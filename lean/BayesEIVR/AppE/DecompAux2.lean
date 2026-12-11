import BayesEIVR.AppE.DecompAux1
import BayesEIVR.AppB.Fit
import BayesEIVR.AppC.Sandwich

/-!
# The Gaussian part of the true-model fit: definitions and an orthogonal rotation of the noise

Paper: Appendix E, Lemma `appE:lem:decomp` (Gaussian part of the true-model fit): the displayed
definitions, and the step of the proof of (b) in which `Ẽ = E_{S₀} - ατ_z(1+αω‖β⋆‖²)⁻¹e⋆β⋆ᵀ` is
shown to be independent of `e⋆`.

Definitions (at a fixed `n`, truth `θ`, as functions of the noise `ω = (ε, E)`):
`1 + αω‖β⋆‖²` is `decVar`, `e⋆ = ατ_zE_{S₀}β⋆ - ε` is `eStar`,
`X_{0,S₀}(β_{0,S₀} - αβ⋆)/σ` is `decM`, `z_e = zE`, `χ_e = chiE`, `Σ⋆ = SigmaStar`,
`𝐞 = ebold = e⋆ - decM`, `r⋆ = rStar`, `Ẽ = Etil`, `𝐚 = abold`, `ℓ_e = ellE`, `δ_e = deltaE`,
`ξ^G = xiG`, `𝐮 = uvec`, `𝐮^G = uG`. The convention `𝐚 = 0` on `{𝐞 = 0}` is automatic, as
`𝐚 = ‖𝐞‖⁻¹Ẽᵀ𝐞` and `0⁻¹ = 0` (`abold_of_ebold_eq_zero`).

The rotation. Write `b = ατ_zβ⋆` (`decBeta`), so `e⋆ᵢ = -εᵢ + bᵀE_{i,S₀}` and `‖b‖² = αω‖β⋆‖²`.
Each row `(εᵢ, E_{i,S₀})` of the noise is rotated by the Householder reflection that maps the
first basis vector to `(-1, b)/(1 + ‖b‖²)^{1/2}`: the rows `decW` (indexed by
`Fin n ⊕ (Fin n × S₀)`) are orthogonal, with squared norms `1 + αω‖β⋆‖²` (the `e⋆ᵢ`) and `1`
(`decW_orth`). With `F = I - γbbᵀ`, `γ = {ρ(ρ+1)}⁻¹`, `ρ = (1+‖b‖²)^{1/2}` (`decF`),
`Ẽ_{ik} = ∑ⱼ F_{kj} hᵢⱼ` where the `hᵢⱼ` are the forms of the second kind (`Etil_eq`), and
`FFᵀ = Σ⋆`, `‖Fz‖ ≤ ‖z‖` (`decF_mul_transpose`, `sqNorm_decF_mulVec_le`). Hence
`(e⋆, 𝐚) = decRed(decPhi ω)` (`pair_eq_decRed`), where `decPhi` collects the rotated forms and
`decRed(g, h) = (g, F hᵀa(g))`, `a(g) = (g - decM)/‖g - decM‖`.

Status: proved. Departures: none in the definitions (they are the paper's displays).
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace BayesEIVR

/-! ### Rows of noise weights -/

section Rows

variable {n p : ℕ}

/-- The noise weights of the form `a εᵢ + ∑ₗ ρₗ E_{il}`. -/
def rowW (i : Fin n) (a : ℝ) (ρ : Fin p → ℝ) : NIdx n p → ℝ
  | .inl i' => if i' = i then a else 0
  | .inr q => if q.1 = i then ρ q.2 else 0

lemma rowW_noise (i : Fin n) (a : ℝ) (ρ : Fin p → ℝ) (ω : Noise n p) :
    ∑ k, rowW i a ρ k * noiseCoord k ω = a * ω.1 i + ∑ l, ρ l * ω.2 i l := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, rowW, noiseCoord, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

lemma rowW_dot (i i' : Fin n) (a a' : ℝ) (ρ ρ' : Fin p → ℝ) :
    ∑ k, rowW i a ρ k * rowW i' a' ρ' k =
      if i = i' then a * a' + ∑ l, ρ l * ρ' l else 0 := by
  by_cases h : i = i'
  · subst h
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, rowW, mul_ite, ite_mul, mul_zero,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases k with i'' | ⟨i'', j⟩
    · simp only [rowW]; split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) h | simp
    · simp only [rowW]; split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) h | simp

lemma sum_extZero_mul_extZero {U : Finset (Fin p)} (f g : U → ℝ) :
    ∑ l, extZero f l * extZero g l = f ⬝ᵥ g := by
  rw [sum_mul_extZero]
  simp only [extZero_coe, dotProduct]

lemma sum_extZero_mul_noise {U : Finset (Fin p)} (f : U → ℝ) (x : Fin p → ℝ) :
    ∑ l, extZero f l * x l = ∑ j : U, f j * x j := by
  rw [show (fun l ↦ extZero f l * x l) = fun l ↦ x l * extZero f l from
    funext fun _ ↦ mul_comm _ _, sum_mul_extZero]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end Rows

/-- `X_{0,S₀}ᵀ y` for `y ∈ ℝⁿ`. -/
noncomputable def decXt {n p : ℕ} (θ : Truth n p) (y : Fin n → ℝ) : θ.supp → ℝ :=
  fun j ↦ ∑ i, θ.X0 i j * y i

/-- The scalar identities behind the rotation: with `γ = {ρ(ρ+1)}⁻¹` and `N = ρ² - 1`,
`ρ(1 - γN) = 1` and `2γ - γ²N = 1/ρ²`. -/
lemma decGam_scalar {ρ : ℝ} (hρ : 0 < ρ) :
    ρ * (1 - 1 / (ρ * (ρ + 1)) * (ρ ^ 2 - 1)) = 1 ∧
      2 * (1 / (ρ * (ρ + 1))) - (1 / (ρ * (ρ + 1))) ^ 2 * (ρ ^ 2 - 1) = 1 / ρ ^ 2 := by
  have h1 : ρ + 1 ≠ 0 := by positivity
  constructor
  · field_simp; ring
  · field_simp; ring

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-! ### The definitions of `appE:lem:decomp` -/

/-- `1 + αω‖β⋆‖²`, the variance of the entries of `e⋆`. -/
noncomputable def decVar : ℝ := 1 + s.α * s.ω * sqNorm (s.betaStar θ)

/-- `b = ατ_z β⋆`. -/
noncomputable def decBeta : θ.supp → ℝ := (s.α * s.τz) • s.betaStar θ

/-- `e⋆ = ατ_z E_{S₀}β⋆ - ε ∈ ℝⁿ` (`appE:lem:decomp`). -/
noncomputable def eStar (ω : Noise n p) : Fin n → ℝ :=
  fun i ↦ s.α * s.τz * ∑ j : θ.supp, ω.2 i j * s.betaStar θ j - ω.1 i

/-- The deterministic vector `X_{0,S₀}(β_{0,S₀} - αβ⋆)/σ ∈ ℝⁿ`. -/
noncomputable def decM : Fin n → ℝ :=
  fun i ↦ (∑ j : θ.supp, θ.X0 i j * (θ.β0 j - s.α * s.betaStar θ j)) / s.σ

/-- `z_e = (β_{0,S₀} - αβ⋆)ᵀX_{0,S₀}ᵀe⋆/(n^{1/2}σ)` (`appE:lem:decomp`). -/
noncomputable def zE (ω : Noise n p) : ℝ := (s.decM θ ⬝ᵥ s.eStar θ ω) / √(n : ℝ)

/-- `χ_e = {‖e⋆‖² - n(1 + αω‖β⋆‖²)}/n^{1/2}` (`appE:lem:decomp`). -/
noncomputable def chiE (ω : Noise n p) : ℝ :=
  (sqNorm (s.eStar θ ω) - n * s.decVar θ) / √(n : ℝ)

/-- `Σ⋆ = I - αω(1 + αω‖β⋆‖²)⁻¹β⋆β⋆ᵀ` (`appE:lem:decomp`). -/
noncomputable def SigmaStar : Matrix θ.supp θ.supp ℝ :=
  1 - (s.α * s.ω / s.decVar θ) • vecMulVec (s.betaStar θ) (s.betaStar θ)

/-- `𝐞 = e⋆ - σ⁻¹X_{0,S₀}(β_{0,S₀} - αβ⋆)` (`appE:lem:decomp`). -/
noncomputable def ebold (ω : Noise n p) : Fin n → ℝ := s.eStar θ ω - s.decM θ

/-- `r⋆ = 1 + αω‖β⋆‖² + q⋆` (`appE:lem:decomp`). -/
noncomputable def rStar : ℝ := s.decVar θ + s.qStar θ

/-- `Ẽ = E_{S₀} - ατ_z(1 + αω‖β⋆‖²)⁻¹e⋆β⋆ᵀ` (proof of `appE:lem:decomp`). -/
noncomputable def Etil (ω : Noise n p) : Matrix (Fin n) θ.supp ℝ :=
  fun i j ↦ ω.2 i j - s.α * s.τz / s.decVar θ * s.eStar θ ω i * s.betaStar θ j

/-- `𝐚 = Ẽᵀ𝐞/‖𝐞‖`, with `𝐚 = 0` when `𝐞 = 0` (`appE:lem:decomp`). -/
noncomputable def abold (ω : Noise n p) : θ.supp → ℝ :=
  (√(sqNorm (s.ebold θ ω)))⁻¹ • ((s.Etil θ ω)ᵀ *ᵥ s.ebold θ ω)

/-- `ℓ_e = (2ω/v(β⋆) - αω/(1+αω‖β⋆‖²)) z_e + ω(α/(1+αω‖β⋆‖²) - 1/v(β⋆)) χ_e`. -/
noncomputable def ellE (ω : Noise n p) : ℝ :=
  (2 * s.ω / s.v (s.betaStar θ) - s.α * s.ω / s.decVar θ) * s.zE θ ω
    + s.ω * (s.α / s.decVar θ - 1 / s.v (s.betaStar θ)) * s.chiE θ ω

/-- `δ_e = ‖𝐞‖/(n r⋆)^{1/2} - 1` (`appE:lem:decomp`). -/
noncomputable def deltaE (ω : Noise n p) : ℝ :=
  √(sqNorm (s.ebold θ ω)) / √(n * s.rStar θ) - 1

/-- `ξ^G = αX_{0,S₀}ᵀe⋆/(n^{1/2}σ) + ατ_z r⋆^{1/2} 𝐚` (`appE:lem:decomp`). -/
noncomputable def xiG (ω : Noise n p) : θ.supp → ℝ :=
  (s.α / (√(n : ℝ) * s.σ)) • decXt θ (s.eStar θ ω)
    + (s.α * s.τz * √(s.rStar θ)) • s.abold θ ω

/-- `𝐮 = n^{1/2}(b̂_{S₀} - β⋆)` (`appE:lem:decomp`). -/
noncomputable def uvec (ω : Noise n p) : θ.supp → ℝ :=
  √(n : ℝ) • (s.bhat (s.data θ ω) θ.supp - s.betaStar θ)

/-- `𝐮^G = -v(β⋆)⁻¹{∇²E₀[J_{S₀}](β⋆)}⁻¹ξ^G` (`appE:lem:decomp`). -/
noncomputable def uG (ω : Noise n p) : θ.supp → ℝ :=
  -(s.v (s.betaStar θ))⁻¹ • ((s.popHess θ θ.supp (s.betaStar θ))⁻¹ *ᵥ s.xiG θ ω)

lemma abold_of_ebold_eq_zero {ω : Noise n p} (h : s.ebold θ ω = 0) : s.abold θ ω = 0 := by
  simp [abold, h, sqNorm]

/-! ### Scalar facts -/

lemma sqNorm_decBeta : sqNorm (s.decBeta θ) = s.α * s.ω * sqNorm (s.betaStar θ) := by
  rw [decBeta, sqNorm_smul, mul_pow, s.identities.2.1]

lemma decVar_eq : s.decVar θ = 1 + sqNorm (s.decBeta θ) := by
  rw [sqNorm_decBeta, decVar]

lemma one_le_decVar : 1 ≤ s.decVar θ := by
  rw [decVar_eq]; linarith [sqNorm_nonneg (s.decBeta θ)]

lemma decVar_pos : 0 < s.decVar θ := lt_of_lt_of_le one_pos (s.one_le_decVar θ)

/-- `γ = {ρ(ρ + 1)}⁻¹`, `ρ = (1 + αω‖β⋆‖²)^{1/2}`. -/
noncomputable def decGam : ℝ := 1 / (√(s.decVar θ) * (√(s.decVar θ) + 1))

lemma decGam_id1 : √(s.decVar θ) * (1 - s.decGam θ * sqNorm (s.decBeta θ)) = 1 := by
  have h0 := s.decVar_pos θ
  have hρ : 0 < √(s.decVar θ) := Real.sqrt_pos.2 h0
  have hsq : √(s.decVar θ) ^ 2 = s.decVar θ := Real.sq_sqrt h0.le
  have hN : sqNorm (s.decBeta θ) = √(s.decVar θ) ^ 2 - 1 := by rw [hsq, decVar_eq]; ring
  rw [hN, decGam]
  exact (decGam_scalar hρ).1

lemma decGam_id2 :
    2 * s.decGam θ - s.decGam θ ^ 2 * sqNorm (s.decBeta θ) = 1 / s.decVar θ := by
  have h0 := s.decVar_pos θ
  have hρ : 0 < √(s.decVar θ) := Real.sqrt_pos.2 h0
  have hsq : √(s.decVar θ) ^ 2 = s.decVar θ := Real.sq_sqrt h0.le
  have hN : sqNorm (s.decBeta θ) = √(s.decVar θ) ^ 2 - 1 := by rw [hsq, decVar_eq]; ring
  have := (decGam_scalar hρ).2
  rw [hN, decGam, this, hsq]

lemma decGam_id3 :
    1 / s.decVar θ - 2 * s.decGam θ + s.decGam θ ^ 2 * sqNorm (s.decBeta θ) = 0 := by
  linarith [s.decGam_id2 θ]

/-! ### The rotation -/

/-- The orthogonal rows of the rotated noise: `inl i` gives `e⋆ᵢ`, `inr (i, j)` gives the
`j`-th coordinate of the rotated `i`-th row orthogonal to it. -/
noncomputable def decW : Fin n ⊕ (Fin n × θ.supp) → NIdx n p → ℝ
  | .inl i => rowW i (-1) (extZero (s.decBeta θ))
  | .inr q => rowW q.1 (s.decBeta θ q.2 / √(s.decVar θ))
      (extZero (Pi.single q.2 (1 : ℝ) - (s.decGam θ * s.decBeta θ q.2) • s.decBeta θ))

/-- The squared norms of the rows `decW`. -/
noncomputable def decD : Fin n ⊕ (Fin n × θ.supp) → ℝ
  | .inl _ => s.decVar θ
  | .inr _ => 1

/-- The rows `decW` are orthogonal with squared norms `decD`.

Status: proved. -/
theorem decW_orth (k k' : Fin n ⊕ (Fin n × θ.supp)) :
    ∑ m, s.decW θ k m * s.decW θ k' m = if k = k' then s.decD θ k else 0 := by
  classical
  have h0 := s.decVar_pos θ
  have hρ : 0 < √(s.decVar θ) := Real.sqrt_pos.2 h0
  have hsq : √(s.decVar θ) ^ 2 = s.decVar θ := Real.sq_sqrt h0.le
  set b := s.decBeta θ
  set γ := s.decGam θ
  have h1 := s.decGam_id1 θ
  have h3 := s.decGam_id3 θ
  rcases k with i | ⟨i, j⟩ <;> rcases k' with i' | ⟨i', j'⟩
  · simp only [decW, decD, rowW_dot, sum_extZero_mul_extZero, Sum.inl.injEq]
    split_ifs <;> simp [decVar_eq, sqNorm_eq_dot]
  · simp only [decW, decD, rowW_dot, sum_extZero_mul_extZero, reduceCtorEq, ite_false]
    split_ifs
    · simp only [dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one,
        ← sqNorm_eq_dot]
      have : b j' * (1 - γ * sqNorm b) = b j' / √(s.decVar θ) := by
        rw [eq_div_iff hρ.ne']; linear_combination b j' * h1
      linear_combination this
    · rfl
  · simp only [decW, decD, rowW_dot, sum_extZero_mul_extZero, reduceCtorEq, ite_false]
    split_ifs
    · simp only [sub_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul, one_mul,
        ← sqNorm_eq_dot]
      have : b j * (1 - γ * sqNorm b) = b j / √(s.decVar θ) := by
        rw [eq_div_iff hρ.ne']; linear_combination b j * h1
      linear_combination this
    · rfl
  · simp only [decW, decD, rowW_dot, sum_extZero_mul_extZero, Sum.inr.injEq, Prod.mk.injEq]
    by_cases hi : i = i'
    · subst hi
      simp only [ite_true, true_and]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        single_dotProduct, dotProduct_single, smul_eq_mul, one_mul, mul_one, ← sqNorm_eq_dot,
        Pi.sub_apply, Pi.smul_apply]
      have hs : (Pi.single j (1 : ℝ) : θ.supp → ℝ) j' = if j = j' then 1 else 0 := by
        by_cases h : j = j'
        · subst h; simp
        · simp [Ne.symm h, h]
      rw [hs]
      have e : b j / √(s.decVar θ) * (b j' / √(s.decVar θ)) = b j * b j' / s.decVar θ := by
        rw [div_mul_div_comm, Real.mul_self_sqrt h0.le]
      rw [e]
      split_ifs with hj
      · subst hj
        linear_combination (b j) ^ 2 * h3
      · linear_combination (b j * b j') * h3
    · simp [hi]

/-- `F = I - γbbᵀ`. -/
noncomputable def decF : Matrix θ.supp θ.supp ℝ :=
  1 - s.decGam θ • vecMulVec (s.decBeta θ) (s.decBeta θ)

lemma decF_transpose : (s.decF θ)ᵀ = s.decF θ := by
  simp [decF, transpose_vecMulVec]

/-- `FFᵀ = Σ⋆`.

Status: proved. -/
theorem decF_mul_transpose : s.decF θ * (s.decF θ)ᵀ = s.SigmaStar θ := by
  rw [decF_transpose]
  have h2 := s.decGam_id2 θ
  set V := vecMulVec (s.decBeta θ) (s.decBeta θ)
  have hvv : V * V = sqNorm (s.decBeta θ) • V := by
    simp only [V]
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul, sqNorm_eq_dot]
  have e : s.decF θ * s.decF θ =
      1 - (2 * s.decGam θ - s.decGam θ ^ 2 * sqNorm (s.decBeta θ)) • V := by
    rw [show s.decF θ = 1 - s.decGam θ • V from rfl]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hvv]
    module
  rw [e, h2]
  ext k l
  simp only [SigmaStar, V, decBeta, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul]
  have hid := s.identities.2.1
  have h0 := (s.decVar_pos θ).ne'
  field_simp
  linear_combination (-(s.betaStar θ k * s.betaStar θ l)) * hid

/-- `‖Fz‖ ≤ ‖z‖`: `‖Fz‖² = ‖z‖² - (bᵀz)²/(1 + αω‖β⋆‖²)`.

Status: proved. -/
theorem sqNorm_decF_mulVec_le (z : θ.supp → ℝ) : sqNorm (s.decF θ *ᵥ z) ≤ sqNorm z := by
  have h2 := s.decGam_id2 θ
  have h0 := s.decVar_pos θ
  have e : sqNorm (s.decF θ *ᵥ z) =
      sqNorm z - (2 * s.decGam θ - s.decGam θ ^ 2 * sqNorm (s.decBeta θ)) *
        (s.decBeta θ ⬝ᵥ z) ^ 2 := by
    simp only [decF, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec', sqNorm_eq_dot,
      sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm z (s.decBeta θ)]
    ring
  rw [e, h2]
  have : 0 ≤ 1 / s.decVar θ * (s.decBeta θ ⬝ᵥ z) ^ 2 := by positivity
  linarith

/-! ### Pointwise identities -/

lemma eStar_eq_W (ω : Noise n p) (i : Fin n) :
    s.eStar θ ω i = ∑ m, s.decW θ (.inl i) m * noiseCoord m ω := by
  rw [decW, rowW_noise, sum_extZero_mul_noise]
  simp only [eStar, decBeta, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [neg_one_mul, sub_eq_neg_add]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The rotated forms of the second kind, in closed form:
`hᵢⱼ = bⱼ(εᵢ/ρ - γ bᵀE_{i,S₀}) + E_{ij}`. -/
lemma decH_eq (ω : Noise n p) (i : Fin n) (j : θ.supp) :
    ∑ m, s.decW θ (.inr (i, j)) m * noiseCoord m ω =
      s.decBeta θ j * (ω.1 i / √(s.decVar θ)
        - s.decGam θ * ∑ l : θ.supp, s.decBeta θ l * ω.2 i l) + ω.2 i j := by
  rw [decW, rowW_noise, sum_extZero_mul_noise]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
    Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [show ∑ x : θ.supp, s.decGam θ * s.decBeta θ j * s.decBeta θ x * ω.2 i x =
      s.decGam θ * s.decBeta θ j * ∑ x : θ.supp, s.decBeta θ x * ω.2 i x by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

/-- `Ẽ_{ik} = ∑ⱼ F_{kj} hᵢⱼ`.

Status: proved. -/
theorem Etil_eq (ω : Noise n p) (i : Fin n) (k : θ.supp) :
    s.Etil θ ω i k =
      ∑ j, s.decF θ k j * ∑ m, s.decW θ (.inr (i, j)) m * noiseCoord m ω := by
  have h0 := s.decVar_pos θ
  have hρ : 0 < √(s.decVar θ) := Real.sqrt_pos.2 h0
  have hsq : √(s.decVar θ) ^ 2 = s.decVar θ := Real.sq_sqrt h0.le
  have h1 := s.decGam_id1 θ
  simp_rw [decH_eq]
  set b := s.decBeta θ
  set γ := s.decGam θ
  set T := ∑ l : θ.supp, b l * ω.2 i l
  set c := ω.1 i / √(s.decVar θ) - γ * T
  have hF : ∀ j, s.decF θ k j = (if k = j then 1 else 0) - γ * (b k * b j) := by
    intro j
    simp only [decF, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Matrix.one_apply,
      smul_eq_mul, γ, b]
  simp_rw [hF, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have e1 : ∑ j, γ * (b k * b j) * (b j * c + ω.2 i j) =
      γ * b k * (sqNorm b * c + T) := by
    have : ∑ j, γ * (b k * b j) * (b j * c + ω.2 i j) =
        γ * b k * c * ∑ j, b j ^ 2 + γ * b k * ∑ j, b j * ω.2 i j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [this]; simp only [sqNorm, T]; ring
  rw [e1]
  have hT : s.eStar θ ω i = T - ω.1 i := by
    simp only [eStar, T, b, decBeta, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hb : b k = s.α * s.τz * s.betaStar θ k := rfl
  simp only [Etil, hT]
  set ρ := √(s.decVar θ) with hρdef
  have hc0 : s.decVar θ = ρ ^ 2 := hsq.symm
  have hγ : γ * (ρ + 1) * ρ = 1 := by
    simp only [γ, decGam]; rw [← hρdef]; field_simp
  -- `c - γ(Nc + T) = -(T - εᵢ)/(1 + αω‖β⋆‖²)`
  have key : c - γ * (sqNorm b * c + T) = -(T - ω.1 i) / s.decVar θ := by
    have h1' : 1 - γ * sqNorm b = 1 / ρ := by
      rw [eq_div_iff hρ.ne']; linear_combination h1
    rw [show c - γ * (sqNorm b * c + T) = c * (1 - γ * sqNorm b) - γ * T by ring, h1', hc0]
    simp only [c]
    field_simp
    linear_combination (-(T * ρ)) * hγ
  rw [show b k * c + ω.2 i k - γ * b k * (sqNorm b * c + T) =
      ω.2 i k + b k * (c - γ * (sqNorm b * c + T)) by ring, key, hb]
  ring

/-- `a(g) = (g - decM)/‖g - decM‖` (zero when `g = decM`). -/
noncomputable def decA (g : Fin n → ℝ) : Fin n → ℝ :=
  (√(sqNorm (g - s.decM θ)))⁻¹ • (g - s.decM θ)

/-- The rotated noise: `(e⋆, h)`. -/
noncomputable def decPhi (ω : Noise n p) : (Fin n → ℝ) × (Fin n × θ.supp → ℝ) :=
  MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ (Fin n × θ.supp) ↦ ℝ)
    (fun k ↦ ∑ m, s.decW θ k m * noiseCoord m ω)

/-- `(g, h) ↦ (g, F hᵀa(g))`. -/
noncomputable def decRed (x : (Fin n → ℝ) × (Fin n × θ.supp → ℝ)) :
    (Fin n → ℝ) × (θ.supp → ℝ) :=
  (x.1, s.decF θ *ᵥ fun j ↦ ∑ i, s.decA θ x.1 i * x.2 (i, j))

lemma decPhi_fst (ω : Noise n p) : (s.decPhi θ ω).1 = s.eStar θ ω := by
  funext i; rw [eStar_eq_W]; rfl

lemma decPhi_snd (ω : Noise n p) (q : Fin n × θ.supp) :
    (s.decPhi θ ω).2 q = ∑ m, s.decW θ (.inr q) m * noiseCoord m ω := rfl

/-- `(e⋆, 𝐚) = decRed(decPhi ω)`.

Status: proved. -/
theorem pair_eq_decRed (ω : Noise n p) :
    (s.eStar θ ω, s.abold θ ω) = s.decRed θ (s.decPhi θ ω) := by
  simp only [decRed, decPhi_fst, Prod.mk.injEq, true_and]
  funext k
  simp only [abold, ebold, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, transpose_apply,
    decA]
  simp_rw [Etil_eq, decPhi_snd, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Scales

end BayesEIVR
