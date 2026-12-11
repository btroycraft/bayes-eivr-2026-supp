import BayesEIVR.AppR.BenchAux2
import BayesEIVR.AppR.BenchAux3

/-!
# The regression benchmark: consequences of `𝓔_K`, scores `ζ_j`, weights, and Part (a)

Paper: Appendix R (`app:regression`), Subsection `appR:sec:proof`, displays `appR:eq:QY`,
`appR:eq:BA`, `appR:eq:fixedk`, `appR:eq:prod`, `appR:eq:weights`, and the proof of Proposition
`appR:prop:bench`(a).

We derive the deterministic bounds `appR:eq:QY`, `appR:eq:BA`, and `appR:eq:prod` on the
regularity event `regEvent` (`𝓔_K`), represent the inactive scores `ζ_j` and prove their exact
i.i.d. `N(0, 1)` joint law (`zetaVec_law`) via Tonelli's theorem and characteristic functions,
establish the asymptotics `appR:eq:fixedk` and the uniform `R3` envelope for `w⁺_{k,j}`, and
prove the uniform version of Proposition `appR:prop:bench`(a).

Departures from the paper:
- To avoid a null-set exception in the definition of `ζ_j = X_{0,j}ᵀ Q_{S₀} Y / (τ_x σ ‖Q_{S₀} Y‖)`,
  the unit direction `zetaDir` is set to the first coordinate vector `e₀` when `Q_{S₀} Y = 0`.
  On `𝓔_K` with `ε₁ < 1`, `‖Q_{S₀} Y‖ > 0` holds deterministically, so `zetaScore` agrees with the
  paper's `ζ_j` everywhere on `𝓔_K`, while its unconditional law is exact `N(0, I)` with no
  almost-sure qualification.
- All constants (`regC1`, `r3C`, `barWConst`) are explicit closed forms in `s, B, C_R`.
-/

open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped NNReal Topology

namespace BayesEIVR.Regression

/-! ### Explicit constants and deterministic bounds on `𝓔_K` (`appR:eq:QY`, `appR:eq:BA`) -/

/-- The explicit constant `C₁` of `appR:eq:QY`. -/
noncomputable def regC1 (s : Scales) (B CR : ℝ) : ℝ :=
  4 * CR * B ^ 2 / (s.σ ^ 2 * s.τβ ^ 4) + 12 * CR ^ 2 / s.τβ ^ 4

lemma regC1_nonneg (s : Scales) (B CR : ℝ) (hCR : 0 ≤ CR) : 0 ≤ regC1 s B CR := by
  unfold regC1; have := s.σ_pos; have := s.τβ_pos; positivity

/-- Upper deviation `δ_k⁺` of `appR:eq:BA`. -/
noncomputable def deltaPlus (s : Scales) (CR : ℝ) (n s0 P k : ℕ) : ℝ :=
  deltaK (n - s0) P k +
    (etaSq s s0 P k * (1 + s.τβ ^ 2 * n / CR)⁻¹ + (s.τβ ^ 2)⁻¹) /
      (s.τx ^ 2 * s.σ ^ 2 * (n - s0 : ℕ))

/-- Upper exponent multiplier `κ_k⁺ = (1 + ε₁ + C₁/n) / (1 - δ_k)` of `appR:sec:proof`. -/
noncomputable def kappaPlus (s : Scales) (B CR : ℝ) (n s0 P k : ℕ) : ℝ :=
  (1 + epsOne (n - s0) P + regC1 s B CR / n) / (1 - deltaK (n - s0) P k)

/-- Lower exponent multiplier `κ_k⁻ = (1 - ε₁) / (1 + δ_k⁺)` of `appR:sec:proof`. -/
noncomputable def kappaMinus (s : Scales) (CR : ℝ) (n s0 P k : ℕ) : ℝ :=
  (1 - epsOne (n - s0) P) / (1 + deltaPlus s CR n s0 P k)

lemma deltaK_nonneg (m P k : ℕ) (hP : 3 ≤ P) : 0 ≤ deltaK m P k := by
  unfold deltaK yLevel
  have h1 : 0 < Real.log (Real.exp 1 * P) := by
    refine Real.log_pos ?_
    have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have hP' : (3 : ℝ) ≤ P := by exact_mod_cast hP
    nlinarith
  positivity

lemma deltaPlus_ge_deltaK (s : Scales) {CR : ℝ} (hCR : 0 < CR) (n s0 P k : ℕ) (hP : 3 ≤ P) :
    deltaK (n - s0) P k ≤ deltaPlus s CR n s0 P k := by
  unfold deltaPlus etaSq
  have hσ := s.σ_pos; have hτx := s.τx_pos; have hτβ := s.τβ_pos
  have hlog : 0 < Real.log (Real.exp 1 * P) := by
    refine Real.log_pos ?_
    have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have hP' : (3 : ℝ) ≤ P := by exact_mod_cast hP
    nlinarith
  have hnn : 0 ≤ (36 * s.τx ^ 2 * s.σ ^ 2 * (s0 + (k + 1) * Real.log (Real.exp 1 * P)) *
      (1 + s.τβ ^ 2 * n / CR)⁻¹ + (s.τβ ^ 2)⁻¹) / (s.τx ^ 2 * s.σ ^ 2 * (n - s0 : ℕ)) := by
    positivity
  linarith

lemma deltaPlus_nonneg (s : Scales) {CR : ℝ} (hCR : 0 < CR) (n s0 P k : ℕ) (hP : 3 ≤ P) :
    0 ≤ deltaPlus s CR n s0 P k :=
  (deltaK_nonneg (n - s0) P k hP).trans (deltaPlus_ge_deltaK s hCR n s0 P k hP)

lemma epsOne_nonneg (m P : ℕ) (hP : 3 ≤ P) : 0 ≤ epsOne m P := by
  unfold epsOne
  have hlog : 0 < Real.log (Real.exp 1 * P) := by
    refine Real.log_pos ?_
    have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have hP' : (3 : ℝ) ≤ P := by exact_mod_cast hP
    nlinarith
  positivity

lemma kappaMinus_le_one (s : Scales) {CR : ℝ} (hCR : 0 < CR) (n s0 P k : ℕ) (hP : 3 ≤ P) :
    kappaMinus s CR n s0 P k ≤ 1 := by
  unfold kappaMinus
  have h1 := epsOne_nonneg (n - s0) P hP
  have h2 := deltaPlus_nonneg s hCR n s0 P k hP
  rw [div_le_one (by linarith)]
  linarith

/-- Display `appR:eq:QY`: on `𝓔_K` (when `2|S₀| ≤ n` and `|S₀| + log(e P) ≤ n`),
`1 - ε₁ ≤ ‖Q_{S₀} Y‖² / (σ² (n - |S₀|)) ≤ 1 + ε₁ + C₁ / n`.

Status: proved. -/
theorem eq_QY (s : Scales) {B CR : ℝ} (hCR : 1 ≤ CR) {n p K : ℕ} {θ : Truth n p}
    (hR1 : R1At B CR θ) (hn : 0 < n) (h2s : 2 * θ.supp.card ≤ n)
    (_hP3 : 3 ≤ p - θ.supp.card)
    (hsnlog : (θ.supp.card : ℝ) + Real.log (Real.exp 1 * (p - θ.supp.card : ℕ)) ≤ n)
    {ω : Noise n p} (hω : ω ∈ regEvent s CR θ K) :
    let m := n - θ.supp.card
    let P := p - θ.supp.card
    1 - epsOne m P ≤
      sqNorm (Qmat s (regX s θ ω) θ.supp *ᵥ regY s θ ω) / (s.σ ^ 2 * m) ∧
    sqNorm (Qmat s (regX s θ ω) θ.supp *ᵥ regY s θ ω) / (s.σ ^ 2 * m) ≤
      1 + epsOne m P + regC1 s B CR / n := by
  intro m P
  have hCR0 : 0 < CR := by linarith
  have hsn : θ.supp.card < n := by omega
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  have hG0 := R1At_gram_posDef hCR0 hn hR1
  have hQeq : Qmat s (regX s θ ω) θ.supp = Qmat s θ.X0 θ.supp := by
    simp [Qmat, Xcol_regX_supp]
  rw [hQeq]
  set P0 := projMat θ.X0 θ.supp
  set Q0 := Qmat s θ.X0 θ.supp
  set Y := regY s θ ω
  obtain ⟨hQ0_split, _, hP0Q0_sq, hQ0X_sq⟩ := eq_Q0 s hCR0 hn hR1
  -- Decompose `Q0 Y = σ (I - P0) ε + P0 Q0 P0 Y`
  have hY_eq : Y = Xcol θ.X0 θ.supp *ᵥ (fun j : θ.supp ↦ θ.β0 j) + s.σ • ω.1 := by
    ext i
    simp only [Y, regY, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Xcol]
    congr 1
    rw [Finset.sum_coe_sort θ.supp (fun j ↦ θ.X0 i j * θ.β0 j)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    simp [θ.β0_eq_zero_of_not_mem hj]
  have h1mP0_Y : (1 - P0) *ᵥ Y = s.σ • ((1 - P0) *ᵥ ω.1) := by
    rw [hY_eq, mulVec_add, mulVec_mulVec, compl_projMat_mul_Xcol θ.X0 hG0, zero_mulVec, zero_add,
      mulVec_smul]
  have hQ0Y : Q0 *ᵥ Y = s.σ • ((1 - P0) *ᵥ ω.1) + (P0 * Q0 * P0) *ᵥ Y := by
    conv_lhs => rw [show Q0 = Qmat s θ.X0 θ.supp from rfl, hQ0_split]
    rw [add_mulVec, h1mP0_Y]
  have horth : (s.σ • ((1 - P0) *ᵥ ω.1)) ⬝ᵥ ((P0 * Q0 * P0) *ᵥ Y) = 0 := by
    rw [smul_dotProduct, smul_eq_mul, dotProduct_mulVec, ← mulVec_transpose]
    have hT : (P0 * Q0 * P0)ᵀ = P0 * Q0 * P0 := by
      simp only [P0, Q0, transpose_mul, projMat_symm θ.X0, Qmat_symm, Matrix.mul_assoc]
    rw [hT, mulVec_mulVec]
    have h0 : (P0 * Q0 * P0) * (1 - P0) = 0 := by
      simp only [P0, Matrix.mul_assoc, projMat_mul_compl θ.X0 hG0, Matrix.mul_zero]
    rw [h0, zero_mulVec, zero_dotProduct, mul_zero]
  have hsq_split : sqNorm (Q0 *ᵥ Y) =
      s.σ ^ 2 * sqNorm ((1 - P0) *ᵥ ω.1) + sqNorm ((P0 * Q0 * P0) *ᵥ Y) := by
    rw [hQ0Y]
    have h := sqNorm_add_smul (s.σ • ((1 - P0) *ᵥ ω.1)) ((P0 * Q0 * P0) *ᵥ Y) 1
    rw [one_smul, mul_one, one_pow, one_mul, horth, mul_zero, add_zero, sqNorm_smul] at h
    exact h
  -- Extract bounds from `ω ∈ regEvent`
  have h4 : |sqNorm ((1 - P0) *ᵥ ω.1) / m - 1| ≤ epsOne m P := hω.2.1
  have h5 : sqNorm (P0 *ᵥ ω.1) ≤ 2 * θ.supp.card + 3 * Real.log (Real.exp 1 * P) := hω.2.2.1
  -- Lower bound
  have hlow : 1 - epsOne m P ≤ sqNorm (Q0 *ᵥ Y) / (s.σ ^ 2 * m) := by
    have h1 : 1 - epsOne m P ≤ sqNorm ((1 - P0) *ᵥ ω.1) / m := by linarith [(abs_le.mp h4).1]
    have h2 : s.σ ^ 2 * sqNorm ((1 - P0) *ᵥ ω.1) / (s.σ ^ 2 * m) =
        sqNorm ((1 - P0) *ᵥ ω.1) / m := by field_simp
    have h3 : 0 ≤ sqNorm ((P0 * Q0 * P0) *ᵥ Y) / (s.σ ^ 2 * m) :=
      div_nonneg (sqNorm_nonneg _) (by positivity)
    rw [hsq_split, add_div, h2]; linarith
  -- Upper bound on `‖P0 Q0 P0 Y‖²`
  have hP0Q0_Y : (P0 * Q0 * P0) *ᵥ Y =
      (Q0 * Xcol θ.X0 θ.supp) *ᵥ (fun j : θ.supp ↦ θ.β0 j) + s.σ • ((P0 * Q0 * P0) *ᵥ ω.1) := by
    rw [hY_eq, mulVec_add, mulVec_smul, mulVec_mulVec]
    congr 1
    have hQX : (P0 * Q0 * P0) * Xcol θ.X0 θ.supp = Q0 * Xcol θ.X0 θ.supp := by
      have h1 : Q0 * Xcol θ.X0 θ.supp = (1 - P0) * Xcol θ.X0 θ.supp +
          (P0 * Q0 * P0) * Xcol θ.X0 θ.supp := by
        conv_lhs => rw [show Q0 = Qmat s θ.X0 θ.supp from rfl, hQ0_split]
        rw [Matrix.add_mul]
      rw [compl_projMat_mul_Xcol θ.X0 hG0, zero_add] at h1
      exact h1.symm
    rw [hQX]
  have hβ_sq : sqNorm (fun j : θ.supp ↦ θ.β0 j) ≤ B ^ 2 := by
    have h1 : sqNorm (fun j : θ.supp ↦ θ.β0 j) = sqNorm θ.β0 := by
      unfold sqNorm
      rw [Finset.sum_coe_sort θ.supp (fun j ↦ θ.β0 j ^ 2)]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      simp [θ.β0_eq_zero_of_not_mem hj]
    rw [h1, ← Real.sq_sqrt (sqNorm_nonneg θ.β0)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hR1.2 2
  have hterm1 : sqNorm ((Q0 * Xcol θ.X0 θ.supp) *ᵥ (fun j : θ.supp ↦ θ.β0 j)) ≤
      CR * B ^ 2 / (s.τβ ^ 4 * n) := by
    calc sqNorm ((Q0 * Xcol θ.X0 θ.supp) *ᵥ (fun j : θ.supp ↦ θ.β0 j))
        ≤ (CR / n) / s.τβ ^ 4 * sqNorm (fun j : θ.supp ↦ θ.β0 j) := hQ0X_sq _
      _ ≤ (CR / n) / s.τβ ^ 4 * B ^ 2 := mul_le_mul_of_nonneg_left hβ_sq (by positivity)
      _ = CR * B ^ 2 / (s.τβ ^ 4 * n) := by ring
  have hterm2 : sqNorm (s.σ • ((P0 * Q0 * P0) *ᵥ ω.1)) ≤
      3 * s.σ ^ 2 * CR ^ 2 / (s.τβ ^ 4 * n) := by
    rw [sqNorm_smul]
    have h1 := hP0Q0_sq ω.1
    have h2 : (1 + s.τβ ^ 2 * n / CR)⁻¹ ≤ CR / (s.τβ ^ 2 * n) := by
      rw [show CR / (s.τβ ^ 2 * n) = (s.τβ ^ 2 * n / CR)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) (by linarith)
    have h3 : (1 + s.τβ ^ 2 * n / CR)⁻¹ ^ 2 ≤ (CR / (s.τβ ^ 2 * n)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    have hP0e : sqNorm (projMat θ.X0 θ.supp *ᵥ ω.1) ≤ 3 * n := by linarith
    calc s.σ ^ 2 * sqNorm ((P0 * Q0 * P0) *ᵥ ω.1)
        ≤ s.σ ^ 2 * ((1 + s.τβ ^ 2 * n / CR)⁻¹ ^ 2 * sqNorm (projMat θ.X0 θ.supp *ᵥ ω.1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ s.σ ^ 2 * ((CR / (s.τβ ^ 2 * n)) ^ 2 * (3 * n)) := by
          gcongr
          exact sqNorm_nonneg _
      _ = 3 * s.σ ^ 2 * CR ^ 2 / (s.τβ ^ 4 * n) := by field_simp
  have hP0Q0_bd : sqNorm ((P0 * Q0 * P0) *ᵥ Y) ≤
      2 * (CR * B ^ 2 / (s.τβ ^ 4 * n)) + 2 * (3 * s.σ ^ 2 * CR ^ 2 / (s.τβ ^ 4 * n)) := by
    rw [hP0Q0_Y]
    have hadd : ∀ u v : Fin n → ℝ, sqNorm (u + v) ≤ 2 * sqNorm u + 2 * sqNorm v := fun u v ↦ by
      have h1 := sqNorm_add_smul u v 1
      have h2 := sqNorm_sub u v
      have h3 : 0 ≤ sqNorm (u - v) := sqNorm_nonneg _
      rw [one_smul, mul_one, one_pow, one_mul] at h1
      linarith
    linarith [hadd ((Q0 * Xcol θ.X0 θ.supp) *ᵥ (fun j : θ.supp ↦ θ.β0 j))
      (s.σ • ((P0 * Q0 * P0) *ᵥ ω.1))]
  have hm_ge : (n : ℝ) / 2 ≤ m := by
    have : (m : ℝ) = (n : ℝ) - θ.supp.card := Nat.cast_sub hsn.le
    have : 2 * (θ.supp.card : ℝ) ≤ n := by exact_mod_cast h2s
    linarith
  have hrem : sqNorm ((P0 * Q0 * P0) *ᵥ Y) / (s.σ ^ 2 * m) ≤ regC1 s B CR / n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : sqNorm ((P0 * Q0 * P0) *ᵥ Y) / (s.σ ^ 2 * m) ≤
        (2 * (CR * B ^ 2 / (s.τβ ^ 4 * n)) + 2 * (3 * s.σ ^ 2 * CR ^ 2 / (s.τβ ^ 4 * n))) /
          (s.σ ^ 2 * (n / 2)) := by
      calc sqNorm ((P0 * Q0 * P0) *ᵥ Y) / (s.σ ^ 2 * m)
          ≤ (2 * (CR * B ^ 2 / (s.τβ ^ 4 * n)) + 2 * (3 * s.σ ^ 2 * CR ^ 2 / (s.τβ ^ 4 * n))) /
              (s.σ ^ 2 * m) := div_le_div_of_nonneg_right hP0Q0_bd (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hm_ge (by positivity))
    have h2 : (2 * (CR * B ^ 2 / (s.τβ ^ 4 * n)) + 2 * (3 * s.σ ^ 2 * CR ^ 2 / (s.τβ ^ 4 * n))) /
        (s.σ ^ 2 * (n / 2)) = regC1 s B CR / n ^ 2 := by
      unfold regC1; field_simp; ring
    have h3 : regC1 s B CR / n ^ 2 ≤ regC1 s B CR / n := by
      refine div_le_div_of_nonneg_left (regC1_nonneg s B CR hCR0.le) hn' ?_
      nlinarith
    linarith
  refine ⟨hlow, ?_⟩
  have h1 : sqNorm ((1 - P0) *ᵥ ω.1) / m ≤ 1 + epsOne m P := by linarith [(abs_le.mp h4).2]
  have h2 : s.σ ^ 2 * sqNorm ((1 - P0) *ᵥ ω.1) / (s.σ ^ 2 * m) =
      sqNorm ((1 - P0) *ᵥ ω.1) / m := by field_simp
  rw [hsq_split, add_div, h2]; linarith

/-- Display `appR:eq:BA`: on `𝓔_K`, for `A ⊆ S₀ᶜ` with `1 ≤ |A| = k ≤ K`,
`τ_x² σ² (n - |S₀|) (1 - δ_k) I ⪯ X_Aᵀ Q_{S₀} X_A ⪯ τ_β⁻² I + X_Aᵀ Q_{S₀} X_A`
`⪯ τ_x² σ² (n - |S₀|) (1 + δ_k⁺) I`.

Status: proved. -/
theorem eq_BA (s : Scales) {B CR : ℝ} (hCR : 0 < CR) {n p K : ℕ} {θ : Truth n p}
    (hR1 : R1At B CR θ) (hsn : θ.supp.card < n)
    {ω : Noise n p} (hω : ω ∈ regEvent s CR θ K)
    {A : Finset (Fin p)} (hdisj : Disjoint A θ.supp) (hk1 : 1 ≤ A.card) (hkK : A.card ≤ K) :
    let X := regX s θ ω
    let Q0 := Qmat s X θ.supp
    let m := n - θ.supp.card
    let P := p - θ.supp.card
    ∀ v : A → ℝ,
      s.τx ^ 2 * s.σ ^ 2 * m * (1 - deltaK m P A.card) * sqNorm v ≤
        v ⬝ᵥ (((Xcol X A)ᵀ * Q0 * Xcol X A) *ᵥ v) ∧
      v ⬝ᵥ (((Xcol X A)ᵀ * Q0 * Xcol X A) *ᵥ v) ≤
        v ⬝ᵥ (((s.τβ ^ 2)⁻¹ • (1 : Matrix A A ℝ) + (Xcol X A)ᵀ * Q0 * Xcol X A) *ᵥ v) ∧
      v ⬝ᵥ (((s.τβ ^ 2)⁻¹ • (1 : Matrix A A ℝ) + (Xcol X A)ᵀ * Q0 * Xcol X A) *ᵥ v) ≤
        s.τx ^ 2 * s.σ ^ 2 * m * (1 + deltaPlus s CR n θ.supp.card P A.card) * sqNorm v := by
  intro X Q0 m P v
  have hn : 0 < n := by omega
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hσ := s.σ_pos; have hτx := s.τx_pos; have hτβ := s.τβ_pos
  have htsm : 0 < s.τx ^ 2 * s.σ ^ 2 * m := by positivity
  have hQeq : Q0 = Qmat s θ.X0 θ.supp := by simp [Q0, X, Qmat, Xcol_regX_supp]
  have hPeq : projMat X θ.supp = projMat θ.X0 θ.supp := by simp [X, projMat, Xcol_regX_supp]
  obtain ⟨hQ0_split, hP0Q0, _, _⟩ := eq_Q0 s hCR hn hR1
  obtain ⟨h_i, h_ii, _⟩ := hω.1 A hdisj hk1 hkK
  set P0 := projMat θ.X0 θ.supp
  set w := Xcol X A *ᵥ v
  -- `vᵀ X_Aᵀ Q0 X_A v = vᵀ M_A v + wᵀ (P0 Q0 P0) w`
  have hquad_split : v ⬝ᵥ (((Xcol X A)ᵀ * Q0 * Xcol X A) *ᵥ v) =
      v ⬝ᵥ (Mmat X θ.supp A *ᵥ v) + w ⬝ᵥ ((P0 * Qmat s θ.X0 θ.supp * P0) *ᵥ w) := by
    have h1 : v ⬝ᵥ (((Xcol X A)ᵀ * Q0 * Xcol X A) *ᵥ v) = w ⬝ᵥ (Qmat s θ.X0 θ.supp *ᵥ w) := by
      rw [hQeq, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        ← mulVec_transpose, transpose_transpose]
    have h2 : v ⬝ᵥ (Mmat X θ.supp A *ᵥ v) = w ⬝ᵥ ((1 - P0) *ᵥ w) := by
      simp only [Mmat, hPeq, P0, Matrix.mul_assoc, ← mulVec_mulVec]
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    rw [h1, h2]
    conv_lhs => rw [hQ0_split]
    rw [add_mulVec, dotProduct_add]
  -- Bounds on `vᵀ M_A v` from clause (i)
  have hMA_abs : |v ⬝ᵥ (((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat X θ.supp A - 1) *ᵥ v)| ≤
      deltaK m P A.card * sqNorm v :=
    (abs_quad_le_opNormSym _ v).trans (mul_le_mul_of_nonneg_right h_i (sqNorm_nonneg v))
  have hMA_expr : v ⬝ᵥ (((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat X θ.supp A - 1) *ᵥ v) =
      (s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ * (v ⬝ᵥ (Mmat X θ.supp A *ᵥ v)) - sqNorm v := by
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      ← sqNorm_eq_dot]
  rw [hMA_expr] at hMA_abs
  have hMA_low : s.τx ^ 2 * s.σ ^ 2 * m * (1 - deltaK m P A.card) * sqNorm v ≤
      v ⬝ᵥ (Mmat X θ.supp A *ᵥ v) := by
    have h1 := (abs_le.mp hMA_abs).1
    have h2 : (1 - deltaK m P A.card) * sqNorm v ≤
        (s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ * (v ⬝ᵥ (Mmat X θ.supp A *ᵥ v)) := by linarith
    calc s.τx ^ 2 * s.σ ^ 2 * m * (1 - deltaK m P A.card) * sqNorm v
        = (s.τx ^ 2 * s.σ ^ 2 * m) * ((1 - deltaK m P A.card) * sqNorm v) := by ring
      _ ≤ (s.τx ^ 2 * s.σ ^ 2 * m) *
          ((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ * (v ⬝ᵥ (Mmat X θ.supp A *ᵥ v))) :=
          mul_le_mul_of_nonneg_left h2 htsm.le
      _ = v ⬝ᵥ (Mmat X θ.supp A *ᵥ v) := by field_simp
  have hMA_high : v ⬝ᵥ (Mmat X θ.supp A *ᵥ v) ≤
      s.τx ^ 2 * s.σ ^ 2 * m * (1 + deltaK m P A.card) * sqNorm v := by
    have h1 := (abs_le.mp hMA_abs).2
    have h2 : (s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ * (v ⬝ᵥ (Mmat X θ.supp A *ᵥ v)) ≤
        (1 + deltaK m P A.card) * sqNorm v := by linarith
    calc v ⬝ᵥ (Mmat X θ.supp A *ᵥ v)
        = (s.τx ^ 2 * s.σ ^ 2 * m) *
          ((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ * (v ⬝ᵥ (Mmat X θ.supp A *ᵥ v))) := by field_simp
      _ ≤ (s.τx ^ 2 * s.σ ^ 2 * m) * ((1 + deltaK m P A.card) * sqNorm v) :=
          mul_le_mul_of_nonneg_left h2 htsm.le
      _ = s.τx ^ 2 * s.σ ^ 2 * m * (1 + deltaK m P A.card) * sqNorm v := by ring
  -- Bound `sqNorm (P0 *ᵥ w) ≤ η_k² * sqNorm v` from clause (ii)
  have hP0w_sq : sqNorm (P0 *ᵥ w) ≤ etaSq s θ.supp.card P A.card * sqNorm v := by
    have h1 : P0 *ᵥ w = (P0 * Xcol X A) *ᵥ v := by simp only [w, mulVec_mulVec]
    rw [h1]
    set z := (P0 * Xcol X A) *ᵥ v
    have hcs := abs_dot_le_opNormRect (P0 * Xcol X A) z v
    rw [← sqNorm_eq_dot, abs_of_nonneg (sqNorm_nonneg z)] at hcs
    have hle : Real.sqrt (sqNorm z) ≤ opNormRect (P0 * Xcol X A) * Real.sqrt (sqNorm v) := by
      by_cases hz : sqNorm z = 0
      · rw [hz, Real.sqrt_zero]; exact mul_nonneg (opNormRect_nonneg _) (Real.sqrt_nonneg _)
      have hpos : 0 < Real.sqrt (sqNorm z) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm hz))
      have hsq : Real.sqrt (sqNorm z) * Real.sqrt (sqNorm z) = sqNorm z :=
        Real.mul_self_sqrt (sqNorm_nonneg _)
      exact le_of_mul_le_mul_left (by rw [hsq]; linarith) hpos
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [Real.sq_sqrt (sqNorm_nonneg z), mul_pow, Real.sq_sqrt (sqNorm_nonneg v)] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right h_ii (sqNorm_nonneg v))
  have hmid_add : v ⬝ᵥ (((s.τβ ^ 2)⁻¹ • (1 : Matrix A A ℝ) + (Xcol X A)ᵀ * Q0 * Xcol X A) *ᵥ v) =
      (s.τβ ^ 2)⁻¹ * sqNorm v + v ⬝ᵥ (((Xcol X A)ᵀ * Q0 * Xcol X A) *ᵥ v) := by
    simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      ← sqNorm_eq_dot]
  refine ⟨?_, ?_, ?_⟩
  · rw [hquad_split]; linarith [(hP0Q0 w).1]
  · rw [hmid_add]; linarith [mul_nonneg (inv_nonneg.mpr (sq_nonneg s.τβ)) (sqNorm_nonneg v)]
  · rw [hmid_add, hquad_split]
    have hP0Q0_hi : w ⬝ᵥ ((P0 * Qmat s θ.X0 θ.supp * P0) *ᵥ w) ≤
        (1 + s.τβ ^ 2 * n / CR)⁻¹ * (etaSq s θ.supp.card P A.card * sqNorm v) :=
      (hP0Q0 w).2.trans (mul_le_mul_of_nonneg_left hP0w_sq (by positivity))
    have hdp : s.τx ^ 2 * s.σ ^ 2 * m * (1 + deltaPlus s CR n θ.supp.card P A.card) =
        s.τx ^ 2 * s.σ ^ 2 * m * (1 + deltaK m P A.card) +
          etaSq s θ.supp.card P A.card * (1 + s.τβ ^ 2 * n / CR)⁻¹ + (s.τβ ^ 2)⁻¹ := by
      unfold deltaPlus
      change s.τx ^ 2 * s.σ ^ 2 * m * (1 + (deltaK m P A.card +
        (etaSq s θ.supp.card P A.card * (1 + s.τβ ^ 2 * n / CR)⁻¹ + (s.τβ ^ 2)⁻¹) /
          (s.τx ^ 2 * s.σ ^ 2 * m))) = _
      field_simp; ring
    rw [hdp]; nlinarith [sqNorm_nonneg v]

/-! ### Score representation `ζ_j` and exact i.i.d. `N(0, 1)` law -/

section Scores

/-- Unit direction `Q_{S₀} Y / ‖Q_{S₀} Y‖` (defaulting to `e₀` on the null set `{Q_{S₀} Y = 0}`). -/
noncomputable def zetaDir (s : Scales) {n p : ℕ} (hn : 0 < n) (θ : Truth n p)
    (ε : Fin n → ℝ) : Fin n → ℝ :=
  let v := Qmat s θ.X0 θ.supp *ᵥ (θ.X0 *ᵥ θ.β0 + s.σ • ε)
  if sqNorm v = 0 then Pi.single ⟨0, hn⟩ 1 else (Real.sqrt (sqNorm v))⁻¹ • v

lemma sqNorm_zetaDir (s : Scales) {n p : ℕ} (hn : 0 < n) (θ : Truth n p) (ε : Fin n → ℝ) :
    sqNorm (zetaDir s hn θ ε) = 1 := by
  unfold zetaDir
  dsimp only
  split_ifs with h
  · simp [sqNorm, Pi.single_apply]
  · rw [sqNorm_smul, inv_pow, Real.sq_sqrt (sqNorm_nonneg _), inv_mul_cancel₀ h]

lemma measurable_zetaDir (s : Scales) {n p : ℕ} (hn : 0 < n) (θ : Truth n p) :
    Measurable (zetaDir s hn θ) := by
  set f : (Fin n → ℝ) → Fin n → ℝ := fun ε ↦ Qmat s θ.X0 θ.supp *ᵥ (θ.X0 *ᵥ θ.β0 + s.σ • ε)
  have hf : Measurable f :=
    measurable_pi_iff.2 fun i ↦ by
      simp only [f, mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
  have hsq : Measurable fun ε ↦ sqNorm (f ε) := continuous_sqNorm.measurable.comp hf
  have hset : MeasurableSet {ε | sqNorm (f ε) = 0} :=
    measurableSet_eq_fun hsq measurable_const
  refine Measurable.ite hset measurable_const ?_
  refine measurable_pi_iff.2 fun i ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  exact ((hsq.sqrt).inv).mul ((measurable_pi_apply i).comp hf)

/-- Standardized score `ζ_j = u(ε)ᵀ E_{·,j}` of column `j` (`appR:sec:proof`). -/
noncomputable def zetaScore (s : Scales) {n p : ℕ} (hn : 0 < n) (θ : Truth n p)
    (ω : Noise n p) (j : Fin p) : ℝ :=
  zetaDir s hn θ ω.1 ⬝ᵥ (fun i ↦ ω.2 i j)

/-- Equivalence indexing `S₀ᶜ` by `Fin (p - |S₀|)`. -/
noncomputable def complEquiv {n p : ℕ} (θ : Truth n p) :
    ↥(θ.suppᶜ) ≃ Fin (p - θ.supp.card) :=
  (θ.suppᶜ).equivFin.trans
    (Fin.castOrderIso (by rw [Finset.card_compl, Fintype.card_fin])).toEquiv

/-- Vector `(ζ_j)_{j ∉ S₀}` indexed by `Fin (p - |S₀|)`. -/
noncomputable def zetaVec (s : Scales) {n p : ℕ} (hn : 0 < n) (θ : Truth n p)
    (ω : Noise n p) : Fin (p - θ.supp.card) → ℝ :=
  fun r ↦ zetaScore s hn θ ω ((complEquiv θ).symm r).1

lemma measurable_zetaVec (s : Scales) {n p : ℕ} (hn : 0 < n) (θ : Truth n p) :
    Measurable (zetaVec s hn θ) := by
  refine measurable_pi_iff.2 fun r ↦ ?_
  simp only [zetaVec, zetaScore, dotProduct]
  have h1 : ∀ i, Measurable fun ω : Noise n p ↦ zetaDir s hn θ ω.1 i := fun i ↦
    (measurable_pi_apply i).comp ((measurable_zetaDir s hn θ).comp measurable_fst)
  have h2 : ∀ i, Measurable fun ω : Noise n p ↦ ω.2 i ((complEquiv θ).symm r).1 := fun i ↦
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)
  exact Finset.measurable_sum _ fun i _ ↦ (h1 i).mul (h2 i)

/-- For a fixed unit vector `u ∈ ℝⁿ`, `(uᵀ E_{·,j})_{j ∉ S₀}` has exact law `N_P(0, I_P)`. -/
private lemma map_unit_dot_E {n p : ℕ} (θ : Truth n p) {u : Fin n → ℝ} (hu : sqNorm u = 1) :
    (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).map
      (fun E (r : Fin (p - θ.supp.card)) ↦ u ⬝ᵥ (fun i ↦ E i ((complEquiv θ).symm r).1)) =
      stdLaw (p - θ.supp.card) := by
  open Complex in
  set P := p - θ.supp.card
  set μE : Measure (Fin n → Fin p → ℝ) :=
    Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ gaussianReal 0 1
  let g : (Fin n → Fin p → ℝ) → Fin P → ℝ :=
    fun E r ↦ u ⬝ᵥ (fun i ↦ E i ((complEquiv θ).symm r).1)
  have hgm : Measurable g :=
    measurable_pi_iff.2 fun r ↦ by simp only [g, dotProduct]; fun_prop
  rw [stdLaw, ← charFun_eq_pi_iff]
  intro t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    integral_map hgm.aemeasurable (by fun_prop)]
  -- Express inner product as a sum over rows `i : Fin n`
  let c : Fin p → ℝ := fun j ↦
    if h : j ∈ θ.suppᶜ then t (complEquiv θ ⟨j, h⟩) else 0
  have hinner : ∀ E : Fin n → Fin p → ℝ,
      cexp ((inner ℝ (WithLp.toLp 2 (g E)) t : ℝ) * I) =
        ∏ i : Fin n, cexp ((∑ j : Fin p, (u i * c j) * E i j : ℝ) * I) := by
    intro E
    rw [← Complex.exp_sum]; congr 2
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    push_cast; rw [← Finset.sum_mul]; congr 1
    have hre : ∑ r : Fin P, t.ofLp r * g E r = ∑ i : Fin n, ∑ j : Fin p, u i * c j * E i j := by
      simp only [g, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc ∑ r : Fin P, t.ofLp r * (u i * E i ((complEquiv θ).symm r).1)
          = ∑ j : ↥(θ.suppᶜ), t.ofLp (complEquiv θ j) * (u i * E i j.1) := by
            rw [← (complEquiv θ).symm.sum_comp]
            refine Finset.sum_congr rfl fun r _ ↦ by simp
        _ = ∑ j ∈ θ.suppᶜ, (u i * c j) * E i j := by
            rw [← Finset.sum_coe_sort (θ.suppᶜ)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [c, j.2, dite_true]; ring
        _ = ∑ j : Fin p, (u i * c j) * E i j := by
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
            simp only [c, hj, dite_false, mul_zero, zero_mul]
    exact_mod_cast hre
  simp_rw [hinner]
  rw [integral_fintype_prod_eq_prod
    (f := fun i (row : Fin p → ℝ) ↦ cexp ((∑ j : Fin p, (u i * c j) * row j : ℝ) * I))]
  simp_rw [integral_cexp_pi, ← Complex.exp_sum]
  have hcsq : ∑ j : Fin p, c j ^ 2 = ∑ r : Fin P, t.ofLp r ^ 2 := by
    calc ∑ j : Fin p, c j ^ 2
        = ∑ j ∈ θ.suppᶜ, c j ^ 2 := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
          simp only [c, hj, dite_false, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      _ = ∑ j : ↥(θ.suppᶜ), t.ofLp (complEquiv θ j) ^ 2 := by
          rw [← Finset.sum_coe_sort (θ.suppᶜ)]
          refine Finset.sum_congr rfl fun j _ ↦ by simp only [c, j.2, dite_true]
      _ = ∑ r : Fin P, t.ofLp r ^ 2 := (complEquiv θ).sum_comp (fun r : Fin P ↦ t.ofLp r ^ 2)
  have hsum : ∑ i : Fin n, -((∑ j : Fin p, (u i * c j) ^ 2 : ℝ) : ℂ) / 2 =
      ∑ r : Fin P, -((t.ofLp r ^ 2 : ℝ) : ℂ) / 2 := by
    have hrow : ∀ i : Fin n,
        ∑ j : Fin p, (u i * c j) ^ 2 = u i ^ 2 * ∑ r : Fin P, t.ofLp r ^ 2 := by
      intro i
      rw [← hcsq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrow]
    rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    congr 2
    push_cast
    rw [← Finset.sum_mul]
    have huC : (∑ i : Fin n, (u i : ℂ) ^ 2) = 1 := by
      have : (∑ i : Fin n, (u i : ℂ) ^ 2) = ((sqNorm u : ℝ) : ℂ) := by
        unfold sqNorm; push_cast; rfl
      rw [this, hu, Complex.ofReal_one]
    rw [huC, one_mul]
  rw [hsum, Complex.exp_sum]
  congr 1; ext r
  rw [charFun_gaussianReal]; push_cast; congr 1; ring

/-- Exact joint law of the standardized inactive scores (`appR:sec:proof`):
under `noiseLaw n p`, `(ζ_j)_{j ∉ S₀}` has law `N_{p - |S₀|}(0, I)`.

Status: proved. -/
theorem zetaVec_law (s : Scales) {n p : ℕ} (hn : 0 < n) (θ : Truth n p) :
    (noiseLaw n p).map (zetaVec s hn θ) = stdLaw (p - θ.supp.card) := by
  ext S hS
  rw [Measure.map_apply (measurable_zetaVec s hn θ) hS]
  have hpre : MeasurableSet (zetaVec s hn θ ⁻¹' S) := (measurable_zetaVec s hn θ) hS
  rw [noiseLaw, Measure.prod_apply hpre]
  have hsec : ∀ ε : Fin n → ℝ,
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)
        (Prod.mk ε ⁻¹' (zetaVec s hn θ ⁻¹' S)) = stdLaw (p - θ.supp.card) S := by
    intro ε
    let g : (Fin n → Fin p → ℝ) → Fin (p - θ.supp.card) → ℝ :=
      fun E r ↦ zetaDir s hn θ ε ⬝ᵥ (fun i ↦ E i ((complEquiv θ).symm r).1)
    have hgm : Measurable g :=
      measurable_pi_iff.2 fun r ↦ by simp only [g, dotProduct]; fun_prop
    have heq : Prod.mk ε ⁻¹' (zetaVec s hn θ ⁻¹' S) = g ⁻¹' S := rfl
    rw [heq, ← Measure.map_apply hgm hS, map_unit_dot_E θ (sqNorm_zetaDir s hn θ ε)]
  simp_rw [hsec]
  simp

/-- On `{‖Q_{S₀} Y‖ > 0}`, `X_Aᵀ Q_{S₀} Y = τ_x σ ‖Q_{S₀} Y‖ ζ_A` for `A` disjoint from `S₀`. -/
lemma score_vec_eq (s : Scales) {n p : ℕ} (hn : 0 < n) (θ : Truth n p) (ω : Noise n p)
    {A : Finset (Fin p)} (hdisj : Disjoint A θ.supp)
    (hpos : 0 < sqNorm (Qmat s (regX s θ ω) θ.supp *ᵥ regY s θ ω)) :
    (Xcol (regX s θ ω) A)ᵀ *ᵥ (Qmat s (regX s θ ω) θ.supp *ᵥ regY s θ ω) =
      (s.τx * s.σ * Real.sqrt (sqNorm (Qmat s (regX s θ ω) θ.supp *ᵥ regY s θ ω))) •
        (fun j : A ↦ zetaScore s hn θ ω j.1) := by
  have hQeq : Qmat s (regX s θ ω) θ.supp = Qmat s θ.X0 θ.supp := by
    simp [Qmat, Xcol_regX_supp]
  set v := Qmat s θ.X0 θ.supp *ᵥ regY s θ ω
  have hv_eq : Qmat s θ.X0 θ.supp *ᵥ (θ.X0 *ᵥ θ.β0 + s.σ • ω.1) = v := rfl
  have hvpos : 0 < sqNorm v := by simpa [v, hQeq] using hpos
  have hdir : zetaDir s hn θ ω.1 = (Real.sqrt (sqNorm v))⁻¹ • v := by
    unfold zetaDir
    simp only [hv_eq, hvpos.ne', ite_false]
  ext j
  simp only [hQeq, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    Xcol_regX_disjoint s θ ω hdisj, zetaScore, hdir]
  have hsq : Real.sqrt (sqNorm v) ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change s.τx * s.σ * ω.2 i j.1 * v i =
    s.τx * s.σ * Real.sqrt (sqNorm v) * ((Real.sqrt (sqNorm v))⁻¹ * v i * ω.2 i j.1)
  field_simp

end Scores

/-! ### Product bounds `appR:eq:prod` and weight sums -/

section ProductBounds

/-- Upper weight `w⁺_{k,j}` of `appR:eq:prod`. -/
noncomputable def weightPlus (s : Scales) (B CR : ℝ) (n s0 P k : ℕ) (πn z : ℝ) : ℝ :=
  Real.exp (-(regW s n πn)) *
    Real.sqrt (2 * π * n / (s.τx ^ 2 * (n - s0 : ℕ) * (1 - deltaK (n - s0) P k))) *
    Real.exp (kappaPlus s B CR n s0 P k * z ^ 2 / 2)

/-- Lower weight `w⁻_{k,j}` of `appR:eq:prod`. -/
noncomputable def weightMinus (s : Scales) (CR : ℝ) (n s0 P k : ℕ) (πn z : ℝ) : ℝ :=
  Real.exp (-(regW s n πn)) *
    Real.sqrt (2 * π * n / (s.τx ^ 2 * (n - s0 : ℕ) * (1 + deltaPlus s CR n s0 P k))) *
    Real.exp (kappaMinus s CR n s0 P k * z ^ 2 / 2)

lemma weightPlus_nonneg (s : Scales) (B CR : ℝ) (n s0 P k : ℕ) (πn z : ℝ) :
    0 ≤ weightPlus s B CR n s0 P k πn z := by
  unfold weightPlus; positivity

lemma weightMinus_nonneg (s : Scales) (CR : ℝ) (n s0 P k : ℕ) (πn z : ℝ) :
    0 ≤ weightMinus s CR n s0 P k πn z := by
  unfold weightMinus; positivity

/-- Relation between `π_n / (1 - π_n)` and `exp(-W)`:
`(π_n / (1 - π_n)) / (τ_β σ) = √(2π n) exp(-W)`. -/
lemma prior_ratio_eq_exp_neg_W (s : Scales) {n : ℕ} (hn : 0 < n) {πn : ℝ}
    (hπ0 : 0 < πn) (hπ1 : πn < 1) :
    (πn / (1 - πn)) / (s.τβ * s.σ) = Real.sqrt (2 * π * n) * Real.exp (-(regW s n πn)) := by
  have h1π : 0 < 1 - πn := by linarith
  have hσ := s.σ_pos; have hτ := s.τβ_pos
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq2 : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  unfold regW Scales.Λ
  rw [neg_add, neg_add, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
    Real.exp_log (div_pos h1π hπ0), Real.exp_log (by positivity),
    show -(Real.log n / 2) = -(Real.log (Real.sqrt n)) by rw [Real.log_sqrt hn'.le],
    Real.exp_neg, Real.exp_log hsqn, Real.sqrt_mul (by positivity)]
  field_simp

/-- Lower bound on `yᵀ M⁻¹ y` for symmetric positive definite `M ⪯ λ₊ I`. -/
lemma le_quad_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {lam : ℝ}
    (hM : M.PosDef) (_hlam : 0 < lam)
    (hup : ∀ x : ι → ℝ, x ⬝ᵥ (M *ᵥ x) ≤ lam * sqNorm x) (y : ι → ℝ) :
    sqNorm y / lam ≤ y ⬝ᵥ (M⁻¹ *ᵥ y) := by
  have hMT : Mᵀ = M := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.1
  have hu := isUnit_det_of_posDef hM
  set x := M⁻¹ *ᵥ y
  have hMx : M *ᵥ x = y := by simp [x, mulVec_mulVec, mul_nonsing_inv _ hu]
  have hxy : y ⬝ᵥ x = x ⬝ᵥ (M *ᵥ x) := by rw [hMx, dotProduct_comm]
  have h1 : ∀ z : ι → ℝ, lam⁻¹ * sqNorm z ≤ z ⬝ᵥ (M⁻¹ *ᵥ z) := by
    -- Spectral decomposition of `M`
    have hH := hM.1
    intro z
    set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
    set ev := hH.eigenvalues
    have hev : ∀ i, 0 < ev i := hM.eigenvalues_pos
    have hspec : M = U * diagonal ev * Uᵀ := by
      have h := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h
      simpa [Matrix.star_eq_conjTranspose] using h
    have hU1 : Uᵀ * U = 1 := by
      have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      simpa [Matrix.star_eq_conjTranspose] using h
    have hU2 : U * Uᵀ = 1 := by
      have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      simpa [Matrix.star_eq_conjTranspose] using h
    have hMinv : M⁻¹ = U * diagonal (fun i ↦ (ev i)⁻¹) * Uᵀ := by
      apply inv_eq_right_inv
      calc M * (U * diagonal (fun i ↦ (ev i)⁻¹) * Uᵀ)
          = U * diagonal ev * (Uᵀ * U) * diagonal (fun i ↦ (ev i)⁻¹) * Uᵀ := by
            rw [hspec]; simp only [Matrix.mul_assoc]
        _ = U * (diagonal ev * diagonal (fun i ↦ (ev i)⁻¹)) * Uᵀ := by
            rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * 1 * Uᵀ := by
            congr 2; rw [diagonal_mul_diagonal, ← diagonal_one]
            congr 1; ext i; exact mul_inv_cancel₀ (hev i).ne'
        _ = 1 := by rw [Matrix.mul_one, hU2]
    have hq : z ⬝ᵥ (M⁻¹ *ᵥ z) = ∑ i, (ev i)⁻¹ * (Uᵀ *ᵥ z) i ^ 2 := by
      rw [hMinv, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        ← mulVec_transpose]
      simp only [dotProduct, mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hUz : sqNorm (Uᵀ *ᵥ z) = sqNorm z := by
      rw [← dot_mulVec_transpose, transpose_transpose, hU2, one_mulVec, ← sqNorm_eq_dot]
    have hev_le : ∀ i, ev i ≤ lam := fun i ↦ eigenvalue_le hH hup i
    rw [hq, ← hUz]
    calc lam⁻¹ * sqNorm (Uᵀ *ᵥ z)
        = ∑ i, lam⁻¹ * (Uᵀ *ᵥ z) i ^ 2 := by unfold sqNorm; rw [Finset.mul_sum]
      _ ≤ ∑ i, (ev i)⁻¹ * (Uᵀ *ᵥ z) i ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (inv_anti₀ (hev i) (hev_le i)) (sq_nonneg _)
  have h2 := h1 y
  rwa [← div_eq_inv_mul] at h2

/-- Display `appR:eq:prod`: on `𝓔_K`, for `A ⊆ S₀ᶜ` with `1 ≤ |A| = k ≤ K`,
`∏_{j ∈ A} w⁻_{k,j} ≤ Π(S₀ ∪ A ∣ Y, X₀, 𝒞) / Π(S₀ ∣ Y, X₀, 𝒞) ≤ ∏_{j ∈ A} w⁺_{k,j}`.

Status: proved. -/
theorem eq_prod (s : Scales) {B CR : ℝ} (hCR : 1 ≤ CR) {n p K : ℕ} {θ : Truth n p}
    (hR1 : R1At B CR θ) (hn : 0 < n) (h2s : 2 * θ.supp.card ≤ n)
    (hP3 : 3 ≤ p - θ.supp.card)
    (hsnlog : (θ.supp.card : ℝ) + Real.log (Real.exp 1 * (p - θ.supp.card : ℕ)) ≤ n)
    {πn : ℝ} (hπ0 : 0 < πn) (hπ1 : πn < 1)
    {𝒞 : Finset (Finset (Fin p))} {A : Finset (Fin p)}
    (hdisj : Disjoint A θ.supp) (hk1 : 1 ≤ A.card) (hkK : A.card ≤ K)
    (h0𝒞 : θ.supp ∈ 𝒞) (hU𝒞 : θ.supp ∪ A ∈ 𝒞)
    (heps1 : epsOne (n - θ.supp.card) (p - θ.supp.card) < 1)
    (hdel1 : deltaK (n - θ.supp.card) (p - θ.supp.card) A.card < 1)
    {ω : Noise n p} (hω : ω ∈ regEvent s CR θ K) :
    let X := regX s θ ω
    let Y := regY s θ ω
    let s0 := θ.supp.card
    let P := p - s0
    ∏ j ∈ A, weightMinus s CR n s0 P A.card πn (zetaScore s hn θ ω j) ≤
      regPosterior s Y X πn 𝒞 (θ.supp ∪ A) / regPosterior s Y X πn 𝒞 θ.supp ∧
    regPosterior s Y X πn 𝒞 (θ.supp ∪ A) / regPosterior s Y X πn 𝒞 θ.supp ≤
      ∏ j ∈ A, weightPlus s B CR n s0 P A.card πn (zetaScore s hn θ ω j) := by
  intro X Y s0 P
  have hCR0 : 0 < CR := by linarith
  have hsn : s0 < n := by omega
  set m := n - s0
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ := s.σ_pos; have hτx := s.τx_pos; have hτβ := s.τβ_pos
  have hdel_pos : 0 < 1 - deltaK m P A.card := by linarith
  have hdelp_pos : 0 < 1 + deltaPlus s CR n s0 P A.card := by
    have := deltaPlus_nonneg s hCR0 n s0 P A.card hP3; linarith
  -- Apply Lemma `appR:lem:odds`(a) with `S = θ.supp`, `T = θ.supp ∪ A`
  have hodds := lemma_odds_a_odds s Y X hπ0 hπ1 h0𝒞 hU𝒞 Finset.subset_union_left
  dsimp only at hodds
  have hsdiff : (θ.supp ∪ A) \ θ.supp = A := Finset.union_sdiff_cancel_left hdisj.symm
  rw [hsdiff] at hodds
  rw [hodds, quad_score_eq]
  -- Bounds from `eq_QY` and `eq_BA`
  obtain ⟨hQY_lo, hQY_hi⟩ := eq_QY s hCR hR1 hn h2s hP3 hsnlog hω
  have hQY_pos : 0 < sqNorm (Qmat s X θ.supp *ᵥ Y) := by
    have h1 : 0 < 1 - epsOne m P := by linarith
    have h2 : 0 < s.σ ^ 2 * m := by positivity
    have h3 : (1 - epsOne m P) * (s.σ ^ 2 * m) ≤ sqNorm (Qmat s X θ.supp *ᵥ Y) :=
      (le_div_iff₀ h2).mp hQY_lo
    linarith [mul_pos h1 h2]
  have hBA := eq_BA s hCR0 hR1 hsn hω hdisj hk1 hkK
  set Q0 := Qmat s X θ.supp
  set G_A := (Xcol X A)ᵀ * Q0 * Xcol X A
  set B_A := (s.τβ ^ 2)⁻¹ • (1 : Matrix A A ℝ) + G_A
  set M_det := (1 : Matrix A A ℝ) + s.τβ ^ 2 • G_A
  set c_lo := s.τx ^ 2 * s.σ ^ 2 * m * (1 - deltaK m P A.card)
  set c_hi := s.τx ^ 2 * s.σ ^ 2 * m * (1 + deltaPlus s CR n s0 P A.card)
  have hc_lo : 0 < c_lo := by positivity
  have hc_hi : 0 < c_hi := by positivity
  -- Determinant bounds
  have hMdetT : M_detᵀ = M_det := by
    simp only [M_det, G_A, Q0, transpose_add, transpose_one, transpose_smul, transpose_mul,
      transpose_transpose, Qmat_symm, Matrix.mul_assoc]
  have hMdet_lo : ∀ v : A → ℝ, (s.τβ ^ 2 * c_lo) * sqNorm v ≤ v ⬝ᵥ (M_det *ᵥ v) := fun v ↦ by
    have h1 := (hBA v).1
    simp only [M_det, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, ← sqNorm_eq_dot]
    have h2 : s.τβ ^ 2 * c_lo * sqNorm v ≤ s.τβ ^ 2 * (v ⬝ᵥ (G_A *ᵥ v)) := by
      calc s.τβ ^ 2 * c_lo * sqNorm v = s.τβ ^ 2 * (c_lo * sqNorm v) := by ring
        _ ≤ s.τβ ^ 2 * (v ⬝ᵥ (G_A *ᵥ v)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg s.τβ)
    linarith [sqNorm_nonneg v]
  have hMdet_hi : ∀ v : A → ℝ, v ⬝ᵥ (M_det *ᵥ v) ≤ (s.τβ ^ 2 * c_hi) * sqNorm v := fun v ↦ by
    have h1 := (hBA v).2.2
    have hM_eq : M_det = s.τβ ^ 2 • B_A := by
      simp only [M_det, B_A, smul_add, smul_smul, mul_inv_cancel₀ (sq_pos_of_pos hτβ).ne', one_smul]
    rw [hM_eq, smul_mulVec, dotProduct_smul, smul_eq_mul]
    calc s.τβ ^ 2 * (v ⬝ᵥ (B_A *ᵥ v))
        ≤ s.τβ ^ 2 * (c_hi * sqNorm v) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = s.τβ ^ 2 * c_hi * sqNorm v := by ring
  have hdet_lo : (s.τβ ^ 2 * c_lo) ^ A.card ≤ M_det.det := by
    simpa [Fintype.card_coe] using pow_le_det hMdetT (by positivity) hMdet_lo
  have hdet_hi : M_det.det ≤ (s.τβ ^ 2 * c_hi) ^ A.card := by
    have hpsd : ∀ v : A → ℝ, 0 ≤ v ⬝ᵥ (M_det *ᵥ v) := fun v ↦
      le_trans (mul_nonneg (by positivity) (sqNorm_nonneg v)) (hMdet_lo v)
    simpa [Fintype.card_coe] using det_le_pow hMdetT hpsd hMdet_hi
  have hdet_pos : 0 < M_det.det := lt_of_lt_of_le (pow_pos (by positivity) _) hdet_lo
  have hsqrt_pow : ∀ {x : ℝ}, 0 ≤ x → ∀ k : ℕ, Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
    intro x hx k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx _), ih]
  have hsqrt_det_inv_lo : (Real.sqrt (s.τβ ^ 2 * c_hi))⁻¹ ^ A.card ≤ (Real.sqrt M_det.det)⁻¹ := by
    rw [inv_pow, ← hsqrt_pow (by positivity)]
    exact inv_anti₀ (Real.sqrt_pos.mpr hdet_pos) (Real.sqrt_le_sqrt hdet_hi)
  have hsqrt_det_inv_hi : (Real.sqrt M_det.det)⁻¹ ≤ (Real.sqrt (s.τβ ^ 2 * c_lo))⁻¹ ^ A.card := by
    rw [inv_pow, ← hsqrt_pow (by positivity)]
    exact inv_anti₀ (Real.sqrt_pos.mpr (pow_pos (by positivity) _)) (Real.sqrt_le_sqrt hdet_lo)
  -- Prefactor algebra
  have hpre_eq : ∀ d : ℝ, 0 < d →
      (πn / (1 - πn)) * (Real.sqrt (s.τβ ^ 2 * (s.τx ^ 2 * s.σ ^ 2 * m * d)))⁻¹ =
        Real.exp (-(regW s n πn)) * Real.sqrt (2 * π * n / (s.τx ^ 2 * m * d)) := by
    intro d hd
    have h1 := prior_ratio_eq_exp_neg_W s hn hπ0 hπ1
    have hsq : Real.sqrt (s.τβ ^ 2 * (s.τx ^ 2 * s.σ ^ 2 * m * d)) =
        (s.τβ * s.σ) * Real.sqrt (s.τx ^ 2 * m * d) := by
      rw [show s.τβ ^ 2 * (s.τx ^ 2 * s.σ ^ 2 * m * d) =
          (s.τβ * s.σ) ^ 2 * (s.τx ^ 2 * m * d) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hsq, mul_inv, ← mul_assoc,
      show πn / (1 - πn) * (s.τβ * s.σ)⁻¹ = πn / (1 - πn) / (s.τβ * s.σ) by ring,
      h1, Real.sqrt_div (by positivity)]
    ring
  -- Exponent bounds via `quad_inv_le` and `le_quad_inv`
  have hBA_pd : B_A.PosDef :=
    posDef_smul_one_add_quad (Qmat_posDef s X θ.supp) (Xcol X A) (inv_pos.mpr (sq_pos_of_pos hτβ))
  set z := (Xcol X A)ᵀ *ᵥ (Q0 *ᵥ Y)
  have hz_sq : sqNorm z =
      s.τx ^ 2 * s.σ ^ 2 * sqNorm (Q0 *ᵥ Y) * ∑ j ∈ A, zetaScore s hn θ ω j ^ 2 := by
    rw [show z = _ from score_vec_eq s hn θ ω hdisj hQY_pos, sqNorm_smul, mul_pow, mul_pow,
      Real.sq_sqrt (sqNorm_nonneg _)]
    unfold sqNorm
    rw [Finset.sum_coe_sort A (fun j ↦ zetaScore s hn θ ω j ^ 2)]
  have hquad_lo : sqNorm z / c_hi ≤ z ⬝ᵥ (B_A⁻¹ *ᵥ z) :=
    le_quad_inv hBA_pd hc_hi (fun v ↦ (hBA v).2.2) z
  have hquad_hi : z ⬝ᵥ (B_A⁻¹ *ᵥ z) ≤ sqNorm z / c_lo :=
    quad_inv_le hc_lo (fun v ↦ (hBA v).1.trans (hBA v).2.1) (isUnit_det_of_posDef hBA_pd) z
  have hexp_lo : ∑ j ∈ A, kappaMinus s CR n s0 P A.card * zetaScore s hn θ ω j ^ 2 / 2 ≤
      z ⬝ᵥ (B_A⁻¹ *ᵥ z) / (2 * s.σ ^ 2) := by
    have hsum_nn : 0 ≤ ∑ j ∈ A, zetaScore s hn θ ω j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : sqNorm z / c_hi / (2 * s.σ ^ 2) =
        (sqNorm (Q0 *ᵥ Y) / (s.σ ^ 2 * m)) / (1 + deltaPlus s CR n s0 P A.card) *
          (∑ j ∈ A, zetaScore s hn θ ω j ^ 2) / 2 := by
      rw [hz_sq]; simp only [c_hi]; field_simp
    have h2 : kappaMinus s CR n s0 P A.card ≤
        (sqNorm (Q0 *ᵥ Y) / (s.σ ^ 2 * m)) / (1 + deltaPlus s CR n s0 P A.card) :=
      div_le_div_of_nonneg_right hQY_lo hdelp_pos.le
    calc ∑ j ∈ A, kappaMinus s CR n s0 P A.card * zetaScore s hn θ ω j ^ 2 / 2
        = kappaMinus s CR n s0 P A.card * (∑ j ∈ A, zetaScore s hn θ ω j ^ 2) / 2 := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ (sqNorm (Q0 *ᵥ Y) / (s.σ ^ 2 * m)) / (1 + deltaPlus s CR n s0 P A.card) *
            (∑ j ∈ A, zetaScore s hn θ ω j ^ 2) / 2 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hsum_nn) (by norm_num)
      _ = sqNorm z / c_hi / (2 * s.σ ^ 2) := h1.symm
      _ ≤ z ⬝ᵥ (B_A⁻¹ *ᵥ z) / (2 * s.σ ^ 2) :=
          div_le_div_of_nonneg_right hquad_lo (by positivity)
  have hexp_hi : z ⬝ᵥ (B_A⁻¹ *ᵥ z) / (2 * s.σ ^ 2) ≤
      ∑ j ∈ A, kappaPlus s B CR n s0 P A.card * zetaScore s hn θ ω j ^ 2 / 2 := by
    have hsum_nn : 0 ≤ ∑ j ∈ A, zetaScore s hn θ ω j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : sqNorm z / c_lo / (2 * s.σ ^ 2) =
        (sqNorm (Q0 *ᵥ Y) / (s.σ ^ 2 * m)) / (1 - deltaK m P A.card) *
          (∑ j ∈ A, zetaScore s hn θ ω j ^ 2) / 2 := by
      rw [hz_sq]; simp only [c_lo]; field_simp
    have h2 : (sqNorm (Q0 *ᵥ Y) / (s.σ ^ 2 * m)) / (1 - deltaK m P A.card) ≤
        kappaPlus s B CR n s0 P A.card :=
      div_le_div_of_nonneg_right hQY_hi hdel_pos.le
    calc z ⬝ᵥ (B_A⁻¹ *ᵥ z) / (2 * s.σ ^ 2)
        ≤ sqNorm z / c_lo / (2 * s.σ ^ 2) :=
          div_le_div_of_nonneg_right hquad_hi (by positivity)
      _ = (sqNorm (Q0 *ᵥ Y) / (s.σ ^ 2 * m)) / (1 - deltaK m P A.card) *
            (∑ j ∈ A, zetaScore s hn θ ω j ^ 2) / 2 := h1
      _ ≤ kappaPlus s B CR n s0 P A.card * (∑ j ∈ A, zetaScore s hn θ ω j ^ 2) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hsum_nn) (by norm_num)
      _ = ∑ j ∈ A, kappaPlus s B CR n s0 P A.card * zetaScore s hn θ ω j ^ 2 / 2 := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
  -- Combine prefactor and exponential bounds
  have h1π : 0 < 1 - πn := by linarith
  have hπpos : 0 < (πn / (1 - πn)) ^ A.card := by positivity
  refine ⟨?_, ?_⟩
  · calc ∏ j ∈ A, weightMinus s CR n s0 P A.card πn (zetaScore s hn θ ω j)
        = (Real.exp (-(regW s n πn)) *
            Real.sqrt (2 * π * n / (s.τx ^ 2 * m * (1 + deltaPlus s CR n s0 P A.card)))) ^ A.card *
          Real.exp (∑ j ∈ A, kappaMinus s CR n s0 P A.card * zetaScore s hn θ ω j ^ 2 / 2) := by
          unfold weightMinus
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
      _ = ((πn / (1 - πn)) ^ A.card * (Real.sqrt (s.τβ ^ 2 * c_hi))⁻¹ ^ A.card) *
          Real.exp (∑ j ∈ A, kappaMinus s CR n s0 P A.card * zetaScore s hn θ ω j ^ 2 / 2) := by
          rw [← hpre_eq (1 + deltaPlus s CR n s0 P A.card) hdelp_pos, mul_pow]
      _ ≤ ((πn / (1 - πn)) ^ A.card * (Real.sqrt M_det.det)⁻¹) *
          Real.exp (z ⬝ᵥ (B_A⁻¹ *ᵥ z) / (2 * s.σ ^ 2)) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.mpr hexp_lo) (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_left hsqrt_det_inv_lo hπpos.le
  · calc ((πn / (1 - πn)) ^ A.card * (Real.sqrt M_det.det)⁻¹) *
          Real.exp (z ⬝ᵥ (B_A⁻¹ *ᵥ z) / (2 * s.σ ^ 2))
        ≤ ((πn / (1 - πn)) ^ A.card * (Real.sqrt (s.τβ ^ 2 * c_lo))⁻¹ ^ A.card) *
          Real.exp (∑ j ∈ A, kappaPlus s B CR n s0 P A.card * zetaScore s hn θ ω j ^ 2 / 2) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.mpr hexp_hi) (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_left hsqrt_det_inv_hi hπpos.le
      _ = (Real.exp (-(regW s n πn)) *
            Real.sqrt (2 * π * n / (s.τx ^ 2 * m * (1 - deltaK m P A.card)))) ^ A.card *
          Real.exp (∑ j ∈ A, kappaPlus s B CR n s0 P A.card * zetaScore s hn θ ω j ^ 2 / 2) := by
          rw [← hpre_eq (1 - deltaK m P A.card) hdel_pos, mul_pow]
      _ = ∏ j ∈ A, weightPlus s B CR n s0 P A.card πn (zetaScore s hn θ ω j) := by
          unfold weightPlus
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]

/-- Algebraic identity connecting `exp(-W) √(2π / τ_x²) · expHalfSqScale P` to `regMu`. -/
lemma mu_eq_prefactor_mul_scale (s : Scales) {n p s0 : ℕ} (hs0 : s0 ≤ p)
    (hP3 : 3 ≤ p - s0) (πn : ℝ) :
    Real.exp (-(regW s n πn)) * Real.sqrt (2 * π / s.τx ^ 2) * expHalfSqScale (p - s0) =
      regMu s n p s0 πn := by
  have hτx := s.τx_pos
  have hP_cast : ((p - s0 : ℕ) : ℝ) = (p : ℝ) - s0 := Nat.cast_sub hs0
  have hlog : 0 < Real.log (p - s0 : ℕ) := lt_trans zero_lt_one (one_lt_log_of_three_le hP3)
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.mpr pi_pos
  unfold expHalfSqScale regMu
  rw [← hP_cast, Real.sqrt_div hlog.le, Real.sqrt_div (by positivity),
    Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  field_simp

/-- Pointwise bounds on `∑_{j ∉ S₀} w±_{k,j} / μ` on the event `{max_j ζ_j² ≤ u}`. -/
lemma sum_weights_div_mu_bounds (s : Scales) {B CR : ℝ} (hCR : 0 < CR)
    {n p : ℕ} (hn : 0 < n) {θ : Truth n p} (hsn : θ.supp.card < n)
    (hP3 : 3 ≤ p - θ.supp.card) (k : ℕ) (πn : ℝ)
    (hdel1 : deltaK (n - θ.supp.card) (p - θ.supp.card) k < 1)
    {ω : Noise n p}
    (hmax : ∀ r : Fin (p - θ.supp.card), zetaVec s hn θ ω r ^ 2 ≤ uLevel (p - θ.supp.card)) :
    let s0 := θ.supp.card
    let P := p - s0
    let m := n - s0
    let Vr := expHalfSqSum P (zetaVec s hn θ ω) / expHalfSqScale P
    (Real.sqrt (n / (m * (1 + deltaPlus s CR n s0 P k))) *
      Real.exp (-|kappaMinus s CR n s0 P k - 1| * uLevel P / 2)) * Vr ≤
      (regMu s n p s0 πn)⁻¹ *
        ∑ j ∈ θ.suppᶜ, weightMinus s CR n s0 P k πn (zetaScore s hn θ ω j) ∧
    (regMu s n p s0 πn)⁻¹ *
        ∑ j ∈ θ.suppᶜ, weightPlus s B CR n s0 P k πn (zetaScore s hn θ ω j) ≤
      (Real.sqrt (n / (m * (1 - deltaK m P k))) *
        Real.exp (|kappaPlus s B CR n s0 P k - 1| * uLevel P / 2)) * Vr := by
  intro s0 P m Vr
  have hs0p : s0 ≤ p := by simpa [s0] using Finset.card_le_univ θ.supp
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hτx := s.τx_pos
  have hlog : 1 < Real.log P := one_lt_log_of_three_le hP3
  have hP0 : (0 : ℝ) < P := by positivity
  have hsc : 0 < expHalfSqScale P := by unfold expHalfSqScale; positivity
  have hmu_eq := mu_eq_prefactor_mul_scale s (n := n) hs0p hP3 πn
  have hmu_pos : 0 < regMu s n p s0 πn := by
    rw [← hmu_eq]; positivity
  have hdel_pos : 0 < 1 - deltaK m P k := by linarith
  have hdelp_pos : 0 < 1 + deltaPlus s CR n s0 P k := by
    have := deltaPlus_nonneg s hCR n s0 P k hP3; linarith
  have hsum_reidx : ∀ f : ℝ → ℝ,
      ∑ j ∈ θ.suppᶜ, f (zetaScore s hn θ ω j) = ∑ r : Fin P, f (zetaVec s hn θ ω r) := fun f ↦ by
    rw [← Finset.sum_coe_sort (θ.suppᶜ)]
    exact (complEquiv θ).symm.sum_comp (fun j : ↥(θ.suppᶜ) ↦ f (zetaScore s hn θ ω j.1)) |>.symm
  -- General exponential comparison under `ζ² ≤ u`
  have hexp_cmp : ∀ κ : ℝ,
      Real.exp (-|κ - 1| * uLevel P / 2) * expHalfSqSum P (zetaVec s hn θ ω) ≤
        ∑ r : Fin P, Real.exp (κ * zetaVec s hn θ ω r ^ 2 / 2) ∧
      ∑ r : Fin P, Real.exp (κ * zetaVec s hn θ ω r ^ 2 / 2) ≤
        Real.exp (|κ - 1| * uLevel P / 2) * expHalfSqSum P (zetaVec s hn θ ω) := by
    intro κ
    unfold expHalfSqSum
    rw [Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun r _ ↦ ?_, Finset.sum_le_sum fun r _ ↦ ?_⟩
    · rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have h1 := hmax r
      have h2 := neg_abs_le (κ - 1)
      nlinarith [sq_nonneg (zetaVec s hn θ ω r), abs_nonneg (κ - 1)]
    · rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have h1 := hmax r
      have h2 := le_abs_self (κ - 1)
      nlinarith [sq_nonneg (zetaVec s hn θ ω r), abs_nonneg (κ - 1)]
  have hsqrt_split : ∀ d : ℝ, 0 < d →
      Real.sqrt (2 * π * n / (s.τx ^ 2 * m * d)) =
        Real.sqrt (2 * π / s.τx ^ 2) * Real.sqrt (n / (m * d)) := fun d hd ↦ by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  refine ⟨?_, ?_⟩
  · -- Lower bound for `weightMinus`
    have hsum : ∑ j ∈ θ.suppᶜ, weightMinus s CR n s0 P k πn (zetaScore s hn θ ω j) =
        Real.exp (-(regW s n πn)) * Real.sqrt (2 * π / s.τx ^ 2) *
          Real.sqrt (n / (m * (1 + deltaPlus s CR n s0 P k))) *
          ∑ r : Fin P, Real.exp (kappaMinus s CR n s0 P k * zetaVec s hn θ ω r ^ 2 / 2) := by
      unfold weightMinus
      rw [← Finset.mul_sum,
        hsum_reidx (fun z ↦ Real.exp (kappaMinus s CR n s0 P k * z ^ 2 / 2)),
        show (n - s0 : ℕ) = m from rfl, hsqrt_split _ hdelp_pos]; ring
    rw [hsum, ← hmu_eq]
    have hlo := (hexp_cmp (kappaMinus s CR n s0 P k)).1
    have hpref : 0 < Real.exp (-(regW s n πn)) * Real.sqrt (2 * π / s.τx ^ 2) := by positivity
    have hcancel : (Real.exp (-(regW s n πn)) * Real.sqrt (2 * π / s.τx ^ 2) *
          expHalfSqScale P)⁻¹ *
        (Real.exp (-(regW s n πn)) * Real.sqrt (2 * π / s.τx ^ 2) *
          Real.sqrt (n / (m * (1 + deltaPlus s CR n s0 P k))) *
          ∑ r : Fin P, Real.exp (kappaMinus s CR n s0 P k * zetaVec s hn θ ω r ^ 2 / 2)) =
        Real.sqrt (n / (m * (1 + deltaPlus s CR n s0 P k))) *
          ((∑ r : Fin P, Real.exp (kappaMinus s CR n s0 P k * zetaVec s hn θ ω r ^ 2 / 2)) /
            expHalfSqScale P) := by
      field_simp
    rw [hcancel]
    have hdiv := div_le_div_of_nonneg_right hlo hsc.le
    rw [mul_div_assoc] at hdiv
    calc (Real.sqrt (n / (m * (1 + deltaPlus s CR n s0 P k))) *
            Real.exp (-|kappaMinus s CR n s0 P k - 1| * uLevel P / 2)) * Vr
        = Real.sqrt (n / (m * (1 + deltaPlus s CR n s0 P k))) *
            (Real.exp (-|kappaMinus s CR n s0 P k - 1| * uLevel P / 2) * Vr) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg _)
  · -- Upper bound for `weightPlus`
    have hsum : ∑ j ∈ θ.suppᶜ, weightPlus s B CR n s0 P k πn (zetaScore s hn θ ω j) =
        Real.exp (-(regW s n πn)) * Real.sqrt (2 * π / s.τx ^ 2) *
          Real.sqrt (n / (m * (1 - deltaK m P k))) *
          ∑ r : Fin P, Real.exp (kappaPlus s B CR n s0 P k * zetaVec s hn θ ω r ^ 2 / 2) := by
      unfold weightPlus
      rw [← Finset.mul_sum,
        hsum_reidx (fun z ↦ Real.exp (kappaPlus s B CR n s0 P k * z ^ 2 / 2)),
        show (n - s0 : ℕ) = m from rfl, hsqrt_split _ hdel_pos]; ring
    rw [hsum, ← hmu_eq]
    have hhi := (hexp_cmp (kappaPlus s B CR n s0 P k)).2
    have hpref : 0 < Real.exp (-(regW s n πn)) * Real.sqrt (2 * π / s.τx ^ 2) := by positivity
    have hcancel : (Real.exp (-(regW s n πn)) * Real.sqrt (2 * π / s.τx ^ 2) *
          expHalfSqScale P)⁻¹ *
        (Real.exp (-(regW s n πn)) * Real.sqrt (2 * π / s.τx ^ 2) *
          Real.sqrt (n / (m * (1 - deltaK m P k))) *
          ∑ r : Fin P, Real.exp (kappaPlus s B CR n s0 P k * zetaVec s hn θ ω r ^ 2 / 2)) =
        Real.sqrt (n / (m * (1 - deltaK m P k))) *
          ((∑ r : Fin P, Real.exp (kappaPlus s B CR n s0 P k * zetaVec s hn θ ω r ^ 2 / 2)) /
            expHalfSqScale P) := by
      field_simp
    rw [hcancel]
    have hdiv := div_le_div_of_nonneg_right hhi hsc.le
    rw [mul_div_assoc] at hdiv
    calc Real.sqrt (n / (m * (1 - deltaK m P k))) *
            ((∑ r : Fin P, Real.exp (kappaPlus s B CR n s0 P k * zetaVec s hn θ ω r ^ 2 / 2)) /
              expHalfSqScale P)
        ≤ Real.sqrt (n / (m * (1 - deltaK m P k))) *
            (Real.exp (|kappaPlus s B CR n s0 P k - 1| * uLevel P / 2) * Vr) :=
          mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg _)
      _ = _ := by ring

end ProductBounds

/-! ### Asymptotic conditions R2, R3 and limits (`appR:eq:fixedk`, `appR:prop:bench`(a)) -/

section Asymptotics

/-- Condition R2 on deterministic sequences `p(n)` and `s₀(n) = |S₀|` (`appR:sec:setting`):
`|S₀| ≥ 1`, `|S₀|/n → 0`, `p - |S₀| → ∞`, and `log³{e(p - |S₀|)} / n → 0`. -/
def R2Seq (p s0 : ℕ → ℕ) : Prop :=
  (∀ᶠ n in atTop, 1 ≤ s0 n) ∧
  Tendsto (fun n ↦ (s0 n : ℝ) / n) atTop (𝓝 0) ∧
  Tendsto (fun n ↦ (p n : ℝ) - s0 n) atTop atTop ∧
  Tendsto (fun n ↦ Real.log (Real.exp 1 * ((p n : ℝ) - s0 n)) ^ 3 / n) atTop (𝓝 0)

/-- Condition R3 on deterministic sequences `p(n)`, `s₀(n)` and `s̄(n)` (`appR:sec:setting`):
`|S₀| ≤ s̄` and `s̄ log³{e(p - |S₀|)} ≤ C_R n`. -/
def R3Seq (CR : ℝ) (p s0 sbar : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, s0 n ≤ sbar n ∧
    (sbar n : ℝ) * Real.log (Real.exp 1 * ((p n : ℝ) - s0 n)) ^ 3 ≤ CR * n

lemma one_le_log_exp_mul {P : ℕ} (hP : 3 ≤ P) : 1 ≤ Real.log (Real.exp 1 * P) := by
  have hP' : (3 : ℝ) ≤ P := by exact_mod_cast hP
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 * P) :=
        Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_pos 1])

lemma R2Seq_eventually_basic {p s0 : ℕ → ℕ} (hR2 : R2Seq p s0) :
    ∀ᶠ n in atTop,
      1 ≤ n ∧ 1 ≤ s0 n ∧ s0 n ≤ p n ∧ 3 ≤ p n - s0 n ∧ 2 * s0 n ≤ n ∧
      (s0 n : ℝ) + Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ≤ n := by
  have h1 : ∀ᶠ n in atTop, 1 ≤ n := eventually_ge_atTop 1
  have h2 : ∀ᶠ n in atTop, 1 ≤ s0 n := hR2.1
  have h3 : ∀ᶠ n in atTop, (3 : ℝ) ≤ (p n : ℝ) - s0 n :=
    hR2.2.2.1.eventually (eventually_ge_atTop 3)
  have h4 : ∀ᶠ n in atTop, (s0 n : ℝ) / n ≤ 1 / 2 :=
    hR2.2.1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have h5 : ∀ᶠ n in atTop, Real.log (Real.exp 1 * ((p n : ℝ) - s0 n)) ^ 3 / n ≤ 1 / 2 :=
    hR2.2.2.2.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [h1, h2, h3, h4, h5] with n hn hs0 hP3 hs_half hlog_half
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs0p : s0 n ≤ p n := by
    have : (s0 n : ℝ) ≤ p n := by linarith
    exact_mod_cast this
  have hP_cast : ((p n - s0 n : ℕ) : ℝ) = (p n : ℝ) - s0 n := Nat.cast_sub hs0p
  have hP3nat : 3 ≤ p n - s0 n := by
    have : (3 : ℝ) ≤ (p n - s0 n : ℕ) := by linarith
    exact_mod_cast this
  have h2s : 2 * s0 n ≤ n := by
    have h' : (s0 n : ℝ) ≤ n / 2 := by
      have := (div_le_iff₀ hn').mp hs_half; linarith
    have : (2 * s0 n : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) := one_le_log_exp_mul hP3nat
  have hlog_le_cub : Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ≤
      Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ^ 3 := by
    nlinarith [sq_nonneg (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) - 1)]
  have hlog_le : Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ≤ n / 2 := by
    rw [← hP_cast] at hlog_half
    have := (div_le_iff₀ hn').mp hlog_half
    linarith
  have hs0_le : (s0 n : ℝ) ≤ n / 2 := by
    have := (div_le_iff₀ hn').mp hs_half; linarith
  exact ⟨hn, hs0, hs0p, hP3nat, h2s, by linarith⟩

lemma tendsto_P_atTop {p s0 : ℕ → ℕ} (hR2 : R2Seq p s0) :
    Tendsto (fun n ↦ p n - s0 n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  have h := (hR2.2.2.1.eventually (eventually_ge_atTop (b : ℝ))).and (R2Seq_eventually_basic hR2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hb, _, _, hs0p, _, _, _⟩ := hN n hn
  have hcast : ((p n - s0 n : ℕ) : ℝ) = (p n : ℝ) - s0 n := Nat.cast_sub hs0p
  rw [← hcast] at hb
  exact_mod_cast hb

lemma uLevel_le_three_log {P : ℕ} (hP : 3 ≤ P) :
    uLevel P ≤ 3 * Real.log (Real.exp 1 * P) := by
  have hlog1 : 1 < Real.log P := one_lt_log_of_three_le hP
  have hP0 : (0 : ℝ) < P := by positivity
  have hlog_eP : Real.log (Real.exp 1 * P) = 1 + Real.log P := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hP0.ne', Real.log_exp]
  have hloglog : Real.log (Real.log P) ≤ Real.log P :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  unfold uLevel
  rw [hlog_eP]
  linarith

lemma tendsto_sqrt_zero' {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n ↦ Real.sqrt (f n)) atTop (𝓝 0) := by
  change Tendsto (Real.sqrt ∘ f) atTop (𝓝 0)
  simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hf

lemma R2Seq_log_eP_div_n {p s0 : ℕ → ℕ} (hR2 : R2Seq p s0) :
    Tendsto (fun n ↦ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) / n) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ^ 2 / n) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ^ 3 / n) atTop (𝓝 0) := by
  have h3 : Tendsto (fun n ↦ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ^ 3 / n) atTop (𝓝 0) := by
    refine hR2.2.2.2.congr' ?_
    filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, hs0p, _, _, _⟩
    rw [Nat.cast_sub hs0p]
  have h2 : Tendsto (fun n ↦ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ^ 2 / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
    · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
      positivity
    · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
      have hlog1 : 1 ≤ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) := one_le_log_exp_mul hP3
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      nlinarith
  have h1 : Tendsto (fun n ↦ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
    · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
      have : 0 ≤ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) :=
        le_trans zero_le_one (one_le_log_exp_mul hP3)
      positivity
    · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
      have hlog1 : 1 ≤ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) := one_le_log_exp_mul hP3
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      nlinarith [sq_nonneg (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) - 1)]
  exact ⟨h1, h2, h3⟩

/-- Display `appR:eq:fixedk`: under R2, for every fixed `k ≥ 1`,
`log(e(p - |S₀|)) (|κ_k⁺ - 1| + |κ_k⁻ - 1| + δ_k + δ_k⁺) → 0`,
and in particular `ε₁ → 0`, `δ_k → 0`, `δ_k⁺ → 0`.

Status: proved. -/
theorem eq_fixedk (s : Scales) (B : ℝ) {CR : ℝ} (hCR : 1 ≤ CR) {p s0 : ℕ → ℕ} (hR2 : R2Seq p s0)
    (k : ℕ) :
    Tendsto (fun n ↦ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
      (|kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| +
        |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| +
        deltaK (n - s0 n) (p n - s0 n) k +
        deltaPlus s CR n (s0 n) (p n - s0 n) k)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ epsOne (n - s0 n) (p n - s0 n)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ deltaK (n - s0 n) (p n - s0 n) k) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ deltaPlus s CR n (s0 n) (p n - s0 n) k) atTop (𝓝 0) := by
  have hCR0 : 0 < CR := by linarith
  have hσ := s.σ_pos; have hτx := s.τx_pos; have hτβ := s.τβ_pos
  obtain ⟨hL1, hL2, hL3⟩ := R2Seq_log_eP_div_n hR2
  have hinv_n : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  -- `L * δ_k → 0`
  have hL_del : Tendsto (fun n ↦ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
      deltaK (n - s0 n) (p n - s0 n) k) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n ↦
        4 * Real.sqrt (12 * (k : ℝ) * (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ^ 3 / n)) +
        48 * (k : ℝ) * (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ^ 2 / n)) atTop (𝓝 0) := by
      have t1 : Tendsto (fun n ↦ 4 * Real.sqrt (12 * (k : ℝ) *
          (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ^ 3 / n))) atTop (𝓝 0) := by
        have h := (tendsto_sqrt_zero'
          (by simpa only [mul_zero] using hL3.const_mul (12 * (k : ℝ)))).const_mul 4
        rwa [mul_zero] at h
      have t2 : Tendsto (fun n ↦ 48 * (k : ℝ) *
          (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ^ 2 / n)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hL2.const_mul (48 * (k : ℝ))
      simpa only [add_zero] using t1.add t2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
      have hlog : 0 ≤ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) := by
        refine Real.log_nonneg ?_
        have : (3 : ℝ) ≤ (p n - s0 n : ℕ) := by exact_mod_cast hP3
        have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        nlinarith
      exact mul_nonneg hlog (deltaK_nonneg _ _ _ hP3)
    · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨hn, _, _, hP3, h2s, _⟩
      set L := Real.log (Real.exp 1 * (p n - s0 n : ℕ))
      have hL0 : 0 ≤ L := by
        refine Real.log_nonneg ?_
        have : (3 : ℝ) ≤ (p n - s0 n : ℕ) := by exact_mod_cast hP3
        have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        nlinarith
      have hsn : s0 n < n := by omega
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hm_ge : (n : ℝ) / 2 ≤ (n - s0 n : ℕ) := by
        rw [Nat.cast_sub hsn.le]
        have : 2 * (s0 n : ℝ) ≤ n := by exact_mod_cast h2s
        linarith
      have hdiv : yLevel (p n - s0 n) k / (n - s0 n : ℕ) ≤ 12 * (k : ℝ) * L / n := by
        unfold yLevel
        calc 6 * k * L / (n - s0 n : ℕ)
            ≤ 6 * k * L / (n / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hm_ge
          _ = 12 * k * L / n := by ring
      have hsq : L * Real.sqrt (yLevel (p n - s0 n) k / (n - s0 n : ℕ)) ≤
          Real.sqrt (12 * k * (L ^ 3 / n)) := by
        conv_lhs => rw [← Real.sqrt_sq hL0, ← Real.sqrt_mul (sq_nonneg L)]
        refine Real.sqrt_le_sqrt ?_
        calc L ^ 2 * (yLevel (p n - s0 n) k / (n - s0 n : ℕ))
            ≤ L ^ 2 * (12 * k * L / n) := mul_le_mul_of_nonneg_left hdiv (sq_nonneg L)
          _ = 12 * k * (L ^ 3 / n) := by ring
      have hlin : L * (yLevel (p n - s0 n) k / (n - s0 n : ℕ)) ≤ 12 * k * (L ^ 2 / n) := by
        calc L * (yLevel (p n - s0 n) k / (n - s0 n : ℕ))
            ≤ L * (12 * k * L / n) := mul_le_mul_of_nonneg_left hdiv hL0
          _ = 12 * k * (L ^ 2 / n) := by ring
      unfold deltaK
      linarith
  -- `L * ε₁ → 0`
  have hL_eps : Tendsto (fun n ↦ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
      epsOne (n - s0 n) (p n - s0 n)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n ↦
        2 * Real.sqrt (2 * (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ^ 3 / n)) +
        4 * (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ^ 2 / n)) atTop (𝓝 0) := by
      have t1 : Tendsto (fun n ↦ 2 * Real.sqrt (2 *
          (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ^ 3 / n))) atTop (𝓝 0) := by
        have h := (tendsto_sqrt_zero'
          (by simpa only [mul_zero] using hL3.const_mul 2)).const_mul 2
        rwa [mul_zero] at h
      have t2 : Tendsto (fun n ↦ 4 *
          (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ^ 2 / n)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hL2.const_mul 4
      simpa only [add_zero] using t1.add t2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
      have hlog : 0 ≤ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) := by
        refine Real.log_nonneg ?_
        have : (3 : ℝ) ≤ (p n - s0 n : ℕ) := by exact_mod_cast hP3
        have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        nlinarith
      exact mul_nonneg hlog (epsOne_nonneg _ _ hP3)
    · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨hn, _, _, hP3, h2s, _⟩
      set L := Real.log (Real.exp 1 * (p n - s0 n : ℕ))
      have hL0 : 0 ≤ L := by
        refine Real.log_nonneg ?_
        have : (3 : ℝ) ≤ (p n - s0 n : ℕ) := by exact_mod_cast hP3
        have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        nlinarith
      have hsn : s0 n < n := by omega
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hm_ge : (n : ℝ) / 2 ≤ (n - s0 n : ℕ) := by
        rw [Nat.cast_sub hsn.le]
        have : 2 * (s0 n : ℝ) ≤ n := by exact_mod_cast h2s
        linarith
      have hdiv : L / (n - s0 n : ℕ) ≤ 2 * L / n := by
        calc L / (n - s0 n : ℕ) ≤ L / (n / 2) := div_le_div_of_nonneg_left hL0 (by positivity) hm_ge
          _ = 2 * L / n := by ring
      have hsq : L * Real.sqrt (L / (n - s0 n : ℕ)) ≤ Real.sqrt (2 * (L ^ 3 / n)) := by
        conv_lhs => arg 1; rw [← Real.sqrt_sq hL0]
        rw [← Real.sqrt_mul (sq_nonneg L)]
        refine Real.sqrt_le_sqrt ?_
        calc L ^ 2 * (L / (n - s0 n : ℕ)) ≤ L ^ 2 * (2 * L / n) :=
              mul_le_mul_of_nonneg_left hdiv (sq_nonneg L)
          _ = 2 * (L ^ 3 / n) := by ring
      have hlin : L * (2 * L / (n - s0 n : ℕ)) ≤ 4 * (L ^ 2 / n) := by
        calc L * (2 * L / (n - s0 n : ℕ)) = 2 * L * (L / (n - s0 n : ℕ)) := by ring
          _ ≤ 2 * L * (2 * L / n) := mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = 4 * (L ^ 2 / n) := by ring
      unfold epsOne; linarith
  -- `L * (δ_k⁺ - δ_k) → 0`
  have hL_diff : Tendsto (fun n ↦ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
      (deltaPlus s CR n (s0 n) (p n - s0 n) k - deltaK (n - s0 n) (p n - s0 n) k)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n ↦
        72 * CR / s.τβ ^ 2 * (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) / n) +
        72 * CR / s.τβ ^ 2 * (k + 1 : ℝ) * (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ^ 2 / n) +
        2 / (s.τβ ^ 2 * s.τx ^ 2 * s.σ ^ 2) * (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) / n))
        atTop (𝓝 0) := by
      have t1 : Tendsto (fun n ↦ 72 * CR / s.τβ ^ 2 *
          (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) / n)) atTop (𝓝 0) := by
        simpa using hL1.const_mul _
      have t2 : Tendsto (fun n ↦ 72 * CR / s.τβ ^ 2 * (k + 1 : ℝ) *
          (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ^ 2 / n)) atTop (𝓝 0) := by
        simpa using hL2.const_mul _
      have t3 : Tendsto (fun n ↦ 2 / (s.τβ ^ 2 * s.τx ^ 2 * s.σ ^ 2) *
          (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) / n)) atTop (𝓝 0) := by
        simpa using hL1.const_mul _
      simpa using (t1.add t2).add t3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
      have hL0 : 0 ≤ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) := by
        refine Real.log_nonneg ?_
        have : (3 : ℝ) ≤ (p n - s0 n : ℕ) := by exact_mod_cast hP3
        have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        nlinarith
      exact mul_nonneg hL0 (sub_nonneg.mpr (deltaPlus_ge_deltaK s hCR0 _ _ _ _ hP3))
    · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨hn, _, _, hP3, h2s, _⟩
      set L := Real.log (Real.exp 1 * (p n - s0 n : ℕ))
      have hL0 : 0 ≤ L := by
        refine Real.log_nonneg ?_
        have : (3 : ℝ) ≤ (p n - s0 n : ℕ) := by exact_mod_cast hP3
        have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        nlinarith
      have hsn : s0 n < n := by omega
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hm_ge : (n : ℝ) / 2 ≤ (n - s0 n : ℕ) := by
        rw [Nat.cast_sub hsn.le]
        have : 2 * (s0 n : ℝ) ≤ n := by exact_mod_cast h2s
        linarith
      have hinv_le : (1 + s.τβ ^ 2 * n / CR)⁻¹ ≤ CR / (s.τβ ^ 2 * n) := by
        rw [show CR / (s.τβ ^ 2 * n) = (s.τβ ^ 2 * n / CR)⁻¹ by field_simp]
        exact inv_anti₀ (by positivity) (by linarith)
      have hs0_le : (s0 n : ℝ) ≤ n := by exact_mod_cast hsn.le
      unfold deltaPlus etaSq
      rw [add_sub_cancel_left]
      have h1 : (36 * s.τx ^ 2 * s.σ ^ 2 * (s0 n + (k + 1) * L) * (1 + s.τβ ^ 2 * n / CR)⁻¹ +
            (s.τβ ^ 2)⁻¹) / (s.τx ^ 2 * s.σ ^ 2 * (n - s0 n : ℕ)) ≤
          (36 * s.τx ^ 2 * s.σ ^ 2 * (n + (k + 1) * L) * (CR / (s.τβ ^ 2 * n)) + (s.τβ ^ 2)⁻¹) /
            (s.τx ^ 2 * s.σ ^ 2 * (n / 2)) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity)
          (mul_le_mul_of_nonneg_left hm_ge (by positivity))
        gcongr
      have h2 : (36 * s.τx ^ 2 * s.σ ^ 2 * (n + (k + 1) * L) * (CR / (s.τβ ^ 2 * n)) +
            (s.τβ ^ 2)⁻¹) / (s.τx ^ 2 * s.σ ^ 2 * (n / 2)) =
          72 * CR / s.τβ ^ 2 / n + 72 * CR / s.τβ ^ 2 * (k + 1) * (L / n ^ 2) +
            2 / (s.τβ ^ 2 * s.τx ^ 2 * s.σ ^ 2) / n := by
        field_simp; ring
      have h3 : L * (72 * CR / s.τβ ^ 2 / n + 72 * CR / s.τβ ^ 2 * (k + 1) * (L / n ^ 2) +
          2 / (s.τβ ^ 2 * s.τx ^ 2 * s.σ ^ 2) / n) ≤
          72 * CR / s.τβ ^ 2 * (L / n) + 72 * CR / s.τβ ^ 2 * (k + 1) * (L ^ 2 / n) +
          2 / (s.τβ ^ 2 * s.τx ^ 2 * s.σ ^ 2) * (L / n) := by
        have hsqn : L ^ 2 / n ^ 2 ≤ L ^ 2 / n :=
          div_le_div_of_nonneg_left (sq_nonneg L) hn' (by nlinarith)
        have hstep : 72 * CR / s.τβ ^ 2 * (k + 1) * (L ^ 2 / n ^ 2) ≤
            72 * CR / s.τβ ^ 2 * (k + 1) * (L ^ 2 / n) :=
          mul_le_mul_of_nonneg_left hsqn (by positivity)
        have hre : L * (72 * CR / s.τβ ^ 2 / n + 72 * CR / s.τβ ^ 2 * (k + 1) * (L / n ^ 2) +
            2 / (s.τβ ^ 2 * s.τx ^ 2 * s.σ ^ 2) / n) =
            72 * CR / s.τβ ^ 2 * (L / n) + 72 * CR / s.τβ ^ 2 * (k + 1) * (L ^ 2 / n ^ 2) +
            2 / (s.τβ ^ 2 * s.τx ^ 2 * s.σ ^ 2) * (L / n) := by ring
        linarith
      exact (mul_le_mul_of_nonneg_left (h1.trans_eq h2) hL0).trans h3
  have hL_delp : Tendsto (fun n ↦ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
      deltaPlus s CR n (s0 n) (p n - s0 n) k) atTop (𝓝 0) := by
    have h := hL_del.add hL_diff
    rw [add_zero] at h
    exact h.congr fun n ↦ by ring
  -- Helper: if `L * f → 0` and `f ≥ 0`, then `f → 0` (since `L ≥ 1` eventually)
  have hdrop : ∀ f : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ f n) →
      Tendsto (fun n ↦ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) * f n) atTop (𝓝 0) →
      Tendsto f atTop (𝓝 0) := by
    intro f hf0 hLf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLf hf0 ?_
    filter_upwards [R2Seq_eventually_basic hR2, hf0] with n ⟨_, _, _, hP3, _, _⟩ hfn
    have hL1' : 1 ≤ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) := one_le_log_exp_mul hP3
    nlinarith
  have heps0 : Tendsto (fun n ↦ epsOne (n - s0 n) (p n - s0 n)) atTop (𝓝 0) :=
    hdrop _ (by
      filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
      exact epsOne_nonneg _ _ hP3) hL_eps
  have hdel0 : Tendsto (fun n ↦ deltaK (n - s0 n) (p n - s0 n) k) atTop (𝓝 0) :=
    hdrop _ (by
      filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
      exact deltaK_nonneg _ _ _ hP3) hL_del
  have hdelp0 : Tendsto (fun n ↦ deltaPlus s CR n (s0 n) (p n - s0 n) k) atTop (𝓝 0) :=
    hdrop _ (by
      filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
      exact deltaPlus_nonneg s hCR0 _ _ _ _ hP3) hL_delp
  -- `L * |κ⁺ - 1| → 0` and `L * |κ⁻ - 1| → 0`
  have hL_kp : Tendsto (fun n ↦ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
      |kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1|) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n ↦ 2 * (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
        epsOne (n - s0 n) (p n - s0 n) +
        regC1 s B CR * (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) / n) +
        Real.log (Real.exp 1 * (p n - s0 n : ℕ)) * deltaK (n - s0 n) (p n - s0 n) k))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ regC1 s B CR *
          (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) / n)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hL1.const_mul (regC1 s B CR)
      simpa only [add_zero, mul_zero] using ((hL_eps.add h1).add hL_del).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
      have hL0 : 0 ≤ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) := by
        refine Real.log_nonneg ?_
        have : (3 : ℝ) ≤ (p n - s0 n : ℕ) := by exact_mod_cast hP3
        have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        nlinarith
      exact mul_nonneg hL0 (abs_nonneg _)
    · filter_upwards [R2Seq_eventually_basic hR2,
        hdel0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n
          ⟨hn, _, _, hP3, _, _⟩ hdel_half
      set L := Real.log (Real.exp 1 * (p n - s0 n : ℕ))
      have hL0 : 0 ≤ L := by
        refine Real.log_nonneg ?_
        have : (3 : ℝ) ≤ (p n - s0 n : ℕ) := by exact_mod_cast hP3
        have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        nlinarith
      have hden : 1 / 2 ≤ 1 - deltaK (n - s0 n) (p n - s0 n) k := by linarith
      have he1 := epsOne_nonneg (n - s0 n) (p n - s0 n) hP3
      have hd1 := deltaK_nonneg (n - s0 n) (p n - s0 n) k hP3
      have hc1 := regC1_nonneg s B CR hCR0.le
      have hdiff : kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1 =
          (epsOne (n - s0 n) (p n - s0 n) + regC1 s B CR / n +
            deltaK (n - s0 n) (p n - s0 n) k) / (1 - deltaK (n - s0 n) (p n - s0 n) k) := by
        unfold kappaPlus; field_simp; ring
      have hnn : 0 ≤ epsOne (n - s0 n) (p n - s0 n) + regC1 s B CR / n +
          deltaK (n - s0 n) (p n - s0 n) k := by positivity
      rw [hdiff, abs_of_nonneg (div_nonneg hnn (by linarith))]
      have hdiv : (epsOne (n - s0 n) (p n - s0 n) + regC1 s B CR / n +
            deltaK (n - s0 n) (p n - s0 n) k) / (1 - deltaK (n - s0 n) (p n - s0 n) k) ≤
          2 * (epsOne (n - s0 n) (p n - s0 n) + regC1 s B CR / n +
            deltaK (n - s0 n) (p n - s0 n) k) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hmul := mul_le_mul_of_nonneg_left hdiv hL0
      linarith [show L * (2 * (epsOne (n - s0 n) (p n - s0 n) + regC1 s B CR / n +
          deltaK (n - s0 n) (p n - s0 n) k)) =
        2 * (L * epsOne (n - s0 n) (p n - s0 n) + regC1 s B CR * (L / n) +
          L * deltaK (n - s0 n) (p n - s0 n) k) by ring]
  have hL_km : Tendsto (fun n ↦ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
      |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1|) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n ↦ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
        epsOne (n - s0 n) (p n - s0 n) +
        Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
          deltaPlus s CR n (s0 n) (p n - s0 n) k) atTop (𝓝 0) := by
      simpa using hL_eps.add hL_delp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
      have hL0 : 0 ≤ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) := by
        refine Real.log_nonneg ?_
        have : (3 : ℝ) ≤ (p n - s0 n : ℕ) := by exact_mod_cast hP3
        have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        nlinarith
      exact mul_nonneg hL0 (abs_nonneg _)
    · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
      set L := Real.log (Real.exp 1 * (p n - s0 n : ℕ))
      have hL0 : 0 ≤ L := by
        refine Real.log_nonneg ?_
        have : (3 : ℝ) ≤ (p n - s0 n : ℕ) := by exact_mod_cast hP3
        have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        nlinarith
      have he1 := epsOne_nonneg (n - s0 n) (p n - s0 n) hP3
      have hdp := deltaPlus_nonneg s hCR0 n (s0 n) (p n - s0 n) k hP3
      have hdiff : kappaMinus s CR n (s0 n) (p n - s0 n) k - 1 =
          -((epsOne (n - s0 n) (p n - s0 n) + deltaPlus s CR n (s0 n) (p n - s0 n) k) /
            (1 + deltaPlus s CR n (s0 n) (p n - s0 n) k)) := by
        unfold kappaMinus; field_simp; ring
      rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
      have hdiv : (epsOne (n - s0 n) (p n - s0 n) + deltaPlus s CR n (s0 n) (p n - s0 n) k) /
            (1 + deltaPlus s CR n (s0 n) (p n - s0 n) k) ≤
          epsOne (n - s0 n) (p n - s0 n) + deltaPlus s CR n (s0 n) (p n - s0 n) k :=
        div_le_self (by linarith) (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hdiv hL0
      linarith [show L * (epsOne (n - s0 n) (p n - s0 n) + deltaPlus s CR n (s0 n) (p n - s0 n) k) =
        L * epsOne (n - s0 n) (p n - s0 n) + L * deltaPlus s CR n (s0 n) (p n - s0 n) k by ring]
  refine ⟨?_, heps0, hdel0, hdelp0⟩
  have hsum := ((hL_kp.add hL_km).add hL_del).add hL_delp
  simpa [mul_add] using hsum

/-- Explicit constant bounding `log(e P) (|κ_k⁺ - 1| + δ_k⁺)` uniformly for `1 ≤ k ≤ s̄`
under R2 and R3 (`appR:sec:proof`, lines 6487–6488). -/
noncomputable def r3KappaBound (s : Scales) (B CR : ℝ) : ℝ :=
  3 * (4 * (Real.sqrt (12 * CR) + 12 * CR) + 1 + regC1 s B CR) +
    72 * CR / s.τβ ^ 2 * (1 + 2 * CR) + 2 / (s.τβ ^ 2 * s.τx ^ 2 * s.σ ^ 2)

/-- Explicit multiplier `C_w` for `w̄ = C_w μ V / scale` (`appR:sec:proof`, line 6514). -/
noncomputable def barWConst (s : Scales) (B CR : ℝ) : ℝ :=
  2 * Real.exp (3 * r3KappaBound s B CR / 2)

lemma r3KappaBound_nonneg (s : Scales) (B CR : ℝ) (hCR : 0 ≤ CR) :
    0 ≤ r3KappaBound s B CR := by
  unfold r3KappaBound
  have := regC1_nonneg s B CR hCR
  have := s.σ_pos; have := s.τx_pos; have := s.τβ_pos
  positivity

lemma barWConst_pos (s : Scales) (B CR : ℝ) : 0 < barWConst s B CR := by
  unfold barWConst; positivity

/-- Uniform R3 bounds (`appR:sec:proof`, lines 6487–6488): eventually, for every `1 ≤ k ≤ s̄`,
`δ_k ≤ 1/2` and `log(e P) (|κ_k⁺ - 1| + δ_k⁺) ≤ r3KappaBound s B CR`.

Status: proved. -/
theorem r3_uniform_bounds (s : Scales) (B : ℝ) {CR : ℝ} (hCR : 1 ≤ CR)
    {p s0 sbar : ℕ → ℕ} (hR2 : R2Seq p s0) (hR3 : R3Seq CR p s0 sbar) :
    ∀ᶠ n in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ sbar n →
      deltaK (n - s0 n) (p n - s0 n) k ≤ 1 / 2 ∧
      Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
        (|kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| +
          deltaPlus s CR n (s0 n) (p n - s0 n) k) ≤ r3KappaBound s B CR := by
  have hCR0 : 0 < CR := by linarith
  have hσ := s.σ_pos; have hτx := s.τx_pos; have hτβ := s.τβ_pos
  obtain ⟨hL1, _, _⟩ := R2Seq_log_eP_div_n hR2
  -- `L → ∞` since `P → ∞`
  have hL_atTop : Tendsto (fun n ↦ Real.log (Real.exp 1 * (p n - s0 n : ℕ))) atTop atTop := by
    have hP := tendsto_P_atTop hR2
    have hP' : Tendsto (fun n ↦ Real.exp 1 * (p n - s0 n : ℕ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hP).const_mul_atTop (Real.exp_pos 1)
    exact Real.tendsto_log_atTop.comp hP'
  have hL_large : ∀ᶠ n in atTop,
      2 * (4 * (Real.sqrt (12 * CR) + 12 * CR)) ≤ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) :=
    hL_atTop.eventually (eventually_ge_atTop _)
  have hL_eps : ∀ᶠ n in atTop,
      Real.log (Real.exp 1 * (p n - s0 n : ℕ)) * epsOne (n - s0 n) (p n - s0 n) ≤ 1 := by
    have h1 := (eq_fixedk s B hCR hR2 1).2.1
    -- `L * ε₁ → 0` follows from `L * |κ₁⁻ - 1| → 0` or directly; let's bound via `L³/n ≤ 1/16`
    filter_upwards [R2Seq_eventually_basic hR2,
      (R2Seq_log_eP_div_n hR2).2.2.eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))] with n ⟨hn, _, _, hP3, h2s, _⟩ hL3_sm
    set L := Real.log (Real.exp 1 * (p n - s0 n : ℕ))
    have hL1' : 1 ≤ L := one_le_log_exp_mul hP3
    have hsn : s0 n < n := by omega
    have hm_ge : (n : ℝ) / 2 ≤ (n - s0 n : ℕ) := by
      rw [Nat.cast_sub hsn.le]
      have : 2 * (s0 n : ℝ) ≤ n := by exact_mod_cast h2s
      linarith
    have hdiv : L / (n - s0 n : ℕ) ≤ 2 * L / n := by
      calc L / (n - s0 n : ℕ) ≤ L / (n / 2) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hm_ge
        _ = 2 * L / n := by ring
    have hsq : L * Real.sqrt (L / (n - s0 n : ℕ)) ≤ 1 / 4 := by
      conv_lhs => arg 1; rw [← Real.sqrt_sq (by linarith : 0 ≤ L)]
      rw [← Real.sqrt_mul (sq_nonneg L)]
      have hle : L ^ 2 * (L / (n - s0 n : ℕ)) ≤ (1 / 4) ^ 2 := by
        calc L ^ 2 * (L / (n - s0 n : ℕ)) ≤ L ^ 2 * (2 * L / n) :=
              mul_le_mul_of_nonneg_left hdiv (sq_nonneg L)
          _ = 2 * (L ^ 3 / n) := by ring
          _ ≤ 2 * (1 / 64) := by linarith
          _ ≤ (1 / 4) ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by norm_num))
    have hlin : L * (2 * L / (n - s0 n : ℕ)) ≤ 1 / 2 := by
      calc L * (2 * L / (n - s0 n : ℕ)) = 2 * L * (L / (n - s0 n : ℕ)) := by ring
        _ ≤ 2 * L * (2 * L / n) := mul_le_mul_of_nonneg_left hdiv (by linarith)
        _ = 4 * (L ^ 2 / n) := by ring
        _ ≤ 4 * (L ^ 3 / n) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
              (by norm_num)
            nlinarith
        _ ≤ 4 * (1 / 64) := by linarith
        _ ≤ 1 / 2 := by norm_num
    unfold epsOne; linarith
  have hL1_le : ∀ᶠ n in atTop, Real.log (Real.exp 1 * (p n - s0 n : ℕ)) / n ≤ 1 :=
    hL1.eventually (Iic_mem_nhds one_pos)
  filter_upwards [R2Seq_eventually_basic hR2, hR3, hL_large, hL_eps, hL1_le] with n
    ⟨hn, _, hs0p, hP3, h2s, _⟩ ⟨hs0bar, hR3n⟩ hLbig hLeps hL1n
  intro k hk1 hksbar
  set P := p n - s0 n
  set m := n - s0 n
  set L := Real.log (Real.exp 1 * P)
  have hP_cast : (P : ℝ) = (p n : ℝ) - s0 n := Nat.cast_sub hs0p
  rw [← hP_cast] at hR3n
  have hsn : s0 n < n := by omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL1' : 1 ≤ L := one_le_log_exp_mul hP3
  have hm_ge : (n : ℝ) / 2 ≤ m := by
    have : (m : ℝ) = (n : ℝ) - s0 n := Nat.cast_sub hsn.le
    have : 2 * (s0 n : ℝ) ≤ n := by exact_mod_cast h2s
    linarith
  have hk_le_sbar : (k : ℝ) ≤ sbar n := by exact_mod_cast hksbar
  have hkL3 : (k : ℝ) * L ^ 3 / n ≤ CR := by
    rw [div_le_iff₀ hn']
    exact (mul_le_mul_of_nonneg_right hk_le_sbar (by positivity)).trans hR3n
  have hkL2 : (k : ℝ) * L ^ 2 / n ≤ CR := by
    refine le_trans ?_ hkL3
    refine div_le_div_of_nonneg_right ?_ hn'.le
    have : L ^ 2 ≤ L ^ 3 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg k)
  -- Bound `L * δ_k ≤ 4 (√(12 CR) + 12 CR)`
  have hL_del : L * deltaK m P k ≤ 4 * (Real.sqrt (12 * CR) + 12 * CR) := by
    have hdiv : yLevel P k / m ≤ 12 * k * L / n := by
      unfold yLevel
      calc 6 * k * L / m ≤ 6 * k * L / (n / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hm_ge
        _ = 12 * k * L / n := by ring
    have hsq : L * Real.sqrt (yLevel P k / m) ≤ Real.sqrt (12 * CR) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ L), ← Real.sqrt_mul (sq_nonneg L)]
      refine Real.sqrt_le_sqrt ?_
      calc L ^ 2 * (yLevel P k / m) ≤ L ^ 2 * (12 * k * L / n) :=
            mul_le_mul_of_nonneg_left hdiv (sq_nonneg L)
        _ = 12 * (k * L ^ 3 / n) := by ring
        _ ≤ 12 * CR := by linarith
    have hlin : L * (yLevel P k / m) ≤ 12 * CR := by
      calc L * (yLevel P k / m) ≤ L * (12 * k * L / n) :=
            mul_le_mul_of_nonneg_left hdiv (by linarith)
        _ = 12 * (k * L ^ 2 / n) := by ring
        _ ≤ 12 * CR := by linarith
    unfold deltaK; linarith
  -- Hence `δ_k ≤ 1/2`
  have hdel_half : deltaK m P k ≤ 1 / 2 := by
    have h1 : deltaK m P k * L ≤ (1 / 2) * L := by linarith
    exact le_of_mul_le_mul_right h1 (by linarith)
  -- Bound `L * (δ_k⁺ - δ_k)`
  have hL_diff : L * (deltaPlus s CR n (s0 n) P k - deltaK m P k) ≤
      72 * CR / s.τβ ^ 2 * (1 + 2 * CR) + 2 / (s.τβ ^ 2 * s.τx ^ 2 * s.σ ^ 2) := by
    have hinv_le : (1 + s.τβ ^ 2 * n / CR)⁻¹ ≤ CR / (s.τβ ^ 2 * n) := by
      rw [show CR / (s.τβ ^ 2 * n) = (s.τβ ^ 2 * n / CR)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) (by linarith)
    have hs0_le : (s0 n : ℝ) ≤ n := by exact_mod_cast hsn.le
    have hk1_le : ((k : ℝ) + 1) * L ^ 2 / n ≤ 2 * CR := by
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      calc ((k : ℝ) + 1) * L ^ 2 / n ≤ (2 * k) * L ^ 2 / n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L))
              hn'.le
        _ = 2 * (k * L ^ 2 / n) := by ring
        _ ≤ 2 * CR := by linarith
    unfold deltaPlus etaSq
    rw [add_sub_cancel_left]
    have h1 : (36 * s.τx ^ 2 * s.σ ^ 2 * (s0 n + (k + 1) * L) * (1 + s.τβ ^ 2 * n / CR)⁻¹ +
          (s.τβ ^ 2)⁻¹) / (s.τx ^ 2 * s.σ ^ 2 * m) ≤
        (36 * s.τx ^ 2 * s.σ ^ 2 * (n + (k + 1) * L) * (CR / (s.τβ ^ 2 * n)) + (s.τβ ^ 2)⁻¹) /
          (s.τx ^ 2 * s.σ ^ 2 * (n / 2)) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity)
        (mul_le_mul_of_nonneg_left hm_ge (by positivity))
      gcongr
    have h2 : L * ((36 * s.τx ^ 2 * s.σ ^ 2 * (n + (k + 1) * L) * (CR / (s.τβ ^ 2 * n)) +
          (s.τβ ^ 2)⁻¹) / (s.τx ^ 2 * s.σ ^ 2 * (n / 2))) =
        72 * CR / s.τβ ^ 2 * (L / n + ((k + 1) * L ^ 2 / n) / n) +
          2 / (s.τβ ^ 2 * s.τx ^ 2 * s.σ ^ 2) * (L / n) := by
      field_simp; ring
    have h3 : ((k + 1 : ℝ) * L ^ 2 / n) / n ≤ 2 * CR :=
      (div_le_self (by positivity) hn1).trans hk1_le
    calc L * ((36 * s.τx ^ 2 * s.σ ^ 2 * (s0 n + (k + 1) * L) * (1 + s.τβ ^ 2 * n / CR)⁻¹ +
            (s.τβ ^ 2)⁻¹) / (s.τx ^ 2 * s.σ ^ 2 * m))
        ≤ L * ((36 * s.τx ^ 2 * s.σ ^ 2 * (n + (k + 1) * L) * (CR / (s.τβ ^ 2 * n)) +
            (s.τβ ^ 2)⁻¹) / (s.τx ^ 2 * s.σ ^ 2 * (n / 2))) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 72 * CR / s.τβ ^ 2 * (L / n + ((k + 1) * L ^ 2 / n) / n) +
          2 / (s.τβ ^ 2 * s.τx ^ 2 * s.σ ^ 2) * (L / n) := h2
      _ ≤ 72 * CR / s.τβ ^ 2 * (1 + 2 * CR) + 2 / (s.τβ ^ 2 * s.τx ^ 2 * s.σ ^ 2) * 1 := by
          gcongr
      _ = _ := by ring
  -- Bound `L * |κ_k⁺ - 1| ≤ 2 (L ε₁ + C₁ (L/n) + L δ_k)`
  have hL_kp : L * |kappaPlus s B CR n (s0 n) P k - 1| ≤
      2 * (1 + regC1 s B CR + 4 * (Real.sqrt (12 * CR) + 12 * CR)) := by
    have he1 := epsOne_nonneg m P hP3
    have hd1 := deltaK_nonneg m P k hP3
    have hc1 := regC1_nonneg s B CR hCR0.le
    have hdiff : kappaPlus s B CR n (s0 n) P k - 1 =
        (epsOne m P + regC1 s B CR / n + deltaK m P k) / (1 - deltaK m P k) := by
      have hden : 1 - deltaK (n - s0 n) P k ≠ 0 := by
        change 1 - deltaK m P k ≠ 0; linarith
      simp only [m, kappaPlus]; field_simp; ring
    have hnn : 0 ≤ epsOne m P + regC1 s B CR / n + deltaK m P k := by positivity
    rw [hdiff, abs_of_nonneg (div_nonneg hnn (by linarith))]
    have hdiv : (epsOne m P + regC1 s B CR / n + deltaK m P k) / (1 - deltaK m P k) ≤
        2 * (epsOne m P + regC1 s B CR / n + deltaK m P k) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (by linarith : 0 ≤ L)
    have hC1 : regC1 s B CR * (L / n) ≤ regC1 s B CR := by
      have := mul_le_mul_of_nonneg_left hL1n hc1; linarith
    have hre : L * (2 * (epsOne m P + regC1 s B CR / n + deltaK m P k)) =
        2 * (L * epsOne m P + regC1 s B CR * (L / n) + L * deltaK m P k) := by ring
    linarith
  refine ⟨hdel_half, ?_⟩
  unfold r3KappaBound
  have hdp_split : L * deltaPlus s CR n (s0 n) P k =
      L * deltaK m P k + L * (deltaPlus s CR n (s0 n) P k - deltaK m P k) := by ring
  have hc1 := regC1_nonneg s B CR hCR0.le
  rw [mul_add, hdp_split]
  linarith

/-- Uniform weight-sum convergence (`appR:eq:weights`) for a fixed `k ≥ 1`:
under R2, for every `ε, δ > 0`, eventually for all `θ` with `|S₀| = s₀(n)` satisfying R1,
both `∑ w⁻_{k,j} / μ` and `∑ w⁺_{k,j} / μ` lie in `[1 - ε, 1 + ε]` outside probability `δ`.

Status: proved. -/
theorem weights_sum_uniform (s : Scales) (B : ℝ) {CR : ℝ} (hCR : 1 ≤ CR)
    {p s0 : ℕ → ℕ} (hR2 : R2Seq p s0) (πn : ℕ → ℝ) (k : ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ (hn : 0 < n) (θ : Truth n (p n)),
      θ.supp.card = s0 n →
      noiseLaw n (p n) {ω |
        ε < |(regMu s n (p n) (s0 n) (πn n))⁻¹ *
          (∑ j ∈ θ.suppᶜ, weightMinus s CR n (s0 n) (p n - s0 n) k (πn n)
            (zetaScore s hn θ ω j)) - 1| ∨
        ε < |(regMu s n (p n) (s0 n) (πn n))⁻¹ *
          (∑ j ∈ θ.suppᶜ, weightPlus s B CR n (s0 n) (p n - s0 n) k (πn n)
            (zetaScore s hn θ ω j)) - 1|} ≤ ENNReal.ofReal δ := by
  have hCR0 : 0 < CR := by linarith
  -- Choose `ε' = min (ε / 4) (1 / 2)` so that if `c ∈ [1 - ε', 1 + ε']` and `Vr ∈ [1 - ε', 1 + ε']`
  -- then `|c * Vr - 1| ≤ ε`
  set ε' := min (ε / 4) (1 / 2)
  have hε' : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'_le1 : ε' ≤ ε / 4 := min_le_left _ _
  have hε'_le2 : ε' ≤ 1 / 2 := min_le_right _ _
  --Deterministic factor limits
  obtain ⟨hfix, _, hdel0, hdelp0⟩ := eq_fixedk s B hCR hR2 k
  have h_n_div_m : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n - s0 n : ℕ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (s0 n : ℝ) / n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hR2.2.1
    have h2 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - (s0 n : ℝ) / n)⁻¹) atTop (𝓝 1) := by
      simpa using h1.inv₀ one_ne_zero
    refine h2.congr' ?_
    filter_upwards [R2Seq_eventually_basic hR2] with n ⟨hn, _, _, _, h2s, _⟩
    have hsn : s0 n < n := by omega
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_sub hsn.le]
    have hpos : (0 : ℝ) < n - s0 n := by
      have : 2 * (s0 n : ℝ) ≤ n := by exact_mod_cast h2s
      linarith
    field_simp
  have hfac_lo : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) / ((n - s0 n : ℕ) * (1 + deltaPlus s CR n (s0 n) (p n - s0 n) k))) *
      Real.exp (-|kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| *
        uLevel (p n - s0 n) / 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - s0 n : ℕ) *
        (1 + deltaPlus s CR n (s0 n) (p n - s0 n) k))) atTop (𝓝 1) := by
      have hden : Tendsto (fun n : ℕ ↦ 1 + deltaPlus s CR n (s0 n) (p n - s0 n) k) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hdelp0
      have hq := h_n_div_m.div hden one_ne_zero
      rw [div_one] at hq
      exact hq.congr fun n ↦ (div_mul_eq_div_div _ _ _).symm
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n - s0 n : ℕ) *
        (1 + deltaPlus s CR n (s0 n) (p n - s0 n) k)))) atTop (𝓝 1) := by
      change Tendsto (Real.sqrt ∘ _) atTop (𝓝 1)
      simpa only [Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h1
    have hexp0 : Tendsto (fun n ↦
        -|kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| * uLevel (p n - s0 n) / 2) atTop (𝓝 0) := by
      have hneg : Tendsto (fun n ↦ -(3 / 2 : ℝ) * (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
          (|kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| +
            |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| +
            deltaK (n - s0 n) (p n - s0 n) k +
            deltaPlus s CR n (s0 n) (p n - s0 n) k))) atTop (𝓝 0) := by
        simpa using hfix.const_mul (-(3 / 2 : ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg tendsto_const_nhds ?_ ?_
      · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
        have hu := uLevel_le_three_log hP3
        have hu0 : 0 ≤ uLevel (p n - s0 n) := by
          unfold uLevel
          have h1 := one_lt_log_of_three_le hP3
          have h2 : 0 ≤ Real.log (Real.log (p n - s0 n : ℕ)) := Real.log_nonneg h1.le
          linarith
        have hL0 : 0 ≤ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) := by
          refine Real.log_nonneg ?_
          have : (3 : ℝ) ≤ (p n - s0 n : ℕ) := by exact_mod_cast hP3
          have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
          nlinarith
        have hsum_ge : |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| ≤
            |kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| +
            |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| +
            deltaK (n - s0 n) (p n - s0 n) k + deltaPlus s CR n (s0 n) (p n - s0 n) k := by
          have := deltaK_nonneg (n - s0 n) (p n - s0 n) k hP3
          have := deltaPlus_nonneg s hCR0 n (s0 n) (p n - s0 n) k hP3
          linarith [abs_nonneg (kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1)]
        have h1 : |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| * uLevel (p n - s0 n) ≤
            3 * Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
              (|kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| +
                |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| +
                deltaK (n - s0 n) (p n - s0 n) k + deltaPlus s CR n (s0 n) (p n - s0 n) k) := by
          calc |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| * uLevel (p n - s0 n)
              ≤ |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| *
                  (3 * Real.log (Real.exp 1 * (p n - s0 n : ℕ))) :=
                mul_le_mul_of_nonneg_left hu (abs_nonneg _)
            _ = 3 * Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
                  |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
        linarith
      · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
        have hu0 : 0 ≤ uLevel (p n - s0 n) := by
          unfold uLevel
          have h1 := one_lt_log_of_three_le hP3
          have h2 : 0 ≤ Real.log (Real.log (p n - s0 n : ℕ)) := Real.log_nonneg h1.le
          linarith
        nlinarith [abs_nonneg (kappaMinus s CR n (s0 n) (p n - s0 n) k - 1)]
    simpa only [Function.comp_apply, Real.exp_zero, mul_one] using
      hsq.mul ((Real.continuous_exp.tendsto 0).comp hexp0)
  have hfac_hi : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) / ((n - s0 n : ℕ) * (1 - deltaK (n - s0 n) (p n - s0 n) k))) *
      Real.exp (|kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| *
        uLevel (p n - s0 n) / 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - s0 n : ℕ) *
        (1 - deltaK (n - s0 n) (p n - s0 n) k))) atTop (𝓝 1) := by
      have hden : Tendsto (fun n : ℕ ↦ 1 - deltaK (n - s0 n) (p n - s0 n) k) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hdel0
      have hq := h_n_div_m.div hden one_ne_zero
      rw [div_one] at hq
      exact hq.congr fun n ↦ (div_mul_eq_div_div _ _ _).symm
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n - s0 n : ℕ) *
        (1 - deltaK (n - s0 n) (p n - s0 n) k)))) atTop (𝓝 1) := by
      change Tendsto (Real.sqrt ∘ _) atTop (𝓝 1)
      simpa only [Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h1
    have hexp0 : Tendsto (fun n ↦
        |kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| * uLevel (p n - s0 n) / 2) atTop (𝓝 0) := by
      have hpos : Tendsto (fun n ↦ (3 / 2 : ℝ) * (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
          (|kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| +
            |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| +
            deltaK (n - s0 n) (p n - s0 n) k +
            deltaPlus s CR n (s0 n) (p n - s0 n) k))) atTop (𝓝 0) := by
        simpa using hfix.const_mul (3 / 2 : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpos ?_ ?_
      · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
        have hu0 : 0 ≤ uLevel (p n - s0 n) := by
          unfold uLevel
          have h1 := one_lt_log_of_three_le hP3
          have h2 : 0 ≤ Real.log (Real.log (p n - s0 n : ℕ)) := Real.log_nonneg h1.le
          linarith
        nlinarith [abs_nonneg (kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1)]
      · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
        have hu := uLevel_le_three_log hP3
        have hL0 : 0 ≤ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) := by
          refine Real.log_nonneg ?_
          have : (3 : ℝ) ≤ (p n - s0 n : ℕ) := by exact_mod_cast hP3
          have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
          nlinarith
        have hsum_ge : |kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| ≤
            |kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| +
            |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| +
            deltaK (n - s0 n) (p n - s0 n) k + deltaPlus s CR n (s0 n) (p n - s0 n) k := by
          have := deltaK_nonneg (n - s0 n) (p n - s0 n) k hP3
          have := deltaPlus_nonneg s hCR0 n (s0 n) (p n - s0 n) k hP3
          linarith [abs_nonneg (kappaMinus s CR n (s0 n) (p n - s0 n) k - 1)]
        have h1 : |kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| * uLevel (p n - s0 n) ≤
            3 * Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
              (|kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| +
                |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| +
                deltaK (n - s0 n) (p n - s0 n) k + deltaPlus s CR n (s0 n) (p n - s0 n) k) := by
          calc |kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| * uLevel (p n - s0 n)
              ≤ |kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| *
                  (3 * Real.log (Real.exp 1 * (p n - s0 n : ℕ))) :=
                mul_le_mul_of_nonneg_left hu (abs_nonneg _)
            _ = 3 * Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
                  |kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
        linarith
    simpa only [Function.comp_apply, Real.exp_zero, mul_one] using
      hsq.mul ((Real.continuous_exp.tendsto 0).comp hexp0)
  -- Probability bounds from `BenchAux2` vanish as `P → ∞`
  have hP_top := tendsto_P_atTop hR2
  have hlogP_top : Tendsto (fun n ↦ Real.log (p n - s0 n : ℕ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hP_top)
  have hprob_u : ∀ᶠ n in atTop, (Real.sqrt π * Real.log (p n - s0 n : ℕ))⁻¹ ≤ δ / 2 := by
    have ht : Tendsto (fun n ↦ (Real.sqrt π * Real.log (p n - s0 n : ℕ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hlogP_top.const_mul_atTop (Real.sqrt_pos.mpr pi_pos))
    exact ht.eventually (Iic_mem_nhds (by positivity))
  have hprob_V : ∀ᶠ n in atTop,
      (stdLaw (p n - s0 n) {ζ | ε' <
        |expHalfSqSum (p n - s0 n) ζ / expHalfSqScale (p n - s0 n) - 1|}).toReal ≤ δ / 2 :=
    ((expHalfSqSum_ratio_tendsto hε').comp hP_top).eventually (Iic_mem_nhds (by positivity))
  have hev_lo : ∀ᶠ n : ℕ in atTop,
      1 - ε' ≤ Real.sqrt ((n : ℝ) / ((n - s0 n : ℕ) *
        (1 + deltaPlus s CR n (s0 n) (p n - s0 n) k))) *
        Real.exp (-|kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| * uLevel (p n - s0 n) / 2) ∧
      Real.sqrt ((n : ℝ) / ((n - s0 n : ℕ) *
        (1 + deltaPlus s CR n (s0 n) (p n - s0 n) k))) *
        Real.exp (|kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| * uLevel (p n - s0 n) / 2) ≤
        1 + ε' := by
    have h1 := hfac_lo.eventually (Ici_mem_nhds (show 1 - ε' < 1 by linarith))
    -- Also `√(n/(m(1+δ⁺))) ≤ √(n/(m(1-δ)))` and `exp(|κ⁻ - 1| u/2) → 1`
    have hfac_lo_up : Tendsto (fun n : ℕ ↦
        Real.sqrt ((n : ℝ) / ((n - s0 n : ℕ) * (1 + deltaPlus s CR n (s0 n) (p n - s0 n) k))) *
        Real.exp (|kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| *
          uLevel (p n - s0 n) / 2)) atTop (𝓝 1) := by
      have ha : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - s0 n : ℕ) *
          (1 + deltaPlus s CR n (s0 n) (p n - s0 n) k))) atTop (𝓝 1) := by
        have hden : Tendsto (fun n : ℕ ↦ 1 + deltaPlus s CR n (s0 n) (p n - s0 n) k)
            atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add hdelp0
        have hq := h_n_div_m.div hden one_ne_zero
        rw [div_one] at hq
        exact hq.congr fun n ↦ (div_mul_eq_div_div _ _ _).symm
      have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n - s0 n : ℕ) *
          (1 + deltaPlus s CR n (s0 n) (p n - s0 n) k)))) atTop (𝓝 1) := by
        change Tendsto (Real.sqrt ∘ _) atTop (𝓝 1)
        simpa only [Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp ha
      have hexp0 : Tendsto (fun n ↦
          |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| * uLevel (p n - s0 n) / 2)
          atTop (𝓝 0) := by
        have hpos : Tendsto (fun n ↦ (3 / 2 : ℝ) * (Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
            (|kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| +
              |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| +
              deltaK (n - s0 n) (p n - s0 n) k +
              deltaPlus s CR n (s0 n) (p n - s0 n) k))) atTop (𝓝 0) := by
          simpa using hfix.const_mul (3 / 2 : ℝ)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpos ?_ ?_
        · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
          have hu0 : 0 ≤ uLevel (p n - s0 n) := by
            unfold uLevel
            have := one_lt_log_of_three_le hP3
            linarith [Real.log_nonneg this.le]
          nlinarith [abs_nonneg (kappaMinus s CR n (s0 n) (p n - s0 n) k - 1)]
        · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, _, hP3, _, _⟩
          have hu := uLevel_le_three_log hP3
          have hL0 : 0 ≤ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) := by
            refine Real.log_nonneg ?_
            have : (3 : ℝ) ≤ (p n - s0 n : ℕ) := by exact_mod_cast hP3
            have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
            nlinarith
          have hsum_ge : |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| ≤
              |kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| +
              |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| +
              deltaK (n - s0 n) (p n - s0 n) k + deltaPlus s CR n (s0 n) (p n - s0 n) k := by
            have := deltaK_nonneg (n - s0 n) (p n - s0 n) k hP3
            have := deltaPlus_nonneg s hCR0 n (s0 n) (p n - s0 n) k hP3
            linarith [abs_nonneg (kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1)]
          have h1 : |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| * uLevel (p n - s0 n) ≤
              3 * Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
                (|kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| +
                  |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| +
                  deltaK (n - s0 n) (p n - s0 n) k + deltaPlus s CR n (s0 n) (p n - s0 n) k) := by
            calc |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| * uLevel (p n - s0 n)
                ≤ |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| *
                    (3 * Real.log (Real.exp 1 * (p n - s0 n : ℕ))) :=
                  mul_le_mul_of_nonneg_left hu (abs_nonneg _)
              _ = 3 * Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
                    |kappaMinus s CR n (s0 n) (p n - s0 n) k - 1| := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
          linarith
      simpa only [Function.comp_apply, Real.exp_zero, mul_one] using
        hsq.mul ((Real.continuous_exp.tendsto 0).comp hexp0)
    exact h1.and (hfac_lo_up.eventually (Iic_mem_nhds (show 1 < 1 + ε' by linarith)))
  have hev_hi : ∀ᶠ n : ℕ in atTop,
      Real.sqrt ((n : ℝ) / ((n - s0 n : ℕ) * (1 - deltaK (n - s0 n) (p n - s0 n) k))) *
        Real.exp (|kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| * uLevel (p n - s0 n) / 2) ≤
        1 + ε' :=
    hfac_hi.eventually (Iic_mem_nhds (show 1 < 1 + ε' by linarith))
  have hev_del : ∀ᶠ n in atTop, deltaK (n - s0 n) (p n - s0 n) k < 1 :=
    hdel0.eventually (Iio_mem_nhds one_pos)
  filter_upwards [R2Seq_eventually_basic hR2, hprob_u, hprob_V, hev_lo, hev_hi, hev_del] with n
    ⟨_, _, hs0p, hP3, h2s, _⟩ hpu hpV ⟨hflo_lo, hflo_hi⟩ hfhi hdel1
  intro hn θ hθcard
  rw [← hθcard] at hs0p hP3 h2s hpu hpV hflo_lo hflo_hi hfhi hdel1 ⊢
  set P := p n - θ.supp.card
  set m := n - θ.supp.card
  have hsn : θ.supp.card < n := by omega
  have hne : (Finset.univ : Finset (Fin P)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  set Eu : Set (Fin P → ℝ) := {ζ | uLevel P < Finset.univ.sup' hne (fun r ↦ ζ r ^ 2)}
  set EV : Set (Fin P → ℝ) := {ζ | ε' < |expHalfSqSum P ζ / expHalfSqScale P - 1|}
  -- Notice `w⁻ ≤ w⁺` pointwise!
  have hw_le : ∀ z : ℝ, weightMinus s CR n θ.supp.card P k (πn n) z ≤
      weightPlus s B CR n θ.supp.card P k (πn n) z := fun z ↦ by
    unfold weightMinus weightPlus
    have hdel_pos : 0 < 1 - deltaK m P k := by linarith
    have hdelp_ge : 1 - deltaK m P k ≤ 1 + deltaPlus s CR n θ.supp.card P k := by
      have := deltaK_nonneg m P k hP3
      have := deltaPlus_nonneg s hCR0 n θ.supp.card P k hP3
      linarith
    have h1 : Real.sqrt (2 * π * n / (s.τx ^ 2 * m * (1 + deltaPlus s CR n θ.supp.card P k))) ≤
        Real.sqrt (2 * π * n / (s.τx ^ 2 * m * (1 - deltaK m P k))) := by
      have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have := s.τx_pos
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
      exact mul_le_mul_of_nonneg_left hdelp_ge (by positivity)
    have h2 : kappaMinus s CR n θ.supp.card P k ≤ kappaPlus s B CR n θ.supp.card P k := by
      have he1 := epsOne_nonneg m P hP3
      have hc1 := regC1_nonneg s B CR hCR0.le
      have hkm : kappaMinus s CR n θ.supp.card P k ≤ 1 :=
        kappaMinus_le_one s hCR0 n θ.supp.card P k hP3
      have hkp : 1 ≤ kappaPlus s B CR n θ.supp.card P k := by
        unfold kappaPlus
        rw [one_le_div hdel_pos]
        have := deltaK_nonneg m P k hP3
        linarith [div_nonneg hc1 (Nat.cast_nonneg n)]
      linarith
    have h3 : Real.exp (kappaMinus s CR n θ.supp.card P k * z ^ 2 / 2) ≤
        Real.exp (kappaPlus s B CR n θ.supp.card P k * z ^ 2 / 2) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2 (sq_nonneg z)) (by norm_num))
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) h3
      (Real.exp_pos _).le (by positivity)
  have hsub : {ω : Noise n (p n) |
      ε < |(regMu s n (p n) θ.supp.card (πn n))⁻¹ *
        (∑ j ∈ θ.suppᶜ, weightMinus s CR n θ.supp.card P k (πn n)
          (zetaScore s hn θ ω j)) - 1| ∨
      ε < |(regMu s n (p n) θ.supp.card (πn n))⁻¹ *
        (∑ j ∈ θ.suppᶜ, weightPlus s B CR n θ.supp.card P k (πn n)
          (zetaScore s hn θ ω j)) - 1|} ⊆
      zetaVec s hn θ ⁻¹' (Eu ∪ EV) := by
    intro ω hω
    by_contra hnot
    simp only [mem_preimage, mem_union, not_or] at hnot
    have hmax : ∀ r : Fin P, zetaVec s hn θ ω r ^ 2 ≤ uLevel P := fun r ↦ by
      have h1 : Finset.univ.sup' hne (fun r ↦ zetaVec s hn θ ω r ^ 2) ≤ uLevel P :=
        not_lt.mp hnot.1
      exact (Finset.le_sup' (fun r ↦ zetaVec s hn θ ω r ^ 2) (Finset.mem_univ r)).trans h1
    have hVr : |expHalfSqSum P (zetaVec s hn θ ω) / expHalfSqScale P - 1| ≤ ε' :=
      not_lt.mp hnot.2
    obtain ⟨hlo, hhi⟩ := sum_weights_div_mu_bounds s hCR0 hn hsn hP3 k (πn n) hdel1 hmax
    set Vr := expHalfSqSum P (zetaVec s hn θ ω) / expHalfSqScale P
    set Sminus := (regMu s n (p n) θ.supp.card (πn n))⁻¹ *
      ∑ j ∈ θ.suppᶜ, weightMinus s CR n θ.supp.card P k (πn n) (zetaScore s hn θ ω j)
    set Splus := (regMu s n (p n) θ.supp.card (πn n))⁻¹ *
      ∑ j ∈ θ.suppᶜ, weightPlus s B CR n θ.supp.card P k (πn n) (zetaScore s hn θ ω j)
    have hS_le : Sminus ≤ Splus := by
      have hmu_pos : 0 < regMu s n (p n) θ.supp.card (πn n) := by
        rw [← mu_eq_prefactor_mul_scale s hs0p hP3 (πn n)]
        have : 0 < expHalfSqScale P := by
          unfold expHalfSqScale
          have := one_lt_log_of_three_le hP3
          have : (0 : ℝ) < P := by positivity
          positivity
        have := s.τx_pos
        positivity
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hw_le _)
        (inv_nonneg.mpr hmu_pos.le)
    have hVr_lo : 1 - ε' ≤ Vr := by linarith [(abs_le.mp hVr).1]
    have hVr_hi : Vr ≤ 1 + ε' := by linarith [(abs_le.mp hVr).2]
    have hSmin_lo : 1 - ε ≤ Sminus := by
      have h1 : (1 - ε') * (1 - ε') ≤ Sminus :=
        (mul_le_mul hflo_lo hVr_lo (by linarith) (by linarith)).trans hlo
      nlinarith
    have hSmax_hi : Splus ≤ 1 + ε := by
      have h1 : Splus ≤ (1 + ε') * (1 + ε') :=
        hhi.trans (mul_le_mul hfhi hVr_hi (by linarith) (by linarith))
      nlinarith
    have habs_m : |Sminus - 1| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
    have habs_p : |Splus - 1| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
    rcases hω with hm | hp
    · exact not_lt.mpr habs_m hm
    · exact not_lt.mpr habs_p hp
  calc noiseLaw n (p n) _
      ≤ noiseLaw n (p n) (zetaVec s hn θ ⁻¹' (Eu ∪ EV)) := measure_mono hsub
    _ ≤ ((noiseLaw n (p n)).map (zetaVec s hn θ)) (Eu ∪ EV) :=
        Measure.le_map_apply (measurable_zetaVec s hn θ).aemeasurable _
    _ = stdLaw P (Eu ∪ EV) := by rw [zetaVec_law]
    _ ≤ stdLaw P Eu + stdLaw P EV := measure_union_le Eu EV
    _ = ENNReal.ofReal (stdLaw P Eu).toReal + ENNReal.ofReal (stdLaw P EV).toReal := by
        rw [ENNReal.ofReal_toReal (measure_ne_top _ _),
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
        gcongr
        exact (max_sq_gt_u_le hP3).trans hpu
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Proposition `appR:prop:bench`(a), uniform version: assume R1 (uniformly over `(X_{0,S₀}, β₀)`
with `|S₀| = s₀(n)`) and R2 (and `0 < π_n < 1` eventually). Then
`(1 / μ) ∑_{j ∉ S₀} Π(S₀ ∪ {j} ∣ Y, X₀) / Π(S₀ ∣ Y, X₀) → 1` in probability, uniformly.

Status: proved. -/
theorem prop_bench_a_uniform (s : Scales) (B : ℝ) {CR : ℝ} (hCR : 1 ≤ CR)
    {p s0 : ℕ → ℕ} (hR2 : R2Seq p s0) {πn : ℕ → ℝ}
    (hπ : ∀ᶠ n in atTop, 0 < πn n ∧ πn n < 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ θ : Truth n (p n),
      θ.supp.card = s0 n → R1At B CR θ →
      noiseLaw n (p n) {ω |
        ε < |(regMu s n (p n) (s0 n) (πn n))⁻¹ *
          (∑ j ∈ θ.suppᶜ,
            regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ (θ.supp ∪ {j}) /
              regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ θ.supp) - 1|} ≤
        ENNReal.ofReal δ := by
  have hCR0 : 0 < CR := by linarith
  obtain ⟨_, heps0, hdel0, _⟩ := eq_fixedk s B hCR hR2 1
  have hW := weights_sum_uniform s B hCR hR2 πn 1 hε (half_pos hδ)
  have hP_top := tendsto_P_atTop hR2
  have hreg_prob : ∀ᶠ n in atTop,
      8 / (Real.exp 1 * (p n - s0 n : ℕ)) + Real.exp (-(n : ℝ) / 10) ≤ δ / 2 := by
    have h1 : Tendsto (fun n ↦ 8 / (Real.exp 1 * (p n - s0 n : ℕ))) atTop (𝓝 0) := by
      have ht : Tendsto (fun n ↦ Real.exp 1 * (p n - s0 n : ℕ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hP_top).const_mul_atTop (Real.exp_pos 1)
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ht).const_mul 8
    have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) / 10)) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ -(n : ℝ) / 10) atTop atBot :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
          (by norm_num : -(1 / 10 : ℝ) < 0)).congr fun n ↦ by ring
      exact Real.tendsto_exp_atBot.comp ht
    have h12 : Tendsto (fun n ↦ 8 / (Real.exp 1 * (p n - s0 n : ℕ)) +
        Real.exp (-(n : ℝ) / 10)) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    exact h12.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [R2Seq_eventually_basic hR2, hπ, hW, hreg_prob,
    heps0.eventually (Iio_mem_nhds one_pos), hdel0.eventually (Iio_mem_nhds one_pos)] with n
    ⟨hn1, hs0, hs0p, hP3, h2s, hsnlog⟩ ⟨hπ0, hπ1⟩ hWn hreg_le heps1 hdel1
  intro θ hθcard hR1
  have hn : 0 < n := by omega
  have hWθ := hWn hn θ hθcard
  rw [← hθcard] at hs0 hs0p hP3 h2s hsnlog hreg_le heps1 hdel1 hWθ ⊢
  set P := p n - θ.supp.card
  set SbadW : Set (Noise n (p n)) := {ω |
    ε < |(regMu s n (p n) θ.supp.card (πn n))⁻¹ *
      (∑ j ∈ θ.suppᶜ, weightMinus s CR n θ.supp.card P 1 (πn n) (zetaScore s hn θ ω j)) - 1| ∨
    ε < |(regMu s n (p n) θ.supp.card (πn n))⁻¹ *
      (∑ j ∈ θ.suppᶜ, weightPlus s B CR n θ.supp.card P 1 (πn n) (zetaScore s hn θ ω j)) - 1|}
  have hsub : {ω : Noise n (p n) |
      ε < |(regMu s n (p n) θ.supp.card (πn n))⁻¹ *
        (∑ j ∈ θ.suppᶜ,
          regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ (θ.supp ∪ {j}) /
            regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ θ.supp) - 1|} ⊆
      (regEvent s CR θ 1)ᶜ ∪ SbadW := by
    intro ω hω
    by_cases hE : ω ∈ regEvent s CR θ 1
    · right
      by_contra hnot
      simp only [SbadW, mem_ofPred_eq, not_or, not_lt] at hnot
      -- On `regEvent s CR θ 1`, each term lies between `w⁻_{1,j}` and `w⁺_{1,j}`
      have hterm : ∀ j ∈ θ.suppᶜ,
          weightMinus s CR n θ.supp.card P 1 (πn n) (zetaScore s hn θ ω j) ≤
            regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ (θ.supp ∪ {j}) /
              regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ θ.supp ∧
          regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ (θ.supp ∪ {j}) /
              regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ θ.supp ≤
            weightPlus s B CR n θ.supp.card P 1 (πn n) (zetaScore s hn θ ω j) := by
        intro j hj
        have hdisj : Disjoint ({j} : Finset (Fin (p n))) θ.supp :=
          Finset.disjoint_singleton_left.mpr (Finset.mem_compl.mp hj)
        have hprod := eq_prod s hCR hR1 hn h2s hP3 hsnlog hπ0 hπ1 hdisj
          (by simp) (by simp) (Finset.mem_univ _) (Finset.mem_univ _)
          heps1 (by simpa using hdel1) hE
        simpa using hprod
      have hmu_pos : 0 < regMu s n (p n) θ.supp.card (πn n) := by
        rw [← mu_eq_prefactor_mul_scale s hs0p hP3 (πn n)]
        have : 0 < expHalfSqScale P := by
          unfold expHalfSqScale
          have := one_lt_log_of_three_le hP3
          have : (0 : ℝ) < P := by positivity
          positivity
        have := s.τx_pos
        positivity
      have hlo : (regMu s n (p n) θ.supp.card (πn n))⁻¹ *
          ∑ j ∈ θ.suppᶜ, weightMinus s CR n θ.supp.card P 1 (πn n) (zetaScore s hn θ ω j) ≤
          (regMu s n (p n) θ.supp.card (πn n))⁻¹ *
          ∑ j ∈ θ.suppᶜ,
            regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ (θ.supp ∪ {j}) /
              regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ θ.supp :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ (hterm j hj).1)
          (inv_nonneg.mpr hmu_pos.le)
      have hhi : (regMu s n (p n) θ.supp.card (πn n))⁻¹ *
          ∑ j ∈ θ.suppᶜ,
            regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ (θ.supp ∪ {j}) /
              regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ θ.supp ≤
          (regMu s n (p n) θ.supp.card (πn n))⁻¹ *
          ∑ j ∈ θ.suppᶜ, weightPlus s B CR n θ.supp.card P 1 (πn n) (zetaScore s hn θ ω j) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ (hterm j hj).2)
          (inv_nonneg.mpr hmu_pos.le)
      have habs : |(regMu s n (p n) θ.supp.card (πn n))⁻¹ *
          (∑ j ∈ θ.suppᶜ,
            regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ (θ.supp ∪ {j}) /
              regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ θ.supp) - 1| ≤ ε :=
        abs_le.mpr ⟨by linarith [(abs_le.mp hnot.1).1], by linarith [(abs_le.mp hnot.2).2]⟩
      exact not_lt.mpr habs hω
    · exact Or.inl hE
  calc noiseLaw n (p n) _
      ≤ noiseLaw n (p n) ((regEvent s CR θ 1)ᶜ ∪ SbadW) := measure_mono hsub
    _ ≤ noiseLaw n (p n) (regEvent s CR θ 1)ᶜ + noiseLaw n (p n) SbadW := measure_union_le _ _
    _ ≤ ENNReal.ofReal (8 / (Real.exp 1 * P) + Real.exp (-(n : ℝ) / 10)) +
          ENNReal.ofReal (δ / 2) :=
        add_le_add (regEvent_compl_le s hCR0 hR1 hs0 (by omega) hP3 1) hWθ
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
        add_le_add (ENNReal.ofReal_le_ofReal hreg_le) le_rfl
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Deterministic upper bound on `Π(S₀ ∣ Y, X, 𝒞)` in terms of the single-addition odds sum
whenever `S₀ ∈ 𝒞` and every `S₀ ∪ {j} ∈ 𝒞` (`j ∉ S₀`). -/
lemma regPosterior_le_inv_one_add_sum (s : Scales) {n p : ℕ} (Y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {πn : ℝ} (hπ0 : 0 < πn) (hπ1 : πn < 1)
    {𝒞 : Finset (Finset (Fin p))} {S0 : Finset (Fin p)}
    (hS0 : S0 ∈ 𝒞) (hadd : ∀ j ∈ S0ᶜ, S0 ∪ {j} ∈ 𝒞) :
    regPosterior s Y X πn 𝒞 S0 ≤
      (1 + ∑ j ∈ S0ᶜ,
        regPosterior s Y X πn Finset.univ (S0 ∪ {j}) /
          regPosterior s Y X πn Finset.univ S0)⁻¹ := by
  have hpos : 0 < regWeight s Y X πn S0 := regWeight_pos s Y X hπ0 hπ1 S0
  rw [regPosterior_eq s Y X hπ0 hπ1]
  simp only [hS0, ite_true]
  -- Lower bound `∑ T ∈ 𝒞, w(T)` by `w(S0) + ∑_{j ∉ S0} w(S0 ∪ {j})`
  have hinj : ∀ j1 ∈ S0ᶜ, ∀ j2 ∈ S0ᶜ, S0 ∪ {j1} = S0 ∪ {j2} → j1 = j2 := by
    intro j1 hj1 j2 _ heq
    have h1 : j1 ∈ S0 ∪ {j2} := by rw [← heq]; simp
    rcases Finset.mem_union.mp h1 with hS | h2
    · exact absurd hS (Finset.mem_compl.mp hj1)
    · exact Finset.mem_singleton.mp h2
  have hnotmem : S0 ∉ S0ᶜ.image (fun j ↦ S0 ∪ {j}) := by
    intro h
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
    have : j ∈ S0 := by rw [← heq]; simp
    exact Finset.mem_compl.mp hj this
  have hsub : insert S0 (S0ᶜ.image (fun j ↦ S0 ∪ {j})) ⊆ 𝒞 := by
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hT'
    · exact hS0
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hT'
      exact hadd j hj
  have hsum_ge : regWeight s Y X πn S0 + ∑ j ∈ S0ᶜ, regWeight s Y X πn (S0 ∪ {j}) ≤
      ∑ T ∈ 𝒞, regWeight s Y X πn T := by
    calc regWeight s Y X πn S0 + ∑ j ∈ S0ᶜ, regWeight s Y X πn (S0 ∪ {j})
        = regWeight s Y X πn S0 +
            ∑ T ∈ S0ᶜ.image (fun j ↦ S0 ∪ {j}), regWeight s Y X πn T := by
          rw [Finset.sum_image (fun a ha b hb h ↦ hinj a ha b hb h)]
      _ = ∑ T ∈ insert S0 (S0ᶜ.image (fun j ↦ S0 ∪ {j})), regWeight s Y X πn T := by
          rw [Finset.sum_insert hnotmem]
      _ ≤ ∑ T ∈ 𝒞, regWeight s Y X πn T :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun T _ _ ↦
            (regWeight_pos s Y X hπ0 hπ1 T).le
  have hratio : 1 + ∑ j ∈ S0ᶜ,
      regPosterior s Y X πn Finset.univ (S0 ∪ {j}) / regPosterior s Y X πn Finset.univ S0 =
      (regWeight s Y X πn S0 + ∑ j ∈ S0ᶜ, regWeight s Y X πn (S0 ∪ {j})) /
        regWeight s Y X πn S0 := by
    have h1 : ∀ j ∈ S0ᶜ,
        regPosterior s Y X πn Finset.univ (S0 ∪ {j}) / regPosterior s Y X πn Finset.univ S0 =
          regWeight s Y X πn (S0 ∪ {j}) / regWeight s Y X πn S0 := fun j _ ↦
      regPosterior_div s Y X hπ0 hπ1 (Finset.mem_univ _) (Finset.mem_univ _)
    rw [Finset.sum_congr rfl h1, ← Finset.sum_div, add_div, div_self hpos.ne']
  rw [hratio, inv_div]
  exact div_le_div_of_nonneg_left hpos.le
    (add_pos_of_pos_of_nonneg hpos (Finset.sum_nonneg fun j _ ↦ (regWeight_pos s Y X hπ0 hπ1 _).le))
    hsum_ge

/-- Identity `regMu = √(8 / τ_x²) exp(-(W - log P - ½ log log P))` for `P ≥ 3`. -/
lemma regMu_eq_exp_neg_shift (s : Scales) {n p s0 : ℕ} (hs0 : s0 ≤ p)
    (hP3 : 3 ≤ p - s0) (πn : ℝ) :
    regMu s n p s0 πn =
      Real.sqrt (8 / s.τx ^ 2) *
        Real.exp (-(regW s n πn - Real.log ((p : ℝ) - s0) -
          Real.log (Real.log ((p : ℝ) - s0)) / 2)) := by
  have hP_cast : ((p - s0 : ℕ) : ℝ) = (p : ℝ) - s0 := Nat.cast_sub hs0
  have hP0 : (0 : ℝ) < (p : ℝ) - s0 := by rw [← hP_cast]; positivity
  have hlog : 0 < Real.log ((p : ℝ) - s0) := by
    rw [← hP_cast]; exact lt_trans zero_lt_one (one_lt_log_of_three_le hP3)
  unfold regMu
  rw [show -(regW s n πn - Real.log ((p : ℝ) - s0) - Real.log (Real.log ((p : ℝ) - s0)) / 2) =
      Real.log ((p : ℝ) - s0) + Real.log (Real.sqrt (Real.log ((p : ℝ) - s0))) +
        -(regW s n πn) by rw [Real.log_sqrt hlog.le]; ring,
    Real.exp_add, Real.exp_add, Real.exp_log hP0, Real.exp_log (Real.sqrt_pos.mpr hlog)]
  ring

/-- Proposition `appR:prop:bench`(a), consequence: if
`W - log(p - |S₀|) - ½ log log(p - |S₀|) → -∞`, then `Π(S₀ ∣ Y, X₀) → 0` uniformly in probability,
and also `Π(S₀ ∣ Y, X₀, 𝒞) → 0` uniformly when `s̄ ≥ |S₀| + 1` eventually.

Status: proved. -/
theorem prop_bench_a_conseq_uniform (s : Scales) (B : ℝ) {CR : ℝ} (hCR : 1 ≤ CR)
    {p s0 : ℕ → ℕ} (hR2 : R2Seq p s0) {πn : ℕ → ℝ}
    (hπ : ∀ᶠ n in atTop, 0 < πn n ∧ πn n < 1)
    (hdiv : Tendsto (fun n ↦ regW s n (πn n) - Real.log ((p n : ℝ) - s0 n) -
      Real.log (Real.log ((p n : ℝ) - s0 n)) / 2) atTop atBot)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (∀ᶠ n in atTop, ∀ θ : Truth n (p n),
      θ.supp.card = s0 n → R1At B CR θ →
      noiseLaw n (p n) {ω |
        ε < |regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ θ.supp|} ≤
        ENNReal.ofReal δ) ∧
    (∀ sbar : ℕ → ℕ, (∀ᶠ n in atTop, s0 n + 1 ≤ sbar n) →
      ∀ᶠ n in atTop, ∀ θ : Truth n (p n),
        θ.supp.card = s0 n → R1At B CR θ →
        noiseLaw n (p n) {ω |
          ε < |regPosterior s (regY s θ ω) (regX s θ ω) (πn n)
            (capClass (p n) (sbar n)) θ.supp|} ≤ ENNReal.ofReal δ) := by
  -- `μ → ∞`
  have hmu_top : Tendsto (fun n ↦ regMu s n (p n) (s0 n) (πn n)) atTop atTop := by
    have h1 : Tendsto (fun n ↦ Real.sqrt (8 / s.τx ^ 2) *
        Real.exp (-(regW s n (πn n) - Real.log ((p n : ℝ) - s0 n) -
          Real.log (Real.log ((p n : ℝ) - s0 n)) / 2))) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp hdiv)).const_mul_atTop
        (Real.sqrt_pos.mpr (by have := s.τx_pos; positivity))
    refine h1.congr' ?_
    filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, hs0p, hP3, _, _⟩
    exact (regMu_eq_exp_neg_shift s hs0p hP3 (πn n)).symm
  have ha := prop_bench_a_uniform s B hCR hR2 hπ (by norm_num : (0 : ℝ) < 1 / 2) hδ
  have hmu_big : ∀ᶠ n in atTop, 2 / ε ≤ regMu s n (p n) (s0 n) (πn n) :=
    hmu_top.eventually (eventually_ge_atTop (2 / ε))
  have hgen : ∀ (𝒞 : ∀ n, Finset (Finset (Fin (p n)))),
      (∀ᶠ n in atTop, ∀ θ : Truth n (p n), θ.supp.card = s0 n →
        θ.supp ∈ 𝒞 n ∧ ∀ j ∈ θ.suppᶜ, θ.supp ∪ {j} ∈ 𝒞 n) →
      ∀ᶠ n in atTop, ∀ θ : Truth n (p n), θ.supp.card = s0 n → R1At B CR θ →
        noiseLaw n (p n) {ω |
          ε < |regPosterior s (regY s θ ω) (regX s θ ω) (πn n) (𝒞 n) θ.supp|} ≤
          ENNReal.ofReal δ := by
    intro 𝒞 h𝒞
    filter_upwards [ha, hmu_big, hπ, h𝒞] with n han hmu ⟨hπ0, hπ1⟩ h𝒞n
    intro θ hθcard hR1
    obtain ⟨h0𝒞, hadd𝒞⟩ := h𝒞n θ hθcard
    have hsub : {ω : Noise n (p n) |
        ε < |regPosterior s (regY s θ ω) (regX s θ ω) (πn n) (𝒞 n) θ.supp|} ⊆
        {ω | 1 / 2 < |(regMu s n (p n) (s0 n) (πn n))⁻¹ *
          (∑ j ∈ θ.suppᶜ,
            regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ (θ.supp ∪ {j}) /
              regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ θ.supp) - 1|} := by
      intro ω hω
      by_contra hle
      simp only [mem_ofPred_eq, not_lt] at hle
      have hsum_ge : regMu s n (p n) (s0 n) (πn n) / 2 ≤
          ∑ j ∈ θ.suppᶜ,
            regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ (θ.supp ∪ {j}) /
              regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ θ.supp := by
        have hmu0 : 0 < regMu s n (p n) (s0 n) (πn n) := lt_of_lt_of_le (by positivity) hmu
        have h1 : 1 / 2 ≤ (regMu s n (p n) (s0 n) (πn n))⁻¹ *
            ∑ j ∈ θ.suppᶜ,
              regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ (θ.supp ∪ {j}) /
                regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ θ.supp := by
          linarith [(abs_le.mp hle).1]
        have h2 := mul_le_mul_of_nonneg_left h1 hmu0.le
        rw [← mul_assoc, mul_inv_cancel₀ hmu0.ne', one_mul] at h2
        linarith
      have hpost_le := regPosterior_le_inv_one_add_sum s (regY s θ ω) (regX s θ ω) hπ0 hπ1
        h0𝒞 hadd𝒞
      have hpost_nn := regPosterior_nonneg s (regY s θ ω) (regX s θ ω) hπ0 hπ1 (𝒞 n) θ.supp
      have hhalf : 1 / ε ≤ regMu s n (p n) (s0 n) (πn n) / 2 := by
        have : 1 / ε = (2 / ε) / 2 := by ring
        linarith
      have hpos_half : 0 < regMu s n (p n) (s0 n) (πn n) / 2 :=
        lt_of_lt_of_le (by positivity) hhalf
      have hbound : regPosterior s (regY s θ ω) (regX s θ ω) (πn n) (𝒞 n) θ.supp ≤ ε := by
        calc regPosterior s (regY s θ ω) (regX s θ ω) (πn n) (𝒞 n) θ.supp
            ≤ (1 + ∑ j ∈ θ.suppᶜ,
                regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ (θ.supp ∪ {j}) /
                  regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ θ.supp)⁻¹ := hpost_le
          _ ≤ (regMu s n (p n) (s0 n) (πn n) / 2)⁻¹ :=
              inv_anti₀ hpos_half (by linarith)
          _ ≤ (1 / ε)⁻¹ := inv_anti₀ (by positivity) hhalf
          _ = ε := by field_simp
      simp only [mem_ofPred_eq, abs_of_nonneg hpost_nn] at hω
      linarith
    exact (measure_mono hsub).trans (han θ hθcard hR1)
  refine ⟨hgen (fun _ ↦ Finset.univ) (Eventually.of_forall fun _ _ _ ↦
    ⟨Finset.mem_univ _, fun _ _ ↦ Finset.mem_univ _⟩), fun sbar hsbar ↦ ?_⟩
  refine hgen (fun n ↦ capClass (p n) (sbar n)) ?_
  filter_upwards [hsbar] with n hsn θ hθcard
  refine ⟨by simp [capClass, hθcard]; omega, fun j hj ↦ ?_⟩
  simp only [capClass, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard : (θ.supp ∪ {j}).card = θ.supp.card + 1 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr
      (Finset.mem_compl.mp hj)), Finset.card_singleton]
  omega

end Asymptotics

end BayesEIVR.Regression
