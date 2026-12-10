import BayesEIVR.Truth
import BayesEIVR.AppA.Fiber

/-!
# The population criterion

Paper: Appendix C, Lemma `appC:lem:criterion` (Population criterion), displays `appC:eq:residual`,
`appC:eq:population`, `appC:eq:gradient` and `appC:eq:hessian`; Appendix B, display `appB:eq:means`.

A coefficient `b` on a support `S` is embedded in `ℝ^p` by zeros (`extZero b`), and `β₀ ∈ ℝ^p`
vanishes off `S₀`. The paper works in `ℝ^U` with `U = S ∪ S₀`; since both vectors vanish off `U`,
quadratic forms in `G` and in its block `G_U` agree (`quad_restr`), and both forms are given.

Part (c) holds for every `U` (the paper assumes `U ⊇ S₀` only to embed `β₀` in `ℝ^U`); there
`β₀ᵀGβ₀ = β_{0,S₀}ᵀ G_{S₀} β_{0,S₀}` and `E₀[g_U] = α G_{U,S₀} β_{0,S₀} = α (Gβ₀)_U` (`popg_apply`).
As in `AppA/Stats.lean`, the gradient and the Hessian (`popGrad`, `popHess`) are the explicit
formulas `appC:eq:gradient` and `appC:eq:hessian`, proved to be the first and second derivatives
along every line. Statements involving `1/n` assume `0 < n`.
-/

open MeasureTheory Matrix

namespace BayesEIVR

/-! ### Vectors vanishing off a support -/

section Restrict

variable {p : ℕ}

/-- The restriction `x_U` of `x ∈ ℝ^p` to `U`. -/
def restr (U : Finset (Fin p)) (x : Fin p → ℝ) : U → ℝ := fun j ↦ x j

lemma sum_subtype_of_zero {U : Finset (Fin p)} (f : Fin p → ℝ) (hf : ∀ j ∉ U, f j = 0) :
    ∑ j : U, f j = ∑ j, f j := by
  rw [Finset.sum_coe_sort U f]
  exact Finset.sum_subset (Finset.subset_univ U) fun j _ hj ↦ hf j hj

lemma extZero_coe {U : Finset (Fin p)} (b : U → ℝ) (j : U) : extZero b (j : Fin p) = b j := by
  simp [extZero, j.2]

lemma extZero_of_not_mem {U : Finset (Fin p)} (b : U → ℝ) {j : Fin p} (hj : j ∉ U) :
    extZero b j = 0 := by
  simp [extZero, hj]

lemma restr_extZero {U : Finset (Fin p)} (b : U → ℝ) : restr U (extZero b) = b := by
  funext j; exact extZero_coe b j

lemma extZero_restr {U : Finset (Fin p)} {x : Fin p → ℝ} (hx : ∀ j ∉ U, x j = 0) :
    extZero (restr U x) = x := by
  funext j
  by_cases hj : j ∈ U
  · simp [extZero, hj, restr]
  · rw [extZero_of_not_mem _ hj, hx j hj]

/-- `∑ⱼ fⱼ (b, 0)ⱼ = ∑_{j ∈ U} fⱼ bⱼ`. -/
lemma sum_mul_extZero {U : Finset (Fin p)} (f : Fin p → ℝ) (b : U → ℝ) :
    ∑ j, f j * extZero b j = ∑ j : U, f j * b j := by
  rw [← sum_subtype_of_zero (U := U) (fun j ↦ f j * extZero b j)
    (fun j hj ↦ by simp [extZero_of_not_mem b hj])]
  simp only [extZero_coe]

lemma extZero_dotProduct {U : Finset (Fin p)} (b : U → ℝ) (z : Fin p → ℝ) :
    extZero b ⬝ᵥ z = b ⬝ᵥ restr U z := by
  simp only [dotProduct, restr]
  rw [show (∑ i, extZero b i * z i) = ∑ i, z i * extZero b i from
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, sum_mul_extZero]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

lemma sqNorm_extZero {U : Finset (Fin p)} (b : U → ℝ) : sqNorm (extZero b) = sqNorm b := by
  rw [sqNorm_eq_dot, extZero_dotProduct, restr_extZero, sqNorm_eq_dot]

lemma dotProduct_restr {U : Finset (Fin p)} {x : Fin p → ℝ} (hx : ∀ j ∉ U, x j = 0)
    (y : Fin p → ℝ) : restr U x ⬝ᵥ restr U y = x ⬝ᵥ y := by
  rw [← extZero_dotProduct, extZero_restr hx]

lemma sqNorm_restr {U : Finset (Fin p)} {x : Fin p → ℝ} (hx : ∀ j ∉ U, x j = 0) :
    sqNorm (restr U x) = sqNorm x := by
  rw [sqNorm_eq_dot, dotProduct_restr hx, sqNorm_eq_dot]

/-- `(M_{U,V} y)ᵢ = (M (y, 0))ᵢ`. -/
lemma submatrix_mulVec {U V : Finset (Fin p)} (M : Matrix (Fin p) (Fin p) ℝ) (y : V → ℝ) (i : U) :
    (M.submatrix Subtype.val Subtype.val *ᵥ y) i = (M *ᵥ extZero y) i := by
  simp only [mulVec, dotProduct, submatrix_apply]
  rw [sum_mul_extZero]

/-- For `x` vanishing off `U`: `x_Uᵀ M_U x_U = xᵀ M x`. -/
lemma quad_restr {U : Finset (Fin p)} (M : Matrix (Fin p) (Fin p) ℝ) {x : Fin p → ℝ}
    (hx : ∀ j ∉ U, x j = 0) :
    restr U x ⬝ᵥ (M.submatrix Subtype.val Subtype.val *ᵥ restr U x) = x ⬝ᵥ (M *ᵥ x) := by
  have : (M.submatrix Subtype.val Subtype.val *ᵥ restr U x) = restr U (M *ᵥ x) := by
    funext i; rw [submatrix_mulVec, extZero_restr hx]; rfl
  rw [this, dotProduct_restr hx]

lemma dot_sub_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (c : ℝ)
    (x : ι → ℝ) : x ⬝ᵥ ((M - c • (1 : Matrix ι ι ℝ)) *ᵥ x) = x ⬝ᵥ (M *ᵥ x) - c * sqNorm x := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sqNorm_eq_dot]

end Restrict

/-! ### The mismatch quadratic -/

namespace Truth

variable {n p : ℕ}

/-- The mismatch quadratic `Q(x) = (β₀ - αx)ᵀ (G - τ_x² I)(β₀ - αx)` on `ℝ^p`. -/
noncomputable def Q (s : Scales) (θ : Truth n p) (x : Fin p → ℝ) : ℝ :=
  (θ.β0 - s.α • x) ⬝ᵥ ((θ.G s - s.τx ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ (θ.β0 - s.α • x))

/-- The mismatch quadratic `Q_U(b) = (β₀ - αb)ᵀ (G_U - τ_x² I)(β₀ - αb)` of `U`, for `b ∈ ℝ^U`. -/
noncomputable def QU (s : Scales) (θ : Truth n p) (U : Finset (Fin p)) (b : U → ℝ) : ℝ :=
  (restr U θ.β0 - s.α • b) ⬝ᵥ
    ((θ.Gblk s U U - s.τx ^ 2 • (1 : Matrix U U ℝ)) *ᵥ (restr U θ.β0 - s.α • b))

/-- `Q_U(b_U) = Q(b)` for `b` vanishing off `U ⊇ S₀`. Status: proved. -/
theorem QU_restr (s : Scales) (θ : Truth n p) {U : Finset (Fin p)} (hU : θ.supp ⊆ U)
    {x : Fin p → ℝ} (hx : ∀ j ∉ U, x j = 0) : θ.QU s U (restr U x) = θ.Q s x := by
  have hy : ∀ j ∉ U, (θ.β0 - s.α • x) j = 0 := by
    intro j hj
    simp [hx j hj, θ.β0_eq_zero_of_not_mem (fun h ↦ hj (hU h))]
  have hr : restr U θ.β0 - s.α • restr U x = restr U (θ.β0 - s.α • x) := by
    funext j; simp [restr]
  rw [QU, Q, hr, dot_sub_smul_one, dot_sub_smul_one, Gblk, quad_restr _ hy, sqNorm_restr hy]

end Truth

/-! ### Part (a): the expected residual -/

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- The noise weights of the `i`-th residual `Yᵢ - α (Z c)ᵢ`: `σ` on `εᵢ` and `-α τ_z σ cⱼ` on
`E_{ij}`. -/
noncomputable def residW (i : Fin n) (c : Fin p → ℝ) : NIdx n p → ℝ
  | .inl i' => if i' = i then s.σ else 0
  | .inr q => if q.1 = i then -(s.α * s.τz * s.σ) * c q.2 else 0

/-- `Y - α Z_S b = X₀(β₀ - α b) + σ ε - α τ_z σ E b`, coordinatewise, with `b` embedded by zeros. -/
lemma resid_data (S : Finset (Fin p)) (b : S → ℝ) (ω : Noise n p) (i : Fin n) :
    s.resid (s.data θ ω) S b i =
      aff ((θ.X0 *ᵥ (θ.β0 - s.α • extZero b)) i) (s.residW i (extZero b)) ω := by
  have hsum : ∑ j : S, (s.data θ ω).Z i j * b j =
      ∑ j, (θ.X0 i j + s.τz * s.σ * ω.2 i j) * extZero b j := by
    rw [sum_mul_extZero]; rfl
  show (s.data θ ω).Y i - s.α * ∑ j : S, (s.data θ ω).Z i j * b j = _
  rw [hsum]
  simp only [aff, Fintype.sum_sum_type, Fintype.sum_prod_type, residW, noiseCoord,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, data, mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hB : ∑ x, θ.X0 i x * (s.α * extZero b x) = s.α * ∑ x, θ.X0 i x * extZero b x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hD : ∑ x, -(s.α * s.τz * s.σ) * extZero b x * ω.2 i x =
      -(s.α * ∑ x, s.τz * s.σ * ω.2 i x * extZero b x) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hB, hD]
  ring

lemma sum_residW_sq (i : Fin n) (c : Fin p → ℝ) :
    ∑ k, s.residW i c k * s.residW i c k = s.σ ^ 2 + (s.α * s.τz * s.σ) ^ 2 * sqNorm c := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, residW, mul_ite, ite_mul, mul_zero,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, sqNorm, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ ↦ by ring

lemma r_data (S : Finset (Fin p)) (b : S → ℝ) (ω : Noise n p) :
    s.r (s.data θ ω) S b =
      (∑ i, aff ((θ.X0 *ᵥ (θ.β0 - s.α • extZero b)) i) (s.residW i (extZero b)) ω *
        aff ((θ.X0 *ᵥ (θ.β0 - s.α • extZero b)) i) (s.residW i (extZero b)) ω) /
        (n * s.σ ^ 2) := by
  simp only [r, sqNorm, resid_data, sq]

lemma integrable_r (S : Finset (Fin p)) (b : S → ℝ) :
    Integrable (fun ω ↦ s.r (s.data θ ω) S b) (noiseLaw n p) := by
  simp_rw [r_data]
  exact (integrable_finsetSum _ fun i _ ↦ integrable_aff_mul _ _ _ _).div_const _

/-- `appC:lem:criterion`(a), first form of `appC:eq:residual`:
`E₀[r_S](b) = 1 + (β₀ - αb)ᵀ G (β₀ - αb) + αω‖b‖²`, with `b` embedded in `ℝ^p` by zeros.

Status: proved. -/
theorem E0_r (hn : 0 < n) (S : Finset (Fin p)) (b : S → ℝ) :
    s.E0 θ (fun D ↦ s.r D S b) =
      1 + (θ.β0 - s.α • extZero b) ⬝ᵥ (θ.G s *ᵥ (θ.β0 - s.α • extZero b))
        + s.α * s.ω * sqNorm b := by
  have hσ := s.σ_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hid := s.identities.2.1
  unfold E0
  simp_rw [r_data]
  rw [integral_div, integral_finsetSum _ fun i _ ↦ integrable_aff_mul _ _ _ _]
  simp_rw [integral_aff_mul, sum_residW_sq, sqNorm_extZero]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Truth.dot_G_eq, nsmul_eq_mul]
  simp only [sqNorm, sq]
  field_simp
  rw [show s.α ^ 2 * s.τz ^ 2 = s.α * s.ω from hid] at *
  ring_nf

/-- `appC:lem:criterion`(a), second form of `appC:eq:residual`:
`E₀[r_S](b) = v(β₀) + α τ_x² ‖b - β₀‖² + Q(b)`, with `b` embedded in `ℝ^p` by zeros.

Status: proved. -/
theorem E0_r_eq (hn : 0 < n) (S : Finset (Fin p)) (b : S → ℝ) :
    s.E0 θ (fun D ↦ s.r D S b) =
      s.v θ.β0 + s.α * s.τx ^ 2 * sqNorm (extZero b - θ.β0) + θ.Q s (extZero b) := by
  have hω := s.identities.2.2
  rw [E0_r s θ hn, Truth.Q, dot_sub_smul_one, v, sqNorm_sub, sqNorm_sub, sqNorm_smul,
    ← sqNorm_extZero b, dotProduct_smul, smul_eq_mul, dotProduct_comm (extZero b) θ.β0, hω]
  ring

/-- `appC:lem:criterion`(a): `E₀[r_S](b) ≥ 1`.

Status: proved. -/
theorem one_le_E0_r (hn : 0 < n) (S : Finset (Fin p)) (b : S → ℝ) :
    1 ≤ s.E0 θ (fun D ↦ s.r D S b) := by
  rw [E0_r s θ hn]
  have := θ.dot_G_nonneg s (θ.β0 - s.α • extZero b)
  have := mul_nonneg (mul_nonneg s.α_pos.le s.ω_pos.le) (sqNorm_nonneg b)
  linarith

/-- `appC:lem:criterion`(a) in the paper's coordinates: with `U = S ∪ S₀`, `b_U = (b, 0) ∈ ℝ^U` and
`β₀ ∈ ℝ^U`, `E₀[r_S](b) = 1 + (β₀ - αb)ᵀ G_U (β₀ - αb) + αω‖b‖² = v(β₀) + ατ_x²‖b - β₀‖² + Q_U(b)`.

Status: proved. -/
theorem E0_r_U_form (hn : 0 < n) (S : Finset (Fin p)) (b : S → ℝ) :
    s.E0 θ (fun D ↦ s.r D S b) =
        1 + (restr (S ∪ θ.supp) θ.β0 - s.α • restr (S ∪ θ.supp) (extZero b)) ⬝ᵥ
          (θ.Gblk s (S ∪ θ.supp) (S ∪ θ.supp) *ᵥ
            (restr (S ∪ θ.supp) θ.β0 - s.α • restr (S ∪ θ.supp) (extZero b)))
          + s.α * s.ω * sqNorm (restr (S ∪ θ.supp) (extZero b)) ∧
      s.E0 θ (fun D ↦ s.r D S b) =
        s.v (restr (S ∪ θ.supp) θ.β0)
          + s.α * s.τx ^ 2 * sqNorm (restr (S ∪ θ.supp) (extZero b) - restr (S ∪ θ.supp) θ.β0)
          + θ.QU s (S ∪ θ.supp) (restr (S ∪ θ.supp) (extZero b)) := by
  set U := S ∪ θ.supp
  have hb : ∀ j ∉ U, extZero b j = 0 := fun j hj ↦
    extZero_of_not_mem b fun h ↦ hj (Finset.mem_union_left _ h)
  have hβ : ∀ j ∉ U, θ.β0 j = 0 := fun j hj ↦
    θ.β0_eq_zero_of_not_mem fun h ↦ hj (Finset.mem_union_right _ h)
  have hx : ∀ j ∉ U, (θ.β0 - s.α • extZero b) j = 0 := fun j hj ↦ by simp [hb j hj, hβ j hj]
  have hy : ∀ j ∉ U, (extZero b - θ.β0) j = 0 := fun j hj ↦ by simp [hb j hj, hβ j hj]
  have h1 : restr U θ.β0 - s.α • restr U (extZero b) = restr U (θ.β0 - s.α • extZero b) := by
    funext j; simp [restr]
  have h2 : restr U (extZero b) - restr U θ.β0 = restr U (extZero b - θ.β0) := by
    funext j; simp [restr]
  refine ⟨?_, ?_⟩
  · rw [E0_r s θ hn, h1, Truth.Gblk, quad_restr _ hx, sqNorm_restr hb, sqNorm_extZero]
  · rw [E0_r_eq s θ hn, h2, sqNorm_restr hy, Truth.QU_restr s θ Finset.subset_union_right hb]
    simp only [v, sqNorm_restr hβ]

/-! ### Part (b): the population criterion -/

/-- `appC:lem:criterion`(b), display `appC:eq:population`:
`E₀[J_S](b) = ½ log v(b) + E₀[r_S](b)/(2v(b)) + ‖b‖²/(2nσ²τ_β²)`.

Status: proved. -/
theorem E0_J (S : Finset (Fin p)) (b : S → ℝ) :
    s.E0 θ (fun D ↦ s.J D S b) =
      Real.log (s.v b) / 2 + s.E0 θ (fun D ↦ s.r D S b) / (2 * s.v b)
        + sqNorm b / (2 * n * s.σ ^ 2 * s.τβ ^ 2) := by
  unfold E0
  simp_rw [J_eq]
  rw [integral_add, integral_add, integral_const, integral_const, integral_div]
  · simp
  · exact integrable_const _
  · exact (s.integrable_r θ S b).div_const _
  · exact (integrable_const _).add ((s.integrable_r θ S b).div_const _)
  · exact integrable_const _

/-- `appC:lem:criterion`(b): `E₀[J_S](b', 0) = E₀[J_{S'}](b')` for `S' ⊆ S`.

Status: proved. -/
theorem E0_J_pad {S' S : Finset (Fin p)} (h : S' ⊆ S) (b' : S' → ℝ) :
    s.E0 θ (fun D ↦ s.J D S (pad S b')) = s.E0 θ (fun D ↦ s.J D S' b') := by
  simp only [s.J_pad _ h]

/-- `appC:lem:criterion`(b): `E₀[J_S](b) = E₀[J_U](b)` for `U = S ∪ S₀` and the embedded `b`.

Status: proved. -/
theorem E0_J_union (S : Finset (Fin p)) (b : S → ℝ) :
    s.E0 θ (fun D ↦ s.J D (S ∪ θ.supp) (pad (S ∪ θ.supp) b)) = s.E0 θ (fun D ↦ s.J D S b) :=
  s.E0_J_pad θ Finset.subset_union_left b

/-- `appC:lem:criterion`(b): `E₀[J_{S₀ ∪ A}](ϑ, 0_A) = E₀[J_{S₀}](ϑ)`.

Status: proved. -/
theorem E0_J_supp_union (A : Finset (Fin p)) (ϑ : θ.supp → ℝ) :
    s.E0 θ (fun D ↦ s.J D (θ.supp ∪ A) (pad (θ.supp ∪ A) ϑ)) = s.E0 θ (fun D ↦ s.J D θ.supp ϑ) :=
  s.E0_J_pad θ Finset.subset_union_left ϑ

/-! ### Part (c): the means of the statistics, and derivatives -/

/-- `E₀[g_U] = α G_{U,S₀} β_{0,S₀}` (`appB:eq:means`). -/
noncomputable def popg (U : Finset (Fin p)) : U → ℝ :=
  s.α • (θ.Gblk s U θ.supp *ᵥ restr θ.supp θ.β0)

/-- `E₀[H_U] = α² (G_U + τ_z² I)` (`appB:eq:means`). -/
noncomputable def popH (U : Finset (Fin p)) : Matrix U U ℝ :=
  s.α ^ 2 • (θ.Gblk s U U + s.τz ^ 2 • (1 : Matrix U U ℝ))

/-- The expected residual `1 + β₀ᵀGβ₀ - 2 E₀[g_U]ᵀ b + bᵀ E₀[H_U] b` of `appC:lem:criterion`(c). -/
noncomputable def popr (U : Finset (Fin p)) (b : U → ℝ) : ℝ :=
  1 + θ.β0 ⬝ᵥ (θ.G s *ᵥ θ.β0) - 2 * (s.popg θ U ⬝ᵥ b) + b ⬝ᵥ (s.popH θ U *ᵥ b)

lemma G_mulVec_apply (x : Fin p → ℝ) (j : Fin p) :
    (θ.G s *ᵥ x) j = 1 / (n * s.σ ^ 2) * ∑ i, θ.X0 i j * (θ.X0 *ᵥ x) i := by
  rw [Truth.G, smul_mulVec, ← mulVec_mulVec, Pi.smul_apply, smul_eq_mul]
  simp [mulVec, dotProduct, transpose_apply]

lemma G_apply (j k : Fin p) :
    θ.G s j k = 1 / (n * s.σ ^ 2) * ∑ i, θ.X0 i j * θ.X0 i k := by
  simp only [Truth.G, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply]

lemma popg_apply (U : Finset (Fin p)) (j : U) : s.popg θ U j = s.α * (θ.G s *ᵥ θ.β0) j := by
  rw [popg, Pi.smul_apply, smul_eq_mul, Truth.Gblk, submatrix_mulVec,
    extZero_restr fun _ hj ↦ θ.β0_eq_zero_of_not_mem hj]

/-- `appC:lem:criterion`(c), `appB:eq:means`: `E₀[‖Y‖²/(nσ²)] = 1 + β₀ᵀGβ₀`.

Status: proved. -/
theorem E0_sqNorm_Y (hn : 0 < n) :
    s.E0 θ (fun D ↦ sqNorm D.Y / (n * s.σ ^ 2)) = 1 + θ.β0 ⬝ᵥ (θ.G s *ᵥ θ.β0) := by
  have h := s.E0_r θ hn ∅ 0
  have hr : ∀ D : Data n p, s.r D ∅ 0 = sqNorm D.Y / (n * s.σ ^ 2) := by
    intro D
    have : s.resid D ∅ 0 = D.Y := by funext i; simp [resid]
    rw [r, this]
  have hz : extZero (0 : (∅ : Finset (Fin p)) → ℝ) = 0 := by funext j; simp [extZero]
  simp only [hr, hz, smul_zero, sub_zero] at h
  rw [h]
  simp [sqNorm]

/-- `appC:lem:criterion`(c), `appB:eq:means`: `E₀[g_U] = α G_{U,S₀} β_{0,S₀}` entrywise.

Status: proved. -/
theorem E0_g (U : Finset (Fin p)) (j : U) :
    s.E0 θ (fun D ↦ s.g D U j) = s.popg θ U j := by
  have h : s.E0 θ (fun D ↦ s.g D U j) =
      s.α / (n * s.σ ^ 2) * ∑ i, s.E0 θ (fun D ↦ D.Z i j * D.Y i) := by
    unfold E0
    simp only [g, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, transpose_apply, Data.ZS]
    rw [integral_const_mul, integral_finsetSum]
    intro i _
    simp_rw [Y_eq_aff, Z_eq_aff]
    exact integrable_aff_mul _ _ _ _
  have hZY : ∀ i, s.E0 θ (fun D ↦ D.Z i j * D.Y i) = θ.X0 i j * (θ.X0 *ᵥ θ.β0) i := by
    intro i
    rw [show (fun D : Data n p ↦ D.Z i j * D.Y i) = fun D ↦ D.Y i * D.Z i j from
      funext fun _ ↦ mul_comm _ _, E0_Y_mul_Z]
    ring
  rw [h, popg_apply, G_mulVec_apply]
  simp_rw [hZY]
  ring

/-- `appC:lem:criterion`(c), `appB:eq:means`: `E₀[H_U] = α² (G_U + τ_z² I)` entrywise.

Status: proved. -/
theorem E0_H (hn : 0 < n) (U : Finset (Fin p)) (j k : U) :
    s.E0 θ (fun D ↦ s.H D U j k) = s.popH θ U j k := by
  have hσ := s.σ_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : s.E0 θ (fun D ↦ s.H D U j k) =
      s.α ^ 2 / (n * s.σ ^ 2) * ∑ i, s.E0 θ (fun D ↦ D.Z i j * D.Z i k) := by
    unfold E0
    simp only [H, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply, Data.ZS]
    rw [integral_const_mul, integral_finsetSum]
    intro i _
    simp_rw [Z_eq_aff]
    exact integrable_aff_mul _ _ _ _
  rw [h]
  simp_rw [E0_Z_mul_Z]
  simp only [popH, Matrix.smul_apply, Matrix.add_apply, Truth.Gblk, submatrix_apply, G_apply,
    Matrix.one_apply, smul_eq_mul, true_and, Finset.sum_add_distrib]
  by_cases hjk : j = k
  · simp only [hjk, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  · have hjk' : (j : Fin p) ≠ k := fun h ↦ hjk (Subtype.ext h)
    simp only [hjk', hjk, ite_false, Finset.sum_const_zero]
    field_simp
    ring

/-- `appC:lem:criterion`(c): `E₀[r_U](b) = 1 + β₀ᵀGβ₀ - 2 E₀[g_U]ᵀ b + bᵀ E₀[H_U] b`.

Status: proved. -/
theorem E0_r_U (hn : 0 < n) (U : Finset (Fin p)) (b : U → ℝ) :
    s.E0 θ (fun D ↦ s.r D U b) = s.popr θ U b := by
  have hid := s.identities.2.1
  have hsym := θ.G_transpose s
  have hsymm : ∀ x y : Fin p → ℝ, x ⬝ᵥ (θ.G s *ᵥ y) = y ⬝ᵥ (θ.G s *ᵥ x) := by
    intro x y; rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  have hg : s.popg θ U = s.α • restr U (θ.G s *ᵥ θ.β0) := by
    funext j; simp [popg_apply, restr]
  have hGc : restr U (θ.G s *ᵥ extZero b) = θ.Gblk s U U *ᵥ b := by
    funext j; rw [Truth.Gblk, submatrix_mulVec]; rfl
  have hH : s.popH θ U *ᵥ b = s.α ^ 2 • (θ.Gblk s U U *ᵥ b + s.τz ^ 2 • b) := by
    simp [popH, smul_mulVec, add_mulVec, one_mulVec]
  rw [E0_r s θ hn, popr, hg, hH]
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, dotProduct_add]
  rw [hsymm θ.β0 (extZero b), extZero_dotProduct, extZero_dotProduct, hGc, sqNorm_eq_dot,
    dotProduct_comm (restr U _) b]
  linear_combination (-(b ⬝ᵥ b)) * hid

/-- `E₀[J_U](b) = ½ log v(b) + E₀[r_U](b)/(2v(b)) + ‖b‖²/(2nσ²τ_β²)` with `E₀[r_U]` written out by
`appB:eq:means` (`appC:lem:criterion`(b) and (c)). -/
lemma E0_J_U (hn : 0 < n) (U : Finset (Fin p)) (b : U → ℝ) :
    s.E0 θ (fun D ↦ s.J D U b) =
      Real.log (s.v b) / 2 + s.popr θ U b / (2 * s.v b)
        + sqNorm b / (2 * n * s.σ ^ 2 * s.τβ ^ 2) := by
  rw [E0_J, E0_r_U s θ hn]

lemma popH_transpose (U : Finset (Fin p)) : (s.popH θ U)ᵀ = s.popH θ U := by
  simp only [popH, transpose_smul, transpose_add, transpose_one, Truth.Gblk, transpose_submatrix,
    θ.G_transpose s]

lemma dot_popH_comm (U : Finset (Fin p)) (b h : U → ℝ) :
    b ⬝ᵥ (s.popH θ U *ᵥ h) = h ⬝ᵥ (s.popH θ U *ᵥ b) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, popH_transpose, dotProduct_comm]

lemma popr_line (U : Finset (Fin p)) (b h : U → ℝ) (u : ℝ) :
    s.popr θ U (b + u • h) = s.popr θ U b + 2 * u * ((s.popH θ U *ᵥ b - s.popg θ U) ⬝ᵥ h)
      + u ^ 2 * (h ⬝ᵥ (s.popH θ U *ᵥ h)) := by
  simp only [popr, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, sub_dotProduct]
  rw [dot_popH_comm s θ U b h, dotProduct_comm h (s.popH θ U *ᵥ b),
    dotProduct_comm (s.popg θ U) h]
  ring

/-- The gradient `∇E₀[J_U](b)` of `appC:eq:gradient`:
`(ωb + E₀[H_U] b - E₀[g_U])/v(b) - ω E₀[r_U](b) b / v(b)² + b/(nσ²τ_β²)`. -/
noncomputable def popGrad (U : Finset (Fin p)) (b : U → ℝ) : U → ℝ :=
  (s.v b)⁻¹ • (s.ω • b + s.popH θ U *ᵥ b - s.popg θ U)
    - (s.ω * s.popr θ U b / s.v b ^ 2) • b + (1 / (n * s.σ ^ 2 * s.τβ ^ 2)) • b

/-- The Hessian `∇²E₀[J_U](b)` of `appC:eq:hessian`, with `w = E₀[H_U] b - E₀[g_U]` and `v = v(b)`:
`(ωI + E₀[H_U])/v - 2ω² b bᵀ/v² - 2ω (w bᵀ + b wᵀ)/v² - ω E₀[r_U](b) I/v² + 4ω² E₀[r_U](b) b bᵀ/v³
+ I/(nσ²τ_β²)`. -/
noncomputable def popHess (U : Finset (Fin p)) (b : U → ℝ) : Matrix U U ℝ :=
  (s.v b)⁻¹ • (s.ω • (1 : Matrix U U ℝ) + s.popH θ U)
    - (2 * s.ω ^ 2 / s.v b ^ 2) • vecMulVec b b
    - (2 * s.ω / s.v b ^ 2) • (vecMulVec (s.popH θ U *ᵥ b - s.popg θ U) b
        + vecMulVec b (s.popH θ U *ᵥ b - s.popg θ U))
    - (s.ω * s.popr θ U b / s.v b ^ 2) • (1 : Matrix U U ℝ)
    + (4 * s.ω ^ 2 * s.popr θ U b / s.v b ^ 3) • vecMulVec b b
    + (1 / (n * s.σ ^ 2 * s.τβ ^ 2)) • (1 : Matrix U U ℝ)

lemma popGrad_dot (U : Finset (Fin p)) (b h : U → ℝ) :
    s.popGrad θ U b ⬝ᵥ h =
      (s.ω * (b ⬝ᵥ h) + (s.popH θ U *ᵥ b - s.popg θ U) ⬝ᵥ h) / s.v b
        - s.ω * s.popr θ U b * (b ⬝ᵥ h) / s.v b ^ 2 + (b ⬝ᵥ h) / (n * s.σ ^ 2 * s.τβ ^ 2) := by
  simp only [popGrad, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  field_simp
  ring

lemma popHess_quad (U : Finset (Fin p)) (b h : U → ℝ) :
    h ⬝ᵥ (s.popHess θ U b *ᵥ h) =
      (s.ω * sqNorm h + h ⬝ᵥ (s.popH θ U *ᵥ h)) / s.v b
        - 2 * s.ω ^ 2 * (b ⬝ᵥ h) ^ 2 / s.v b ^ 2
        - 4 * s.ω * (b ⬝ᵥ h) * ((s.popH θ U *ᵥ b - s.popg θ U) ⬝ᵥ h) / s.v b ^ 2
        - s.ω * s.popr θ U b * sqNorm h / s.v b ^ 2
        + 4 * s.ω ^ 2 * s.popr θ U b * (b ⬝ᵥ h) ^ 2 / s.v b ^ 3
        + sqNorm h / (n * s.σ ^ 2 * s.τβ ^ 2) := by
  simp only [popHess, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, dot_vecMulVec, sqNorm_eq_dot, sub_dotProduct]
  rw [dotProduct_comm h b, dotProduct_comm h (s.popH θ U *ᵥ b), dotProduct_comm h (s.popg θ U)]
  field_simp
  ring

/-- `appC:lem:criterion`(c), display `appC:eq:gradient`: along every line the derivative of the
population criterion `u ↦ E₀[J_U](b + u h)` at `u = 0` is `∇E₀[J_U](b)ᵀ h`.

Status: proved. -/
theorem hasDerivAt_E0_J_line_zero (hn : 0 < n) (U : Finset (Fin p)) (b h : U → ℝ) :
    HasDerivAt (fun u : ℝ ↦ s.E0 θ (fun D ↦ s.J D U (b + u • h))) (s.popGrad θ U b ⬝ᵥ h) 0 := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos b
  set w := (s.popH θ U *ᵥ b - s.popg θ U) ⬝ᵥ h
  set c := b ⬝ᵥ h
  set q := h ⬝ᵥ (s.popH θ U *ᵥ h)
  set m := sqNorm h
  set N := 2 * (n : ℝ) * s.σ ^ 2 * s.τβ ^ 2
  have hfun : (fun u : ℝ ↦ s.E0 θ (fun D ↦ s.J D U (b + u • h))) = fun u ↦
      Real.log (s.v b + 2 * s.ω * u * c + s.ω * u ^ 2 * m) / 2
      + (s.popr θ U b + 2 * u * w + u ^ 2 * q) / (2 * (s.v b + 2 * s.ω * u * c + s.ω * u ^ 2 * m))
      + (sqNorm b + 2 * u * c + u ^ 2 * m) / N := by
    funext u
    rw [E0_J_U s θ hn, v_line, popr_line, sqNorm_add_smul]
  rw [hfun]
  have hP : HasDerivAt (fun u : ℝ ↦ s.v b + 2 * s.ω * u * c + s.ω * u ^ 2 * m)
      (2 * s.ω * c) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * s.ω * c)).add
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (s.ω * m)))
    convert (this.const_add (s.v b)) using 1
    · funext u; simp; ring
    · simp
  have hR : HasDerivAt (fun u : ℝ ↦ s.popr θ U b + 2 * u * w + u ^ 2 * q) (2 * w) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * w)).add
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul q))
    convert (this.const_add (s.popr θ U b)) using 1
    · funext u; simp; ring
    · simp
  have hQ : HasDerivAt (fun u : ℝ ↦ sqNorm b + 2 * u * c + u ^ 2 * m) (2 * c) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * c)).add
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul m))
    convert (this.const_add (sqNorm b)) using 1
    · funext u; simp; ring
    · simp
  have hP0 : s.v b + 2 * s.ω * 0 * c + s.ω * 0 ^ 2 * m = s.v b := by ring
  have h1 := (hP.log (by rw [hP0]; exact hv.ne')).div_const 2
  have h2 := hR.div (hP.const_mul 2) (by rw [hP0]; positivity)
  have h3 := hQ.div_const N
  convert (h1.add h2).add h3 using 1
  rw [popGrad_dot]
  simp only [w, c, q, m, N, mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  field_simp
  ring

/-- `appC:lem:criterion`(c), display `appC:eq:gradient`: the derivative of `u ↦ E₀[J_U](b + u h)` at
every point.

Status: proved. -/
theorem hasDerivAt_E0_J_line (hn : 0 < n) (U : Finset (Fin p)) (b h : U → ℝ) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ s.E0 θ (fun D ↦ s.J D U (b + t • h)))
      (s.popGrad θ U (b + u • h) ⬝ᵥ h) u := by
  have h0 := s.hasDerivAt_E0_J_line_zero θ hn U (b + u • h) h
  have := HasDerivAt.comp_sub_const u u (by simpa using h0)
  convert this using 1
  funext t
  simp only [sub_smul, add_assoc, add_sub_cancel]

/-- The first derivative along a line, as a function of the line parameter. -/
lemma popGrad_line_dot (U : Finset (Fin p)) (b h : U → ℝ) (u : ℝ) :
    s.popGrad θ U (b + u • h) ⬝ᵥ h =
      (s.ω * (b ⬝ᵥ h + u * sqNorm h)
          + ((s.popH θ U *ᵥ b - s.popg θ U) ⬝ᵥ h + u * (h ⬝ᵥ (s.popH θ U *ᵥ h))))
        / (s.v b + 2 * s.ω * u * (b ⬝ᵥ h) + s.ω * u ^ 2 * sqNorm h)
      - s.ω * (s.popr θ U b + 2 * u * ((s.popH θ U *ᵥ b - s.popg θ U) ⬝ᵥ h)
          + u ^ 2 * (h ⬝ᵥ (s.popH θ U *ᵥ h))) * (b ⬝ᵥ h + u * sqNorm h)
        / (s.v b + 2 * s.ω * u * (b ⬝ᵥ h) + s.ω * u ^ 2 * sqNorm h) ^ 2
      + (b ⬝ᵥ h + u * sqNorm h) / (n * s.σ ^ 2 * s.τβ ^ 2) := by
  have hbh : (b + u • h) ⬝ᵥ h = b ⬝ᵥ h + u * sqNorm h := by
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, sqNorm_eq_dot]
  have hw : (s.popH θ U *ᵥ (b + u • h) - s.popg θ U) ⬝ᵥ h =
      (s.popH θ U *ᵥ b - s.popg θ U) ⬝ᵥ h + u * (h ⬝ᵥ (s.popH θ U *ᵥ h)) := by
    simp only [mulVec_add, mulVec_smul, sub_dotProduct, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    rw [dotProduct_comm (s.popH θ U *ᵥ h) h]
    ring
  rw [popGrad_dot, v_line, popr_line, hbh, hw]

/-- `appC:lem:criterion`(c), display `appC:eq:hessian`: along every line the second derivative of
the population criterion at `b` is `hᵀ ∇²E₀[J_U](b) h`, i.e. the derivative of
`u ↦ ∇E₀[J_U](b + u h)ᵀ h` at `u = 0`.

Status: proved. -/
theorem hasDerivAt_popGrad_line_zero (hn : 0 < n) (U : Finset (Fin p)) (b h : U → ℝ) :
    HasDerivAt (fun u : ℝ ↦ s.popGrad θ U (b + u • h) ⬝ᵥ h) (h ⬝ᵥ (s.popHess θ U b *ᵥ h)) 0 := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos b
  set w := (s.popH θ U *ᵥ b - s.popg θ U) ⬝ᵥ h
  set c := b ⬝ᵥ h
  set q := h ⬝ᵥ (s.popH θ U *ᵥ h)
  set m := sqNorm h
  set N := (n : ℝ) * s.σ ^ 2 * s.τβ ^ 2
  have hfun : (fun u : ℝ ↦ s.popGrad θ U (b + u • h) ⬝ᵥ h) = fun u ↦
      (s.ω * (c + u * m) + (w + u * q)) / (s.v b + 2 * s.ω * u * c + s.ω * u ^ 2 * m)
      - s.ω * (s.popr θ U b + 2 * u * w + u ^ 2 * q) * (c + u * m)
        / (s.v b + 2 * s.ω * u * c + s.ω * u ^ 2 * m) ^ 2
      + (c + u * m) / N := by
    funext u; exact s.popGrad_line_dot θ U b h u
  rw [hfun]
  have hP : HasDerivAt (fun u : ℝ ↦ s.v b + 2 * s.ω * u * c + s.ω * u ^ 2 * m)
      (2 * s.ω * c) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * s.ω * c)).add
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (s.ω * m)))
    convert (this.const_add (s.v b)) using 1
    · funext u; simp; ring
    · simp
  have hR : HasDerivAt (fun u : ℝ ↦ s.popr θ U b + 2 * u * w + u ^ 2 * q) (2 * w) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * w)).add
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul q))
    convert (this.const_add (s.popr θ U b)) using 1
    · funext u; simp; ring
    · simp
  have hL1 : HasDerivAt (fun u : ℝ ↦ s.ω * (c + u * m) + (w + u * q)) (s.ω * m + q) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const m).const_add c).const_mul s.ω |>.add
      (((hasDerivAt_id (0 : ℝ)).mul_const q).const_add w)
    convert this using 1
    · funext u; simp
    · simp
  have hL2 : HasDerivAt (fun u : ℝ ↦ c + u * m) m 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const m).const_add c
  have hP0 : s.v b + 2 * s.ω * 0 * c + s.ω * 0 ^ 2 * m = s.v b := by ring
  have hPne : s.v b + 2 * s.ω * 0 * c + s.ω * 0 ^ 2 * m ≠ 0 := by rw [hP0]; exact hv.ne'
  have hP2ne : (s.v b + 2 * s.ω * 0 * c + s.ω * 0 ^ 2 * m) ^ 2 ≠ 0 := pow_ne_zero 2 hPne
  have hA := hL1.div hP hPne
  have hB := ((hR.const_mul s.ω).mul hL2).div (hP.pow 2) hP2ne
  have hC := hL2.div_const N
  convert (hA.sub hB).add hC using 1
  rw [popHess_quad]
  simp only [w, c, q, m, N, Pi.pow_apply, Pi.mul_apply, mul_zero, zero_mul, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one]
  field_simp
  ring

end Scales

end BayesEIVR
