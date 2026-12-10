import BayesEIVR.AppA.Fiber
import BayesEIVR.AppA.Hessian
import BayesEIVR.OneDim

/-!
# Nested minima, the variance identity and the cross block

Paper: Appendix A, Lemma `appA:lem:nested` (Nested minima), display `appA:eq:rescorr`, display
`appA:eq:nestedrel`, and Lemma `appA:lem:shared` (Variance identity and cross block), display `appA:eq:varid`.

For `S' ⊆ S` and a global minimizer `b̂_{S'}` of `J_{S'}`, `x₀ = (b̂_{S'}, 0_D)` is the padded fit,
`∇₀ = ∇J_S(x₀)` and `H₀ = ∇²J_S(x₀)`.
-/

open Matrix Set

namespace BayesEIVR

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Completing the square: for a symmetric positive semidefinite invertible `M` and `a > 0`,
`gᵀd - (a/2) dᵀMd ≤ gᵀM⁻¹g / (2a)`. -/
lemma dot_sub_half_quad_le {M : Matrix ι ι ℝ} (hsym : Mᵀ = M) (hpsd : ∀ z, 0 ≤ z ⬝ᵥ (M *ᵥ z))
    (hdet : IsUnit M.det) {a : ℝ} (ha : 0 < a) (g d : ι → ℝ) :
    g ⬝ᵥ d - a / 2 * (d ⬝ᵥ (M *ᵥ d)) ≤ g ⬝ᵥ (M⁻¹ *ᵥ g) / (2 * a) := by
  set y := M⁻¹ *ᵥ g
  have hy : M *ᵥ y = g := by simp [y, mulVec_mulVec, mul_nonsing_inv _ hdet]
  have hsymq : ∀ u w : ι → ℝ, u ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ u) := by
    intro u w; rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  have h0 := hpsd (d - a⁻¹ • y)
  have e : (d - a⁻¹ • y) ⬝ᵥ (M *ᵥ (d - a⁻¹ • y)) =
      d ⬝ᵥ (M *ᵥ d) - 2 * a⁻¹ * (g ⬝ᵥ d) + a⁻¹ ^ 2 * (g ⬝ᵥ y) := by
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hy]
    rw [hsymq y d, hy, dotProduct_comm d g, dotProduct_comm y g]
    ring
  rw [e] at h0
  have : a / 2 * (d ⬝ᵥ (M *ᵥ d) - 2 * a⁻¹ * (g ⬝ᵥ d) + a⁻¹ ^ 2 * (g ⬝ᵥ y)) =
      a / 2 * (d ⬝ᵥ (M *ᵥ d)) - g ⬝ᵥ d + g ⬝ᵥ y / (2 * a) := by
    field_simp; try ring
  have h1 := mul_nonneg (by positivity : (0 : ℝ) ≤ a / 2) h0
  rw [this] at h1
  linarith

/-- A quadratic form of a vector supported on a subset `{j // P j}` only involves that block. -/
lemma quad_of_support {M : Matrix ι ι ℝ} (P : ι → Prop) [DecidablePred P] (x : ι → ℝ)
    (hx : ∀ j, ¬ P j → x j = 0) :
    x ⬝ᵥ (M *ᵥ x) = (fun j : {j // P j} ↦ x j) ⬝ᵥ
      ((M.submatrix Subtype.val Subtype.val) *ᵥ fun j : {j // P j} ↦ x j) := by
  simp only [dotProduct, mulVec, submatrix_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype P]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun j : {j // ¬ P j} ↦ x j * ∑ k, M j k * x k)
    (fun j _ ↦ by rw [hx j j.2, zero_mul]), add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [← Fintype.sum_subtype_add_sum_subtype P]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun k : {k // ¬ P k} ↦ M j k * x k)
    (fun k _ ↦ by rw [hx k k.2, mul_zero]), add_zero]

section Pad

variable {p : ℕ} {S' S : Finset (Fin p)}

lemma pad_mem (b' : S' → ℝ) (j : S) (hj : (j : Fin p) ∈ S') : pad S b' j = b' ⟨j, hj⟩ := by
  simp [pad, join, hj]

lemma pad_not_mem (b' : S' → ℝ) (j : S) (hj : (j : Fin p) ∉ S') : pad S b' j = 0 := by
  simp [pad, join, hj]

lemma one_apply_sub (i j : S) (hi : (i : Fin p) ∈ S') (hj : (j : Fin p) ∈ S') :
    (1 : Matrix S S ℝ) i j = (1 : Matrix S' S' ℝ) ⟨i, hi⟩ ⟨j, hj⟩ := by
  by_cases hij : i = j
  · subst hij; simp
  · have : (⟨i, hi⟩ : S') ≠ ⟨j, hj⟩ := by
      intro e; exact hij (Subtype.ext (Subtype.mk.inj e))
    rw [one_apply_ne hij, one_apply_ne this]

end Pad

namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p)

/-- Second derivative of `J_S` along a line at every point. -/
theorem hasDerivAt_grad_line {S : Finset (Fin p)} (hn : 0 < n) (b h : S → ℝ) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ s.grad D S (b + t • h) ⬝ᵥ h) (h ⬝ᵥ (s.hess D S (b + u • h) *ᵥ h)) u := by
  have h0 := s.hasDerivAt_grad_line_zero D S hn (b + u • h) h
  have := HasDerivAt.comp_sub_const u u (by simpa using h0)
  convert this using 1
  funext t
  simp only [sub_smul, add_assoc, add_sub_cancel]

lemma H_apply (S : Finset (Fin p)) (i j : S) :
    s.H D S i j = s.α ^ 2 / (n * s.σ ^ 2) * ∑ k, D.Z k i * D.Z k j := by
  simp [H, Matrix.mul_apply, Data.ZS]

lemma g_apply (S : Finset (Fin p)) (j : S) :
    s.g D S j = s.α / (n * s.σ ^ 2) * ∑ k, D.Z k j * D.Y k := by
  simp [g, mulVec, dotProduct, Data.ZS]

variable {S' S : Finset (Fin p)}

lemma H_mulVec_pad (h : S' ⊆ S) (b' : S' → ℝ) (j : S) :
    (s.H D S *ᵥ pad S b') j =
      s.α ^ 2 / (n * s.σ ^ 2) * ∑ k, D.Z k j * ∑ l : S', D.Z k l * b' l := by
  calc (s.H D S *ᵥ pad S b') j
      = ∑ x : S, (s.α ^ 2 / (n * s.σ ^ 2) * ∑ k, D.Z k j * D.Z k x) * pad S b' x := by
        simp only [mulVec, dotProduct, H_apply]
    _ = ∑ x : S', (s.α ^ 2 / (n * s.σ ^ 2) * ∑ k, D.Z k j * D.Z k x) * b' x :=
        sum_pad h (fun l ↦ s.α ^ 2 / (n * s.σ ^ 2) * ∑ k, D.Z k j * D.Z k l) b'
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        ring

lemma H_mulVec_apply (b' : S' → ℝ) (j : S') :
    (s.H D S' *ᵥ b') j =
      s.α ^ 2 / (n * s.σ ^ 2) * ∑ k, D.Z k j * ∑ l : S', D.Z k l * b' l := by
  calc (s.H D S' *ᵥ b') j
      = ∑ x : S', (s.α ^ 2 / (n * s.σ ^ 2) * ∑ k, D.Z k j * D.Z k x) * b' x := by
        simp only [mulVec, dotProduct, H_apply]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        ring

lemma r_pad (h : S' ⊆ S) (b' : S' → ℝ) : s.r D S (pad S b') = s.r D S' b' := by
  simp only [r, s.resid_pad D h]

lemma κ_pad (h : S' ⊆ S) (b' : S' → ℝ) : s.κ D S (pad S b') = s.κ D S' b' := by
  simp only [κ, s.r_pad D h, s.v_pad h]

/-- The vector `w = H_S b - g_S` at the padded point, on `S'`. -/
lemma w_pad_mem (h : S' ⊆ S) (b' : S' → ℝ) (j : S) (hj : (j : Fin p) ∈ S') :
    (s.H D S *ᵥ pad S b' - s.g D S) j = (s.H D S' *ᵥ b' - s.g D S') ⟨j, hj⟩ := by
  simp only [Pi.sub_apply, s.H_mulVec_pad D h, s.H_mulVec_apply D, g_apply]

/-- `appA:lem:nested`(i): on `S'`, the gradient at the padded point is the gradient of `J_{S'}`; in particular the
`S'` block of `∇₀` vanishes at a minimizer of `J_{S'}`.

Status: proved. -/
theorem grad_pad_mem (h : S' ⊆ S) (b' : S' → ℝ) (j : S) (hj : (j : Fin p) ∈ S') :
    s.grad D S (pad S b') j = s.grad D S' b' ⟨j, hj⟩ := by
  have hw := s.w_pad_mem D h b' j hj
  simp only [Pi.sub_apply] at hw
  simp only [grad, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, s.v_pad h,
    s.κ_pad D h, pad_mem b' j hj, hw]

/-- `appA:lem:nested`(i), display `appA:eq:rescorr`: for `j ∈ D`,
`(∇₀)_j = α Z_jᵀ(α Z_{S'} b' - Y)/(nσ² v(b'))`.

Status: proved. -/
theorem grad_pad_not_mem (hn : 0 < n) (h : S' ⊆ S) (b' : S' → ℝ) (j : S)
    (hj : (j : Fin p) ∉ S') :
    s.grad D S (pad S b') j =
      s.α / (n * s.σ ^ 2 * s.v b') * ∑ k, D.Z k j * (s.α * ∑ l : S', D.Z k l * b' l - D.Y k) := by
  have hσ := s.σ_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos b'
  simp only [grad, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, s.v_pad h,
    pad_not_mem b' j hj, add_zero, s.H_mulVec_pad D h, g_apply]
  have e : ∑ k, D.Z k j * (s.α * ∑ l : S', D.Z k l * b' l - D.Y k) =
      s.α * ∑ k, D.Z k j * ∑ l : S', D.Z k l * b' l - ∑ k, D.Z k j * D.Y k := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [e]
  field_simp
  ring

/-- `appA:lem:nested`(i): `J_S(x₀) = min J_{S'} ≥ min J_S` and `v(x₀) = v(b̂_{S'})`.

Status: proved. -/
theorem J_pad_min (h : S' ⊆ S) {b' : S' → ℝ} (hb' : s.IsMinimizer D S' b') :
    s.J D S (pad S b') = s.minJ D S' ∧ s.minJ D S ≤ s.minJ D S' ∧ s.v (pad S b') = s.v b' :=
  ⟨by rw [s.J_pad D h, (s.isMinimizer_iff D S' b').mp hb'], s.minJ_le D h, s.v_pad h b'⟩

/-- `appA:lem:nested`(i): the `S'S'` block of `H₀ = ∇²J_S(x₀)` is `∇²J_{S'}(b̂_{S'})` (for every `b'`).

Status: proved. -/
theorem hess_pad_block (h : S' ⊆ S) (b' : S' → ℝ) (i j : S) (hi : (i : Fin p) ∈ S')
    (hj : (j : Fin p) ∈ S') :
    s.hess D S (pad S b') i j = s.hess D S' b' ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp only [hess, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
    s.v_pad h, s.κ_pad D h, s.r_pad D h, pad_mem b' i hi, pad_mem b' j hj,
    s.w_pad_mem D h b' i hi, s.w_pad_mem D h b' j hj, H_apply, one_apply_sub i j hi hj]

/-- `appA:lem:nested`(ii): if `λ₋ > 0` and `∇²J_S ⪰ λ₋ I` on the segment `[x₀, b̂_S]`, then
`‖b̂_S - x₀‖ ≤ ‖∇J_S(x₀)‖/λ₋`. (Stated for any point `x₀`.)

Status: proved. -/
theorem nested_dist (hn : 0 < n) {bS : S → ℝ} (hbS : s.IsMinimizer D S bS) (x₀ : S → ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (hH : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z : S → ℝ,
      lam * sqNorm z ≤ z ⬝ᵥ (s.hess D S (bS + u • (x₀ - bS)) *ᵥ z)) :
    Real.sqrt (sqNorm (bS - x₀)) ≤ Real.sqrt (sqNorm (s.grad D S x₀)) / lam := by
  set d := x₀ - bS
  have hinc := deriv_increment_ge (φ' := fun u ↦ s.grad D S (bS + u • d) ⬝ᵥ d)
    (φ'' := fun u ↦ d ⬝ᵥ (s.hess D S (bS + u • d) *ᵥ d)) (K := lam * sqNorm d)
    (s.hasDerivAt_grad_line D hn bS d) (fun u hu ↦ hH u hu d)
  simp only [zero_smul, add_zero, one_smul, s.grad_eq_zero_of_isMinimizer D S hn hbS,
    zero_dotProduct, zero_add] at hinc
  have hx : bS + d = x₀ := by simp [d]
  rw [hx] at hinc
  have hcs := abs_dot_le (s.grad D S x₀) d
  have hsq : sqNorm (bS - x₀) = sqNorm d := by
    rw [show bS - x₀ = -d by simp [d], show -d = (-1 : ℝ) • d by simp, sqNorm_smul]; ring
  rw [hsq, le_div_iff₀ hlam]
  have hd0 := Real.sqrt_nonneg (sqNorm d)
  have hg0 := Real.sqrt_nonneg (sqNorm (s.grad D S x₀))
  have hsd : sqNorm d = Real.sqrt (sqNorm d) ^ 2 := (Real.sq_sqrt (sqNorm_nonneg d)).symm
  have h1 : lam * Real.sqrt (sqNorm d) ^ 2 ≤
      Real.sqrt (sqNorm (s.grad D S x₀)) * Real.sqrt (sqNorm d) := by
    rw [← hsd]; linarith [le_abs_self (s.grad D S x₀ ⬝ᵥ d)]
  rcases eq_or_lt_of_le hd0 with h0 | hpos
  · rw [← h0, zero_mul]; exact hg0
  · nlinarith

/-- `appA:lem:nested`(iii), display `appA:eq:nestedrel`: if `H₀ = ∇²J_S(x₀) ≻ 0` and `∇²J_S ⪰ (1 - ε₋) H₀` on
`[x₀, b̂_S]` with `ε₋ < 1`, then `J_S(x₀) - min J_S ≤ ∇₀ᵀH₀⁻¹∇₀ / (2(1 - ε₋))`. For `x₀ = (b̂_{S'}, 0_D)`,
`J_S(x₀) = min J_{S'}` (part (i)).

Status: proved. -/
theorem nested_upper (hn : 0 < n) {bS : S → ℝ} (hbS : s.IsMinimizer D S bS) (x₀ : S → ℝ)
    (hpd : (s.hess D S x₀).PosDef) {ε : ℝ} (hε : ε < 1)
    (hH : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z : S → ℝ,
      (1 - ε) * (z ⬝ᵥ (s.hess D S x₀ *ᵥ z)) ≤ z ⬝ᵥ (s.hess D S (x₀ + u • (bS - x₀)) *ᵥ z)) :
    s.J D S x₀ - s.minJ D S ≤
      s.grad D S x₀ ⬝ᵥ ((s.hess D S x₀)⁻¹ *ᵥ s.grad D S x₀) / (2 * (1 - ε)) := by
  set e := bS - x₀
  set H0 := s.hess D S x₀
  have ht := taylor_lower (φ := fun u ↦ s.J D S (x₀ + u • e))
    (φ' := fun u ↦ s.grad D S (x₀ + u • e) ⬝ᵥ e)
    (φ'' := fun u ↦ e ⬝ᵥ (s.hess D S (x₀ + u • e) *ᵥ e)) (K := (1 - ε) * (e ⬝ᵥ (H0 *ᵥ e)))
    (s.hasDerivAt_J_line D S hn x₀ e) (s.hasDerivAt_grad_line D hn x₀ e) (fun u hu ↦ hH u hu e)
  simp only [zero_smul, add_zero, one_smul] at ht
  have hx : x₀ + e = bS := by simp [e]
  rw [hx, (s.isMinimizer_iff D S bS).mp hbS] at ht
  have hsym := s.hess_transpose D S x₀
  have hpsd : ∀ z, 0 ≤ z ⬝ᵥ (H0 *ᵥ z) :=
    fun z ↦ ((posSemidef_iff_quad hsym).mp hpd.posSemidef) z
  have hdet : IsUnit H0.det := (isUnit_iff_isUnit_det _).mp (Matrix.PosDef.isUnit hpd)
  have hcs := dot_sub_half_quad_le hsym hpsd hdet (sub_pos.mpr hε) (s.grad D S x₀) (-e)
  simp only [dotProduct_neg, neg_dotProduct, mulVec_neg, neg_neg] at hcs
  linarith

/-- `appA:lem:nested`(iii), lower bound: if `H₀ ≻ 0` and `∇²J_S ⪯ (1 + ε₊) H₀` on
`[x₀, x₀ - (1 + ε₊)⁻¹ H₀⁻¹ ∇₀]` with `ε₊ > -1`, then `J_S(x₀) - min J_S ≥ ∇₀ᵀH₀⁻¹∇₀ / (2(1 + ε₊))`.

Status: proved. -/
theorem nested_lower (hn : 0 < n) (x₀ : S → ℝ) (hpd : (s.hess D S x₀).PosDef) {ε : ℝ}
    (hε : -1 < ε)
    (hH : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z : S → ℝ,
      z ⬝ᵥ (s.hess D S (x₀ + u • (-((1 + ε)⁻¹ • ((s.hess D S x₀)⁻¹ *ᵥ s.grad D S x₀)))) *ᵥ z)
        ≤ (1 + ε) * (z ⬝ᵥ (s.hess D S x₀ *ᵥ z))) :
    s.grad D S x₀ ⬝ᵥ ((s.hess D S x₀)⁻¹ *ᵥ s.grad D S x₀) / (2 * (1 + ε)) ≤
      s.J D S x₀ - s.minJ D S := by
  set H0 := s.hess D S x₀
  set g0 := s.grad D S x₀
  set e := -((1 + ε)⁻¹ • (H0⁻¹ *ᵥ g0))
  have hε' : 0 < 1 + ε := by linarith
  have ht := taylor_upper (φ := fun u ↦ s.J D S (x₀ + u • e))
    (φ' := fun u ↦ s.grad D S (x₀ + u • e) ⬝ᵥ e)
    (φ'' := fun u ↦ e ⬝ᵥ (s.hess D S (x₀ + u • e) *ᵥ e)) (K := (1 + ε) * (e ⬝ᵥ (H0 *ᵥ e)))
    (s.hasDerivAt_J_line D S hn x₀ e) (s.hasDerivAt_grad_line D hn x₀ e) (fun u hu ↦ hH u hu e)
  simp only [zero_smul, add_zero, one_smul] at ht
  have hbdd : BddBelow (Set.range (s.J D S)) := ⟨0, by rintro _ ⟨b, rfl⟩; exact s.J_nonneg D S b⟩
  have hmin : s.minJ D S ≤ s.J D S (x₀ + e) := ciInf_le hbdd _
  have hdet : IsUnit H0.det := (isUnit_iff_isUnit_det _).mp (Matrix.PosDef.isUnit hpd)
  have hsym := s.hess_transpose D S x₀
  have hHH : H0 *ᵥ (H0⁻¹ *ᵥ g0) = g0 := by simp [mulVec_mulVec, mul_nonsing_inv _ hdet]
  set q := g0 ⬝ᵥ (H0⁻¹ *ᵥ g0)
  have h1 : g0 ⬝ᵥ e = -((1 + ε)⁻¹ * q) := by
    simp only [e, dotProduct_neg, dotProduct_smul, smul_eq_mul, q]
  have h2 : e ⬝ᵥ (H0 *ᵥ e) = (1 + ε)⁻¹ ^ 2 * q := by
    simp only [e, mulVec_neg, mulVec_smul, hHH, dotProduct_neg, neg_dotProduct, neg_neg,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, q, dotProduct_comm (H0⁻¹ *ᵥ g0) g0]
    ring
  rw [h1, h2] at ht
  have : (1 + ε) * ((1 + ε)⁻¹ ^ 2 * q) / 2 = q / (2 * (1 + ε)) := by field_simp
  have : (1 + ε)⁻¹ * q = q / (1 + ε) := by field_simp
  have : q / (1 + ε) - q / (2 * (1 + ε)) = q / (2 * (1 + ε)) := by field_simp; ring
  linarith

/-- `appA:lem:nested`(iii): if `∇₀` vanishes on `S'`, then `∇₀ᵀH₀⁻¹∇₀ = ∇_{0,D}ᵀ(H₀⁻¹)_{DD}∇_{0,D}`.

Status: proved. -/
theorem quad_inv_block (M : Matrix S S ℝ) (x : S → ℝ) (hx : ∀ j : S, (j : Fin p) ∈ S' → x j = 0) :
    x ⬝ᵥ (M *ᵥ x) = (fun j : Blk S' S ↦ x j) ⬝ᵥ
      ((M.submatrix Subtype.val Subtype.val) *ᵥ fun j : Blk S' S ↦ x j) := by
  classical
  exact quad_of_support (fun j : S ↦ (j : Fin p) ∉ S') x (fun j hj ↦ hx j (not_not.mp hj))

/-- The identity behind `appA:eq:varid`: at every `b`,
`κ_S(b) = ω - 2ω J_S(b) + ω log v(b) + (2v(b) - 1)/(nσ²τ_β²)`. -/
lemma κ_eq_J (hn : 0 < n) (S : Finset (Fin p)) (b : S → ℝ) :
    s.κ D S b = s.ω - 2 * s.ω * s.J D S b + s.ω * Real.log (s.v b)
      + (2 * s.v b - 1) / (n * s.σ ^ 2 * s.τβ ^ 2) := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos b
  rw [κ, J_eq, sqNorm_eq_v s S b]
  field_simp
  ring

/-- `appA:lem:shared`(i), display `appA:eq:varid`: for supports `S₁, S₂` (nested or not) with global minimizers,
`κ_{S₁}(b̂₁) - κ_{S₂}(b̂₂) = 2ω(min J_{S₂} - min J_{S₁}) + ω log(v(b̂₁)/v(b̂₂)) + 2(v(b̂₁) - v(b̂₂))/(nσ²τ_β²)`.

Status: proved. -/
theorem varid (hn : 0 < n) {S₁ S₂ : Finset (Fin p)} {b₁ : S₁ → ℝ} {b₂ : S₂ → ℝ}
    (h₁ : s.IsMinimizer D S₁ b₁) (h₂ : s.IsMinimizer D S₂ b₂) :
    s.κ D S₁ b₁ - s.κ D S₂ b₂ = 2 * s.ω * (s.minJ D S₂ - s.minJ D S₁)
      + s.ω * Real.log (s.v b₁ / s.v b₂) + 2 / (n * s.σ ^ 2 * s.τβ ^ 2) * (s.v b₁ - s.v b₂) := by
  rw [s.κ_eq_J D hn S₁ b₁, s.κ_eq_J D hn S₂ b₂, (s.isMinimizer_iff D S₁ b₁).mp h₁,
    (s.isMinimizer_iff D S₂ b₂).mp h₂, Real.log_div (s.v_pos b₁).ne' (s.v_pos b₂).ne']
  ring

/-- `appA:lem:shared`(i): for the nested pair, with `δ = b̂_S - (b̂_{S'}, 0_D)`,
`v(b̂_S) - v(b̂_{S'}) = ω{2(b̂_{S'}, 0_D)ᵀδ + ‖δ‖²}`.

Status: proved. -/
theorem v_sub_pad (h : S' ⊆ S) (bS : S → ℝ) (b' : S' → ℝ) :
    s.v bS - s.v b' = s.ω * (2 * (pad S b' ⬝ᵥ (bS - pad S b')) + sqNorm (bS - pad S b')) := by
  rw [← s.v_pad h b']
  have := s.v_line S (pad S b') (bS - pad S b') 1
  simp only [one_smul, add_sub_cancel] at this
  rw [this]; ring

/-- `appA:lem:shared`(ii): for `i ∈ S'` and `j ∈ D`, the `S'D` block of `∇²J_S(b̂_{S'}, 0_D)` is
`H_{S'D}/v(b̂_{S'}) - (2ω/v(b̂_{S'})) b̂_{S'} ∇_D J_S(b̂_{S'}, 0_D)ᵀ`.

Status: proved. -/
theorem hess_pad_cross (hn : 0 < n) (h : S' ⊆ S) {b' : S' → ℝ} (hb' : s.IsMinimizer D S' b')
    (i j : S) (hi : (i : Fin p) ∈ S') (hj : (j : Fin p) ∉ S') :
    s.hess D S (pad S b') i j =
      s.H D S i j / s.v b' - 2 * s.ω / s.v b' * b' ⟨i, hi⟩ * s.grad D S (pad S b') j := by
  have hv := s.v_pos b'
  have hgrad0 := s.grad_eq_zero_of_isMinimizer D S' hn hb'
  have hwi : (s.H D S *ᵥ pad S b' - s.g D S) i = -(s.κ D S' b' * b' ⟨i, hi⟩) := by
    rw [s.w_pad_mem D h b' i hi]
    have := congrFun hgrad0 ⟨i, hi⟩
    simp only [grad, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply] at this
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 (inv_ne_zero hv.ne')
    · linarith
  have hwj : (s.H D S *ᵥ pad S b' - s.g D S) j = s.v b' * s.grad D S (pad S b') j := by
    simp only [grad, Pi.smul_apply, Pi.add_apply, smul_eq_mul, s.v_pad h, pad_not_mem b' j hj,
      mul_zero, add_zero]
    field_simp
  have hij : i ≠ j := fun e ↦ hj (e ▸ hi)
  simp only [hess, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, s.v_pad h,
    pad_mem b' i hi, pad_not_mem b' j hj, hwi, hwj, one_apply_ne hij]
  field_simp
  ring

end Scales

end BayesEIVR
