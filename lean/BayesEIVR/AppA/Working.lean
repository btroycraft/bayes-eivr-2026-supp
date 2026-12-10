import BayesEIVR.AppA.Hessian
import BayesEIVR.Gaussian
import BayesEIVR.Det

/-!
# The working model: integrating out the latent design

Paper: Appendix A, Lemma `appA:lem:posterior`(a) and (b).

Under the working hierarchy `eq:hierarchy`, `X_{ij} ∼ N(0, σ²τ_x²)` and `Z_{ij} = X_{ij} + τ_z σ E_{ij}`, so the pair
`(X_{ij}, Z_{ij})` has the density `φ_{σ²τ_x²}(x) φ_{σ²τ_z²}(z - x)`. Part (a) is the factorization of this density as the
density of `Z_{ij}` times the conditional density `N(α Z_{ij}, ωσ²)` of `X_{ij}`; part (b) integrates the latent row
against the regression density `N(x_Sᵀβ_S, σ²)` of `Y_i`. Densities are written with `gpdf μ var x`, the normal
density with mean `μ` and variance `var`.
-/

open MeasureTheory Matrix Real

namespace BayesEIVR

/-- The normal density with mean `μ` and variance `var`. -/
noncomputable def gpdf (μ var x : ℝ) : ℝ := (Real.sqrt (2 * π * var))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * var))

lemma gpdf_pos {var : ℝ} (hv : 0 < var) (μ x : ℝ) : 0 < gpdf μ var x := by
  unfold gpdf; positivity

lemma exp_regroup (c1 c2 E1 E2 E3 E4 : ℝ) (h : E1 + E2 = E3 + E4) :
    c1 * Real.exp E1 * (c2 * Real.exp E2) = c1 * c2 * Real.exp E3 * Real.exp E4 := by
  have h1 : Real.exp E1 * Real.exp E2 = Real.exp E3 * Real.exp E4 := by
    rw [← Real.exp_add, ← Real.exp_add, h]
  calc c1 * Real.exp E1 * (c2 * Real.exp E2) = c1 * c2 * (Real.exp E1 * Real.exp E2) := by ring
    _ = c1 * c2 * (Real.exp E3 * Real.exp E4) := by rw [h1]
    _ = _ := by ring

namespace Scales

variable (s : Scales)

/-- `appA:lem:posterior`(a): the joint density of `(X_{ij}, Z_{ij})` factorizes as the density `N(0, σ²(τ_x² + τ_z²))`
of `Z_{ij}` times the density `N(α Z_{ij}, ωσ²)` of `X_{ij}`; that is, given `Z`, `X_{ij} ∼ N(α Z_{ij}, ωσ²)`.

Status: proved. -/
theorem latent_factor (x z : ℝ) :
    gpdf 0 (s.σ ^ 2 * s.τx ^ 2) x * gpdf 0 (s.σ ^ 2 * s.τz ^ 2) (z - x) =
      gpdf 0 (s.σ ^ 2 * (s.τx ^ 2 + s.τz ^ 2)) z * gpdf (s.α * z) (s.ω * s.σ ^ 2) x := by
  have hσ := s.σ_pos; have hx := s.τx_pos; have hz := s.τz_pos
  have hd := s.denom_pos
  unfold gpdf
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Real.sqrt (2 * π * (s.σ ^ 2 * (s.τx ^ 2 + s.τz ^ 2))))⁻¹,
    ← Real.exp_add, ← Real.exp_add, ← mul_inv, ← mul_inv,
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  congr 2 <;> simp only [ω, α] <;> field_simp <;> ring

variable {p : ℕ} {S : Finset (Fin p)}

lemma vecMulVec_self_mul (β : S → ℝ) :
    vecMulVec β β * vecMulVec β β = sqNorm β • vecMulVec β β := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, sqNorm,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- `appA:lem:posterior`(b): integrating a latent row `x ∼ N(α z, ωσ² I)` against the regression density
`N(xᵀβ, σ²)` of `y` gives the density `N(α zᵀβ, σ² v(β))`; that is, `Y_i ∣ β_S, Z ∼ N(α Z_{i,S} β_S, σ² v(β_S))`, and the
rows are independent.

Status: proved. -/
theorem latent_row (β z : S → ℝ) (y : ℝ) :
    ∫ x : S → ℝ, (∏ j, gpdf (s.α * z j) (s.ω * s.σ ^ 2) (x j)) * gpdf (x ⬝ᵥ β) (s.σ ^ 2) y =
      gpdf (s.α * (z ⬝ᵥ β)) (s.σ ^ 2 * s.v β) y := by
  classical
  have hσ := s.σ_pos; have hω := s.ω_pos
  have hv := s.v_pos β
  set a : ℝ := (s.ω * s.σ ^ 2)⁻¹
  set b : ℝ := (s.σ ^ 2)⁻¹
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  set A : Matrix S S ℝ := a • (1 : Matrix S S ℝ) + b • vecMulVec β β
  set c : S → ℝ := (a * s.α) • z + (b * y) • β
  set d := Fintype.card S
  have hquad : ∀ x : S → ℝ, x ⬝ᵥ (A *ᵥ x) = a * sqNorm x + b * (β ⬝ᵥ x) ^ 2 := by
    intro x
    simp only [A, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, dot_vecMulVec, sqNorm_eq_dot]
    rw [dotProduct_comm x β]; ring
  have hA : A.PosDef := by
    have hsym : Aᵀ = A := by simp [A, transpose_vecMulVec]
    rw [posDef_iff_quad hsym]
    intro x hx
    rw [hquad]
    have := sqNorm_pos hx
    positivity
  -- the inverse (Sherman–Morrison)
  have hAinv : A⁻¹ = a⁻¹ • ((1 : Matrix S S ℝ) - (s.ω / s.v β) • vecMulVec β β) := by
    apply inv_eq_left_inv
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_self_mul, smul_add, smul_sub,
      smul_smul]
    have hvβ : s.v β = 1 + s.ω * sqNorm β := rfl
    have hv' : 1 + s.ω * sqNorm β ≠ 0 := by rw [← hvβ]; exact hv.ne'
    match_scalars <;> simp only [a, b, hvβ] <;> field_simp <;> ring
  -- the determinant (matrix determinant lemma)
  have hdet : A.det = a ^ d * s.v β := by
    have : A = a • ((1 : Matrix S S ℝ) + replicateCol Unit ((a⁻¹ * b) • β) * replicateRow Unit β) := by
      rw [← vecMulVec_eq Unit]
      refine Matrix.ext fun i j ↦ ?_
      simp only [A, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply,
        smul_eq_mul]
      field_simp
    rw [this, det_smul, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul,
      ← sqNorm_eq_dot, show a⁻¹ * b = s.ω by simp only [a, b]; field_simp]
    rfl
  -- the integrand as a Gaussian kernel
  have hint : ∀ x : S → ℝ, (∏ j, gpdf (s.α * z j) (s.ω * s.σ ^ 2) (x j)) * gpdf (x ⬝ᵥ β) (s.σ ^ 2) y =
      ((Real.sqrt (2 * π * (s.ω * s.σ ^ 2)))⁻¹ ^ d * (Real.sqrt (2 * π * s.σ ^ 2))⁻¹ *
        Real.exp (-(a * s.α ^ 2 * sqNorm z) / 2 - b * y ^ 2 / 2)) *
      Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / 2 + c ⬝ᵥ x) := by
    intro x
    simp only [gpdf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [← Real.exp_sum]
    have e : ∑ j, -(x j - s.α * z j) ^ 2 / (2 * (s.ω * s.σ ^ 2)) =
        -(a * sqNorm x) / 2 + a * s.α * (z ⬝ᵥ x) - a * s.α ^ 2 * sqNorm z / 2 := by
      have : -(a * sqNorm x) / 2 + a * s.α * (z ⬝ᵥ x) - a * s.α ^ 2 * sqNorm z / 2 =
          ∑ j, (-(a * x j ^ 2) / 2 + a * s.α * (z j * x j) - a * s.α ^ 2 * z j ^ 2 / 2) := by
        simp only [sqNorm, dotProduct, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_div, Finset.mul_sum, neg_div, Finset.sum_neg_distrib]
      rw [this]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [a]; field_simp; ring
    rw [e, hquad]
    have e2 : c ⬝ᵥ x = a * s.α * (z ⬝ᵥ x) + b * y * (β ⬝ᵥ x) := by
      simp only [c, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [e2]
    have e3 : -(y - x ⬝ᵥ β) ^ 2 / (2 * s.σ ^ 2) =
        -(b * y ^ 2) / 2 + b * y * (β ⬝ᵥ x) - b * (β ⬝ᵥ x) ^ 2 / 2 := by
      rw [dotProduct_comm x β]; simp only [b]; field_simp; ring
    rw [e3]
    refine exp_regroup _ _ _ _ _ _ ?_
    ring
  rw [integral_congr_ae (ae_of_all _ hint), integral_const_mul,
    integral_exp_quad_add_linear A hA c, hdet, hAinv]
  -- final algebra
  have hcAc : c ⬝ᵥ ((a⁻¹ • ((1 : Matrix S S ℝ) - (s.ω / s.v β) • vecMulVec β β)) *ᵥ c) =
      a⁻¹ * (sqNorm c - s.ω / s.v β * (β ⬝ᵥ c) ^ 2) := by
    simp only [smul_mulVec, sub_mulVec, one_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul,
      dot_vecMulVec, sqNorm_eq_dot, dotProduct_comm c β]
    ring
  rw [hcAc]
  have hcc : sqNorm c = a ^ 2 * s.α ^ 2 * sqNorm z + 2 * a * s.α * b * y * (z ⬝ᵥ β)
      + b ^ 2 * y ^ 2 * sqNorm β := by
    simp only [c, sqNorm_eq_dot, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm β z]
    ring
  have hβc : β ⬝ᵥ c = a * s.α * (z ⬝ᵥ β) + b * y * sqNorm β := by
    simp only [c, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm β z, sqNorm_eq_dot]
  rw [hcc, hβc]
  unfold gpdf
  have hvβ : s.v β = 1 + s.ω * sqNorm β := rfl
  have hv1 : 1 + s.ω * sqNorm β ≠ 0 := by rw [← hvβ]; exact hv.ne'
  -- prefactors
  have hpre : (Real.sqrt (2 * π * (s.ω * s.σ ^ 2)))⁻¹ ^ d * (Real.sqrt (2 * π * s.σ ^ 2))⁻¹ *
      (Real.sqrt (2 * π) ^ d / Real.sqrt (a ^ d * s.v β)) =
      (Real.sqrt (2 * π * (s.σ ^ 2 * s.v β)))⁻¹ := by
    set t := Real.sqrt (s.ω * s.σ ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have h2π : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
    have hsv : 0 < Real.sqrt (s.v β) := Real.sqrt_pos.mpr hv
    have hs2 : 0 < Real.sqrt (2 * π * s.σ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have e1 : Real.sqrt (2 * π * (s.ω * s.σ ^ 2)) = Real.sqrt (2 * π) * t :=
      Real.sqrt_mul (by positivity) _
    have e2 : Real.sqrt (a ^ d * s.v β) = t⁻¹ ^ d * Real.sqrt (s.v β) := by
      rw [Real.sqrt_mul (pow_nonneg ha.le d), sqrt_pow_eq ha.le, Real.sqrt_inv]
    have e3 : Real.sqrt (2 * π * (s.σ ^ 2 * s.v β)) = Real.sqrt (2 * π * s.σ ^ 2) * Real.sqrt (s.v β) := by
      rw [← mul_assoc, Real.sqrt_mul (by positivity)]
    rw [e1, e2, e3]
    have h1 : (Real.sqrt (2 * π))⁻¹ ^ d * Real.sqrt (2 * π) ^ d = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ h2π.ne', one_pow]
    have h2 : t⁻¹ ^ d ≠ 0 := pow_ne_zero _ (inv_ne_zero ht.ne')
    calc (Real.sqrt (2 * π) * t)⁻¹ ^ d * (Real.sqrt (2 * π * s.σ ^ 2))⁻¹ *
          (Real.sqrt (2 * π) ^ d / (t⁻¹ ^ d * Real.sqrt (s.v β)))
        = ((Real.sqrt (2 * π))⁻¹ ^ d * Real.sqrt (2 * π) ^ d) * (t⁻¹ ^ d / t⁻¹ ^ d) *
          ((Real.sqrt (2 * π * s.σ ^ 2))⁻¹ * (Real.sqrt (s.v β))⁻¹) := by
          rw [mul_inv, mul_pow]; ring
      _ = (Real.sqrt (2 * π * s.σ ^ 2) * Real.sqrt (s.v β))⁻¹ := by
          rw [h1, div_self h2, mul_inv]; ring
  calc _ = (Real.sqrt (2 * π * (s.ω * s.σ ^ 2)))⁻¹ ^ d * (Real.sqrt (2 * π * s.σ ^ 2))⁻¹ *
        (Real.sqrt (2 * π) ^ d / Real.sqrt (a ^ d * s.v β)) *
        Real.exp (-(a * s.α ^ 2 * sqNorm z) / 2 - b * y ^ 2 / 2
          + a⁻¹ * (a ^ 2 * s.α ^ 2 * sqNorm z + 2 * a * s.α * b * y * (z ⬝ᵥ β)
            + b ^ 2 * y ^ 2 * sqNorm β
            - s.ω / s.v β * (a * s.α * (z ⬝ᵥ β) + b * y * sqNorm β) ^ 2) / 2) := by
        rw [Real.exp_add]; ring
    _ = _ := by
        rw [hpre]
        congr 2
        simp only [a, b, hvβ]
        field_simp
        ring

end Scales

end BayesEIVR
