import BayesEIVR.AppG.GordonAux1
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Expected Euclidean norm of a standard Gaussian vector and monotonicity of `√k - a_k`

Reference: Vershynin (2012), Section 5.3.2 (Theorem 5.32); Gordon (1985).

Let `a_k = gaussNormMean k = E‖N(0, I_k)‖ = ∫ z, √(sqNorm z) ∂stdGauss (Fin k)`. We prove:
- `gaussNormMean_le_sqrt`: `a_k ≤ √k` for every `k : ℕ` (from `2 √k √r ≤ k + r`).
- `gaussNormMean_eq_gamma`: `a_k = √2 · Γ((k + 1) / 2) / Γ(k / 2)` for every `k ≥ 1`, via
  Tonelli's theorem on the integral representation `√r = π^{-1/2} ∫_0^∞ u^{-1/2} r e^{-ur} du`
  (avoiding spherical coordinates).
- `gaussNormMean_mul_succ`: the exact recursion `a_k · a_{k + 1} = k` for `k ≥ 1`.
- `gaussNormMean_sq_le_rat`: `a_k² ≤ k - 1/2 + 1/(7k)` for `k ≥ 1`, by monotonicity of
  `m ↦ a_{k + 2m}² / b(k + 2m)` with `b(k) = k - 1/2 + 1/(7k)` and
  `a_n² / b(n) ≤ n / (n - 1/2) → 1`.
- `sqrt_sub_gaussNormMean_succ_le`, `gaussNormMean_sub_ge`: `k ↦ √k - a_k` is nonincreasing on
  `k ≥ 1`, so `a_P - a_d ≥ √P - √d` whenever `1 ≤ d ≤ P`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal

namespace BayesEIVR.Gordon

/-- The expected Euclidean norm `a_k = E‖N(0, I_k)‖` of a standard Gaussian vector in `ℝ^k`. -/
noncomputable def gaussNormMean (k : ℕ) : ℝ :=
  ∫ z : Fin k → ℝ, √(sqNorm z) ∂stdGauss (Fin k)

lemma gaussNormMean_nonneg (k : ℕ) : 0 ≤ gaussNormMean k :=
  integral_nonneg fun _ ↦ Real.sqrt_nonneg _

lemma gaussNormMean_zero : gaussNormMean 0 = 0 := by
  unfold gaussNormMean sqNorm
  simp

/-- `E‖N(0, I_k)‖ ≤ √k` for all `k : ℕ` (from `2 √k √(sqNorm z) ≤ k + sqNorm z`).

Status: proved. -/
theorem gaussNormMean_le_sqrt (k : ℕ) : gaussNormMean k ≤ √(k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [gaussNormMean_zero]
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk'
  have hpt : ∀ z : Fin k → ℝ, 2 * √(k : ℝ) * √(sqNorm z) ≤ (k : ℝ) + sqNorm z := by
    intro z
    have h := sq_nonneg (√(sqNorm z) - √(k : ℝ))
    have h1 := Real.sq_sqrt (sqNorm_nonneg z)
    have h2 := Real.sq_sqrt hk'.le
    nlinarith
  have hintL : Integrable (fun z : Fin k → ℝ ↦ 2 * √(k : ℝ) * √(sqNorm z)) (stdGauss (Fin k)) :=
    integrable_sqrt_sqNorm_stdGauss.const_mul _
  have hintR : Integrable (fun z : Fin k → ℝ ↦ (k : ℝ) + sqNorm z) (stdGauss (Fin k)) :=
    (integrable_const _).add integrable_sqNorm_stdGauss
  have hmono := integral_mono hintL hintR hpt
  rw [integral_const_mul, integral_add (integrable_const _) integrable_sqNorm_stdGauss,
    integral_const, probReal_univ, one_smul, integral_sqNorm_stdGauss, Fintype.card_fin] at hmono
  have hsq : √(k : ℝ) * √(k : ℝ) = k := Real.mul_self_sqrt hk'.le
  change 2 * √(k : ℝ) * gaussNormMean k ≤ (k : ℝ) + (k : ℝ) at hmono
  nlinarith

/-! ### Exact Gamma formula for `a_k` via Tonelli's theorem -/

private lemma integrableOn_rpow_mul_exp_neg_mul {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * rexp (-(r * t))) (Ioi 0) := by
  have hbase : IntegrableOn (fun s : ℝ ↦ rexp (-s) * s ^ (a - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent ha
  have hbase' : IntegrableOn (fun s : ℝ ↦ s ^ (a - 1) * rexp (-s)) (Ioi 0) :=
    hbase.congr_fun (fun s _ ↦ mul_comm _ _) measurableSet_Ioi
  have hcomp : IntegrableOn (fun t : ℝ ↦ (r * t) ^ (a - 1) * rexp (-(r * t))) (Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff (fun s : ℝ ↦ s ^ (a - 1) * rexp (-s)) 0 hr).2
    rw [mul_zero] at h
    exact h hbase'
  have hscale : IntegrableOn (fun t : ℝ ↦ r ^ (-(a - 1)) * ((r * t) ^ (a - 1) * rexp (-(r * t))))
      (Ioi 0) := hcomp.const_mul (r ^ (-(a - 1)))
  refine hscale.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only
  have ht0 : 0 < t := ht
  rw [Real.mul_rpow hr.le ht0.le, ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma lintegral_rpow_mul_exp_neg_mul {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * rexp (-(r * t))) =
      ENNReal.ofReal ((1 / r) ^ a * Real.Gamma a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_mul_exp_neg_mul ha hr)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le)]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]

private lemma ofReal_sqrt_eq_lintegral {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (√r) = ENNReal.ofReal (√π)⁻¹ *
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * r * rexp (-(r * u))) := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  have h1 := lintegral_rpow_mul_exp_neg_mul (a := 1 / 2) (r := r) (by norm_num) hrpos
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.Gamma_one_half_eq] at h1
  have h2 : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * r * rexp (-(r * u))) =
      ENNReal.ofReal r *
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * rexp (-(r * u))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [← ENNReal.ofReal_mul hrpos.le]
    congr 1; ring
  rw [h2, h1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [one_div, Real.inv_rpow hrpos.le, ← Real.sqrt_eq_rpow]
  have hπ : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  have hrne : √r ≠ 0 := (Real.sqrt_pos.2 hrpos).ne'
  have hsq : √r * √r = r := Real.mul_self_sqrt hrpos.le
  field_simp
  linarith

private lemma integral_exp_neg_mul_sq_stdGauss {u : ℝ} (hu : 0 < u) :
    ∫ x : ℝ, rexp (-(u * x ^ 2)) ∂gaussianReal 0 1 = (1 + 2 * u) ^ (-(1 / 2 : ℝ)) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpt : ∀ x : ℝ, gaussianPDFReal 0 1 x • rexp (-(u * x ^ 2)) =
      (√(2 * π))⁻¹ * rexp (-(1 / 2 + u) * x ^ 2) := by
    intro x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  simp_rw [hpt, integral_const_mul, integral_gaussian]
  have h12 : 0 < 1 + 2 * u := by linarith
  have hdiv : π / (1 / 2 + u) = 2 * π / (1 + 2 * u) := by field_simp
  rw [hdiv, Real.sqrt_div (by positivity), Real.rpow_neg h12.le, ← Real.sqrt_eq_rpow]
  have h2π : √(2 * π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hs12 : √(1 + 2 * u) ≠ 0 := (Real.sqrt_pos.2 h12).ne'
  field_simp

private lemma integral_sq_mul_exp_neg_mul_sq_stdGauss {u : ℝ} (hu : 0 < u) :
    ∫ x : ℝ, x ^ 2 * rexp (-(u * x ^ 2)) ∂gaussianReal 0 1 =
      (1 + 2 * u) ^ (-(3 / 2 : ℝ)) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h12 : 0 < 1 + 2 * u := by linarith
  set s := √(1 + 2 * u)
  have hs : 0 < s := Real.sqrt_pos.2 h12
  have hs2 : s ^ 2 = 1 + 2 * u := Real.sq_sqrt h12.le
  have hpt : ∀ x : ℝ, gaussianPDFReal 0 1 x • (x ^ 2 * rexp (-(u * x ^ 2))) =
      s ^ (-(2 : ℝ)) * ((s * x) ^ 2 * gaussianPDFReal 0 1 (s * x)) := by
    intro x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    rw [Real.rpow_neg hs.le, Real.rpow_two, hs2, mul_pow, hs2]
    have harg : -x ^ 2 / 2 + -(u * x ^ 2) = -((1 + 2 * u) * x ^ 2) / 2 := by ring
    rw [show (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) * (x ^ 2 * rexp (-(u * x ^ 2))) =
        (√(2 * π))⁻¹ * x ^ 2 * (rexp (-x ^ 2 / 2) * rexp (-(u * x ^ 2))) by ring,
      ← Real.exp_add, harg]
    have h12ne : 1 + 2 * u ≠ 0 := h12.ne'
    field_simp
  simp_rw [hpt, integral_const_mul]
  have hcomp := Measure.integral_comp_mul_left (fun y : ℝ ↦ y ^ 2 * gaussianPDFReal 0 1 y) s
  rw [hcomp, abs_of_pos (inv_pos.2 hs), smul_eq_mul]
  have hvar : ∫ y : ℝ, y ^ 2 * gaussianPDFReal 0 1 y = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at h
    simp only [id, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at h
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h
    simpa [mul_comm] using h
  rw [hvar, mul_one, Real.rpow_neg h12.le, Real.rpow_neg hs.le, Real.rpow_two, hs2]
  have h32 : (1 + 2 * u) ^ (3 / 2 : ℝ) = (1 + 2 * u) * s := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h12, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [h32, mul_inv]

private lemma integral_sqNorm_mul_exp_stdGauss (k : ℕ) {u : ℝ} (hu : 0 < u) :
    ∫ z : Fin k → ℝ, sqNorm z * rexp (-(sqNorm z * u)) ∂stdGauss (Fin k) =
      (k : ℝ) * (1 + 2 * u) ^ (-((k : ℝ) / 2 + 1)) := by
  have h12 : 0 < 1 + 2 * u := by linarith
  have hexp : ∀ z : Fin k → ℝ, rexp (-(sqNorm z * u)) = ∏ j : Fin k, rexp (-(u * z j ^ 2)) := by
    intro z
    rw [← Real.exp_sum]
    congr 1
    simp only [sqNorm, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hpt : ∀ z : Fin k → ℝ, sqNorm z * rexp (-(sqNorm z * u)) =
      ∑ i : Fin k, ∏ j : Fin k, (if j = i then z j ^ 2 else 1) * rexp (-(u * z j ^ 2)) := by
    intro z
    rw [sqNorm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← hexp z]
    congr 1
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have hint : ∀ i : Fin k, Integrable (fun z : Fin k → ℝ ↦
      ∏ j : Fin k, (if j = i then z j ^ 2 else 1) * rexp (-(u * z j ^ 2))) (stdGauss (Fin k)) := by
    intro i
    unfold stdGauss
    refine Integrable.fintype_prod (f := fun j (x : ℝ) ↦
      (if j = i then x ^ 2 else 1) * rexp (-(u * x ^ 2))) fun j ↦ ?_
    split_ifs
    · have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
        ((memLp_id_gaussianReal' 2 (by norm_num)).integrable_mul
          (memLp_id_gaussianReal' 2 (by norm_num))).congr (ae_of_all _ fun x ↦ by simp [sq])
      refine Integrable.mono' h2 (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x),
        abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (sq_nonneg x)
        (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x]))
    · refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hterm : ∀ i : Fin k,
      ∫ z : Fin k → ℝ, ∏ j : Fin k, (if j = i then z j ^ 2 else 1) * rexp (-(u * z j ^ 2))
        ∂stdGauss (Fin k) = (1 + 2 * u) ^ (-((k : ℝ) / 2 + 1)) := by
    intro i
    unfold stdGauss
    rw [integral_fintype_prod_eq_prod
      (f := fun j (x : ℝ) ↦ (if j = i then x ^ 2 else 1) * rexp (-(u * x ^ 2)))]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [ite_true, integral_sq_mul_exp_neg_mul_sq_stdGauss hu]
    have hprod : ∏ j ∈ Finset.univ.erase i,
        ∫ x : ℝ, (if j = i then x ^ 2 else 1) * rexp (-(u * x ^ 2)) ∂gaussianReal 0 1 =
        ((1 + 2 * u) ^ (-(1 / 2 : ℝ))) ^ (k - 1) := by
      have hcongr : ∀ j ∈ Finset.univ.erase i,
          ∫ x : ℝ, (if j = i then x ^ 2 else 1) * rexp (-(u * x ^ 2)) ∂gaussianReal 0 1 =
            (1 + 2 * u) ^ (-(1 / 2 : ℝ)) := by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.1 hj).1
        simp only [hji, ite_false, one_mul, integral_exp_neg_mul_sq_stdGauss hu]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    rw [hprod, ← Real.rpow_mul_natCast h12.le, ← Real.rpow_add h12]
    congr 1
    have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Fin.pos i)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk1
    rw [hcast]; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Exact Gamma formula for `a_k = E‖N(0, I_k)‖` (`k ≥ 1`):
`a_k = √2 · Γ((k + 1) / 2) / Γ(k / 2)`.

Reference: Vershynin (2012), Section 5.3.2; Gordon (1985).

Status: proved. -/
theorem gaussNormMean_eq_gamma {k : ℕ} (hk : 0 < k) :
    gaussNormMean k = √2 * Real.Gamma (((k : ℝ) + 1) / 2) / Real.Gamma ((k : ℝ) / 2) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set μ := stdGauss (Fin k)
  set ν := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  have hLHS : ENNReal.ofReal (gaussNormMean k) =
      ENNReal.ofReal ((k : ℝ) / √π) *
        ∫⁻ u, ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * (1 + 2 * u) ^ (-((k : ℝ) / 2 + 1))) ∂ν := by
    rw [gaussNormMean, ofReal_integral_eq_lintegral_ofReal integrable_sqrt_sqNorm_stdGauss
      (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)]
    have hpt : ∀ z : Fin k → ℝ, ENNReal.ofReal (√(sqNorm z)) =
        ENNReal.ofReal (√π)⁻¹ *
          ∫⁻ u, ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * sqNorm z * rexp (-(sqNorm z * u))) ∂ν :=
      fun z ↦ ofReal_sqrt_eq_lintegral (sqNorm_nonneg z)
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmeas : AEMeasurable (fun p : (Fin k → ℝ) × ℝ ↦
        ENNReal.ofReal (p.2 ^ (-(1 / 2 : ℝ)) * sqNorm p.1 * rexp (-(sqNorm p.1 * p.2))))
        (μ.prod ν) := by fun_prop
    rw [lintegral_lintegral_swap hmeas]
    have hinner : ∀ u ∈ Ioi (0 : ℝ),
        ∫⁻ z, ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * sqNorm z * rexp (-(sqNorm z * u))) ∂μ =
          ENNReal.ofReal (k : ℝ) *
            ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * (1 + 2 * u) ^ (-((k : ℝ) / 2 + 1))) := by
      intro u hu
      have hu0 : 0 < u := hu
      have hfactor : ∀ z : Fin k → ℝ,
          ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * sqNorm z * rexp (-(sqNorm z * u))) =
            ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) *
              ENNReal.ofReal (sqNorm z * rexp (-(sqNorm z * u))) := by
        intro z
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hu0.le _)]
        congr 1; ring
      simp_rw [hfactor]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hint_z : Integrable (fun z : Fin k → ℝ ↦ sqNorm z * rexp (-(sqNorm z * u))) μ := by
        refine Integrable.mono' integrable_sqNorm_stdGauss (by fun_prop) (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sqNorm_nonneg z),
          abs_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_right (sqNorm_nonneg z)
          (Real.exp_le_one_iff.2 (by nlinarith [sqNorm_nonneg z]))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_z
        (ae_of_all _ fun z ↦ mul_nonneg (sqNorm_nonneg z) (Real.exp_pos _).le),
        integral_sqNorm_mul_exp_stdGauss k hu0, ← ENNReal.ofReal_mul (Real.rpow_nonneg hu0.le _),
        ← ENNReal.ofReal_mul hk'.le]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  have hRHS : ENNReal.ofReal (Real.Gamma ((k : ℝ) / 2 + 1)) *
      ∫⁻ u, ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * (1 + 2 * u) ^ (-((k : ℝ) / 2 + 1))) ∂ν =
      ENNReal.ofReal (√(π / 2) * Real.Gamma (((k : ℝ) + 1) / 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hinner_t : ∀ u ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (Real.Gamma ((k : ℝ) / 2 + 1)) *
            ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * (1 + 2 * u) ^ (-((k : ℝ) / 2 + 1))) =
          ∫⁻ t, ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * t ^ ((k : ℝ) / 2) *
            rexp (-((1 + 2 * u) * t))) ∂ν := by
      intro u hu
      have hu0 : 0 < u := hu
      have h12 : 0 < 1 + 2 * u := by linarith
      have hg := lintegral_rpow_mul_exp_neg_mul (a := (k : ℝ) / 2 + 1) (r := 1 + 2 * u)
        (by positivity) h12
      rw [show (k : ℝ) / 2 + 1 - 1 = (k : ℝ) / 2 by ring, one_div, Real.inv_rpow h12.le,
        ← Real.rpow_neg h12.le] at hg
      have hfactor : ∀ t : ℝ,
          ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * t ^ ((k : ℝ) / 2) * rexp (-((1 + 2 * u) * t))) =
            ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) *
              ENNReal.ofReal (t ^ ((k : ℝ) / 2) * rexp (-((1 + 2 * u) * t))) := by
        intro t
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hu0.le _)]
        congr 1; ring
      simp_rw [hfactor]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hg,
        ← ENNReal.ofReal_mul (Real.Gamma_pos_of_pos (by positivity)).le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hu0.le _)]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_t]
    have hmeas2 : AEMeasurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (p.1 ^ (-(1 / 2 : ℝ)) * p.2 ^ ((k : ℝ) / 2) *
          rexp (-((1 + 2 * p.1) * p.2)))) (ν.prod ν) := by fun_prop
    rw [lintegral_lintegral_swap hmeas2]
    have hinner_u : ∀ t ∈ Ioi (0 : ℝ),
        ∫⁻ u, ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * t ^ ((k : ℝ) / 2) *
          rexp (-((1 + 2 * u) * t))) ∂ν =
          ENNReal.ofReal (√(π / 2)) *
            ENNReal.ofReal (t ^ (((k : ℝ) + 1) / 2 - 1) * rexp (-t)) := by
      intro t ht
      have ht0 : 0 < t := ht
      have hfactor : ∀ u : ℝ,
          ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * t ^ ((k : ℝ) / 2) * rexp (-((1 + 2 * u) * t))) =
            ENNReal.ofReal (t ^ ((k : ℝ) / 2) * rexp (-t)) *
              ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)) * rexp (-(2 * t * u))) := by
        intro u
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le)]
        congr 1
        have harg : -((1 + 2 * u) * t) = -t + -(2 * t * u) := by ring
        rw [harg, Real.exp_add]; ring
      simp_rw [hfactor]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hg := lintegral_rpow_mul_exp_neg_mul (a := 1 / 2) (r := 2 * t) (by norm_num)
        (by positivity)
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.Gamma_one_half_eq] at hg
      rw [hg, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow two_pos.le ht0.le,
        mul_inv, Real.sqrt_div pi_pos.le, ← Real.sqrt_eq_rpow 2]
      have htp : t ^ ((k : ℝ) / 2) * (t ^ (1 / 2 : ℝ))⁻¹ = t ^ (((k : ℝ) + 1) / 2 - 1) := by
        rw [← Real.rpow_neg ht0.le, ← Real.rpow_add ht0]
        congr 1; ring
      calc t ^ ((k : ℝ) / 2) * rexp (-t) * (((√2)⁻¹ * (t ^ (1 / 2 : ℝ))⁻¹) * √π)
          = (√π / √2) * ((t ^ ((k : ℝ) / 2) * (t ^ (1 / 2 : ℝ))⁻¹) * rexp (-t)) := by ring
        _ = √π / √2 * (t ^ (((k : ℝ) + 1) / 2 - 1) * rexp (-t)) := by rw [htp]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_u,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hg2 := lintegral_rpow_mul_exp_neg_mul (a := ((k : ℝ) + 1) / 2) (r := 1)
      (by positivity) one_pos
    simp only [one_mul, div_one, Real.one_rpow] at hg2
    rw [hg2, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hprod : ENNReal.ofReal (Real.Gamma ((k : ℝ) / 2 + 1) * gaussNormMean k) =
      ENNReal.ofReal ((k : ℝ) / √2 * Real.Gamma (((k : ℝ) + 1) / 2)) := by
    rw [ENNReal.ofReal_mul (Real.Gamma_pos_of_pos (by positivity)).le, hLHS, ← mul_assoc,
      mul_comm (ENNReal.ofReal (Real.Gamma _)), mul_assoc, hRHS,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.sqrt_div pi_pos.le]
    have hπ : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
    have h2 : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
    field_simp
  have hreal : Real.Gamma ((k : ℝ) / 2 + 1) * gaussNormMean k =
      (k : ℝ) / √2 * Real.Gamma (((k : ℝ) + 1) / 2) :=
    (ENNReal.ofReal_eq_ofReal_iff
      (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (gaussNormMean_nonneg k))
      (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le)).1 hprod
  rw [Real.Gamma_add_one (by positivity : ((k : ℝ) / 2) ≠ 0)] at hreal
  have hGk : Real.Gamma ((k : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h2 : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  rw [eq_div_iff hGk]
  have h1 : (k : ℝ) * (gaussNormMean k * Real.Gamma ((k : ℝ) / 2)) =
      (k : ℝ) * (√2 * Real.Gamma (((k : ℝ) + 1) / 2)) := by
    have h2' : 2 * ((k : ℝ) / 2 * Real.Gamma ((k : ℝ) / 2) * gaussNormMean k) =
        2 * ((k : ℝ) / √2 * Real.Gamma (((k : ℝ) + 1) / 2)) := congrArg (2 * ·) hreal
    have h3 : 2 * ((k : ℝ) / √2) = (k : ℝ) * √2 := by
      field_simp; linarith
    rw [show 2 * ((k : ℝ) / √2 * Real.Gamma (((k : ℝ) + 1) / 2)) =
      (2 * ((k : ℝ) / √2)) * Real.Gamma (((k : ℝ) + 1) / 2) by ring, h3] at h2'
    linarith
  exact mul_left_cancel₀ hk'.ne' h1

lemma gaussNormMean_pos {k : ℕ} (hk : 0 < k) : 0 < gaussNormMean k := by
  rw [gaussNormMean_eq_gamma hk]
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  positivity

/-- Exact recursion `a_k · a_{k + 1} = k` for all `k ≥ 1`.

Status: proved. -/
theorem gaussNormMean_mul_succ {k : ℕ} (hk : 0 < k) :
    gaussNormMean k * gaussNormMean (k + 1) = k := by
  rw [gaussNormMean_eq_gamma hk, gaussNormMean_eq_gamma (Nat.succ_pos k)]
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hcast : (((k + 1 : ℕ) : ℝ) + 1) / 2 = (k : ℝ) / 2 + 1 := by push_cast; ring
  have hcast2 : ((k + 1 : ℕ) : ℝ) / 2 = ((k : ℝ) + 1) / 2 := by push_cast; ring
  rw [hcast, hcast2, Real.Gamma_add_one (by positivity : ((k : ℝ) / 2) ≠ 0)]
  have hG1 : Real.Gamma ((k : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (((k : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  field_simp
  nlinarith

lemma gaussNormMean_add_two {k : ℕ} (hk : 0 < k) :
    gaussNormMean (k + 2) = (((k : ℝ) + 1) / k) * gaussNormMean k := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h1 := gaussNormMean_mul_succ hk
  have h2 := gaussNormMean_mul_succ (Nat.succ_pos k)
  have hpos := (gaussNormMean_pos (Nat.succ_pos k)).ne'
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h2
  have h3 : gaussNormMean (k + 1) * (gaussNormMean (k + 2) * k) =
      gaussNormMean (k + 1) * (((k : ℝ) + 1) * gaussNormMean k) := by
    calc gaussNormMean (k + 1) * (gaussNormMean (k + 2) * k)
        = (gaussNormMean (k + 1) * gaussNormMean (k + 2)) * k := by ring
      _ = ((k : ℝ) + 1) * (gaussNormMean k * gaussNormMean (k + 1)) := by rw [h2, h1]
      _ = gaussNormMean (k + 1) * (((k : ℝ) + 1) * gaussNormMean k) := by ring
  have h4 := mul_left_cancel₀ hpos h3
  field_simp; linarith

/-! ### Elementary rational upper bound and monotonicity of `√k - a_k` -/

/-- Auxiliary rational upper bound `b(k) = k - 1/2 + 1/(7k)` on `a_k²`. -/
private noncomputable def ratBound (k : ℕ) : ℝ :=
  (k : ℝ) - 1 / 2 + 1 / (7 * (k : ℝ))

private lemma ratBound_pos {k : ℕ} (hk : 0 < k) : 0 < ratBound k := by
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  unfold ratBound
  have h1 : 0 < 1 / (7 * (k : ℝ)) := by positivity
  linarith

private lemma ratBound_ratio_le {k : ℕ} (hk : 0 < k) :
    ratBound (k + 2) ≤ (((k : ℝ) + 1) / k) ^ 2 * ratBound k := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hcast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  unfold ratBound
  rw [hcast]
  have hdiff : (((k : ℝ) + 1) / k) ^ 2 * ((k : ℝ) - 1 / 2 + 1 / (7 * k)) -
      ((k : ℝ) + 2 - 1 / 2 + 1 / (7 * ((k : ℝ) + 2))) =
      ((k : ℝ) - 2) ^ 2 / (14 * (k : ℝ) ^ 3 * ((k : ℝ) + 2)) := by
    field_simp; ring
  have hnonneg : 0 ≤ ((k : ℝ) - 2) ^ 2 / (14 * (k : ℝ) ^ 3 * ((k : ℝ) + 2)) := by positivity
  linarith

/-- Sharp rational upper bound `a_k² ≤ k - 1/2 + 1/(7k)` for all `k ≥ 1`.

Status: proved. -/
theorem gaussNormMean_sq_le_rat {k : ℕ} (hk : 0 < k) :
    gaussNormMean k ^ 2 ≤ (k : ℝ) - 1 / 2 + 1 / (7 * (k : ℝ)) := by
  change gaussNormMean k ^ 2 ≤ ratBound k
  have hstep : ∀ j : ℕ, 0 < j →
      gaussNormMean j ^ 2 / ratBound j ≤ gaussNormMean (j + 2) ^ 2 / ratBound (j + 2) := by
    intro j hj
    have hj' : (0 : ℝ) < j := Nat.cast_pos.2 hj
    have hbj := ratBound_pos hj
    have hbj2 := ratBound_pos (Nat.add_pos_left hj 2)
    rw [gaussNormMean_add_two hj, mul_pow, div_le_div_iff₀ hbj hbj2]
    have hr := ratBound_ratio_le hj
    have ha0 : 0 ≤ gaussNormMean j ^ 2 := sq_nonneg _
    nlinarith
  have hind : ∀ m : ℕ, gaussNormMean k ^ 2 / ratBound k ≤
      gaussNormMean (k + 2 * m) ^ 2 / ratBound (k + 2 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hpos : 0 < k + 2 * m := Nat.add_pos_left hk _
      have heq : k + 2 * (m + 1) = (k + 2 * m) + 2 := by omega
      rw [heq]
      exact ih.trans (hstep _ hpos)
  have hle_one : gaussNormMean k ^ 2 / ratBound k ≤ 1 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (4 * ε))
    set n := k + 2 * m
    have hn : 1 ≤ n := by omega
    have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    have h1 := hind m
    have h2 : gaussNormMean n ^ 2 ≤ n := by
      have h := gaussNormMean_le_sqrt n
      have h0 := gaussNormMean_nonneg n
      calc gaussNormMean n ^ 2 ≤ √(n : ℝ) ^ 2 := pow_le_pow_left₀ h0 h 2
        _ = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have h3 : (n : ℝ) - 1 / 2 < ratBound n := by
      unfold ratBound
      have : 0 < 1 / (7 * (n : ℝ)) := by positivity
      linarith
    have h4 : gaussNormMean n ^ 2 / ratBound n ≤ (n : ℝ) / ((n : ℝ) - 1 / 2) := by
      calc gaussNormMean n ^ 2 / ratBound n
          ≤ (n : ℝ) / ratBound n := div_le_div_of_nonneg_right h2 (ratBound_pos (by omega)).le
        _ ≤ (n : ℝ) / ((n : ℝ) - 1 / 2) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by linarith) h3.le
    have h5 : (n : ℝ) / ((n : ℝ) - 1 / 2) ≤ 1 + ε := by
      have hden : 0 < (n : ℝ) - 1 / 2 := by linarith
      rw [div_le_iff₀ hden]
      have hn_ge : (2 * (m : ℝ) : ℝ) + 1 ≤ n := by
        have : (2 * m + 1 : ℕ) ≤ n := by omega
        exact_mod_cast this
      have hm_lt : 1 / 2 < 2 * ε * (m : ℝ) := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ε)] at hm
        linarith
      nlinarith
    linarith
  have hbk := ratBound_pos hk
  exact (div_le_one hbk).1 hle_one

/-- Monotonicity step: `√(k + 1) - a_{k + 1} ≤ √k - a_k` for every `k ≥ 1`.

Status: proved. -/
theorem sqrt_sub_gaussNormMean_succ_le {k : ℕ} (hk : 0 < k) :
    √((k + 1 : ℕ) : ℝ) - gaussNormMean (k + 1) ≤ √(k : ℝ) - gaussNormMean k := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  set b := ratBound k
  have hb0 : 0 < b := ratBound_pos hk
  have hsb : 0 < √b := Real.sqrt_pos.2 hb0
  have ha0 : 0 < gaussNormMean k := gaussNormMean_pos hk
  have ha_le : gaussNormMean k ≤ √b := by
    rw [Real.le_sqrt ha0.le hb0.le]
    exact gaussNormMean_sq_le_rat hk
  have hdiff_ge : (k - b) / √b ≤ gaussNormMean (k + 1) - gaussNormMean k := by
    have hrec : gaussNormMean (k + 1) = (k : ℝ) / gaussNormMean k := by
      rw [eq_div_iff ha0.ne', mul_comm]; exact gaussNormMean_mul_succ hk
    rw [hrec]
    have h1 : (k : ℝ) / √b ≤ (k : ℝ) / gaussNormMean k :=
      div_le_div_of_nonneg_left hk'.le ha0 ha_le
    have h2 : (k - b) / √b = (k : ℝ) / √b - √b := by
      have hsq : √b * √b = b := Real.mul_self_sqrt hb0.le
      field_simp; linarith
    linarith
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  suffices h : √((k : ℝ) + 1) - √(k : ℝ) ≤ (k - b) / √b by linarith
  rw [le_div_iff₀ hsb]
  have hkb : 0 < (k : ℝ) - b := by
    change 0 < (k : ℝ) - ((k : ℝ) - 1 / 2 + 1 / (7 * (k : ℝ)))
    have h7 : 1 / (7 * (k : ℝ)) ≤ 1 / 7 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hd0 : 0 ≤ √((k : ℝ) + 1) - √(k : ℝ) :=
    sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith))
  suffices hsq : b * (√((k : ℝ) + 1) - √(k : ℝ)) ^ 2 ≤ ((k : ℝ) - b) ^ 2 by
    have h1 : ((√((k : ℝ) + 1) - √(k : ℝ)) * √b) ^ 2 ≤ ((k : ℝ) - b) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hb0.le]; linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (mul_nonneg hd0 hsb.le), Real.sqrt_sq hkb.le] at h2
  have hexp : (√((k : ℝ) + 1) - √(k : ℝ)) ^ 2 =
      2 * (k : ℝ) + 1 - 2 * √((k : ℝ) * ((k : ℝ) + 1)) := by
    have h1 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1)
    have h2 := Real.sq_sqrt hk'.le
    have h3 : √((k : ℝ) + 1) * √(k : ℝ) = √((k : ℝ) * ((k : ℝ) + 1)) := by
      rw [mul_comm, ← Real.sqrt_mul hk'.le]
    nlinarith
  rw [hexp]
  suffices hrad : b * (2 * (k : ℝ) + 1) - ((k : ℝ) - b) ^ 2 ≤
      2 * b * √((k : ℝ) * ((k : ℝ) + 1)) by linarith
  set rhs := b * (2 * (k : ℝ) + 1) - ((k : ℝ) - b) ^ 2
  rcases le_or_gt rhs 0 with hrhs | hrhs
  · exact hrhs.trans (by positivity)
  have hpoly : 0 ≤ 4 * b ^ 2 * ((k : ℝ) * ((k : ℝ) + 1)) - rhs ^ 2 := by
    set m : ℝ := (k : ℝ) - 1
    have hm : 0 ≤ m := by linarith
    have hkm : (k : ℝ) = m + 1 := by ring
    have hid : 4 * b ^ 2 * ((k : ℝ) * ((k : ℝ) + 1)) - rhs ^ 2 =
        (16464 * m ^ 5 + 58359 * m ^ 4 + 82124 * m ^ 3 +
          56994 * m ^ 2 + 19180 * m + 2399) / (38416 * (k : ℝ) ^ 4) := by
      simp only [rhs, b, ratBound]
      rw [hkm]
      have hne : m + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hid]
    positivity
  have hsq2 : rhs ^ 2 ≤ (2 * b * √((k : ℝ) * ((k : ℝ) + 1))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have h3 := Real.sqrt_le_sqrt hsq2
  rwa [Real.sqrt_sq hrhs.le, Real.sqrt_sq (by positivity)] at h3

/-- For `1 ≤ d ≤ P`, `√P - √d ≤ a_P - a_d`, i.e., `k ↦ √k - a_k` is antitone on `k ≥ 1`.

Reference: Vershynin (2012), Theorem 5.32; Gordon (1985).

Status: proved. -/
theorem gaussNormMean_sub_ge {P d : ℕ} (hd : 0 < d) (hdP : d ≤ P) :
    √(P : ℝ) - √(d : ℝ) ≤ gaussNormMean P - gaussNormMean d := by
  suffices h : √(P : ℝ) - gaussNormMean P ≤ √(d : ℝ) - gaussNormMean d by linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hdP
  clear hdP
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 0 < d + m := Nat.add_pos_left hd m
    have hstep := sqrt_sub_gaussNormMean_succ_le hpos
    have hcast : d + (m + 1) = (d + m) + 1 := by omega
    rw [hcast]
    exact hstep.trans ih

end BayesEIVR.Gordon
