import BayesEIVR.Model
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gaussian integrals

Paper: Appendix A, the Gaussian-integral facts used for the coefficient integrals: the chi-square
tail `χ²_d(x) = P{χ²_d > x}` and the density form of a Gaussian tail integral, the volume
`|B_d| = π^{d/2} / Γ(d/2 + 1)` of the unit ball with the bounds `|B_d| ≤ 2 π^{d/2}` and
`|B_d| ≤ (2π)^{d/2}`, the Gaussian integral of a positive definite quadratic form with a linear
term, the fourth moment `E‖h‖⁴ = (tr Σ)² + 2 tr Σ²` of `h ∼ N(0, Σ)`, and the Chernoff bound
`χ²_d(4d) ≤ (4 e^{-3})^{d/2} < 1/2`.

Vectors are functions `ι → ℝ` on a finite index type with Lebesgue measure `volume`
(the product measure), Euclidean squared norm `sqNorm`, dot product `⬝ᵥ` and matrix action `*ᵥ`;
the dimension is `d = Fintype.card ι`. The chi-square tail is defined through the product of `d`
standard normal laws; its density form is proved by identifying that product with the measure of
density `(2π)^{-d/2} exp(-‖z‖²/2)` and scaling. The quadratic-form integrals diagonalize `A` by the
spectral theorem, change variables `x = M y` with `Mᵀ A M = 1` (the Jacobian is `|det M| =
(det A)^{-1/2}`), complete the square by a translation, and evaluate the one-dimensional moments
`∫ t^{2k} e^{-t²/2} dt = √(2π) · (1, 1, 3)` for `k = 0, 1, 2` through the Gamma function.
-/

open MeasureTheory ProbabilityTheory Real Set

namespace BayesEIVR

section Prelim

variable {ι : Type*} [Fintype ι]

private lemma exp_sqNorm_prod (c : ℝ) (b : ι → ℝ) :
    Real.exp (-c * sqNorm b) = ∏ i, Real.exp (-c * b i ^ 2) := by
  rw [← Real.exp_sum]; congr 1; unfold sqNorm; rw [Finset.mul_sum]

private lemma integrable_exp_sqNorm {c : ℝ} (hc : 0 < c) :
    Integrable (fun b : ι → ℝ ↦ Real.exp (-c * sqNorm b)) := by
  have h := Integrable.fintype_prod (f := fun (_ : ι) (x : ℝ) ↦ Real.exp (-c * x ^ 2))
    (μ := fun _ ↦ volume) (fun _ ↦ integrable_exp_neg_mul_sq hc)
  rw [← volume_pi] at h
  simpa only [exp_sqNorm_prod] using h

private lemma integral_exp_sqNorm (c : ℝ) :
    ∫ b : ι → ℝ, Real.exp (-c * sqNorm b) = Real.sqrt (Real.pi / c) ^ Fintype.card ι := by
  simp_rw [exp_sqNorm_prod]
  rw [integral_fintype_prod_volume_eq_prod (fun _ x ↦ Real.exp (-c * x ^ 2))]
  simp_rw [integral_gaussian, Finset.prod_const, Finset.card_univ]

/-- The standard Gaussian density `(2π)^{-d/2} exp(-‖z‖²/2)` on `ι → ℝ`. -/
private noncomputable def gaussDens (z : ι → ℝ) : ℝ :=
  (Real.sqrt (2 * π))⁻¹ ^ Fintype.card ι * Real.exp (-(1 / 2) * sqNorm z)

private lemma gaussDens_eq_prod (z : ι → ℝ) :
    gaussDens z = ∏ i, gaussianPDFReal 0 1 (z i) := by
  simp only [gaussDens, gaussianPDFReal, exp_sqNorm_prod, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, NNReal.coe_one, mul_one, sub_zero]
  congr 1; congr 1; ext i; congr 1; ring

private lemma gaussDens_nonneg (z : ι → ℝ) : 0 ≤ gaussDens z := by
  unfold gaussDens; positivity

private lemma integrable_gaussDens : Integrable (gaussDens : (ι → ℝ) → ℝ) :=
  (integrable_exp_sqNorm (ι := ι) (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

/-- The product of standard normal laws has the standard Gaussian density. -/
private lemma pi_gaussianReal_eq :
    Measure.pi (fun _ : ι ↦ gaussianReal 0 1) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (gaussDens z)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hS : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal
    integrable_gaussDens.integrableOn (ae_of_all _ gaussDens_nonneg)]
  simp_rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ setIntegral_nonneg (hs i)
    (fun x _ ↦ gaussianPDFReal_nonneg _ _ _))]
  congr 1
  rw [← integral_indicator hS]
  have : (univ.pi s).indicator gaussDens =
      fun z : ι → ℝ ↦ ∏ i, (s i).indicator (gaussianPDFReal 0 1) (z i) := by
    ext z
    by_cases hz : z ∈ univ.pi s
    · rw [indicator_of_mem hz, gaussDens_eq_prod]
      exact Finset.prod_congr rfl fun i _ ↦ (indicator_of_mem (hz i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hz]
      simp only [mem_pi, mem_univ, true_implies, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [this, volume_pi, integral_fintype_prod_eq_prod]
  simp_rw [integral_indicator (hs _)]

/-- The Gaussian probability of a measurable set as an integral of the density. -/
private lemma pi_gaussianReal_toReal {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    ((Measure.pi fun _ : ι ↦ gaussianReal 0 1) A).toReal = ∫ z in A, gaussDens z := by
  rw [pi_gaussianReal_eq, withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal
    integrable_gaussDens.integrableOn (ae_of_all _ gaussDens_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hA fun z _ ↦ gaussDens_nonneg z)]

end Prelim

/-- The chi-square upper tail `χ²_d(x) = P{χ²_d > x}`: the probability, under `d` independent
standard normal coordinates, that the squared Euclidean norm exceeds `x` (Appendix A). -/
noncomputable def chiSqTail (d : ℕ) (x : ℝ) : ℝ :=
  ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) {z | x < sqNorm z}).toReal

/-- `χ²_d(x) ≥ 0` (Appendix A).

Status: proved. -/
theorem chiSqTail_nonneg (d : ℕ) (x : ℝ) : 0 ≤ chiSqTail d x := ENNReal.toReal_nonneg

/-- `χ²_d(x) ≤ 1`: a probability (Appendix A).

Status: proved. -/
theorem chiSqTail_le_one (d : ℕ) (x : ℝ) : chiSqTail d x ≤ 1 := by
  unfold chiSqTail
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

/-- `x ↦ χ²_d(x)` is antitone (Appendix A).

Status: proved. -/
theorem chiSqTail_antitone (d : ℕ) : Antitone (chiSqTail d) := by
  intro x y hxy
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun z (hz : y < sqNorm z) ↦ (show x < sqNorm z from lt_of_le_of_lt hxy hz))

section Density

variable {ι : Type*} [Fintype ι]

private lemma measurableSet_lt_sqNorm (x : ℝ) : MeasurableSet {z : ι → ℝ | x < sqNorm z} :=
  measurableSet_lt measurable_const continuous_sqNorm.measurable

private lemma pi_gaussianReal_tail (x : ℝ) :
    ((Measure.pi fun _ : ι ↦ gaussianReal 0 1) {z | x < sqNorm z}).toReal =
      chiSqTail (Fintype.card ι) x := by
  unfold chiSqTail
  have h := measurePreserving_piCongrLeft (fun _ : ι ↦ gaussianReal 0 1)
    (Fintype.equivFin ι).symm
  rw [← h.measure_preimage (measurableSet_lt_sqNorm x).nullMeasurableSet]
  congr 2
  ext z
  simp only [mem_preimage, mem_ofPred_eq, sqNorm]
  rw [← (Fintype.equivFin ι).symm.sum_comp]
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

private lemma sqNorm_smul' (a : ℝ) (z : ι → ℝ) : sqNorm (a • z) = a ^ 2 * sqNorm z := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext; ring

private lemma exp_div_eq (c s : ℝ) : -s / (2 * c) = -(1 / (2 * c)) * s := by ring

/-- Integrability of `exp(-‖b‖²/(2c))` on `ℝ^d`, `c > 0` (Appendix A, density form).

Status: proved. -/
theorem integrable_exp_neg_sqNorm_div {c : ℝ} (hc : 0 < c) :
    Integrable (fun b : ι → ℝ ↦ Real.exp (-(sqNorm b) / (2 * c))) := by
  simp_rw [exp_div_eq c]
  exact integrable_exp_sqNorm (by positivity)

/-- The full Gaussian integral `∫ exp(-‖b‖²/(2c)) db = (2πc)^{d/2}`, `c > 0` (Appendix A).

Status: proved. -/
theorem integral_exp_neg_sqNorm_div {c : ℝ} (hc : 0 < c) :
    ∫ b : ι → ℝ, Real.exp (-(sqNorm b) / (2 * c)) = Real.sqrt (2 * π * c) ^ Fintype.card ι := by
  simp_rw [exp_div_eq c]
  rw [integral_exp_sqNorm]
  congr 2; field_simp

/-- Integrability of `exp(-‖b‖²/(2c))` on `{‖b‖² > R}` (Appendix A, density form).

Status: proved. -/
theorem integrableOn_exp_neg_sqNorm_div {c : ℝ} (hc : 0 < c) (R : ℝ) :
    IntegrableOn (fun b : ι → ℝ ↦ Real.exp (-(sqNorm b) / (2 * c))) {b | R < sqNorm b} :=
  (integrable_exp_neg_sqNorm_div hc).integrableOn

/-- Density form of the chi-square tail (Appendix A): for `c > 0` and `R ∈ ℝ`,
`∫_{‖b‖² > R} exp(-‖b‖²/(2c)) db = (2πc)^{d/2} χ²_d(R/c)` with `d = |ι|`.

Status: proved. -/
theorem setIntegral_exp_neg_sqNorm_div {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∫ b in {b : ι → ℝ | R < sqNorm b}, Real.exp (-(sqNorm b) / (2 * c)) =
      Real.sqrt (2 * π * c) ^ Fintype.card ι * chiSqTail (Fintype.card ι) (R / c) := by
  set A : Set (ι → ℝ) := {b | R < sqNorm b}
  set B : Set (ι → ℝ) := {z | R / c < sqNorm z}
  have hscale := Measure.integral_comp_smul (volume : Measure (ι → ℝ))
    (A.indicator fun b ↦ Real.exp (-(sqNorm b) / (2 * c))) (Real.sqrt c)
  have hpt : ∀ z, A.indicator (fun b ↦ Real.exp (-(sqNorm b) / (2 * c))) (Real.sqrt c • z) =
      B.indicator (fun z ↦ Real.exp (-(1 / 2) * sqNorm z)) z := by
    intro z
    have hs : sqNorm (Real.sqrt c • z) = c * sqNorm z := by
      rw [sqNorm_smul', Real.sq_sqrt hc.le]
    by_cases hz : z ∈ B
    · have : Real.sqrt c • z ∈ A := by
        change R < sqNorm _; rw [hs]; exact (div_lt_iff₀' hc).1 hz
      rw [indicator_of_mem this, indicator_of_mem hz, hs]; congr 1; field_simp
    · have : Real.sqrt c • z ∉ A := by
        intro h; apply hz; change R / c < sqNorm z
        have h' : R < sqNorm _ := h; rw [hs] at h'; exact (div_lt_iff₀' hc).2 h'
      rw [indicator_of_notMem this, indicator_of_notMem hz]
  simp_rw [hpt] at hscale
  rw [Module.finrank_fintype_fun_eq_card, integral_indicator (measurableSet_lt_sqNorm _),
    integral_indicator (measurableSet_lt_sqNorm _)] at hscale
  have hB : ∫ z in B, Real.exp (-(1 / 2) * sqNorm z) =
      Real.sqrt (2 * π) ^ Fintype.card ι * chiSqTail (Fintype.card ι) (R / c) := by
    rw [← pi_gaussianReal_tail, pi_gaussianReal_toReal (measurableSet_lt_sqNorm _)]
    simp only [gaussDens]
    rw [integral_const_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow,
      one_mul]
  have hsc : 0 < Real.sqrt c ^ Fintype.card ι := by positivity
  rw [hB, abs_of_pos (inv_pos.2 hsc), smul_eq_mul] at hscale
  rw [Real.sqrt_mul (by positivity), mul_pow]
  field_simp at hscale ⊢
  linarith

/-- Density form of the chi-square tail with the power written as `(2πc)^{d/2}` (Appendix A).

Status: proved. -/
theorem setIntegral_exp_neg_sqNorm_div_rpow {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∫ b in {b : ι → ℝ | R < sqNorm b}, Real.exp (-(sqNorm b) / (2 * c)) =
      (2 * π * c) ^ ((Fintype.card ι : ℝ) / 2) * chiSqTail (Fintype.card ι) (R / c) := by
  rw [setIntegral_exp_neg_sqNorm_div hc, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  congr 2; ring

end Density

/-- Volume of the unit ball of `ℝ^d`, `|B_d| = π^{d/2} / Γ(d/2 + 1)` (Appendix A). -/
noncomputable def ballVol (d : ℕ) : ℝ := π ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)

/-- `|B_d| > 0` (Appendix A).

Status: proved. -/
theorem ballVol_pos (d : ℕ) : 0 < ballVol d :=
  div_pos (Real.rpow_pos_of_pos pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

/-- Ball volume (Appendix A): for `R ≥ 0`, `vol{b ∈ ℝ^d : ‖b‖² ≤ R²} = |B_d| R^d`, `d = |ι|`.

Status: proved. -/
theorem volume_sqNorm_le {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 ≤ R) :
    volume {b : ι → ℝ | sqNorm b ≤ R ^ 2} =
      ENNReal.ofReal (ballVol (Fintype.card ι) * R ^ Fintype.card ι) := by
  rcases isEmpty_or_nonempty ι with h | h
  · have : {b : ι → ℝ | sqNorm b ≤ R ^ 2} = univ := by
      ext b; simp only [sqNorm, Finset.univ_eq_empty, Finset.sum_empty, mem_ofPred_eq,
        mem_univ, iff_true]; positivity
    rw [this, volume_pi, Measure.pi_of_empty, measure_univ, Fintype.card_eq_zero]
    simp [ballVol]
  · have hpre : (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ⁻¹' Metric.closedBall 0 R =
        {b | sqNorm b ≤ R ^ 2} := by
      ext b
      simp only [mem_preimage, mem_closedBall_zero_iff, mem_ofPred_eq]
      rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero, EuclideanSpace.norm_sq_eq]
      simp [sqNorm, Real.norm_eq_abs, sq_abs]
    rw [← hpre, (PiLp.volume_preserving_toLp ι).measure_preimage
      measurableSet_closedBall.nullMeasurableSet, EuclideanSpace.volume_closedBall,
      ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold ballVol
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast pi_pos.le,
      show (1 / 2 : ℝ) * (Fintype.card ι) = (Fintype.card ι) / 2 by ring]
    ring

private lemma one_le_Gamma_of_ne_one {d : ℕ} (hd : d ≠ 1) :
    1 ≤ Real.Gamma ((d : ℝ) / 2 + 1) := by
  rcases Nat.lt_or_ge d 2 with h | h
  · have : d = 0 := by omega
    subst this; simp
  · have h2 : (2 : ℝ) ≤ (d : ℝ) / 2 + 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast h
      linarith
    calc (1 : ℝ) = Real.Gamma 2 := Real.Gamma_two.symm
      _ ≤ _ := Real.Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 h2) h2

/-- `|B_1| = 2` (Appendix A).

Status: proved. -/
theorem ballVol_one : ballVol 1 = 2 := by
  unfold ballVol
  rw [show ((1 : ℕ) : ℝ) / 2 + 1 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, Nat.cast_one, ← Real.sqrt_eq_rpow]
  have : 0 < Real.sqrt π := Real.sqrt_pos.2 pi_pos
  field_simp

private lemma ballVol_le_rpow_of_ne_one {d : ℕ} (hd : d ≠ 1) : ballVol d ≤ π ^ ((d : ℝ) / 2) :=
  div_le_self (Real.rpow_pos_of_pos pi_pos _).le (one_le_Gamma_of_ne_one hd)

/-- `|B_d| ≤ 2 π^{d/2}` for every `d` (Appendix A: `Γ ≥ 1` on `[2, ∞)` and `|B_1| = 2`).

Status: proved. -/
theorem ballVol_le_two_mul (d : ℕ) : ballVol d ≤ 2 * π ^ ((d : ℝ) / 2) := by
  by_cases hd : d = 1
  · subst hd
    rw [ballVol_one]
    have : 1 ≤ π ^ (((1 : ℕ) : ℝ) / 2) := Real.one_le_rpow (by linarith [two_le_pi]) (by positivity)
    linarith
  · have := ballVol_le_rpow_of_ne_one hd
    have := (Real.rpow_pos_of_pos pi_pos ((d : ℝ) / 2)).le
    linarith

/-- `|B_d| ≤ (2π)^{d/2}` (Appendix A), for every `d` (the paper needs `d ≥ 1`; `d = 0` is an
equality).

Status: proved. -/
theorem ballVol_le_two_pi_rpow (d : ℕ) : ballVol d ≤ (2 * π) ^ ((d : ℝ) / 2) := by
  by_cases hd : d = 1
  · subst hd
    rw [ballVol_one, Nat.cast_one, ← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num)]
    all_goals nlinarith [two_le_pi]
  · refine (ballVol_le_rpow_of_ne_one hd).trans ?_
    exact Real.rpow_le_rpow pi_pos.le (by linarith [pi_pos]) (by positivity)
private lemma chernoff_const {u : ℝ} (hu : u < 1 / 2) :
    (Real.sqrt (2 * π))⁻¹ * Real.sqrt (π / (1 / 2 - u)) = (1 - 2 * u) ^ (-(1 : ℝ) / 2) := by
  have h1 : 0 < 1 - 2 * u := by linarith
  have h2 : π / (1 / 2 - u) = 2 * π / (1 - 2 * u) := by
    have : (1 / 2 - u) ≠ 0 := by linarith
    field_simp
  rw [h2, Real.sqrt_div (by positivity), neg_div, Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow]
  have : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
  have : 0 < Real.sqrt (1 - 2 * u) := Real.sqrt_pos.2 h1
  field_simp

/-- Chernoff bound for the chi-square tail (Appendix A): for `0 < u < 1/2` and every `x`,
`χ²_d(x) ≤ (1 - 2u)^{-d/2} e^{-ux}`. It holds for every `d`, including `d = 0`.

Status: proved. -/
theorem chiSqTail_le_chernoff (d : ℕ) {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 2) (x : ℝ) :
    chiSqTail d x ≤ (1 - 2 * u) ^ (-(d : ℝ) / 2) * Real.exp (-u * x) := by
  have h := pi_gaussianReal_tail (ι := Fin d) x
  rw [Fintype.card_fin] at h
  rw [← h, pi_gaussianReal_toReal (measurableSet_lt_sqNorm x),
    ← integral_indicator (measurableSet_lt_sqNorm x)]
  set K : ℝ := (Real.sqrt (2 * π))⁻¹ ^ d * Real.exp (-u * x)
  have hg : ∀ z : Fin d → ℝ, gaussDens z * Real.exp (u * (sqNorm z - x)) =
      K * Real.exp (-(1 / 2 - u) * sqNorm z) := by
    intro z
    simp only [K, gaussDens, Fintype.card_fin, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hint : Integrable fun z : Fin d → ℝ ↦ gaussDens z * Real.exp (u * (sqNorm z - x)) := by
    simp_rw [hg]
    exact (integrable_exp_sqNorm (by linarith)).const_mul _
  calc ∫ z, {z : Fin d → ℝ | x < sqNorm z}.indicator gaussDens z
      ≤ ∫ z, gaussDens z * Real.exp (u * (sqNorm z - x)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ ?_) hint (ae_of_all _ fun z ↦ ?_)
        · exact indicator_nonneg (fun z _ ↦ gaussDens_nonneg z) z
        · by_cases hz : z ∈ {z : Fin d → ℝ | x < sqNorm z}
          · rw [indicator_of_mem hz]
            have : x < sqNorm z := hz
            exact le_mul_of_one_le_right (gaussDens_nonneg z)
              (Real.one_le_exp (by nlinarith))
          · rw [indicator_of_notMem hz]
            exact mul_nonneg (gaussDens_nonneg z) (Real.exp_pos _).le
    _ = (1 - 2 * u) ^ (-(d : ℝ) / 2) * Real.exp (-u * x) := by
        simp_rw [hg]
        rw [integral_const_mul, integral_exp_sqNorm, Fintype.card_fin]
        simp only [K]
        rw [mul_comm _ (Real.exp _), mul_assoc, ← mul_pow, chernoff_const hu,
          ← Real.rpow_mul_natCast (by linarith), mul_comm]
        congr 2; ring

/-- `χ²_d(4d) ≤ (4 e^{-3})^{d/2}` (Appendix A; the Chernoff bound with `u = 3/8`).

Status: proved. -/
theorem chiSqTail_four_mul_le (d : ℕ) :
    chiSqTail d (4 * d) ≤ (4 * Real.exp (-3)) ^ ((d : ℝ) / 2) := by
  refine (chiSqTail_le_chernoff d (u := 3 / 8) (by norm_num) (by norm_num) _).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul,
    show (1 : ℝ) - 2 * (3 / 8) = 4⁻¹ by norm_num, Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num), neg_div, neg_neg]
  congr 2; ring

/-- `χ²_d(4d) < 1/2` for `d ≥ 1` (Appendix A: `(4 e^{-3})^{d/2} ≤ (4 e^{-3})^{1/2} < 1/2`).

Status: proved. -/
theorem chiSqTail_four_mul_lt_half {d : ℕ} (hd : 1 ≤ d) : chiSqTail d (4 * d) < 1 / 2 := by
  have he : Real.exp 3 > 16 := by
    have h1 := Real.exp_one_gt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by gcongr
    rw [this]; norm_num at h2 ⊢; linarith
  have hpos : 0 < 4 * Real.exp (-3) := by positivity
  have hsmall : 4 * Real.exp (-3) < 1 / 4 := by
    rw [Real.exp_neg]
    rw [← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]; linarith
  refine (chiSqTail_four_mul_le d).trans_lt ?_
  calc (4 * Real.exp (-3)) ^ ((d : ℝ) / 2) ≤ (4 * Real.exp (-3)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hpos (by linarith)
          (by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
              linarith)
    _ < 1 / 2 := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]; linarith

section Moments

/-- The one-dimensional moment integrand `t^{2n} exp(-t²/2)`. -/
private noncomputable def gmom (n : ℕ) (t : ℝ) : ℝ :=
  t ^ (2 * n) * Real.exp (-(1 / 2) * t ^ 2)

private lemma integrable_gmom (n : ℕ) : Integrable (gmom n) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    (s := ((2 * n : ℕ) : ℝ)) (by have : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
  unfold gmom
  simpa only [Real.rpow_natCast] using h

private lemma integral_gmom_half (n : ℕ) :
    ∫ t, gmom n t = 2 * ((1 / 2 : ℝ) ^ (-((2 * n : ℕ) + 1 : ℝ) / 2) * (1 / 2) *
      Real.Gamma (((2 * n : ℕ) + 1 : ℝ) / 2)) := by
  have h : ∀ t, gmom n t = (fun x ↦ x ^ (2 * n) * Real.exp (-(1 / 2) * x ^ 2)) |t| := by
    intro t
    simp only [gmom, sq_abs, pow_mul]
  rw [integral_congr_ae (ae_of_all _ h),
    integral_comp_abs (f := fun x ↦ x ^ (2 * n) * Real.exp (-(1 / 2) * x ^ 2)),
    ← integral_rpow_mul_exp_neg_mul_rpow two_pos
      (by have : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
      (by norm_num : (0 : ℝ) < 1 / 2)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [Real.rpow_natCast, Real.rpow_two]

private lemma sqrt_two_pi : Real.sqrt (2 * π) = Real.sqrt 2 * Real.sqrt π :=
  Real.sqrt_mul (by norm_num) _

private lemma integral_gmom_zero : ∫ t, gmom 0 t = Real.sqrt (2 * π) := by
  simp only [gmom, mul_zero, pow_zero, one_mul]
  rw [integral_gaussian]; congr 1; field_simp

private lemma two_rpow_half : (2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm

private lemma Gamma_three_halves : Real.Gamma (3 / 2) = Real.sqrt π / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]; ring

private lemma integral_gmom_one : ∫ t, gmom 1 t = Real.sqrt (2 * π) := by
  rw [integral_gmom_half]
  rw [show (((2 * 1 : ℕ) : ℝ) + 1) / 2 = 3 / 2 by norm_num,
    show -(((2 * 1 : ℕ) : ℝ) + 1) / 2 = -(1 + 1 / 2) by norm_num,
    Gamma_three_halves, one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
    neg_neg, Real.rpow_add (by norm_num), Real.rpow_one, ← one_div, two_rpow_half, sqrt_two_pi]
  ring

private lemma integral_gmom_two : ∫ t, gmom 2 t = 3 * Real.sqrt (2 * π) := by
  rw [integral_gmom_half]
  rw [show (((2 * 2 : ℕ) : ℝ) + 1) / 2 = 3 / 2 + 1 by norm_num,
    show -(((2 * 2 : ℕ) : ℝ) + 1) / 2 = -(2 + 1 / 2) by norm_num,
    Real.Gamma_add_one (by norm_num),
    Gamma_three_halves, one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
    neg_neg, Real.rpow_add (by norm_num), ← one_div, two_rpow_half, sqrt_two_pi]
  rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  ring

private lemma integral_gmom_le_two {n : ℕ} (hn : n ≤ 2) :
    ∫ t, gmom n t = Real.sqrt (2 * π) * (if n = 2 then 3 else 1) := by
  interval_cases n
  · simp [integral_gmom_zero]
  · simp [integral_gmom_one]
  · simp [integral_gmom_two]; ring

end Moments

section Quadratic

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma map_mulVec_volume (M : Matrix ι ι ℝ) (hM : M.det ≠ 0) :
    ∃ e : (ι → ℝ) ≃ᵐ (ι → ℝ), (∀ y, e y = M *ᵥ y) ∧
      Measure.map e volume = ENNReal.ofReal |M.det⁻¹| • volume := by
  let hinv : Invertible M := M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 hM)
  let L := M.toLinearEquiv' hinv
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) := L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : ∀ y, e y = M *ᵥ y := fun y ↦ rfl
  refine ⟨e, he, ?_⟩
  have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := Matrix.toLin' M)
    (by rwa [LinearMap.det_toLin'])
  rw [LinearMap.det_toLin'] at h
  rw [← h]
  congr 1

private lemma integral_comp_mulVec (M : Matrix ι ι ℝ) (hM : M.det ≠ 0) (f : (ι → ℝ) → ℝ) :
    ∫ x, f x = |M.det| * ∫ y, f (M *ᵥ y) := by
  obtain ⟨e, he, hmap⟩ := map_mulVec_volume M hM
  have h1 : ∫ y, f (M *ᵥ y) = ∫ y, f (e y) := by simp_rw [he]
  rw [h1, ← integral_map_equiv e f, hmap, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, ← mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.2 hM), one_mul]

private lemma integrable_comp_mulVec_iff (M : Matrix ι ι ℝ) (hM : M.det ≠ 0)
    (f : (ι → ℝ) → ℝ) : Integrable f ↔ Integrable (fun y ↦ f (M *ᵥ y)) := by
  obtain ⟨e, he, hmap⟩ := map_mulVec_volume M hM
  have h1 : (fun y ↦ f (M *ᵥ y)) = f ∘ e := by ext y; simp [he]
  rw [h1, ← integrable_map_equiv e f, hmap, integrable_smul_measure]
  · simpa using hM
  · exact ENNReal.ofReal_ne_top

private lemma exists_diag (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∃ M : Matrix ι ι ℝ, Mᵀ * A * M = 1 ∧
      Mᵀ * M = diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹) := by
  set U : Matrix ι ι ℝ := (hA.1.eigenvectorUnitary : Matrix ι ι ℝ)
  set ev := hA.1.eigenvalues
  have hspec : A = U * diagonal ev * Uᵀ := by
    have := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose] using this
  have hU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  have hev : ∀ i, 0 < ev i := hA.eigenvalues_pos
  set D : Matrix ι ι ℝ := diagonal (fun i ↦ (Real.sqrt (ev i))⁻¹)
  refine ⟨U * D, ?_, ?_⟩
  · rw [hspec, transpose_mul, diagonal_transpose]
    calc D * Uᵀ * (U * diagonal ev * Uᵀ) * (U * D)
        = D * (Uᵀ * U) * diagonal ev * (Uᵀ * U) * D := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hU, Matrix.mul_one, Matrix.mul_one]
        simp only [D, diagonal_mul_diagonal]
        rw [← diagonal_one]
        congr 1; ext i
        have := hev i
        have hs := Real.mul_self_sqrt this.le
        have : 0 < Real.sqrt (ev i) := Real.sqrt_pos.2 this
        field_simp
        linarith
  · rw [transpose_mul, diagonal_transpose]
    calc D * Uᵀ * (U * D) = D * (Uᵀ * U) * D := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hU, Matrix.mul_one]
        simp only [D, diagonal_mul_diagonal]
        congr 1; ext i
        have := hev i
        rw [← mul_inv, Real.mul_self_sqrt this.le]

omit [DecidableEq ι] in
private lemma dot_mulVec_left (M : Matrix ι ι ℝ) (y w : ι → ℝ) :
    (M *ᵥ y) ⬝ᵥ w = y ⬝ᵥ (Mᵀ *ᵥ w) := by
  rw [dotProduct_mulVec, vecMul_transpose]

omit [DecidableEq ι] in
private lemma dot_self_eq_sqNorm (y : ι → ℝ) : y ⬝ᵥ y = sqNorm y := by
  simp only [dotProduct, sqNorm, sq]

omit [DecidableEq ι] in
private lemma complete_square (z c : ι → ℝ) :
    -sqNorm (z + c) / 2 + c ⬝ᵥ (z + c) = sqNorm c / 2 + -(1 / 2) * sqNorm z := by
  have h1 : sqNorm (z + c) = sqNorm z + 2 * (c ⬝ᵥ z) + sqNorm c := by
    simp only [sqNorm, dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h2 : c ⬝ᵥ (z + c) = c ⬝ᵥ z + sqNorm c := by rw [dotProduct_add, dot_self_eq_sqNorm]
  rw [h1, h2]; ring

/-- Data of a positive definite matrix used by the change of variables `x = M y`. -/
private lemma posDef_data (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∃ M : Matrix ι ι ℝ, M.det ≠ 0 ∧ |M.det| = 1 / Real.sqrt A.det ∧ A⁻¹ = M * Mᵀ ∧
      (∀ y, (M *ᵥ y) ⬝ᵥ (A *ᵥ (M *ᵥ y)) = sqNorm y) ∧
      Mᵀ * M = diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹) := by
  obtain ⟨M, hMA, hMM⟩ := exists_diag A hA
  have hAdet := hA.det_pos
  have hdet : M.det ^ 2 * A.det = 1 := by
    have := congrArg Matrix.det hMA
    rw [det_mul, det_mul, det_transpose, det_one] at this
    linarith
  have hMdet : M.det ≠ 0 := by
    intro h; rw [h] at hdet; simp at hdet
  refine ⟨M, hMdet, ?_, ?_, ?_, hMM⟩
  · rw [← Real.sqrt_sq_eq_abs, show M.det ^ 2 = 1 / A.det by field_simp; linarith,
      Real.sqrt_div' _ hAdet.le, Real.sqrt_one]
  · apply Matrix.inv_eq_right_inv
    have h1 : Mᵀ * (A * M) = 1 := by rw [← Matrix.mul_assoc]; exact hMA
    have h2 : (A * M) * Mᵀ = 1 := mul_eq_one_comm.1 h1
    rw [← Matrix.mul_assoc]; exact h2
  · intro y
    rw [dot_mulVec_left, mulVec_mulVec, mulVec_mulVec, hMA, one_mulVec,
      dot_self_eq_sqNorm]

omit [DecidableEq ι] in
/-- Integrability of `exp(-xᵀAx/2 + cᵀx)` for positive definite `A` (Appendix A).

Status: proved. -/
theorem integrable_exp_quad_add_linear (A : Matrix ι ι ℝ) (hA : A.PosDef) (c : ι → ℝ) :
    Integrable fun x : ι → ℝ ↦ Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / 2 + c ⬝ᵥ x) := by
  classical
  obtain ⟨M, hMdet, -, -, hquad, -⟩ := posDef_data A hA
  rw [integrable_comp_mulVec_iff M hMdet]
  have hpt : ∀ y, Real.exp (-((M *ᵥ y) ⬝ᵥ (A *ᵥ (M *ᵥ y))) / 2 + c ⬝ᵥ (M *ᵥ y)) =
      (fun z ↦ Real.exp (sqNorm (Mᵀ *ᵥ c) / 2 + -(1 / 2) * sqNorm z)) (y - Mᵀ *ᵥ c) := by
    intro y
    simp only
    rw [← complete_square, sub_add_cancel, hquad, dotProduct_comm c, dot_mulVec_left,
      dotProduct_comm]
  have hint : Integrable fun z : ι → ℝ ↦
      Real.exp (sqNorm (Mᵀ *ᵥ c) / 2 + -(1 / 2) * sqNorm z) := by
    simp_rw [Real.exp_add]
    exact (integrable_exp_sqNorm (by norm_num)).const_mul _
  simp_rw [hpt]
  exact hint.comp_sub_right _

/-- Gaussian integral of a positive definite quadratic form with a linear term (Appendix A):
`∫ exp(-xᵀAx/2 + cᵀx) dx = (2π)^{d/2} (det A)^{-1/2} exp(cᵀA⁻¹c/2)`.

Status: proved. -/
theorem integral_exp_quad_add_linear (A : Matrix ι ι ℝ) (hA : A.PosDef) (c : ι → ℝ) :
    ∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / 2 + c ⬝ᵥ x) =
      Real.sqrt (2 * π) ^ Fintype.card ι / Real.sqrt A.det *
        Real.exp (c ⬝ᵥ (A⁻¹ *ᵥ c) / 2) := by
  obtain ⟨M, hMdet, habs, hinv, hquad, -⟩ := posDef_data A hA
  rw [integral_comp_mulVec M hMdet]
  set c' := Mᵀ *ᵥ c
  have hpt : ∀ y, Real.exp (-((M *ᵥ y) ⬝ᵥ (A *ᵥ (M *ᵥ y))) / 2 + c ⬝ᵥ (M *ᵥ y)) =
      Real.exp (-sqNorm y / 2 + c' ⬝ᵥ y) := by
    intro y
    rw [hquad, dotProduct_comm c, dot_mulVec_left, dotProduct_comm]
  simp_rw [hpt]
  rw [← integral_add_right_eq_self (μ := (volume : Measure (ι → ℝ)))
    (fun y ↦ Real.exp (-sqNorm y / 2 + c' ⬝ᵥ y)) c']
  simp_rw [complete_square, Real.exp_add]
  rw [integral_const_mul, integral_exp_sqNorm, habs]
  have hc' : sqNorm c' = c ⬝ᵥ (A⁻¹ *ᵥ c) := by
    rw [← dot_self_eq_sqNorm, dot_mulVec_left, transpose_transpose, mulVec_mulVec, ← hinv]
  rw [hc', show π / (1 / 2) = 2 * π by ring]
  ring

private lemma prod_pow_ite (y : ι → ℝ) (i : ι) :
    ∏ k, y k ^ (2 * (if k = i then 1 else 0)) = y i ^ 2 := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · simp

private lemma moment_prod (i j : ι) (y : ι → ℝ) :
    ∏ k, gmom ((if k = i then 1 else 0) + (if k = j then 1 else 0)) (y k) =
      y i ^ 2 * y j ^ 2 * Real.exp (-(1 / 2) * sqNorm y) := by
  simp only [gmom, Finset.prod_mul_distrib, mul_add, pow_add]
  rw [prod_pow_ite, prod_pow_ite, ← exp_sqNorm_prod]

private lemma prod_ite_three (i j : ι) :
    ∏ k : ι, (if (if k = i then 1 else 0) + (if k = j then 1 else 0) = 2 then (3 : ℝ) else 1) =
      if i = j then 3 else 1 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.2 (fun h ↦ absurd rfl h), Finset.prod_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  · simp only [hij, ite_false]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki; simp [hij]
    · simp only [hki, ite_false, zero_add]; split_ifs <;> simp_all

omit [Fintype ι] in
private lemma exponent_le_two (i j k : ι) :
    (if k = i then 1 else 0) + (if k = j then 1 else 0) ≤ 2 := by
  split_ifs <;> omega

omit [DecidableEq ι] in
private lemma integrable_term (i j : ι) :
    Integrable fun y : ι → ℝ ↦ y i ^ 2 * y j ^ 2 * Real.exp (-(1 / 2) * sqNorm y) := by
  classical
  simp_rw [← moment_prod]
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun k ↦ gmom ((if k = i then 1 else 0) +
    (if k = j then 1 else 0))) fun k ↦ integrable_gmom _

private lemma integral_term (i j : ι) :
    ∫ y : ι → ℝ, y i ^ 2 * y j ^ 2 * Real.exp (-(1 / 2) * sqNorm y) =
      Real.sqrt (2 * π) ^ Fintype.card ι * (if i = j then 3 else 1) := by
  simp_rw [← moment_prod]
  rw [volume_pi, integral_fintype_prod_eq_prod (fun k ↦ gmom ((if k = i then 1 else 0) +
    (if k = j then 1 else 0))), Finset.prod_congr rfl fun k _ ↦
      integral_gmom_le_two (exponent_le_two i j k), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, prod_ite_three]

private lemma double_sum (a : ι → ℝ) :
    ∑ i, ∑ j, a i * a j * (if i = j then (3 : ℝ) else 1) = (∑ i, a i) ^ 2 + 2 * ∑ i, a i ^ 2 := by
  have h : ∀ i j, a i * a j * (if i = j then (3 : ℝ) else 1) =
      a i * a j + 2 * (if i = j then a i * a j else 0) := by
    intro i j; split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, sq, ← Finset.sum_mul]

private lemma sqNorm_sq_expand (A : Matrix ι ι ℝ) (hA : A.PosDef) (M : Matrix ι ι ℝ)
    (hquad : ∀ y, (M *ᵥ y) ⬝ᵥ (A *ᵥ (M *ᵥ y)) = sqNorm y)
    (hMM : Mᵀ * M = diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹)) (y : ι → ℝ) :
    sqNorm (M *ᵥ y) ^ 2 * Real.exp (-((M *ᵥ y) ⬝ᵥ (A *ᵥ (M *ᵥ y))) / 2) =
      ∑ i, ∑ j, (hA.1.eigenvalues i)⁻¹ * (hA.1.eigenvalues j)⁻¹ *
        (y i ^ 2 * y j ^ 2 * Real.exp (-(1 / 2) * sqNorm y)) := by
  have hsq : sqNorm (M *ᵥ y) = ∑ i, (hA.1.eigenvalues i)⁻¹ * y i ^ 2 := by
    rw [← dot_self_eq_sqNorm, dot_mulVec_left, mulVec_mulVec, hMM]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsq, hquad, sq, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show -sqNorm y / 2 = -(1 / 2) * sqNorm y by ring]
  ring

omit [DecidableEq ι] in
/-- Integrability of `‖x‖⁴ exp(-xᵀAx/2)` for positive definite `A` (Appendix A).

Status: proved. -/
theorem integrable_sqNorm_sq_mul_exp_quad (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    Integrable fun x : ι → ℝ ↦ sqNorm x ^ 2 * Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / 2) := by
  classical
  obtain ⟨M, hMdet, -, -, hquad, hMM⟩ := posDef_data A hA
  rw [integrable_comp_mulVec_iff M hMdet]
  simp_rw [sqNorm_sq_expand A hA M hquad hMM]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_term i j).const_mul _

/-- Fourth moment of a Gaussian (Appendix A): `∫ ‖x‖⁴ exp(-xᵀAx/2) dx =
(2π)^{d/2} (det A)^{-1/2} {(tr A⁻¹)² + 2 tr A⁻²}`, that is, `E‖h‖⁴ = (tr Σ)² + 2 tr Σ²` for
`h ∼ N(0, Σ)`, `Σ = A⁻¹`. For `h ∼ N(0, (nQ)⁻¹)` this is `n⁻²{(tr Q⁻¹)² + 2 tr Q⁻²}`.

Status: proved. -/
theorem integral_sqNorm_sq_mul_exp_quad (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∫ x : ι → ℝ, sqNorm x ^ 2 * Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / 2) =
      Real.sqrt (2 * π) ^ Fintype.card ι / Real.sqrt A.det *
        ((A⁻¹).trace ^ 2 + 2 * (A⁻¹ * A⁻¹).trace) := by
  obtain ⟨M, hMdet, habs, hinv, hquad, hMM⟩ := posDef_data A hA
  set a : ι → ℝ := fun i ↦ (hA.1.eigenvalues i)⁻¹
  rw [integral_comp_mulVec M hMdet]
  simp_rw [sqNorm_sq_expand A hA M hquad hMM]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_term i j).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ ↦ (integrable_term _ j).const_mul _,
    integral_const_mul, integral_term]
  have htr1 : (A⁻¹).trace = ∑ i, a i := by
    rw [hinv, trace_mul_comm, hMM, trace_diagonal]
  have htr2 : (A⁻¹ * A⁻¹).trace = ∑ i, a i ^ 2 := by
    calc (A⁻¹ * A⁻¹).trace = (M * (Mᵀ * M * Mᵀ)).trace := by
          rw [hinv]; simp only [Matrix.mul_assoc]
      _ = (Mᵀ * M * Mᵀ * M).trace := trace_mul_comm _ _
      _ = (Mᵀ * M * (Mᵀ * M)).trace := by simp only [Matrix.mul_assoc]
      _ = ∑ i, a i ^ 2 := by
          rw [hMM, diagonal_mul_diagonal, trace_diagonal]
          simp only [a, sq]
  rw [htr1, htr2, habs, ← double_sum a]
  simp only [a]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end Quadratic

end BayesEIVR

namespace BayesEIVR

section QuadraticTail

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Chi-square tail of a positive definite quadratic form (Appendix A, Lemma `appA:lem:jensen`):
`∫_{xᵀAx > T} exp(-xᵀAx/2) dx = (2π)^{d/2} (det A)^{-1/2} χ²_d(T)`, `d = |ι|`. That is,
`P{hᵀAh > T} = χ²_d(T)` for `h ∼ N(0, A⁻¹)`.

Status: proved. -/
theorem setIntegral_exp_quad_tail (A : Matrix ι ι ℝ) (hA : A.PosDef) (T : ℝ) :
    ∫ x in {x : ι → ℝ | T < x ⬝ᵥ (A *ᵥ x)}, Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / 2) =
      Real.sqrt (2 * π) ^ Fintype.card ι / Real.sqrt A.det
        * chiSqTail (Fintype.card ι) T := by
  obtain ⟨M, hMdet, habs, -, hquad, -⟩ := posDef_data A hA
  have hcont : Continuous fun x : ι → ℝ ↦ x ⬝ᵥ (A *ᵥ x) := by
    unfold dotProduct mulVec dotProduct; fun_prop
  have hmeas : MeasurableSet {x : ι → ℝ | T < x ⬝ᵥ (A *ᵥ x)} :=
    measurableSet_lt measurable_const hcont.measurable
  have hpt : ∀ y : ι → ℝ, {x : ι → ℝ | T < x ⬝ᵥ (A *ᵥ x)}.indicator
      (fun x ↦ Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / 2)) (M *ᵥ y) =
      {y : ι → ℝ | T < sqNorm y}.indicator (fun y ↦ Real.exp (-(sqNorm y) / (2 * 1))) y := by
    intro y
    simp only [Set.indicator, Set.mem_ofPred_eq, hquad, mul_one]
  rw [← integral_indicator hmeas, integral_comp_mulVec M hMdet]
  simp_rw [hpt]
  rw [integral_indicator (measurableSet_lt measurable_const continuous_sqNorm.measurable),
    setIntegral_exp_neg_sqNorm_div one_pos, habs, div_one, mul_one]
  ring

end QuadraticTail

end BayesEIVR
