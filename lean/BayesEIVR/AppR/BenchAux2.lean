import BayesEIVR.AppB.Tails
import BayesEIVR.Truth

/-!
# The regression benchmark: Lemma `appR:lem:odds`(b)

Paper: Appendix R (`app:regression`), Lemma `appR:lem:odds`(b) (Gaussian maxima and weak law of
large numbers for exponentiated squared standard normals).

For `ζ₁, …, ζ_P` independent standard normal (`stdLaw P = Measure.pi fun _ : Fin P ↦ gaussianReal
0 1`), `P ≥ 3`, and `u = 2 log P + log log P`:
- `P{max_j ζ_j² > u} ≤ 1 / (π^{1/2} log P)` (`max_sq_gt_u_le`),
- `P{max_j ζ_j² > 2 log P} ≤ 1 / (π log P)^{1/2}` (`max_sq_gt_two_log_le`),
- `V = ∑_{j=1}^P exp(ζ_j² / 2)` satisfies `V / [2 P (log P / π)^{1/2}] → 1` in probability as
  `P → ∞` (`expHalfSqSum_ratio_tendsto`).

Departures from the paper:
- Instead of citing Durrett's truncated weak law of large numbers (Theorem 2.2.7), we prove the
  convergence of `V / [2 P (log P / π)^{1/2}]` directly by truncating at `ζ_j² ≤ 2 log P` and
  applying Chebyshev's inequality, using `X̄_j² ≤ P X̄_j`. This yields the explicit finite-sample
  tail bound `expHalfSqSum_ratio_tail`, with failure probability at most
  `(π log P)^{-1/2} + π^{1/2} / (2 ε² (log P)^{1/2})`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal Topology

namespace BayesEIVR.Regression

/-- The law of `P` independent standard normal variables on `Fin P → ℝ`. -/
noncomputable def stdLaw (P : ℕ) : Measure (Fin P → ℝ) :=
  Measure.pi fun _ : Fin P ↦ gaussianReal 0 1

instance (P : ℕ) : IsProbabilityMeasure (stdLaw P) := by
  unfold stdLaw; infer_instance

/-- The upper threshold `u = 2 log P + log log P` of Lemma `appR:lem:odds`(b). -/
noncomputable def uLevel (P : ℕ) : ℝ :=
  2 * Real.log P + Real.log (Real.log P)

/-- The sum `V = ∑_{j=1}^P exp(ζ_j² / 2)` of Lemma `appR:lem:odds`(b). -/
noncomputable def expHalfSqSum (P : ℕ) (ζ : Fin P → ℝ) : ℝ :=
  ∑ j : Fin P, Real.exp (ζ j ^ 2 / 2)

/-- The scaling factor `2 P (log P / π)^{1/2}` of Lemma `appR:lem:odds`(b). -/
noncomputable def expHalfSqScale (P : ℕ) : ℝ :=
  2 * P * Real.sqrt (Real.log P / π)

lemma one_lt_log_of_three_le {P : ℕ} (hP : 3 ≤ P) : 1 < Real.log P := by
  have he : Real.exp 1 < (P : ℝ) := by
    have h1 := Real.exp_one_lt_d9
    have h2 : (3 : ℝ) ≤ P := by exact_mod_cast hP
    linarith
  have h0 : (0 : ℝ) < P := by positivity
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) he

/-! ### Gaussian Mills tail and union bounds for maxima -/

private lemma gaussianReal_Iic_neg_toReal (t : ℝ) :
    (gaussianReal 0 1 (Iic (-t))).toReal = (gaussianReal 0 1 (Ioi t)).toReal := by
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero,
    gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      fun x _ ↦ gaussianPDFReal_nonneg 0 1 x),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
      fun x _ ↦ gaussianPDFReal_nonneg 0 1 x),
    ← integral_comp_neg_Ioi]
  congr 1; ext x; simp [gaussianPDFReal]

/-- Two-sided Mills bound for `ζ ∼ N(0, 1)`: `P{|ζ| > t} ≤ 2 (2π)^{-1/2} t^{-1} e^{-t²/2}`
for `t > 0` (proof of Lemma `appR:lem:odds`(b)). -/
lemma gaussianReal_abs_gt_le_mills {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1 {z : ℝ | t < |z|}).toReal ≤
      2 * (Real.sqrt (2 * π))⁻¹ * t⁻¹ * Real.exp (-t ^ 2 / 2) := by
  have hsub : {z : ℝ | t < |z|} ⊆ Ioi t ∪ Iic (-t) := by
    intro z hz
    simp only [mem_ofPred_eq] at hz
    rcases le_or_gt 0 z with h | h
    · left; rw [abs_of_nonneg h] at hz; exact hz
    · right; rw [abs_of_neg h] at hz; simp only [mem_Iic]; linarith
  have hm := gaussianReal_Ioi_le_mills ht
  calc (gaussianReal 0 1 {z : ℝ | t < |z|}).toReal
      ≤ (gaussianReal 0 1 (Ioi t) + gaussianReal 0 1 (Iic (-t))).toReal :=
        ENNReal.toReal_mono (by finiteness) ((measure_mono hsub).trans (measure_union_le _ _))
    _ = (gaussianReal 0 1 (Ioi t)).toReal + (gaussianReal 0 1 (Iic (-t))).toReal :=
        ENNReal.toReal_add (by finiteness) (by finiteness)
    _ = 2 * (gaussianReal 0 1 (Ioi t)).toReal := by rw [gaussianReal_Iic_neg_toReal]; ring
    _ ≤ 2 * ((Real.sqrt (2 * π))⁻¹ * t⁻¹ * Real.exp (-t ^ 2 / 2)) := by linarith
    _ = 2 * (Real.sqrt (2 * π))⁻¹ * t⁻¹ * Real.exp (-t ^ 2 / 2) := by ring

/-- Tail of `exp(ζ² / 2)` for `ζ ∼ N(0, 1)` and `x > 1`:
`P{ζ² > 2 log x} ≤ {x (π log x)^{1/2}}⁻¹` (proof of Lemma `appR:lem:odds`(b)). -/
lemma gaussianReal_sq_gt_two_log_le {x : ℝ} (hx : 1 < x) :
    (gaussianReal 0 1 {z : ℝ | 2 * Real.log x < z ^ 2}).toReal ≤
      (x * Real.sqrt (π * Real.log x))⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  set t := Real.sqrt (2 * Real.log x)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2 : t ^ 2 = 2 * Real.log x := Real.sq_sqrt (by positivity)
  have hset : {z : ℝ | 2 * Real.log x < z ^ 2} = {z : ℝ | t < |z|} := by
    ext z
    simp only [mem_ofPred_eq]
    rw [← sq_abs z, ← ht2, sq_lt_sq, abs_of_pos ht, abs_abs]
  rw [hset]
  refine (gaussianReal_abs_gt_le_mills ht).trans_eq ?_
  have hexp : Real.exp (-t ^ 2 / 2) = x⁻¹ := by
    rw [ht2, show -(2 * Real.log x) / 2 = -Real.log x by ring, Real.exp_neg, Real.exp_log hx0]
  have hsq : Real.sqrt (2 * π) * t = 2 * Real.sqrt (π * Real.log x) := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 * π * (2 * Real.log x) = 2 ^ 2 * (π * Real.log x) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hexp]
  have hpos1 : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hpos2 : 0 < Real.sqrt (π * Real.log x) := Real.sqrt_pos.mpr (by positivity)
  calc 2 * (Real.sqrt (2 * π))⁻¹ * t⁻¹ * x⁻¹
      = 2 * (Real.sqrt (2 * π) * t)⁻¹ * x⁻¹ := by rw [mul_inv]; ring
    _ = 2 * (2 * Real.sqrt (π * Real.log x))⁻¹ * x⁻¹ := by rw [hsq]
    _ = (x * Real.sqrt (π * Real.log x))⁻¹ := by field_simp

/-- Union bound over `Fin P` for `{∃ j, a < ζ_j²}`. -/
lemma stdLaw_exists_sq_gt_le (P : ℕ) (a : ℝ) :
    (stdLaw P {ζ : Fin P → ℝ | ∃ j : Fin P, a < ζ j ^ 2}).toReal ≤
      P * (gaussianReal 0 1 {z : ℝ | a < z ^ 2}).toReal := by
  have hmeas : MeasurableSet {z : ℝ | a < z ^ 2} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hU : {ζ : Fin P → ℝ | ∃ j : Fin P, a < ζ j ^ 2} =
      ⋃ j : Fin P, (fun ζ : Fin P → ℝ ↦ ζ j) ⁻¹' {z : ℝ | a < z ^ 2} := by
    ext ζ; simp
  have hev : ∀ j : Fin P, stdLaw P ((fun ζ : Fin P → ℝ ↦ ζ j) ⁻¹' {z : ℝ | a < z ^ 2}) =
      gaussianReal 0 1 {z : ℝ | a < z ^ 2} := fun j ↦
    (measurePreserving_eval (fun _ : Fin P ↦ gaussianReal 0 1) j).measure_preimage
      hmeas.nullMeasurableSet
  have hle : stdLaw P {ζ : Fin P → ℝ | ∃ j : Fin P, a < ζ j ^ 2} ≤
      (P : ENNReal) * gaussianReal 0 1 {z : ℝ | a < z ^ 2} := by
    rw [hU]
    calc stdLaw P (⋃ j : Fin P, (fun ζ : Fin P → ℝ ↦ ζ j) ⁻¹' {z : ℝ | a < z ^ 2})
        ≤ ∑ j : Fin P, stdLaw P ((fun ζ : Fin P → ℝ ↦ ζ j) ⁻¹' {z : ℝ | a < z ^ 2}) :=
          measure_iUnion_fintype_le _ _
      _ = ∑ _j : Fin P, gaussianReal 0 1 {z : ℝ | a < z ^ 2} := by simp_rw [hev]
      _ = (P : ENNReal) * gaussianReal 0 1 {z : ℝ | a < z ^ 2} := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (stdLaw P {ζ : Fin P → ℝ | ∃ j : Fin P, a < ζ j ^ 2}).toReal
      ≤ ((P : ENNReal) * gaussianReal 0 1 {z : ℝ | a < z ^ 2}).toReal :=
        ENNReal.toReal_mono (by finiteness) hle
    _ = P * (gaussianReal 0 1 {z : ℝ | a < z ^ 2}).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- Lemma `appR:lem:odds`(b), first bound: for `P ≥ 3` and `u = 2 log P + log log P`,
`P{max_j ζ_j² > u} ≤ 1 / (π^{1/2} log P)`.

Status: proved. -/
theorem max_sq_gt_u_le {P : ℕ} (hP : 3 ≤ P) :
    have hne : (Finset.univ : Finset (Fin P)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    (stdLaw P {ζ : Fin P → ℝ | uLevel P < Finset.univ.sup' hne (fun j ↦ ζ j ^ 2)}).toReal ≤
      (Real.sqrt π * Real.log P)⁻¹ := by
  intro hne
  have hlog : 1 < Real.log P := one_lt_log_of_three_le hP
  have hP0 : (0 : ℝ) < P := by positivity
  have hsq : 1 < Real.sqrt (Real.log P) := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  set x := (P : ℝ) * Real.sqrt (Real.log P)
  have hx : 1 < x := by
    have hP3 : (3 : ℝ) ≤ P := by exact_mod_cast hP
    nlinarith
  have hlogx : Real.log x = Real.log P + Real.log (Real.log P) / 2 := by
    rw [Real.log_mul hP0.ne' (by positivity), Real.log_sqrt (by linarith)]
  have hu : uLevel P = 2 * Real.log x := by
    unfold uLevel; rw [hlogx]; ring
  have hset : {ζ : Fin P → ℝ | uLevel P < Finset.univ.sup' hne (fun j ↦ ζ j ^ 2)} =
      {ζ : Fin P → ℝ | ∃ j : Fin P, 2 * Real.log x < ζ j ^ 2} := by
    ext ζ; simp [hu, Finset.lt_sup'_iff]
  rw [hset]
  refine (stdLaw_exists_sq_gt_le P (2 * Real.log x)).trans ?_
  refine (mul_le_mul_of_nonneg_left (gaussianReal_sq_gt_two_log_le hx) hP0.le).trans ?_
  have hlog_ge : Real.log P ≤ Real.log x := by
    rw [hlogx]
    have : 0 ≤ Real.log (Real.log P) := Real.log_nonneg hlog.le
    linarith
  have h1 : Real.sqrt (π * Real.log P) ≤ Real.sqrt (π * Real.log x) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_ge pi_pos.le)
  have hpos1 : 0 < Real.sqrt (π * Real.log P) := Real.sqrt_pos.mpr (by positivity)
  have hpos2 : 0 < Real.sqrt (Real.log P) := Real.sqrt_pos.mpr (by linarith)
  have hsimp : (P : ℝ) * (x * Real.sqrt (π * Real.log x))⁻¹ =
      (Real.sqrt (Real.log P) * Real.sqrt (π * Real.log x))⁻¹ := by
    simp only [x]; field_simp
  rw [hsimp]
  have hdenom : Real.sqrt π * Real.log P =
      Real.sqrt (Real.log P) * Real.sqrt (π * Real.log P) := by
    rw [Real.sqrt_mul pi_pos.le]
    have hsq2 : Real.sqrt (Real.log P) * Real.sqrt (Real.log P) = Real.log P :=
      Real.mul_self_sqrt (by linarith)
    calc Real.sqrt π * Real.log P
        = Real.sqrt π * (Real.sqrt (Real.log P) * Real.sqrt (Real.log P)) := by rw [hsq2]
      _ = Real.sqrt (Real.log P) * (Real.sqrt π * Real.sqrt (Real.log P)) := by ring
  rw [hdenom]
  exact inv_anti₀ (mul_pos hpos2 hpos1) (mul_le_mul_of_nonneg_left h1 hpos2.le)

/-- Lemma `appR:lem:odds`(b), second bound: for `P ≥ 3`,
`P{max_j ζ_j² > 2 log P} ≤ 1 / (π log P)^{1/2}`.

Status: proved. -/
theorem max_sq_gt_two_log_le {P : ℕ} (hP : 3 ≤ P) :
    have hne : (Finset.univ : Finset (Fin P)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    (stdLaw P {ζ : Fin P → ℝ | 2 * Real.log P < Finset.univ.sup' hne (fun j ↦ ζ j ^ 2)}).toReal ≤
      (Real.sqrt (π * Real.log P))⁻¹ := by
  intro hne
  have hP1 : (1 : ℝ) < P := by
    have : (3 : ℝ) ≤ P := by exact_mod_cast hP
    linarith
  have hP0 : (0 : ℝ) < P := by linarith
  have hset : {ζ : Fin P → ℝ | 2 * Real.log P < Finset.univ.sup' hne (fun j ↦ ζ j ^ 2)} =
      {ζ : Fin P → ℝ | ∃ j : Fin P, 2 * Real.log P < ζ j ^ 2} := by
    ext ζ; simp [Finset.lt_sup'_iff]
  rw [hset]
  refine (stdLaw_exists_sq_gt_le P (2 * Real.log P)).trans ?_
  refine (mul_le_mul_of_nonneg_left (gaussianReal_sq_gt_two_log_le hP1) hP0.le).trans_eq ?_
  have hpos : 0 < Real.sqrt (π * Real.log P) :=
    Real.sqrt_pos.mpr (mul_pos pi_pos (Real.log_pos hP1))
  field_simp

/-! ### Truncated weak law of large numbers for `V = ∑ exp(ζ_j² / 2)` -/

/-- The truncated summand `exp(z² / 2) 1_{z² ≤ 2 log P}`. -/
private noncomputable def truncTerm (P : ℕ) (z : ℝ) : ℝ :=
  if z ^ 2 ≤ 2 * Real.log P then Real.exp (z ^ 2 / 2) else 0

private lemma measurable_truncTerm (P : ℕ) : Measurable (truncTerm P) := by
  unfold truncTerm
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact measurableSet_le (by fun_prop) measurable_const

private lemma truncTerm_nonneg (P : ℕ) (z : ℝ) : 0 ≤ truncTerm P z := by
  unfold truncTerm; split_ifs <;> positivity

private lemma truncTerm_le {P : ℕ} (hP : 3 ≤ P) (z : ℝ) : truncTerm P z ≤ P := by
  have hP0 : (0 : ℝ) < P := by positivity
  unfold truncTerm
  split_ifs with h
  · calc Real.exp (z ^ 2 / 2) ≤ Real.exp (Real.log P) := Real.exp_le_exp.mpr (by linarith)
      _ = P := Real.exp_log hP0
  · exact hP0.le

private lemma integrable_truncTerm {P : ℕ} (hP : 3 ≤ P) :
    Integrable (truncTerm P) (gaussianReal 0 1) := by
  refine Integrable.of_bound (measurable_truncTerm P).aestronglyMeasurable (P : ℝ)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (truncTerm_nonneg P z)]
  exact truncTerm_le hP z

private lemma integrable_truncTerm_sq {P : ℕ} (hP : 3 ≤ P) :
    Integrable (fun z ↦ truncTerm P z ^ 2) (gaussianReal 0 1) := by
  refine Integrable.of_bound ((measurable_truncTerm P).pow_const 2).aestronglyMeasurable
    ((P : ℝ) ^ 2) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (truncTerm_nonneg P z) (truncTerm_le hP z) 2

/-- Exact expectation of the truncated summand:
`E[exp(ζ² / 2) 1_{ζ² ≤ 2 log P}] = 2 (log P / π)^{1/2}`. -/
private lemma integral_truncTerm {P : ℕ} (hP : 3 ≤ P) :
    ∫ z, truncTerm P z ∂gaussianReal 0 1 = 2 * Real.sqrt (Real.log P / π) := by
  have hlog : 0 < Real.log P := lt_trans zero_lt_one (one_lt_log_of_three_le hP)
  set T := Real.sqrt (2 * Real.log P)
  have hT : 0 < T := Real.sqrt_pos.mpr (by positivity)
  have hT2 : T ^ 2 = 2 * Real.log P := Real.sq_sqrt (by positivity)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpt : ∀ z : ℝ, gaussianPDFReal 0 1 z • truncTerm P z =
      (Icc (-T) T).indicator (fun _ ↦ (Real.sqrt (2 * π))⁻¹) z := by
    intro z
    have hiff : z ^ 2 ≤ 2 * Real.log P ↔ z ∈ Icc (-T) T := by
      rw [← hT2, sq_le_sq, abs_of_pos hT, abs_le]; rfl
    by_cases hz : z ∈ Icc (-T) T
    · have hle := hiff.mpr hz
      rw [indicator_of_mem hz, smul_eq_mul, truncTerm]
      simp only [hle, ite_true, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      rw [mul_assoc, ← Real.exp_add, show -z ^ 2 / 2 + z ^ 2 / 2 = 0 by ring, Real.exp_zero,
        mul_one]
    · have hnot : ¬ z ^ 2 ≤ 2 * Real.log P := mt hiff.mp hz
      rw [indicator_of_notMem hz, smul_eq_mul, truncTerm]
      simp only [hnot, ite_false, mul_zero]
  simp_rw [hpt]
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  have h1 : T - -T = 2 * T := by ring
  rw [h1]
  have hpos1 : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hpos2 : 0 < Real.sqrt π := Real.sqrt_pos.mpr pi_pos
  have hsq1 : Real.sqrt (2 * π) = Real.sqrt 2 * Real.sqrt π := Real.sqrt_mul (by norm_num) _
  have hsq2 : T = Real.sqrt 2 * Real.sqrt (Real.log P) := Real.sqrt_mul (by norm_num) _
  rw [Real.sqrt_div hlog.le, hsq1, hsq2]
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  field_simp

/-- Second moment of the truncated summand is at most `P · E[X̄₁]`. -/
private lemma integral_truncTerm_sq_le {P : ℕ} (hP : 3 ≤ P) :
    ∫ z, truncTerm P z ^ 2 ∂gaussianReal 0 1 ≤ P * (2 * Real.sqrt (Real.log P / π)) := by
  rw [← integral_truncTerm hP, ← integral_const_mul]
  refine integral_mono (integrable_truncTerm_sq hP) ((integrable_truncTerm hP).const_mul P) ?_
  intro z
  have h1 := truncTerm_nonneg P z
  have h2 := truncTerm_le hP z
  nlinarith

/-- Variance bound for the truncated sum `V̄ = ∑_{j=1}^P X̄_j`:
`E[(V̄ - 2 P (log P / π)^{1/2})²] ≤ 2 P² (log P / π)^{1/2}`. -/
private lemma integral_truncSum_sub_sq_le {P : ℕ} (hP : 3 ≤ P) :
    ∫ ζ, ((∑ j : Fin P, truncTerm P (ζ j)) - expHalfSqScale P) ^ 2 ∂stdLaw P ≤
      (P : ℝ) ^ 2 * (2 * Real.sqrt (Real.log P / π)) := by
  set μ := 2 * Real.sqrt (Real.log P / π)
  set f : ℝ → ℝ := fun z ↦ truncTerm P z - μ
  have hf_int : Integrable f (gaussianReal 0 1) :=
    (integrable_truncTerm hP).sub (integrable_const μ)
  have hf_mean : ∫ z, f z ∂gaussianReal 0 1 = 0 := by
    simp only [f]
    rw [integral_sub (integrable_truncTerm hP) (integrable_const μ), integral_truncTerm hP,
      integral_const, probReal_univ, one_smul, sub_self]
  have hf_sq : Integrable (fun z ↦ f z * f z) (gaussianReal 0 1) := by
    have h1 : ∀ z, f z * f z = truncTerm P z ^ 2 - 2 * μ * truncTerm P z + μ ^ 2 := fun z ↦ by
      simp only [f]; ring
    simp_rw [h1]
    exact ((integrable_truncTerm_sq hP).sub ((integrable_truncTerm hP).const_mul _)).add
      (integrable_const _)
  have hf_var : ∫ z, f z * f z ∂gaussianReal 0 1 ≤ P * μ := by
    have h1 : ∀ z, f z * f z = truncTerm P z ^ 2 - 2 * μ * truncTerm P z + μ ^ 2 := fun z ↦ by
      simp only [f]; ring
    have h12 : Integrable (fun z ↦ truncTerm P z ^ 2 - 2 * μ * truncTerm P z)
        (gaussianReal 0 1) :=
      (integrable_truncTerm_sq hP).sub ((integrable_truncTerm hP).const_mul (2 * μ))
    simp_rw [h1]
    rw [integral_add h12 (integrable_const (μ ^ 2)),
      integral_sub (integrable_truncTerm_sq hP) ((integrable_truncTerm hP).const_mul (2 * μ)),
      integral_const_mul, integral_truncTerm hP, integral_const, probReal_univ, one_smul]
    have h2 := integral_truncTerm_sq_le hP
    nlinarith [sq_nonneg μ]
  have hrewrite : ∀ ζ : Fin P → ℝ,
      ((∑ j : Fin P, truncTerm P (ζ j)) - expHalfSqScale P) ^ 2 =
        ∑ i : Fin P, ∑ j : Fin P, f (ζ i) * f (ζ j) := by
    intro ζ
    have hsc : expHalfSqScale P = ∑ _j : Fin P, μ := by
      simp only [expHalfSqScale, μ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring
    rw [hsc, ← Finset.sum_sub_distrib, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have hint_ij : ∀ i j : Fin P, Integrable (fun ζ : Fin P → ℝ ↦ f (ζ i) * f (ζ j)) (stdLaw P) := by
    intro i j
    have hm : ∀ k : Fin P, MemLp (fun ζ : Fin P → ℝ ↦ f (ζ k)) 2 (stdLaw P) := fun k ↦ by
      have hf2 : MemLp f 2 (gaussianReal 0 1) := by
        refine MemLp.of_bound hf_int.aestronglyMeasurable ((P : ℝ) + |μ|) (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs]
        have h1 := truncTerm_nonneg P z
        have h2 := truncTerm_le hP z
        calc |truncTerm P z - μ| ≤ |truncTerm P z| + |μ| := abs_sub _ _
          _ = truncTerm P z + |μ| := by rw [abs_of_nonneg h1]
          _ ≤ P + |μ| := by linarith
      exact hf2.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin P ↦ gaussianReal 0 1) k)
    exact (hm i).integrable_mul (hm j)
  simp_rw [hrewrite]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  calc ∑ i : Fin P, ∫ ζ, ∑ j : Fin P, f (ζ i) * f (ζ j) ∂stdLaw P
      = ∑ i : Fin P, ∑ j : Fin P, ∫ ζ, f (ζ i) * f (ζ j) ∂stdLaw P := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact integral_finsetSum _ fun j _ ↦ hint_ij i j
    _ = ∑ i : Fin P, ∑ j : Fin P,
          if i = j then ∫ z, f z * f z ∂gaussianReal 0 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [stdLaw, integral_pi_mul (gaussianReal 0 1) f f i j, hf_mean, mul_zero]
    _ = ∑ _i : Fin P, ∫ z, f z * f z ∂gaussianReal 0 1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
    _ ≤ ∑ _i : Fin P, (P : ℝ) * μ := Finset.sum_le_sum fun _ _ ↦ hf_var
    _ = (P : ℝ) ^ 2 * μ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Explicit finite-sample convergence-in-probability bound for `V / [2 P (log P / π)^{1/2}]`
(behind Lemma `appR:lem:odds`(b)): for `P ≥ 3` and `ε > 0`,
`P{|V / (2 P (log P / π)^{1/2}) - 1| > ε} ≤ (π log P)^{-1/2} + π^{1/2} / (2 ε² (log P)^{1/2})`.

Status: proved. -/
theorem expHalfSqSum_ratio_tail {P : ℕ} (hP : 3 ≤ P) {ε : ℝ} (hε : 0 < ε) :
    (stdLaw P {ζ : Fin P → ℝ | ε < |expHalfSqSum P ζ / expHalfSqScale P - 1|}).toReal ≤
      (Real.sqrt (π * Real.log P))⁻¹ + Real.sqrt π / (2 * ε ^ 2 * Real.sqrt (Real.log P)) := by
  have hlog : 0 < Real.log P := lt_trans zero_lt_one (one_lt_log_of_three_le hP)
  have hP0 : (0 : ℝ) < P := by positivity
  set μ := 2 * Real.sqrt (Real.log P / π)
  have hμ : 0 < μ := by positivity
  set S := expHalfSqScale P
  have hS : S = P * μ := by unfold S expHalfSqScale μ; ring
  have hSpos : 0 < S := by rw [hS]; positivity
  set Vbar : (Fin P → ℝ) → ℝ := fun ζ ↦ ∑ j : Fin P, truncTerm P (ζ j)
  set E1 : Set (Fin P → ℝ) := {ζ | ∃ j : Fin P, 2 * Real.log P < ζ j ^ 2}
  set E2 : Set (Fin P → ℝ) := {ζ | (ε * S) ^ 2 ≤ (Vbar ζ - S) ^ 2}
  have hsub : {ζ : Fin P → ℝ | ε < |expHalfSqSum P ζ / S - 1|} ⊆ E1 ∪ E2 := by
    intro ζ hζ
    by_cases h1 : ζ ∈ E1
    · exact Or.inl h1
    · right
      have hle : ∀ j : Fin P, ζ j ^ 2 ≤ 2 * Real.log P := fun j ↦
        not_lt.mp fun hlt ↦ h1 ⟨j, hlt⟩
      have hVeq : expHalfSqSum P ζ = Vbar ζ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [truncTerm, hle j]
      simp only [mem_ofPred_eq] at hζ
      rw [hVeq, show Vbar ζ / S - 1 = (Vbar ζ - S) / S by field_simp, abs_div,
        abs_of_pos hSpos, lt_div_iff₀ hSpos] at hζ
      simp only [E2, mem_ofPred_eq]
      have hsq := pow_le_pow_left₀ (by positivity) hζ.le 2
      rwa [sq_abs] at hsq
  -- Bound `P(E1)`
  have hne : (Finset.univ : Finset (Fin P)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hE1 : (stdLaw P E1).toReal ≤ (Real.sqrt (π * Real.log P))⁻¹ := by
    have h := max_sq_gt_two_log_le hP
    convert h using 3
    ext ζ; simp [E1, Finset.lt_sup'_iff]
  -- Bound `P(E2)` via Markov's inequality
  have hVbar_int : Integrable (fun ζ ↦ (Vbar ζ - S) ^ 2) (stdLaw P) := by
    have hmeas : Measurable (fun ζ ↦ (Vbar ζ - S) ^ 2) :=
      ((Finset.measurable_sum _ fun j _ ↦
        (measurable_truncTerm P).comp (measurable_pi_apply j)).sub measurable_const).pow_const 2
    refine Integrable.of_bound hmeas.aestronglyMeasurable (((P : ℝ) * P + S) ^ 2)
      (ae_of_all _ fun ζ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hVb0 : 0 ≤ Vbar ζ := Finset.sum_nonneg fun j _ ↦ truncTerm_nonneg P _
    have hVb1 : Vbar ζ ≤ P * P := by
      calc Vbar ζ ≤ ∑ _j : Fin P, (P : ℝ) := Finset.sum_le_sum fun j _ ↦ truncTerm_le hP _
        _ = P * P := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hbd : |Vbar ζ - S| ≤ (P : ℝ) * P + S := by
      calc |Vbar ζ - S| ≤ |Vbar ζ| + |S| := abs_sub (Vbar ζ) S
        _ = Vbar ζ + S := by rw [abs_of_nonneg hVb0, abs_of_pos hSpos]
        _ ≤ (P : ℝ) * P + S := by linarith
    rw [sq_le_sq, abs_of_nonneg (show 0 ≤ (P : ℝ) * P + S by positivity)]
    exact hbd
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := stdLaw P)
    (ae_of_all _ fun ζ ↦ sq_nonneg (Vbar ζ - S)) hVbar_int ((ε * S) ^ 2)
  have hE2 : (stdLaw P E2).toReal ≤ Real.sqrt π / (2 * ε ^ 2 * Real.sqrt (Real.log P)) := by
    have hcpos : 0 < (ε * S) ^ 2 := by positivity
    have h1 : (ε * S) ^ 2 * (stdLaw P E2).toReal ≤ (P : ℝ) ^ 2 * μ :=
      hmarkov.trans (integral_truncSum_sub_sq_le hP)
    rw [← le_div_iff₀' hcpos] at h1
    refine h1.trans_eq ?_
    rw [hS]
    have hsq : Real.sqrt (Real.log P / π) = Real.sqrt (Real.log P) / Real.sqrt π :=
      Real.sqrt_div hlog.le π
    have hpos1 : 0 < Real.sqrt (Real.log P) := Real.sqrt_pos.mpr hlog
    have hpos2 : 0 < Real.sqrt π := Real.sqrt_pos.mpr pi_pos
    simp only [μ, hsq]
    field_simp
  calc (stdLaw P {ζ : Fin P → ℝ | ε < |expHalfSqSum P ζ / S - 1|}).toReal
      ≤ (stdLaw P E1 + stdLaw P E2).toReal :=
        ENNReal.toReal_mono (by finiteness) ((measure_mono hsub).trans (measure_union_le _ _))
    _ = (stdLaw P E1).toReal + (stdLaw P E2).toReal :=
        ENNReal.toReal_add (by finiteness) (by finiteness)
    _ ≤ (Real.sqrt (π * Real.log P))⁻¹ + Real.sqrt π / (2 * ε ^ 2 * Real.sqrt (Real.log P)) :=
        add_le_add hE1 hE2

/-- Lemma `appR:lem:odds`(b), weak law of large numbers:
`V / [2 P (log P / π)^{1/2}] → 1` in probability as `P → ∞`.

Status: proved. -/
theorem expHalfSqSum_ratio_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun P ↦ (stdLaw P {ζ : Fin P → ℝ | ε < |expHalfSqSum P ζ / expHalfSqScale P - 1|}).toReal)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun P : ℕ ↦ Real.log P) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt_log : Tendsto (fun P : ℕ ↦ Real.sqrt (Real.log P)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog |>.congr fun P ↦
      (Real.sqrt_eq_rpow _).symm
  have h1 : Tendsto (fun P : ℕ ↦ (Real.sqrt (π * Real.log P))⁻¹) atTop (𝓝 0) := by
    have ht : Tendsto (fun P : ℕ ↦ Real.sqrt (π * Real.log P)) atTop atTop := by
      have := hsqrt_log.const_mul_atTop (Real.sqrt_pos.mpr pi_pos)
      refine this.congr' (Eventually.mono (eventually_ge_atTop 3) fun P hP ↦ ?_)
      exact (Real.sqrt_mul pi_pos.le _).symm
    exact tendsto_inv_atTop_zero.comp ht
  have h2 : Tendsto (fun P : ℕ ↦ Real.sqrt π / (2 * ε ^ 2 * Real.sqrt (Real.log P)))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun P : ℕ ↦ 2 * ε ^ 2 * Real.sqrt (Real.log P)) atTop atTop :=
      hsqrt_log.const_mul_atTop (by positivity)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ht).const_mul (Real.sqrt π)
  have hsum : Tendsto (fun P : ℕ ↦ (Real.sqrt (π * Real.log P))⁻¹ +
      Real.sqrt π / (2 * ε ^ 2 * Real.sqrt (Real.log P))) atTop (𝓝 0) := by
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (Eventually.mono (eventually_ge_atTop 3) fun P hP ↦ expHalfSqSum_ratio_tail hP hε)

end BayesEIVR.Regression
