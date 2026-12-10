import BayesEIVR.Gaussian
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Gaussian and chi-square tails

Paper: Appendix B, Lemma `appB:lem:tails`.

`ζ ∼ N(0, w)` is the measure `gaussianReal 0 w` on `ℝ` (`w : ℝ≥0`, `w ≠ 0`), and `Q ∼ χ²_n` is
`sqNorm` under the product `Measure.pi fun _ : Fin n ↦ gaussianReal 0 1` (so its upper tail is
`chiSqTail`). Probabilities are `(μ A).toReal`. The Gaussian bounds integrate the density
(`P{ζ > t} = ∫₀^∞ φ(t + s) ds`, `(t + s)² ≥ t² + s²`, and the Mills ratio by
`∫_t^∞ u e^{-u²/2} du = e^{-t²/2}`); the chi-square bounds of Laurent and Massart (2000, Lemma 1)
are proved by the Chernoff method with the moment generating function
`E e^{λQ} = (1 - 2λ)^{-n/2}` (`mgf_sqNorm_pi`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal Topology

namespace BayesEIVR

section GaussianTail

private lemma nnreal_pos {v : ℝ≥0} (hv : v ≠ 0) : (0 : ℝ) < v :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)

private lemma pdf_eq (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 v x = (√(2 * π * v))⁻¹ * rexp (-(1 / (2 * v)) * x ^ 2) := by
  simp only [gaussianPDFReal, sub_zero]; congr 2; ring

private lemma setIntegral_pdf_Ioi_zero {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 v x = 1 / 2 := by
  have hv' := nnreal_pos hv
  simp_rw [pdf_eq]
  rw [integral_const_mul, integral_gaussian_Ioi,
    show π / (1 / (2 * (v : ℝ))) = 2 * π * v by field_simp]
  have : 0 < √(2 * π * v) := by positivity
  field_simp

private lemma setIntegral_pdf_Ioi_le {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Ioi t, gaussianPDFReal 0 v x ≤ 1 / 2 * rexp (-t ^ 2 / (2 * v)) := by
  have hv' := nnreal_pos hv
  rw [← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self _ t]
  have hle : ∀ s, (Ioi t).indicator (gaussianPDFReal 0 v) (s + t) ≤
      rexp (-t ^ 2 / (2 * v)) * (Ioi 0).indicator (gaussianPDFReal 0 v) s := by
    intro s
    by_cases hs : 0 < s
    · rw [indicator_of_mem (show s + t ∈ Ioi t by simp [hs]),
        indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs)]
      simp only [gaussianPDFReal, sub_zero]
      rw [mul_left_comm, ← Real.exp_add]
      gcongr
      rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]
      nlinarith
    · rw [indicator_of_notMem (show s + t ∉ Ioi t by simp; linarith)]
      exact mul_nonneg (Real.exp_pos _).le
        (indicator_nonneg (fun x _ ↦ gaussianPDFReal_nonneg 0 v x) s)
  calc _ ≤ ∫ s, rexp (-t ^ 2 / (2 * v)) * (Ioi 0).indicator (gaussianPDFReal 0 v) s :=
        integral_mono
          (((integrable_gaussianPDFReal 0 v).indicator measurableSet_Ioi).comp_add_right t)
          (((integrable_gaussianPDFReal 0 v).indicator measurableSet_Ioi).const_mul _) hle
    _ = _ := by
        rw [integral_const_mul, integral_indicator measurableSet_Ioi, setIntegral_pdf_Ioi_zero hv]
        ring

private lemma gaussianReal_Ioi_toReal {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    (gaussianReal 0 v (Ioi t)).toReal = ∫ x in Ioi t, gaussianPDFReal 0 v x := by
  rw [gaussianReal_apply_eq_integral 0 hv, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ gaussianPDFReal_nonneg 0 v x)]

private lemma gaussianReal_Iic_toReal {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    (gaussianReal 0 v (Iic (-t))).toReal = ∫ x in Ioi t, gaussianPDFReal 0 v x := by
  rw [gaussianReal_apply_eq_integral 0 hv, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Iic fun x _ ↦ gaussianPDFReal_nonneg 0 v x),
    ← integral_comp_neg_Ioi]
  congr 1; ext x; simp [gaussianPDFReal]

/-- The upper tail of `N(0, v)` (Lemma `appB:lem:tails`, the first step of its proof, for a
general variance): for `t ≥ 0`, `P{ζ > t} ≤ ½ e^{-t²/(2v)}`, from
`P{ζ > t} = ∫₀^∞ φ_v(t + s) ds` and `(t + s)² ≥ t² + s²`.

Status: proved. -/
theorem gaussianReal_Ioi_le_half {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v (Ioi t)).toReal ≤ 1 / 2 * rexp (-t ^ 2 / (2 * v)) := by
  rw [gaussianReal_Ioi_toReal hv]; exact setIntegral_pdf_Ioi_le hv ht

/-- Lemma `appB:lem:tails`, first claim: if `ζ ∼ N(0, w)` with `w > 0` and `x > 0`, then
`P{|ζ| > (2wx)^{1/2}} ≤ e^{-x}`.

Status: proved. -/
theorem gaussianReal_abs_tail {w : ℝ≥0} (hw : w ≠ 0) {x : ℝ} (hx : 0 < x) :
    (gaussianReal 0 w {ζ | √(2 * w * x) < |ζ|}).toReal ≤ rexp (-x) := by
  have hw' := nnreal_pos hw
  set s := √(2 * w * x)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : -s ^ 2 / (2 * w) = -x := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  have hsub : {ζ : ℝ | s < |ζ|} ⊆ Ioi s ∪ Iic (-s) := by
    intro ζ hζ
    simp only [mem_ofPred_eq] at hζ
    rcases le_or_gt 0 ζ with h | h
    · left; rw [abs_of_nonneg h] at hζ; exact hζ
    · right; rw [abs_of_neg h] at hζ; simp only [mem_Iic]; linarith
  calc (gaussianReal 0 w {ζ | s < |ζ|}).toReal
      ≤ (gaussianReal 0 w (Ioi s) + gaussianReal 0 w (Iic (-s))).toReal :=
        ENNReal.toReal_mono (by finiteness) ((measure_mono hsub).trans (measure_union_le _ _))
    _ = (gaussianReal 0 w (Ioi s)).toReal + (gaussianReal 0 w (Iic (-s))).toReal :=
        ENNReal.toReal_add (by finiteness) (by finiteness)
    _ ≤ 1 / 2 * rexp (-x) + 1 / 2 * rexp (-x) := by
        rw [gaussianReal_Iic_toReal hw, ← gaussianReal_Ioi_toReal hw, ← hs2]
        exact add_le_add (gaussianReal_Ioi_le_half hw hs) (gaussianReal_Ioi_le_half hw hs)
    _ = rexp (-x) := by ring

private lemma setIntegral_mul_exp_Ioi (t : ℝ) :
    ∫ x in Ioi t, x * rexp (-(1 / 2) * x ^ 2) = rexp (-(1 / 2) * t ^ 2) := by
  have hderiv : ∀ x ∈ Ioi t, HasDerivAt (fun x ↦ -rexp (-(1 / 2) * x ^ 2))
      (x * rexp (-(1 / 2) * x ^ 2)) x := by
    intro x _
    have := (((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))).exp).neg
    convert this using 1; ring
  have hlim : Tendsto (fun x : ℝ ↦ -rexp (-(1 / 2) * x ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ -(1 / 2) * x ^ 2) atTop atBot :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp h1).neg
  have := integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop) hderiv
    (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn hlim
  rw [this]; ring

/-- The Mills-ratio bound [Vershynin 2018, Prop. 2.1.2] (Lemma `appB:lem:tails`): for `t > 0`,
`P{ζ > t} ≤ (2π)^{-1/2} t^{-1} e^{-t²/2}` when `ζ ∼ N(0, 1)`, from
`∫_t^∞ e^{-u²/2} du ≤ ∫_t^∞ (u/t) e^{-u²/2} du = e^{-t²/2}/t`.

Status: proved. -/
theorem gaussianReal_Ioi_le_mills {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1 (Ioi t)).toReal ≤ (√(2 * π))⁻¹ * t⁻¹ * rexp (-t ^ 2 / 2) := by
  rw [gaussianReal_Ioi_toReal one_ne_zero]
  simp_rw [pdf_eq, NNReal.coe_one, mul_one]
  rw [integral_const_mul, mul_assoc]
  gcongr
  calc ∫ x in Ioi t, rexp (-(1 / (2 : ℝ)) * x ^ 2)
      ≤ ∫ x in Ioi t, t⁻¹ * (x * rexp (-(1 / 2) * x ^ 2)) := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun x hx ↦ ?_
        · exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
        · exact ((integrable_mul_exp_neg_mul_sq
            (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn).const_mul _
        · have hx' : t < x := hx
          rw [← mul_assoc]
          refine le_mul_of_one_le_left (Real.exp_pos _).le ?_
          rw [inv_mul_eq_div, one_le_div ht]; exact hx'.le
    _ = t⁻¹ * rexp (-t ^ 2 / 2) := by
        rw [integral_const_mul, setIntegral_mul_exp_Ioi]; congr 2; ring

/-- Lemma `appB:lem:tails`, second claim: if `ζ ∼ N(0, 1)` and `t > 0`, then
`P{ζ > t} ≤ min{½, (2π)^{-1/2} t^{-1}} e^{-t²/2}`.

Status: proved. -/
theorem gaussianReal_Ioi_le_min {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1 (Ioi t)).toReal ≤ min (1 / 2) ((√(2 * π))⁻¹ * t⁻¹) * rexp (-t ^ 2 / 2) := by
  rw [min_mul_of_nonneg _ _ (Real.exp_pos _).le]
  refine le_min ?_ (gaussianReal_Ioi_le_mills ht)
  simpa using gaussianReal_Ioi_le_half one_ne_zero ht.le

end GaussianTail

section ChiSquare

/-- `log y · y ≤ (y² - 1)/2` for `y ≥ 1` (from `a ≤ sinh a`, `a = log y ≥ 0`). -/
private lemma log_mul_le {y : ℝ} (hy : 1 ≤ y) : Real.log y * y ≤ (y ^ 2 - 1) / 2 := by
  have hy0 : 0 < y := by linarith
  have h := Real.self_le_sinh_iff.2 (Real.log_nonneg hy)
  rw [Real.sinh_log hy0] at h
  have : (y - y⁻¹) / 2 * y = (y ^ 2 - 1) / 2 := by field_simp
  rw [← this]
  exact mul_le_mul_of_nonneg_right h hy0.le

/-- `u - u²/2 ≤ log(1 + u)` for `u ≥ 0`. -/
private lemma sub_sq_div_two_le_log {u : ℝ} (hu : 0 ≤ u) : u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun u ↦ Real.log (1 + u) - u + u ^ 2 / 2
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun u ↦ u ^ 2 / (1 + u))
      ?_ (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · intro x hx
      have : (1 + x) ≠ 0 := by have : (0 : ℝ) ≤ x := hx; linarith
      exact ((((continuous_const.add continuous_id).continuousAt).log this).sub
        continuousAt_id).add ((continuous_pow 2).continuousAt.div_const _) |>.continuousWithinAt
    · rw [interior_Ici] at hx
      have hx' : (0 : ℝ) < x := hx
      have h1 : (1 + x) ≠ 0 := by linarith
      have := ((((hasDerivAt_id x).const_add 1).log h1).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)
      refine (this.congr_deriv ?_).hasDerivWithinAt
      simp only [id, Nat.cast_ofNat]
      field_simp; ring
    · rw [interior_Ici] at hx
      have hx' : (0 : ℝ) < x := hx
      positivity
  have := hmono (mem_Ici.2 (le_refl (0 : ℝ))) (show u ∈ Ici (0 : ℝ) from hu) hu
  simp only [f, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at this
  linarith

private lemma gauss_const {t : ℝ} (ht : t < 1 / 2) :
    (√(2 * π))⁻¹ * √(π / (1 / 2 - t)) = (1 - 2 * t) ^ (-(1 : ℝ) / 2) := by
  have h1 : 0 < 1 - 2 * t := by linarith
  have h2 : π / (1 / 2 - t) = 2 * π / (1 - 2 * t) := by
    have : (1 / 2 - t) ≠ 0 := by linarith
    field_simp
  rw [h2, Real.sqrt_div (by positivity), neg_div, Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow]
  have : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have : 0 < √(1 - 2 * t) := Real.sqrt_pos.2 h1
  field_simp

/-- The moment generating function of `Q = ‖z‖² ∼ χ²_n`: `E e^{tQ} = (1 - 2t)^{-n/2}` for
`t < 1/2` (used for Lemma `appB:lem:tails`).

Status: proved. -/
theorem mgf_sqNorm_pi (n : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    mgf (fun z : Fin n → ℝ ↦ sqNorm z) (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) t =
      (1 - 2 * t) ^ (-(n : ℝ) / 2) := by
  unfold mgf
  have hprod : ∀ z : Fin n → ℝ, rexp (t * sqNorm z) = ∏ i, rexp (t * z i ^ 2) := by
    intro z; rw [← Real.exp_sum, sqNorm, Finset.mul_sum]
  simp_rw [hprod]
  rw [integral_fintype_prod_eq_prod (fun _ x ↦ rexp (t * x ^ 2))]
  have h1 : ∫ x, rexp (t * x ^ 2) ∂(gaussianReal 0 1) = (1 - 2 * t) ^ (-(1 : ℝ) / 2) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [pdf_eq, smul_eq_mul, NNReal.coe_one, mul_one, mul_assoc, ← Real.exp_add]
    rw [integral_const_mul, ← gauss_const ht, ← integral_gaussian]
    congr 2; ext x; congr 1; ring
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.rpow_mul_natCast (by linarith)]
  congr 1; ring

/-- The substitution `s = (x/n)^{1/2}`: `x = n s²` and `(nx)^{1/2} = n s`. -/
private lemma subst_s {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    0 < √(x / n) ∧ x = n * √(x / n) ^ 2 ∧ √(n * x) = n * √(x / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs := Real.sqrt_pos.2 (div_pos hx hn')
  have hx_eq : x = n * √(x / n) ^ 2 := by
    rw [Real.sq_sqrt (div_pos hx hn').le]; field_simp
  refine ⟨hs, hx_eq, ?_⟩
  conv_lhs => rw [hx_eq]
  rw [show (n : ℝ) * (n * √(x / n) ^ 2) = (n * √(x / n)) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-- Lemma `appB:lem:tails`, upper chi-square tail [Laurent–Massart 2000, Lemma 1]: if
`Q = ‖z‖² ∼ χ²_n` (`z` standard normal on `ℝⁿ`, `n ≥ 1`) and `x > 0`, then
`P{Q - n > 2(nx)^{1/2} + 2x} ≤ e^{-x}`. Proof by the Chernoff bound `chiSqTail_le_chernoff` at
`λ = s/(1 + 2s)`, `s = (x/n)^{1/2}`, with `log(1 + 2s) ≤ 2s(1 + s)/(1 + 2s)`.

Status: proved. -/
theorem chiSq_upper_tail {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      {z | 2 * √(n * x) + 2 * x < sqNorm z - n}).toReal ≤ rexp (-x) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨hs, hx_eq, hnx⟩ := subst_s hn hx
  set s := √(x / n)
  have hset : {z : Fin n → ℝ | 2 * √(n * x) + 2 * x < sqNorm z - n} =
      {z | n + 2 * √(n * x) + 2 * x < sqNorm z} := by
    ext z; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  change chiSqTail n _ ≤ _
  set D := 1 + 2 * s with hD_def
  have hD : 0 < D := by positivity
  set u := s / D
  have hu0 : 0 < u := div_pos hs hD
  have huD : u * D = s := div_mul_cancel₀ _ hD.ne'
  have hu : u < 1 / 2 := by rw [div_lt_iff₀ hD]; linarith
  have h12 : 1 - 2 * u = D⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_; linear_combination (-2) * huD + hD_def
  refine (chiSqTail_le_chernoff n hu0 hu _).trans ?_
  rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add, Real.exp_le_exp, h12, Real.log_inv,
    hnx]
  conv_rhs => rw [hx_eq]
  conv_lhs => rw [hx_eq]
  have hL := log_mul_le (y := D) (by linarith)
  have key : D * (-Real.log D * (-(n : ℝ) / 2) + -u * (n + 2 * (n * s) + 2 * (n * s ^ 2))
      + n * s ^ 2) = (n / 2) * (Real.log D * D - (D ^ 2 - 1) / 2) := by
    linear_combination (-(n : ℝ) * (1 + 2 * s + 2 * s ^ 2)) * huD
      + ((n : ℝ) * s ^ 2 + n / 4 * (D + 1 + 2 * s)) * hD_def
  have hneg : -Real.log D * (-(n : ℝ) / 2) + -u * (n + 2 * (n * s) + 2 * (n * s ^ 2))
      + n * s ^ 2 ≤ 0 := by
    by_contra h
    have h1 := mul_pos hD (not_le.1 h)
    rw [key] at h1
    nlinarith
  linarith

/-- Lemma `appB:lem:tails`, lower chi-square tail [Laurent–Massart 2000, Lemma 1]: if
`Q = ‖z‖² ∼ χ²_n` (`n ≥ 1`) and `x > 0`, then `P{n - Q > 2(nx)^{1/2}} ≤ e^{-x}`. Proof by the
Chernoff bound for the lower tail with `E e^{-λQ} = (1 + 2λ)^{-n/2}`,
`log(1 + 2λ) ≥ 2λ - 2λ²` and `λ = (x/n)^{1/2}`.

Status: proved. -/
theorem chiSq_lower_tail {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      {z | 2 * √(n * x) < n - sqNorm z}).toReal ≤ rexp (-x) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨hs, hx_eq, hnx⟩ := subst_s hn hx
  set s := √(x / n)
  set μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hsub : {z : Fin n → ℝ | 2 * √(n * x) < n - sqNorm z} ⊆
      {z | sqNorm z ≤ n - 2 * √(n * x)} := by
    intro z hz; simp only [mem_ofPred_eq] at hz ⊢; linarith
  have hint : Integrable (fun z ↦ rexp (-s * sqNorm z)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have := sqNorm_nonneg z
    nlinarith
  have hlog := sub_sq_div_two_le_log (u := 2 * s) (by positivity)
  calc (μ {z | 2 * √(n * x) < n - sqNorm z}).toReal
      ≤ μ.real {z | sqNorm z ≤ n - 2 * √(n * x)} :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ rexp (-(-s) * (n - 2 * √(n * x))) * mgf (fun z ↦ sqNorm z) μ (-s) :=
        measure_le_le_exp_mul_mgf _ (by linarith) hint
    _ ≤ rexp (-x) := by
        rw [mgf_sqNorm_pi n (by linarith), Real.rpow_def_of_pos (by linarith), ← Real.exp_add,
          Real.exp_le_exp, hnx]
        conv_rhs => rw [hx_eq]
        have := mul_le_mul_of_nonneg_left hlog hn'.le
        rw [show 1 - 2 * -s = 1 + 2 * s by ring]
        nlinarith

/-- Lemma `appB:lem:tails`, last claim: if `Q = ‖z‖² ∼ χ²_n` (`n ≥ 1`) and `x > 0`, then
`P{|Q/n - 1| > 2(x/n)^{1/2} + 2x/n} ≤ 2e^{-x}`, the union of the two one-sided bounds.

Status: proved. -/
theorem chiSq_two_sided {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      {z | 2 * √(x / n) + 2 * x / n < |sqNorm z / n - 1|}).toReal ≤ 2 * rexp (-x) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨hs, hx_eq, hnx⟩ := subst_s hn hx
  set μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hsub : {z : Fin n → ℝ | 2 * √(x / n) + 2 * x / n < |sqNorm z / n - 1|} ⊆
      {z | 2 * √(n * x) + 2 * x < sqNorm z - n} ∪ {z | 2 * √(n * x) < n - sqNorm z} := by
    intro z hz
    simp only [mem_ofPred_eq, mem_union] at hz ⊢
    rw [show sqNorm z / n - 1 = (sqNorm z - n) / n by field_simp, abs_div, abs_of_pos hn',
      lt_div_iff₀ hn', show (2 * √(x / n) + 2 * x / n) * n = 2 * √(n * x) + 2 * x by
        rw [hnx]; field_simp] at hz
    rcases lt_abs.1 hz with h | h
    · left; exact h
    · right; linarith
  calc (μ {z | 2 * √(x / n) + 2 * x / n < |sqNorm z / n - 1|}).toReal
      ≤ (μ {z | 2 * √(n * x) + 2 * x < sqNorm z - n} +
          μ {z | 2 * √(n * x) < n - sqNorm z}).toReal :=
        ENNReal.toReal_mono (by finiteness) ((measure_mono hsub).trans (measure_union_le _ _))
    _ = (μ {z | 2 * √(n * x) + 2 * x < sqNorm z - n}).toReal +
          (μ {z | 2 * √(n * x) < n - sqNorm z}).toReal :=
        ENNReal.toReal_add (by finiteness) (by finiteness)
    _ ≤ rexp (-x) + rexp (-x) := add_le_add (chiSq_upper_tail hn hx) (chiSq_lower_tail hn hx)
    _ = 2 * rexp (-x) := by ring

end ChiSquare

end BayesEIVR
