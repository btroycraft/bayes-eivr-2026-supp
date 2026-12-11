import BayesEIVR.AppI.Design
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix I: The profile of the score biases

Paper: Appendix I, Subsection `appI:sec:profile`, Lemma `appI:lem:profile` (The profile of the
score biases; `main.tex`, lines 6093--6138).

Under the Gaussian design law `designLaw s n p` (entries i.i.d. `N(0, τ_x² σ²)`), with the
Borel measurable selection `measBetaStar` (which depends only on `X_{0,S₀}` and agrees with
`Scales.betaStar` whenever `E₀[J_{S₀}]` has a unique global minimizer, in particular on
`designEvent` for all large `n`):
- Part (a) (`scoreBias_cond_law`): conditionally on `X_{0,S₀}`, the score biases `L_j`,
  `j ∉ S₀`, are i.i.d. `N(0, τ_x² q⋆)`.
- Part (b) (`scoreBias_profile`): assuming `p - |S₀| ≥ 3`, on an event `profileEvent s n β0` of
  complement probability at most `89 * log(log(p - |S₀|)) / √(log(p - |S₀|))`,
  `(p - |S₀|)⁻¹ ∑_{j ∉ S₀} exp(t L_j²) ≤ 3 (1 - 2 t τ_x² q⋆)^{-1/2}` for all
  `0 ≤ t < 1 / (2 τ_x² q⋆)` (and all `t ≥ 0` when `q⋆ = 0`).

## Main results

* `scoreBias_cond_law`: Lemma `appI:lem:profile`(a) (and `scoreBias_cond_law_of_unique` for
  `Scales.scoreBias`/`Scales.qStar` when the minimizer is unique).
* `profile_stdGauss`: the pure i.i.d. `N(0, 1)` empirical exponential profile bound for `m ≥ 3`
  with explicit constant `89`.
* `profileEvent`: the profile event `cE` of Lemma `appI:lem:profile`(b), plus
  `measurableSet_profileEvent` and `profileEvent_iff_scoreBias`.
* `scoreBias_profile`: Lemma `appI:lem:profile`(b) with explicit universal constant `89`.

## Departures

* `0 < n` is an explicit hypothesis (needed for `L_j = √n G_{j,S₀}(αβ⋆ - β_{0,S₀})` and
  `measScoreBias_eq_sum`).
* `profileEvent` and `scoreBias_cond_law` are stated using the constructive Borel measurable
  selection `measBetaStar`, `measQStar`, `measScoreBias` from `Select.lean` (matching the
  paper's specification at `main.tex` line 5949 that `β⋆` is a Borel measurable selection of
  minimizers of `E₀[J_{S₀}]` as a function of `X_{0,S₀}`). `scoreBias_cond_law_of_unique` and
  `profileEvent_iff_scoreBias` transfer both parts to `Scales.scoreBias` and `Scales.qStar`
  whenever `E₀[J_{S₀}]` has a unique global minimizer.
* The universal constant in `≲ log log(p - |S₀|) / {log(p - |S₀|)}^{1/2}` is the explicit
  number `89`.
* Lemma `appI:lem:profile` does not require `GordonBounds`.
-/

open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped NNReal

namespace BayesEIVR.AppI

/-! ### Part (a): Conditional Gaussian law of the score biases -/

section CondLaw

/-- Lemma `appI:lem:profile`(a): conditionally on the active columns `XS = X_{0,S₀}`, under
`designLawCols s n {j // j ∉ S₀}` the score biases `L_j` (`j ∉ S₀`) are i.i.d.
`N(0, τ_x² q⋆)`.

Status: proved. -/
theorem scoreBias_cond_law (s : Scales) {n p : ℕ} (hn : 0 < n) (β0 : Fin p → ℝ)
    (XS : Matrix (Fin n) (suppOf β0) ℝ) :
    let S0 := suppOf β0
    (designLawCols s n {j : Fin p // j ∉ S0}).map
      (fun XR j ↦ measScoreBias s β0 (designColMerge S0 (XS, XR)) j.1) =
      Measure.pi fun _ : {j : Fin p // j ∉ S0} ↦
        gaussianReal 0 (s.τx ^ 2 * measQStar s β0 XS).toNNReal := by
  intro S0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := s.σ_pos
  have hsc := measurePreserving_scaleMat_design s n {j : Fin p // j ∉ S0}
  have hmu := GaussConc.measurePreserving_matUncurry (Fin n) {j : Fin p // j ∉ S0}
  -- Linear map `W` from uncurried standard Gaussian entries to `{j // j ∉ S0} → ℝ`
  let W : {j : Fin p // j ∉ S0} → (Fin n × {j : Fin p // j ∉ S0}) → ℝ :=
    fun j q ↦
      if q.2 = j then
        (s.τx * s.σ) * ((∑ k : S0, XS q.1 k * (s.α * measBetaStar s β0 XS k - β0 k.1)) /
          (√(n : ℝ) * s.σ ^ 2))
      else 0
  have hWorth : ∀ j₁ j₂ : {j : Fin p // j ∉ S0}, j₁ ≠ j₂ → ∑ q, W j₁ q * W j₂ q = 0 := by
    intro j₁ j₂ hne
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp only [W]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    · simp
    · simp
    · simp
  have hWnorm : ∀ j : {j : Fin p // j ∉ S0}, ∑ q, W j q ^ 2 = s.τx ^ 2 * measQStar s β0 XS := by
    intro j
    rw [Fintype.sum_prod_type]
    simp only [W, ite_pow, zero_pow two_ne_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      measQStar]
    rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hneg : (∑ k : S0, XS i k * (s.α * measBetaStar s β0 XS k - β0 k.1)) ^ 2 =
        (∑ k : S0, XS i k * (β0 k.1 - s.α * measBetaStar s β0 XS k)) ^ 2 := by
      have : ∑ k : S0, XS i k * (s.α * measBetaStar s β0 XS k - β0 k.1) =
          -(∑ k : S0, XS i k * (β0 k.1 - s.α * measBetaStar s β0 XS k)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [this, neg_sq]
    rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hn'.le, hneg]
    field_simp
    rfl
  let f : Matrix (Fin n) {j : Fin p // j ∉ S0} ℝ → ({j : Fin p // j ∉ S0} → ℝ) :=
    fun XR j ↦ measScoreBias s β0 (designColMerge S0 (XS, XR)) j.1
  have hfm : Measurable f :=
    measurable_pi_iff.mpr fun j ↦
      (measurable_measScoreBias s β0 j.1).comp
        ((designColSplitEquiv S0).symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hlin_eq : f ∘ (fun V ↦ (s.τx * s.σ) • V) =
      (fun z j ↦ ∑ q, W j q * z q) ∘
        GaussConc.matUncurryEquiv (Fin n) {j : Fin p // j ∉ S0} := by
    funext V j
    simp only [Function.comp_apply, f, Fintype.sum_prod_type]
    have hcol_eq : colSubmatrix (designColMerge S0 (XS, (s.τx * s.σ) • V)) S0 = XS := by
      ext i k; simp [colSubmatrix, designColMerge, k.2]
    rw [measScoreBias_eq_sum s hn β0 _ j.1, hcol_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hS : ∀ k : S0, designColMerge S0 (XS, (s.τx * s.σ) • V) i k.1 = XS i k :=
      fun k ↦ by simp [designColMerge, k.2]
    simp_rw [hS]
    simp only [W, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      designColMerge, j.2, dite_false, Matrix.smul_apply, smul_eq_mul]
    change (s.τx * s.σ * V i j) * _ = _ * V i j
    ring
  have hlinm : Measurable (fun z : Fin n × {j : Fin p // j ∉ S0} → ℝ ↦ fun j ↦ ∑ q, W j q * z q) :=
    measurable_pi_iff.mpr fun j ↦
      Finset.measurable_sum Finset.univ fun q _ ↦ (measurable_pi_apply q).const_mul _
  rw [← hsc.map_eq, Measure.map_map hfm hsc.measurable, hlin_eq,
    ← Measure.map_map hlinm hmu.measurable, hmu.map_eq, stdGauss_map_orthRows W hWorth]
  simp only [hWnorm]

/-- Transfer of `scoreBias_cond_law` to `Scales.scoreBias` and `Scales.qStar` when `E₀[J_{S₀}]`
has a unique global minimizer at `XS`. -/
lemma scoreBias_cond_law_of_unique (s : Scales) {n p : ℕ} (hn : 0 < n) (β0 : Fin p → ℝ)
    (XS : Matrix (Fin n) (suppOf β0) ℝ)
    (huniq : ∀ XR : Matrix (Fin n) {j : Fin p // j ∉ suppOf β0} ℝ,
      let X := designColMerge (suppOf β0) (XS, XR)
      ∀ b : (Truth.supp ⟨X, β0⟩) → ℝ,
        (∀ b', s.popJ ⟨X, β0⟩ (Truth.supp ⟨X, β0⟩) b ≤
          s.popJ ⟨X, β0⟩ (Truth.supp ⟨X, β0⟩) b') →
        b = s.betaStar ⟨X, β0⟩) :
    let S0 := suppOf β0
    (designLawCols s n {j : Fin p // j ∉ S0}).map
      (fun XR j ↦ s.scoreBias ⟨designColMerge S0 (XS, XR), β0⟩ j.1) =
      Measure.pi fun _ : {j : Fin p // j ∉ S0} ↦
        gaussianReal 0 (s.τx ^ 2 * measQStar s β0 XS).toNNReal := by
  intro S0
  have hfun :
      (fun (XR : Matrix (Fin n) {j : Fin p // j ∉ S0} ℝ) (j : {j : Fin p // j ∉ S0}) ↦
        s.scoreBias ⟨designColMerge S0 (XS, XR), β0⟩ j.1) =
      (fun (XR : Matrix (Fin n) {j : Fin p // j ∉ S0} ℝ) (j : {j : Fin p // j ∉ S0}) ↦
        measScoreBias s β0 (designColMerge S0 (XS, XR)) j.1) := by
    funext XR j
    have hβ := measBetaStar_eq_betaStar_of_unique s hn β0 (designColMerge S0 (XS, XR)) (huniq XR)
    exact (measScoreBias_eq_scoreBias s β0 _ hβ j.1).symm
  rw [hfun]
  exact scoreBias_cond_law s hn β0 XS

end CondLaw

/-! ### Numerical, calculus, and Gaussian-moment helpers for Part (b) -/

section ProfileHelpers

/-- For `m ≥ 3`, `17 / 16 < log m`, `1 / 17 ≤ log(log m)`, and `1 / 2 < log 2`. -/
private lemma profile_log_bounds {m : ℕ} (hm : 3 ≤ m) :
    (17 : ℝ) / 16 < Real.log m ∧
    (1 : ℝ) / 17 ≤ Real.log (Real.log m) ∧
    (1 : ℝ) / 2 < Real.log 2 := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have he : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h1 : Real.exp 1 ^ 17 < (3 : ℝ) ^ 16 := by
    calc Real.exp 1 ^ 17 < (2.72 : ℝ) ^ 17 :=
          pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      _ < (3 : ℝ) ^ 16 := by norm_num
  have h2 : Real.exp 17 < (3 : ℝ) ^ 16 := by
    rwa [show (17 : ℝ) = ((17 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  have hlog3 : (17 : ℝ) / 16 < Real.log 3 := by
    have h := Real.log_lt_log (Real.exp_pos 17) h2
    rw [Real.log_exp, Real.log_pow] at h
    push_cast at h
    linarith
  have hlogm : (17 : ℝ) / 16 < Real.log m :=
    hlog3.trans_le (Real.log_le_log (by norm_num) hm3)
  have hloglog : (1 : ℝ) / 17 ≤ Real.log (Real.log m) := by
    have h16 : (1 : ℝ) / 17 ≤ Real.log (17 / 16 : ℝ) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 17 / 16)
      linarith [show (1 : ℝ) - (17 / 16 : ℝ)⁻¹ = 1 / 17 by norm_num]
    exact h16.trans (Real.log_le_log (by norm_num) hlogm.le)
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have h := Real.log_lt_log (Real.exp_pos 1) (by linarith : Real.exp 1 < (2 : ℝ) ^ 2)
    rw [Real.log_exp, Real.log_pow] at h
    push_cast at h
    linarith
  exact ⟨hlogm, hloglog, hlog2⟩

/-- Calculus bound: for `z ≥ √2`, `∫ y in (0 : ℝ)..z, exp(y² / 2) ≤ 2 exp(z² / 2) / z`. -/
private lemma intervalIntegral_exp_half_sq_le {z : ℝ} (hz : √2 ≤ z) :
    ∫ y in (0 : ℝ)..z, Real.exp (y ^ 2 / 2) ≤ 2 * Real.exp (z ^ 2 / 2) / z := by
  have hsq2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hcont : Continuous fun y : ℝ ↦ Real.exp (y ^ 2 / 2) :=
    Real.continuous_exp.comp ((continuous_pow 2).div_const 2)
  let g : ℝ → ℝ := fun x ↦ 2 * Real.exp (x ^ 2 / 2) / x - ∫ y in (0 : ℝ)..x, Real.exp (y ^ 2 / 2)
  have hg_deriv : ∀ x ∈ Ici (√2),
      HasDerivAt g (Real.exp (x ^ 2 / 2) * (1 - 2 / x ^ 2)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hsq2_pos hx
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.exp (t ^ 2 / 2))
        (2 * (Real.exp (x ^ 2 / 2) * x)) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
        have := (hasDerivAt_pow 2 x).div_const 2
        convert this using 1; ring
      have hb := ha.exp.const_mul 2
      exact hb
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.exp (t ^ 2 / 2) / t)
        ((2 * (Real.exp (x ^ 2 / 2) * x) * x - 2 * Real.exp (x ^ 2 / 2) * 1) / x ^ 2) x :=
      h1.div (hasDerivAt_id x) hx_pos.ne'
    have h3 : HasDerivAt (fun t : ℝ ↦ ∫ y in (0 : ℝ)..t, Real.exp (y ^ 2 / 2))
        (Real.exp (x ^ 2 / 2)) x :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
        (hcont.stronglyMeasurableAtFilter volume (nhds x)) hcont.continuousAt
    have h4 := h2.sub h3
    convert h4 using 1
    have hxne := hx_pos.ne'
    field_simp
    ring
  have hg_mono : MonotoneOn g (Ici (√2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hx' : √2 ≤ x := interior_subset hx
    rw [(hg_deriv x hx').deriv]
    have hx2 : (2 : ℝ) ≤ x ^ 2 := by
      have h := pow_le_pow_left₀ hsq2_pos.le hx' 2
      rwa [Real.sq_sqrt zero_le_two] at h
    have hdiv : 2 / x ^ 2 ≤ 1 := (div_le_one (by linarith)).mpr hx2
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hg_init : 0 ≤ g (√2) := by
    have hint : ∫ y in (0 : ℝ)..√2, Real.exp (y ^ 2 / 2) ≤ √2 * Real.exp 1 := by
      calc ∫ y in (0 : ℝ)..√2, Real.exp (y ^ 2 / 2)
          ≤ ∫ _ in (0 : ℝ)..√2, Real.exp 1 := by
            refine intervalIntegral.integral_mono_on hsq2_pos.le (hcont.intervalIntegrable 0 _)
              intervalIntegrable_const fun y hy ↦ ?_
            refine Real.exp_le_exp.mpr ?_
            have h1 : y ^ 2 ≤ 2 := by
              have := pow_le_pow_left₀ hy.1 hy.2 2
              rwa [Real.sq_sqrt zero_le_two] at this
            linarith
        _ = √2 * Real.exp 1 := by simp [intervalIntegral.integral_const, smul_eq_mul]
    have hterm : 2 * Real.exp (√2 ^ 2 / 2) / √2 = √2 * Real.exp 1 := by
      rw [Real.sq_sqrt zero_le_two, div_self two_ne_zero, div_eq_iff hsq2_pos.ne']
      have h2 : √2 * Real.exp 1 * √2 = √2 * √2 * Real.exp 1 := by ring
      rw [h2, Real.mul_self_sqrt zero_le_two]
    simp only [g, hterm]
    linarith
  have hgz := hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz) hz
  simp only [g] at hg_init hgz
  linarith

/-- Integrating a function against `gaussianReal 0 1` equals integrating against its density. -/
private lemma integral_gaussianReal_std (f : ℝ → ℝ) :
    ∫ x, f x ∂gaussianReal 0 1 = ∫ x, gaussianPDFReal 0 1 x * f x := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun x ↦ gaussianPDF_lt_top)]
  congr 1; funext x
  simp only [smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x)]

/-- Even integral over `Icc (-a) a` equals twice the integral over `0..a`. -/
private lemma setIntegral_Icc_even {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ}
    (heven : ∀ x, f (-x) = f x) (hint : IntervalIntegrable f volume (-a) a) :
    ∫ x in Icc (-a) a, f x = 2 * ∫ x in (0 : ℝ)..a, f x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have h1 : IntervalIntegrable f volume (-a) 0 :=
    hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (Or.inl ⟨by linarith, ha⟩)))
  have h2 : IntervalIntegrable f volume 0 a :=
    hint.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨by linarith, ha⟩)) right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hneg : ∫ x in (-a)..0, f x = ∫ x in (0 : ℝ)..a, f x := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a) f
    simp only [neg_zero] at h
    have heq : (fun x ↦ f (-x)) = f := funext heven
    rw [heq] at h
    exact h.symm
  rw [hneg]; ring

/-- Truncated first moment of `exp(u ζ² / 2)` for `ζ ∼ N(0, 1)`:
- for `0 ≤ u < 1`: `≤ (1 - u)^{-1/2}`;
- for `u = 1` and `a = √(2 log m)` (`m ≥ 3`): `= 2 √(log m / π)`. -/
private lemma trunc_first_moment_bounds {a : ℝ} (ha : 0 ≤ a) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let f : ℝ → ℝ := fun x ↦ if x ^ 2 ≤ a ^ 2 then Real.exp (u * x ^ 2 / 2) else 0
    (u < 1 → ∫ x, f x ∂gaussianReal 0 1 ≤ (√(1 - u))⁻¹) ∧
    (u = 1 → ∫ x, f x ∂gaussianReal 0 1 = 2 * a / √(2 * π)) := by
  intro f
  have hpdf : ∀ x : ℝ, gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) := by
    intro x; simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]; congr 2; ring
  have hset : {x : ℝ | x ^ 2 ≤ a ^ 2} = Icc (-a) a := by
    ext x; simp only [mem_ofPred_eq, mem_Icc]
    rw [sq_le_sq, abs_of_nonneg ha, abs_le]
  have hf_ind : ∀ x, gaussianPDFReal 0 1 x * f x =
      (Icc (-a) a).indicator (fun x ↦ gaussianPDFReal 0 1 x * Real.exp (u * x ^ 2 / 2)) x := by
    intro x
    by_cases hx : x ^ 2 ≤ a ^ 2
    · have hm : x ∈ Icc (-a) a := by rwa [← hset]
      simp [f, hx, indicator_of_mem hm]
    · have hm : x ∉ Icc (-a) a := by rwa [← hset]
      simp [f, hx, indicator_of_notMem hm]
  constructor
  · intro hlt
    have h1u : 0 < (1 - u) / 2 := by linarith
    have hdom : ∀ x : ℝ, gaussianPDFReal 0 1 x * f x ≤
        (√(2 * π))⁻¹ * Real.exp (-((1 - u) / 2) * x ^ 2) := by
      intro x
      have hprod : gaussianPDFReal 0 1 x * Real.exp (u * x ^ 2 / 2) =
          (√(2 * π))⁻¹ * Real.exp (-((1 - u) / 2) * x ^ 2) := by
        rw [hpdf x, mul_assoc, ← Real.exp_add]; congr 2; ring
      by_cases hx : x ^ 2 ≤ a ^ 2
      · simp only [f, hx, ite_true, hprod, le_rfl]
      · simp only [f, hx, ite_false, mul_zero]; positivity
    have hint_f : Integrable (fun x ↦ gaussianPDFReal 0 1 x * f x) := by
      refine (integrable_exp_neg_mul_sq h1u |>.const_mul (√(2 * π))⁻¹).mono' ?_ ?_
      · have hm : Measurable f :=
          Measurable.ite (measurableSet_le (measurable_id.pow_const 2) measurable_const)
            (by fun_prop) measurable_const
        exact ((measurable_gaussianPDFReal 0 1).mul hm).aestronglyMeasurable
      · refine ae_of_all _ fun x ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 x)
          (by by_cases h : x ^ 2 ≤ a ^ 2 <;> simp [f, h, (Real.exp_pos _).le]))]
        exact hdom x
    calc ∫ x, f x ∂gaussianReal 0 1
        = ∫ x, gaussianPDFReal 0 1 x * f x := integral_gaussianReal_std f
      _ ≤ ∫ x, (√(2 * π))⁻¹ * Real.exp (-((1 - u) / 2) * x ^ 2) :=
          integral_mono hint_f ((integrable_exp_neg_mul_sq h1u).const_mul _) hdom
      _ = (√(2 * π))⁻¹ * √(π / ((1 - u) / 2)) := by
          rw [integral_const_mul, integral_gaussian]
      _ = (√(1 - u))⁻¹ := by
          have h1u' : 0 < 1 - u := by linarith
          have hpi : 0 < π := Real.pi_pos
          have heq : π / ((1 - u) / 2) = (2 * π) / (1 - u) := by field_simp
          have hsq1 : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          have hsq2 : √(1 - u) ≠ 0 := (Real.sqrt_pos.mpr h1u').ne'
          rw [heq, Real.sqrt_div (by positivity)]
          field_simp
  · intro heq1
    subst heq1
    have hsimp : ∀ x, gaussianPDFReal 0 1 x * Real.exp (1 * x ^ 2 / 2) = (√(2 * π))⁻¹ := by
      intro x; rw [hpdf x, mul_assoc, ← Real.exp_add]
      have : -(1 / 2 : ℝ) * x ^ 2 + 1 * x ^ 2 / 2 = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    rw [integral_gaussianReal_std f]
    simp_rw [hf_ind, hsimp]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ a - -a), smul_eq_mul]
    ring

/-- Truncated second moment bound: for `a ≥ √2`, `0 ≤ u ≤ 1`,
`E[exp(u ζ²) 1_{ζ² ≤ a²}] ≤ 4 exp(a² / 2) / (√(2π) a)`. -/
private lemma trunc_second_moment_le {a : ℝ} (ha : √2 ≤ a) {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let f : ℝ → ℝ := fun x ↦ if x ^ 2 ≤ a ^ 2 then Real.exp (u * x ^ 2 / 2) else 0
    ∫ x, f x ^ 2 ∂gaussianReal 0 1 ≤ 4 * Real.exp (a ^ 2 / 2) / (√(2 * π) * a) := by
  intro f
  have ha0 : 0 ≤ a := (Real.sqrt_nonneg 2).trans ha
  have hpdf : ∀ x : ℝ, gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) := by
    intro x; simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]; congr 2; ring
  have hset : {x : ℝ | x ^ 2 ≤ a ^ 2} = Icc (-a) a := by
    ext x; simp only [mem_ofPred_eq, mem_Icc]
    rw [sq_le_sq, abs_of_nonneg ha0, abs_le]
  have hdom : ∀ x, gaussianPDFReal 0 1 x * f x ^ 2 ≤
      (Icc (-a) a).indicator (fun x ↦ (√(2 * π))⁻¹ * Real.exp (x ^ 2 / 2)) x := by
    intro x
    by_cases hx : x ^ 2 ≤ a ^ 2
    · have hm : x ∈ Icc (-a) a := by rwa [← hset]
      simp only [f, hx, ite_true, indicator_of_mem hm]
      rw [hpdf x, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      push_cast; nlinarith [sq_nonneg x]
    · have hm : x ∉ Icc (-a) a := by rwa [← hset]
      simp [f, hx, indicator_of_notMem hm]
  have hint_R : Integrable
      ((Icc (-a) a).indicator (fun x ↦ (√(2 * π))⁻¹ * Real.exp (x ^ 2 / 2))) := by
    refine (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc
  have hint_L : Integrable (fun x ↦ gaussianPDFReal 0 1 x * f x ^ 2) := by
    refine hint_R.mono' ?_ ?_
    · have hm : Measurable f :=
        Measurable.ite (measurableSet_le (measurable_id.pow_const 2) measurable_const)
          (by fun_prop) measurable_const
      exact ((measurable_gaussianPDFReal 0 1).mul (hm.pow_const 2)).aestronglyMeasurable
    · refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (sq_nonneg _))]
      exact hdom x
  calc ∫ x, f x ^ 2 ∂gaussianReal 0 1
      = ∫ x, gaussianPDFReal 0 1 x * f x ^ 2 := integral_gaussianReal_std _
    _ ≤ ∫ x, (Icc (-a) a).indicator (fun x ↦ (√(2 * π))⁻¹ * Real.exp (x ^ 2 / 2)) x :=
        integral_mono hint_L hint_R hdom
    _ = ∫ x in Icc (-a) a, (√(2 * π))⁻¹ * Real.exp (x ^ 2 / 2) :=
        integral_indicator measurableSet_Icc
    _ = (√(2 * π))⁻¹ * ∫ x in Icc (-a) a, Real.exp (x ^ 2 / 2) := integral_const_mul _ _
    _ = (√(2 * π))⁻¹ * (2 * ∫ x in (0 : ℝ)..a, Real.exp (x ^ 2 / 2)) := by
        rw [setIntegral_Icc_even ha0 (fun x ↦ by simp)
          ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (x ^ 2 / 2)).intervalIntegrable _ _)]
    _ ≤ (√(2 * π))⁻¹ * (2 * (2 * Real.exp (a ^ 2 / 2) / a)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (intervalIntegral_exp_half_sq_le ha) zero_le_two)
          (by positivity)
    _ = 4 * Real.exp (a ^ 2 / 2) / (√(2 * π) * a) := by ring

/-- Expectation of a function of a single coordinate under `stdGaussLaw (Fin m)`. -/
private lemma integral_stdGauss_coord {m : ℕ} (j : Fin m) (h : ℝ → ℝ) :
    ∫ ζ, h (ζ j) ∂GaussConc.stdGaussLaw (Fin m) = ∫ x, h x ∂gaussianReal 0 1 := by
  let F : Fin m → ℝ → ℝ := fun k x ↦ if k = j then h x else 1
  have hprod : ∀ ζ : Fin m → ℝ, ∏ k : Fin m, F k (ζ k) = h (ζ j) := fun ζ ↦ by
    simp [F]
  calc ∫ ζ, h (ζ j) ∂GaussConc.stdGaussLaw (Fin m)
      = ∫ ζ, ∏ k : Fin m, F k (ζ k) ∂Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1) := by
        simp_rw [hprod]
    _ = ∏ k : Fin m, ∫ x, F k x ∂gaussianReal 0 1 :=
        MeasureTheory.integral_fintype_prod_eq_prod _
    _ = ∫ x, h x ∂gaussianReal 0 1 := by
        have h1 : ∀ k : Fin m, ∫ x, F k x ∂gaussianReal 0 1 =
            if k = j then ∫ x, h x ∂gaussianReal 0 1 else 1 := fun k ↦ by
          by_cases hk : k = j <;> simp [F, hk]
        simp [h1]

/-- Expectation of a product of two distinct coordinates under `stdGaussLaw (Fin m)`. -/
private lemma integral_stdGauss_two_coords {m : ℕ} {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) (h : ℝ → ℝ) :
    ∫ ζ, h (ζ j₁) * h (ζ j₂) ∂GaussConc.stdGaussLaw (Fin m) =
      (∫ x, h x ∂gaussianReal 0 1) ^ 2 := by
  let F : Fin m → ℝ → ℝ := fun k x ↦ if k = j₁ ∨ k = j₂ then h x else 1
  have hprod : ∀ ζ : Fin m → ℝ, ∏ k : Fin m, F k (ζ k) = h (ζ j₁) * h (ζ j₂) := fun ζ ↦ by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)]
    have hj₂ : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hj₂]
    have hrest : ∏ k ∈ (Finset.univ.erase j₁).erase j₂, F k (ζ k) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        have hk2 := Finset.mem_erase.mp hk
        have hk1 := Finset.mem_erase.mp hk2.2
        simp [F, hk1.1, hk2.1]
    simp [F, hrest]
  calc ∫ ζ, h (ζ j₁) * h (ζ j₂) ∂GaussConc.stdGaussLaw (Fin m)
      = ∫ ζ, ∏ k : Fin m, F k (ζ k) ∂Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1) := by
        simp_rw [hprod]
    _ = ∏ k : Fin m, ∫ x, F k x ∂gaussianReal 0 1 :=
        MeasureTheory.integral_fintype_prod_eq_prod _
    _ = (∫ x, h x ∂gaussianReal 0 1) ^ 2 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)]
        have hj₂ : j₂ ∈ Finset.univ.erase j₁ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ hj₂]
        have hrest : ∏ k ∈ (Finset.univ.erase j₁).erase j₂, ∫ x, F k x ∂gaussianReal 0 1 = 1 :=
          Finset.prod_eq_one fun k hk ↦ by
            have hk2 := Finset.mem_erase.mp hk
            have hk1 := Finset.mem_erase.mp hk2.2
            simp [F, hk1.1, hk2.1]
        simp [F, hrest, sq]

/-- Chebyshev bound for the empirical average of bounded i.i.d. functions of standard normals. -/
private lemma stdGauss_avg_chebyshev {m : ℕ} (hm : 1 ≤ m) (f : ℝ → ℝ) (hf_meas : Measurable f)
    {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) :
    let μf := ∫ x, f x ∂gaussianReal 0 1
    GaussConc.stdGaussLaw (Fin m)
      {ζ | μf + 1 < (1 / (m : ℝ)) * ∑ j : Fin m, f (ζ j)} ≤
      ENNReal.ofReal ((1 / (m : ℝ)) * ∫ x, f x ^ 2 ∂gaussianReal 0 1) := by
  intro μf
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let g : ℝ → ℝ := fun x ↦ f x - μf
  have hg_meas : Measurable g := hf_meas.sub measurable_const
  have hg_bdd : ∀ x, |g x| ≤ M + |μf| := fun x ↦ by
    calc |f x - μf| ≤ |f x| + |μf| := abs_sub _ _
      _ ≤ M + |μf| := add_le_add (hf_bdd x) le_rfl
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hf_bdd 0)
  have hg_int1 : Integrable g (gaussianReal 0 1) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (M + |μf|) (ae_of_all _ fun x ↦ hg_bdd x)
  have hf_int1 : Integrable f (gaussianReal 0 1) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable M (ae_of_all _ fun x ↦ hf_bdd x)
  have hf2_int1 : Integrable (fun x ↦ f x ^ 2) (gaussianReal 0 1) :=
    Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable (M ^ 2)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd x) 2)
  have hg_mean : ∫ x, g x ∂gaussianReal 0 1 = 0 := by
    simp only [g, integral_sub hf_int1 (integrable_const μf), integral_const, probReal_univ,
      one_smul, μf, sub_self]
  have hg_var : ∫ x, g x ^ 2 ∂gaussianReal 0 1 ≤ ∫ x, f x ^ 2 ∂gaussianReal 0 1 := by
    have heq : (fun x ↦ g x ^ 2) = fun x ↦ f x ^ 2 - 2 * μf * f x + μf ^ 2 := by
      funext x; simp only [g]; ring
    have hf_mul_int : Integrable (fun x ↦ 2 * μf * f x) (gaussianReal 0 1) :=
      hf_int1.const_mul (2 * μf)
    have hdiff_int : Integrable (fun x ↦ f x ^ 2 - 2 * μf * f x) (gaussianReal 0 1) :=
      hf2_int1.sub hf_mul_int
    rw [heq, integral_add hdiff_int (integrable_const (μf ^ 2)),
      integral_sub hf2_int1 hf_mul_int, integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change ∫ x, f x ^ 2 ∂gaussianReal 0 1 - 2 * μf * μf + μf ^ 2 ≤ _
    nlinarith [sq_nonneg μf]
  let S : (Fin m → ℝ) → ℝ := fun ζ ↦ (1 / (m : ℝ)) * ∑ j : Fin m, g (ζ j)
  have hS_meas : Measurable S :=
    (Finset.measurable_sum Finset.univ fun j _ ↦ hg_meas.comp (measurable_pi_apply j)).const_mul _
  have hS2_int : Integrable (fun ζ ↦ S ζ ^ 2) (GaussConc.stdGaussLaw (Fin m)) := by
    refine Integrable.of_bound (hS_meas.pow_const 2).aestronglyMeasurable ((M + |μf|) ^ 2)
      (ae_of_all _ fun ζ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have hS_le : |S ζ| ≤ M + |μf| := by
      simp only [S, abs_mul, abs_of_pos (by positivity : 0 < 1 / (m : ℝ))]
      calc 1 / (m : ℝ) * |∑ j : Fin m, g (ζ j)|
          ≤ 1 / (m : ℝ) * ∑ j : Fin m, |g (ζ j)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ 1 / (m : ℝ) * ∑ _j : Fin m, (M + |μf|) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hg_bdd (ζ j)) (by positivity)
        _ = M + |μf| := by simp [Finset.sum_const]; field_simp
    exact pow_le_pow_left₀ (abs_nonneg _) hS_le 2
  have hpair_int : ∀ j₁ j₂ : Fin m,
      Integrable (fun ζ : Fin m → ℝ ↦ g (ζ j₁) * g (ζ j₂)) (GaussConc.stdGaussLaw (Fin m)) := by
    intro j₁ j₂
    refine Integrable.of_bound
      ((hg_meas.comp (measurable_pi_apply j₁)).mul
        (hg_meas.comp (measurable_pi_apply j₂))).aestronglyMeasurable
      ((M + |μf|) ^ 2) (ae_of_all _ fun ζ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (hg_bdd _) (hg_bdd _) (abs_nonneg _) (by positivity)
  have hS2_eq : ∫ ζ, S ζ ^ 2 ∂GaussConc.stdGaussLaw (Fin m) =
      (1 / (m : ℝ)) * ∫ x, g x ^ 2 ∂gaussianReal 0 1 := by
    have hexp : ∀ ζ : Fin m → ℝ, S ζ ^ 2 =
        (1 / (m : ℝ) ^ 2) * ∑ j₁ : Fin m, ∑ j₂ : Fin m, g (ζ j₁) * g (ζ j₂) := by
      intro ζ
      change ((1 / (m : ℝ)) * ∑ j : Fin m, g (ζ j)) ^ 2 = _
      rw [mul_pow, one_div, inv_pow, ← one_div, sq (∑ j : Fin m, g (ζ j))]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    simp_rw [hexp]
    rw [integral_const_mul,
      integral_finsetSum Finset.univ fun j₁ _ ↦
        integrable_finsetSum Finset.univ fun j₂ _ ↦ hpair_int j₁ j₂]
    have hinner : ∀ j₁ : Fin m,
        ∫ ζ, (∑ j₂ : Fin m, g (ζ j₁) * g (ζ j₂)) ∂GaussConc.stdGaussLaw (Fin m) =
          ∫ x, g x ^ 2 ∂gaussianReal 0 1 := by
      intro j₁
      rw [integral_finsetSum Finset.univ fun j₂ _ ↦ hpair_int j₁ j₂]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
      have hoff : ∑ j₂ ∈ Finset.univ.erase j₁,
          ∫ ζ, g (ζ j₁) * g (ζ j₂) ∂GaussConc.stdGaussLaw (Fin m) = 0 :=
        Finset.sum_eq_zero fun j₂ hj₂ ↦ by
          rw [integral_stdGauss_two_coords (Finset.mem_erase.mp hj₂).1.symm g, hg_mean,
            zero_pow two_ne_zero]
      rw [hoff, add_zero]
      simp_rw [← sq]
      exact integral_stdGauss_coord j₁ (fun x ↦ g x ^ 2)
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hsub : {ζ : Fin m → ℝ | μf + 1 < (1 / (m : ℝ)) * ∑ j : Fin m, f (ζ j)} ⊆
      {ζ : Fin m → ℝ | 1 ≤ S ζ ^ 2} := by
    intro ζ hζ
    simp only [mem_ofPred_eq] at hζ ⊢
    have hS_eq : S ζ = (1 / (m : ℝ)) * ∑ j : Fin m, f (ζ j) - μf := by
      simp only [S, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub]
      congr 1; field_simp
    have h1 : 1 < S ζ := by linarith
    nlinarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ζ ↦ sq_nonneg (S ζ)) hS2_int 1
  rw [one_mul, hS2_eq] at hmarkov
  calc GaussConc.stdGaussLaw (Fin m)
        {ζ | μf + 1 < (1 / (m : ℝ)) * ∑ j : Fin m, f (ζ j)}
      ≤ GaussConc.stdGaussLaw (Fin m) {ζ | 1 ≤ S ζ ^ 2} := measure_mono hsub
    _ = ENNReal.ofReal (GaussConc.stdGaussLaw (Fin m) {ζ | 1 ≤ S ζ ^ 2}).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal ((1 / (m : ℝ)) * ∫ x, g x ^ 2 ∂gaussianReal 0 1) :=
        ENNReal.ofReal_le_ofReal hmarkov
    _ ≤ ENNReal.ofReal ((1 / (m : ℝ)) * ∫ x, f x ^ 2 ∂gaussianReal 0 1) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hg_var (by positivity))

end ProfileHelpers

/-! ### Standard-Gaussian empirical profile bound and Lemma `appI:lem:profile`(b) -/

section ProfileMain

/-- Pure standard-Gaussian profile bound (core of Lemma `appI:lem:profile`(b)): for `m ≥ 3` and
`ζ ∼ N_m(0, I)`, outside probability at most `89 * log(log m) / √(log m)`,
`(1 / m) ∑ⱼ exp(u ζⱼ² / 2) ≤ 3 (1 - u)^{-1/2}` for every `0 ≤ u < 1`. -/
theorem profile_stdGauss {m : ℕ} (hm : 3 ≤ m) :
    GaussConc.stdGaussLaw (Fin m)
      {ζ | ∃ u : ℝ, 0 ≤ u ∧ u < 1 ∧
        3 * (1 - u) ^ (-(1 / 2 : ℝ)) < (1 / (m : ℝ)) * ∑ j : Fin m, Real.exp (u * ζ j ^ 2 / 2)} ≤
      ENNReal.ofReal (89 * Real.log (Real.log m) / √(Real.log m)) := by
  have hm1 : 1 ≤ m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨hlogm_gt, hloglog_ge, hlog2_gt⟩ := profile_log_bounds hm
  have hlogm_pos : 0 < Real.log m := by linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hpi1 : (1 : ℝ) ≤ π := by linarith
  set T : ℝ := 2 * Real.log m
  set a : ℝ := √T
  have hT_gt2 : 2 < T := by simp only [T]; linarith
  have ha_ge : √2 ≤ a := Real.sqrt_le_sqrt hT_gt2.le
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) ha_ge
  have ha2 : a ^ 2 = T := Real.sq_sqrt (by linarith)
  have hexp_a2 : Real.exp (a ^ 2 / 2) = m := by
    rw [ha2]; simp only [T]; rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hm']
  -- Dyadic grid: `K = ⌈log(log m) / log 2⌉ ≥ 1`, `u i = 1 - 2^{-i}` for `i ≤ K`, `u (K+1) = 1`
  set K : ℕ := Nat.ceil (Real.log (Real.log m) / Real.log 2)
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : Real.log (Real.log m) / Real.log 2 ≤ 0 := by
      have := Nat.le_ceil (Real.log (Real.log m) / Real.log 2)
      simp only [K, h0, Nat.cast_zero] at this
      exact this
    have hpos : 0 < Real.log (Real.log m) / Real.log 2 := div_pos (by linarith) hlog2_pos
    linarith)
  have hK_le : (K : ℝ) ≤ 2 * Real.log (Real.log m) + 1 := by
    have hlt := Nat.ceil_lt_add_one
      (div_nonneg (by linarith : 0 ≤ Real.log (Real.log m)) hlog2_pos.le)
    have hdiv : Real.log (Real.log m) / Real.log 2 ≤ 2 * Real.log (Real.log m) := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    linarith
  have hlogm_le_2K : Real.log m ≤ (2 : ℝ) ^ K := by
    have h1 : Real.log (Real.log m) / Real.log 2 ≤ K := Nat.le_ceil _
    have h2 : Real.log (Real.log m) ≤ K * Real.log 2 := (div_le_iff₀ hlog2_pos).mp h1
    have h3 : Real.log (Real.log m) ≤ Real.log ((2 : ℝ) ^ K) := by
      rwa [Real.log_pow]
    exact (Real.log_le_log_iff hlogm_pos (by positivity)).mp h3
  let uGrid : ℕ → ℝ := fun i ↦ if i ≤ K then 1 - ((2 : ℝ) ^ i)⁻¹ else 1
  have huGrid_bounds : ∀ i : ℕ, 0 ≤ uGrid i ∧ uGrid i ≤ 1 := fun i ↦ by
    by_cases hi : i ≤ K
    · simp only [uGrid, hi, ite_true]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      have h2 : ((2 : ℝ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      have h3 : 0 ≤ ((2 : ℝ) ^ i)⁻¹ := by positivity
      exact ⟨by linarith, by linarith⟩
    · simp only [uGrid, hi, ite_false]; exact ⟨zero_le_one, le_rfl⟩
  -- Truncated function and mean at parameter `u`
  let fT : ℝ → ℝ → ℝ := fun u x ↦ if x ^ 2 ≤ a ^ 2 then Real.exp (u * x ^ 2 / 2) else 0
  let μT : ℝ → ℝ := fun u ↦ ∫ x, fT u x ∂gaussianReal 0 1
  -- Bad event `E_A`: `∃ j, T < ζ j ^ 2`
  let EA : Set (Fin m → ℝ) := {ζ | ∃ j : Fin m, T < ζ j ^ 2}
  -- Bad event `E_B`: `∃ i ∈ Icc 1 (K + 1), μT (uGrid i) + 1 < (1 / m) ∑ j, fT (uGrid i) (ζ j)`
  let EB : Set (Fin m → ℝ) :=
    ⋃ i ∈ Finset.Icc 1 (K + 1),
      {ζ | μT (uGrid i) + 1 < (1 / (m : ℝ)) * ∑ j : Fin m, fT (uGrid i) (ζ j)}
  -- Step 1: Inclusion of the profile bad event in `EA ∪ EB`
  have hsub : {ζ : Fin m → ℝ | ∃ u : ℝ, 0 ≤ u ∧ u < 1 ∧
      3 * (1 - u) ^ (-(1 / 2 : ℝ)) < (1 / (m : ℝ)) * ∑ j : Fin m, Real.exp (u * ζ j ^ 2 / 2)} ⊆
      EA ∪ EB := by
    intro ζ hζ
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨hA, hB⟩ := hnot
    have hζ_le : ∀ j : Fin m, ζ j ^ 2 ≤ a ^ 2 := by
      intro j; rw [ha2]; by_contra h; exact hA ⟨j, not_le.mp h⟩
    have hB' : ∀ i ∈ Finset.Icc 1 (K + 1),
        (1 / (m : ℝ)) * ∑ j : Fin m, fT (uGrid i) (ζ j) ≤ μT (uGrid i) + 1 := by
      intro i hi; by_contra h
      exact hB (Set.mem_iUnion₂.mpr ⟨i, hi, not_le.mp h⟩)
    obtain ⟨u, hu0, hu1, hlt⟩ := hζ
    -- Find `i ∈ {0, ..., K}` with `uGrid i ≤ u < uGrid (i + 1)`
    have hex_i : ∃ i ≤ K, uGrid i ≤ u ∧ u < uGrid (i + 1) := by
      by_cases huK : u < uGrid K
      · -- `1 - u > 2^{-K}`, pick the largest `i < K` with `1 - 2^{-i} ≤ u`
        have hex : ∃ i : ℕ, u < uGrid (i + 1) := ⟨K, by simp [uGrid, hu1]⟩
        let i := Nat.find hex
        have hi_lt : u < uGrid (i + 1) := Nat.find_spec hex
        have hi_leK : i ≤ K := by
          by_contra hgt
          have hK_lt : K < i := not_le.mp hgt
          have hnotK := Nat.find_min hex (show K - 1 < i by omega)
          have hKeq : K - 1 + 1 = K := by omega
          rw [hKeq] at hnotK
          exact hnotK huK
        have hi_ge : uGrid i ≤ u := by
          rcases Nat.eq_zero_or_pos i with hi0 | hipos
          · simp [uGrid, hi0, hu0]
          · have hprev := Nat.find_min hex (Nat.sub_lt hipos one_pos)
            have hpeq : i - 1 + 1 = i := by omega
            rw [hpeq] at hprev
            exact not_lt.mp hprev
        exact ⟨i, hi_leK, hi_ge, hi_lt⟩
      · refine ⟨K, le_rfl, not_lt.mp huK, ?_⟩
        simp [uGrid, hu1]
    obtain ⟨i, hiK, hui_le, hui_lt⟩ := hex_i
    have hi1_mem : i + 1 ∈ Finset.Icc 1 (K + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1u_pos : 0 < 1 - u := by linarith
    have h1u_le : 1 - u ≤ ((2 : ℝ) ^ i)⁻¹ := by
      simp only [uGrid, hiK, ite_true] at hui_le; linarith
    -- Bound `μT (uGrid (i + 1)) ≤ √2 * (√(1 - u))⁻¹`
    have hμ_le : μT (uGrid (i + 1)) ≤ √2 * (√(1 - u))⁻¹ := by
      have hfm := trunc_first_moment_bounds ha_pos.le (huGrid_bounds (i + 1)).1
        (huGrid_bounds (i + 1)).2
      by_cases hi_ltK : i + 1 ≤ K
      · have hu_eq : uGrid (i + 1) = 1 - ((2 : ℝ) ^ (i + 1))⁻¹ := by simp [uGrid, hi_ltK]
        have hu_lt1 : uGrid (i + 1) < 1 := by
          rw [hu_eq]
          have : (0 : ℝ) < ((2 : ℝ) ^ (i + 1))⁻¹ := by positivity
          linarith
        have h1 := hfm.1 hu_lt1
        have h1sub : 1 - uGrid (i + 1) = ((2 : ℝ) ^ (i + 1))⁻¹ := by rw [hu_eq]; ring
        rw [h1sub, Real.sqrt_inv, inv_inv] at h1
        have hsq : √((2 : ℝ) ^ (i + 1)) = √2 * √((2 : ℝ) ^ i) := by
          rw [pow_succ, mul_comm, Real.sqrt_mul zero_le_two]
        have hinv_le : √((2 : ℝ) ^ i) ≤ (√(1 - u))⁻¹ := by
          rw [← inv_inv (√((2 : ℝ) ^ i)), ← Real.sqrt_inv]
          exact inv_anti₀ (Real.sqrt_pos.mpr h1u_pos) (Real.sqrt_le_sqrt h1u_le)
        calc μT (uGrid (i + 1)) ≤ √((2 : ℝ) ^ (i + 1)) := h1
          _ = √2 * √((2 : ℝ) ^ i) := hsq
          _ ≤ √2 * (√(1 - u))⁻¹ := mul_le_mul_of_nonneg_left hinv_le (Real.sqrt_nonneg 2)
      · have hi_eqK : i = K := by omega
        have hu_eq1 : uGrid (i + 1) = 1 := by simp [uGrid, hi_ltK]
        have h1 := hfm.2 hu_eq1
        have h2a : 2 * a / √(2 * π) ≤ √2 * √(Real.log m) := by
          have h4pi : (2 : ℝ) ≤ √(2 * π) :=
            calc (2 : ℝ) = √4 := by norm_num
              _ ≤ √(2 * π) := Real.sqrt_le_sqrt (by linarith)
          have ha_eq : a = √2 * √(Real.log m) := by
            simp only [a, T]; exact Real.sqrt_mul zero_le_two _
          calc 2 * a / √(2 * π)
              ≤ 2 * a / 2 := div_le_div_of_nonneg_left (by positivity) zero_lt_two h4pi
            _ = a := by ring
            _ = √2 * √(Real.log m) := ha_eq
        have hlog_le : √(Real.log m) ≤ √((2 : ℝ) ^ K) := Real.sqrt_le_sqrt hlogm_le_2K
        have hinv_le : √((2 : ℝ) ^ K) ≤ (√(1 - u))⁻¹ := by
          rw [← inv_inv (√((2 : ℝ) ^ K)), ← Real.sqrt_inv]
          exact inv_anti₀ (Real.sqrt_pos.mpr h1u_pos)
            (Real.sqrt_le_sqrt (by rwa [← hi_eqK]))
        calc μT (uGrid (i + 1)) = 2 * a / √(2 * π) := h1
          _ ≤ √2 * √(Real.log m) := h2a
          _ ≤ √2 * √((2 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg 2)
          _ ≤ √2 * (√(1 - u))⁻¹ := mul_le_mul_of_nonneg_left hinv_le (Real.sqrt_nonneg 2)
    -- Monotonicity on `EAᶜ`: `M(u) = M_T(u) ≤ M_T(uGrid (i + 1)) ≤ μT + 1 ≤ 3 (1 - u)^{-1/2}`
    have hM_le : (1 / (m : ℝ)) * ∑ j : Fin m, Real.exp (u * ζ j ^ 2 / 2) ≤
        (1 / (m : ℝ)) * ∑ j : Fin m, fT (uGrid (i + 1)) (ζ j) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
      simp only [fT, hζ_le j, ite_true]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (ζ j)])
    have h1_le_inv : (1 : ℝ) ≤ (√(1 - u))⁻¹ := by
      have hsq1 : √(1 - u) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt (show 1 - u ≤ 1 by linarith)
      exact one_le_inv₀ (Real.sqrt_pos.mpr h1u_pos) |>.mpr hsq1
    have hsqrt2_le : √2 ≤ 2 :=
      calc √2 ≤ √4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by norm_num
    have hrpow_eq : (1 - u) ^ (-(1 / 2 : ℝ)) = (√(1 - u))⁻¹ := by
      rw [Real.rpow_neg h1u_pos.le, ← Real.sqrt_eq_rpow]
    rw [hrpow_eq] at hlt
    have hBi := hB' (i + 1) hi1_mem
    nlinarith
  -- Step 2: Bound `P(EA) ≤ 1 / √(π log m)` via `gaussianReal_Ioi_le_mills`
  have hPA : GaussConc.stdGaussLaw (Fin m) EA ≤ ENNReal.ofReal (1 / √(π * Real.log m)) := by
    have hEA_eq : EA = ⋃ j ∈ (Finset.univ : Finset (Fin m)), {ζ | a < |ζ j|} := by
      ext ζ; simp only [EA, mem_ofPred_eq, mem_iUnion, Finset.mem_univ, exists_true_left]
      refine exists_congr fun j ↦ ?_
      rw [← ha2, sq_lt_sq, abs_of_pos ha_pos]
    rw [hEA_eq]
    have hcoord : ∀ j : Fin m,
        GaussConc.stdGaussLaw (Fin m) {ζ | a < |ζ j|} ≤
          ENNReal.ofReal (1 / (m * √(π * Real.log m))) := by
      intro j
      have hmp : MeasurePreserving (fun ζ : Fin m → ℝ ↦ ζ j)
          (GaussConc.stdGaussLaw (Fin m)) (gaussianReal 0 1) :=
        measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) j
      have hSm : MeasurableSet {x : ℝ | a < |x|} :=
        measurableSet_lt measurable_const measurable_id.abs
      have hpre : {ζ : Fin m → ℝ | a < |ζ j|} = (fun ζ ↦ ζ j) ⁻¹' {x | a < |x|} := rfl
      rw [hpre, hmp.measure_preimage hSm.nullMeasurableSet]
      have hsub_abs : {x : ℝ | a < |x|} ⊆ Ioi a ∪ Iic (-a) := by
        intro x hx; simp only [mem_ofPred_eq] at hx
        rcases le_or_gt 0 x with h | h
        · left; rwa [abs_of_nonneg h] at hx
        · right; rw [abs_of_neg h] at hx; simp only [mem_Iic]; linarith
      have hIic : gaussianReal 0 1 (Iic (-a)) = gaussianReal 0 1 (Ioi a) := by
        rw [gaussianReal_apply_eq_integral 0 one_ne_zero,
          gaussianReal_apply_eq_integral 0 one_ne_zero]
        congr 1
        rw [← integral_comp_neg_Ioi]
        congr 1; ext x; simp [gaussianPDFReal]
      have hmills := gaussianReal_Ioi_le_mills ha_pos
      have hval : 2 * ((√(2 * π))⁻¹ * a⁻¹ * Real.exp (-a ^ 2 / 2)) =
          1 / (m * √(π * Real.log m)) := by
        have hexp_neg : Real.exp (-a ^ 2 / 2) = (m : ℝ)⁻¹ := by
          rw [neg_div, Real.exp_neg, hexp_a2]
        rw [hexp_neg]
        have hsqrt : √(2 * π) * a = 2 * √(π * Real.log m) := by
          simp only [a, T]
          rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * π),
            show 2 * π * (2 * Real.log m) = 2 ^ 2 * (π * Real.log m) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
        have hpi0 : 0 < √(π * Real.log m) := Real.sqrt_pos.mpr (by positivity)
        have h2pi0 : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
        field_simp
        nlinarith
      calc gaussianReal 0 1 {x | a < |x|}
          ≤ gaussianReal 0 1 (Ioi a ∪ Iic (-a)) := measure_mono hsub_abs
        _ ≤ gaussianReal 0 1 (Ioi a) + gaussianReal 0 1 (Iic (-a)) := measure_union_le _ _
        _ = gaussianReal 0 1 (Ioi a) + gaussianReal 0 1 (Ioi a) := by rw [hIic]
        _ = ENNReal.ofReal (2 * (gaussianReal 0 1 (Ioi a)).toReal) := by
            rw [two_mul, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ ENNReal.ofReal (2 * ((√(2 * π))⁻¹ * a⁻¹ * Real.exp (-a ^ 2 / 2))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmills zero_le_two)
        _ = ENNReal.ofReal (1 / (m * √(π * Real.log m))) := by rw [hval]
    calc GaussConc.stdGaussLaw (Fin m) (⋃ j ∈ (Finset.univ : Finset (Fin m)), _)
        ≤ ∑ j : Fin m, GaussConc.stdGaussLaw (Fin m) {ζ | a < |ζ j|} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _j : Fin m, ENNReal.ofReal (1 / (m * √(π * Real.log m))) :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = ENNReal.ofReal (1 / √(π * Real.log m)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; field_simp
  -- Step 3: Bound `P(EB) ≤ 2 (K + 1) / √(log m)` via Chebyshev
  have hPB : GaussConc.stdGaussLaw (Fin m) EB ≤
      ENNReal.ofReal (2 * ((K : ℝ) + 1) / √(Real.log m)) := by
    have hBi : ∀ i ∈ Finset.Icc 1 (K + 1),
        GaussConc.stdGaussLaw (Fin m)
          {ζ | μT (uGrid i) + 1 < (1 / (m : ℝ)) * ∑ j : Fin m, fT (uGrid i) (ζ j)} ≤
          ENNReal.ofReal (2 / √(Real.log m)) := by
      intro i _
      obtain ⟨hu0, hu1⟩ := huGrid_bounds i
      have hfm : Measurable (fT (uGrid i)) :=
        Measurable.ite (measurableSet_le (measurable_id.pow_const 2) measurable_const)
          (by fun_prop) measurable_const
      have hfbdd : ∀ x, |fT (uGrid i) x| ≤ m := fun x ↦ by
        by_cases hx : x ^ 2 ≤ a ^ 2
        · simp only [fT, hx, ite_true, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (uGrid i * x ^ 2 / 2)
              ≤ Real.exp (a ^ 2 / 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
            _ = m := hexp_a2
        · simp [fT, hx, hm'.le]
      have hch := stdGauss_avg_chebyshev hm1 (fT (uGrid i)) hfm hfbdd
      have h2m := trunc_second_moment_le ha_ge hu0 hu1
      refine hch.trans (ENNReal.ofReal_le_ofReal ?_)
      have hsqrt : √(2 * π) * a = 2 * √(π * Real.log m) := by
        simp only [a, T]
        rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * π),
          show 2 * π * (2 * Real.log m) = 2 ^ 2 * (π * Real.log m) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
      have hval : (1 / (m : ℝ)) * (4 * Real.exp (a ^ 2 / 2) / (√(2 * π) * a)) =
          2 / √(π * Real.log m) := by
        rw [hexp_a2, hsqrt]; field_simp; ring
      have hpi_le : √(Real.log m) ≤ √(π * Real.log m) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_left hlogm_pos.le hpi1)
      calc (1 / (m : ℝ)) * ∫ x, fT (uGrid i) x ^ 2 ∂gaussianReal 0 1
          ≤ (1 / (m : ℝ)) * (4 * Real.exp (a ^ 2 / 2) / (√(2 * π) * a)) :=
            mul_le_mul_of_nonneg_left h2m (by positivity)
        _ = 2 / √(π * Real.log m) := hval
        _ ≤ 2 / √(Real.log m) :=
            div_le_div_of_nonneg_left zero_le_two (Real.sqrt_pos.mpr hlogm_pos) hpi_le
    calc GaussConc.stdGaussLaw (Fin m) EB
        ≤ ∑ i ∈ Finset.Icc 1 (K + 1),
            GaussConc.stdGaussLaw (Fin m)
              {ζ | μT (uGrid i) + 1 < (1 / (m : ℝ)) * ∑ j : Fin m, fT (uGrid i) (ζ j)} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ Finset.Icc 1 (K + 1), ENNReal.ofReal (2 / √(Real.log m)) :=
          Finset.sum_le_sum hBi
      _ = ENNReal.ofReal (2 * ((K : ℝ) + 1) / √(Real.log m)) := by
          rw [Finset.sum_const, Nat.card_Icc, show K + 1 + 1 - 1 = K + 1 by omega, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; push_cast; ring
  -- Step 4: Combine `EA` and `EB` into `89 * log(log m) / √(log m)`
  calc GaussConc.stdGaussLaw (Fin m) _
      ≤ GaussConc.stdGaussLaw (Fin m) (EA ∪ EB) := measure_mono hsub
    _ ≤ GaussConc.stdGaussLaw (Fin m) EA + GaussConc.stdGaussLaw (Fin m) EB :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (1 / √(π * Real.log m)) +
          ENNReal.ofReal (2 * ((K : ℝ) + 1) / √(Real.log m)) := add_le_add hPA hPB
    _ = ENNReal.ofReal (1 / √(π * Real.log m) + 2 * ((K : ℝ) + 1) / √(Real.log m)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (89 * Real.log (Real.log m) / √(Real.log m)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 / √(π * Real.log m) ≤ 1 / √(Real.log m) :=
          div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hlogm_pos)
            (Real.sqrt_le_sqrt (le_mul_of_one_le_left hlogm_pos.le hpi1))
        have hnum : 1 + 2 * ((K : ℝ) + 1) ≤ 89 * Real.log (Real.log m) := by linarith
        calc 1 / √(π * Real.log m) + 2 * ((K : ℝ) + 1) / √(Real.log m)
            ≤ 1 / √(Real.log m) + 2 * ((K : ℝ) + 1) / √(Real.log m) := add_le_add h1 le_rfl
          _ = (1 + 2 * ((K : ℝ) + 1)) / √(Real.log m) := by ring
          _ ≤ 89 * Real.log (Real.log m) / √(Real.log m) :=
              div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)

/-- The empirical score-bias profile event `cE` of Lemma `appI:lem:profile`(b), formulated with
the Borel measurable selection `measBetaStar`/`measQStar`/`measScoreBias`. -/
noncomputable def profileEvent (s : Scales) (n : ℕ) {p : ℕ} (β0 : Fin p → ℝ) :
    Set (Matrix (Fin n) (Fin p) ℝ) :=
  let S0 := suppOf β0
  let m : ℝ := (p : ℝ) - S0.card
  {X |
    let q := measQStar s β0 (colSubmatrix X S0)
    ∀ t : ℝ, 0 ≤ t → (q = 0 ∨ 2 * t * s.τx ^ 2 * q < 1) →
      (1 / m) * ∑ j : {j : Fin p // j ∉ S0},
          Real.exp (t * measScoreBias s β0 X j.1 ^ 2) ≤
        3 * (1 - 2 * t * s.τx ^ 2 * q) ^ (-(1 / 2 : ℝ))}

/-- On any design `X` where `E₀[J_{S₀}]` has a unique global minimizer, `X ∈ profileEvent s n β0`
is equivalent to the profile inequality stated with `Scales.scoreBias` and `Scales.qStar`. -/
lemma profileEvent_iff_scoreBias (s : Scales) {n p : ℕ} (hn : 0 < n) (β0 : Fin p → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ)
    (huniq : ∀ b : (Truth.supp ⟨X, β0⟩) → ℝ,
      (∀ b', s.popJ ⟨X, β0⟩ (Truth.supp ⟨X, β0⟩) b ≤
        s.popJ ⟨X, β0⟩ (Truth.supp ⟨X, β0⟩) b') →
      b = s.betaStar ⟨X, β0⟩) :
    let S0 := suppOf β0
    let m : ℝ := (p : ℝ) - S0.card
    X ∈ profileEvent s n β0 ↔
      ∀ t : ℝ, 0 ≤ t → (s.qStar ⟨X, β0⟩ = 0 ∨ 2 * t * s.τx ^ 2 * s.qStar ⟨X, β0⟩ < 1) →
        (1 / m) * ∑ j : {j : Fin p // j ∉ S0},
            Real.exp (t * s.scoreBias ⟨X, β0⟩ j.1 ^ 2) ≤
          3 * (1 - 2 * t * s.τx ^ 2 * s.qStar ⟨X, β0⟩) ^ (-(1 / 2 : ℝ)) := by
  have hβ := measBetaStar_eq_betaStar_of_unique s hn β0 X huniq
  have hq := measQStar_eq_qStar s β0 X hβ
  have hL : ∀ j : Fin p, measScoreBias s β0 X j = s.scoreBias ⟨X, β0⟩ j :=
    measScoreBias_eq_scoreBias s β0 X hβ
  simp only [profileEvent, mem_ofPred_eq, hq, hL]

/-- Density reduction to `ℚ`: for any `c ≥ 0` and finite weights `w`, an exponential profile bound
holds for all `t ∈ [0, ∞)` (if `c = 0`) or `t ∈ [0, 1/c)` (if `c > 0`) iff it fails at no
rational `r : ℚ`. -/
private lemma profile_fail_iff_rat {ι : Type*} [Fintype ι] (m c : ℝ) (hc : 0 ≤ c) (w : ι → ℝ) :
    (∃ t : ℝ, 0 ≤ t ∧ (c = 0 ∨ t * c < 1) ∧
      3 * (1 - t * c) ^ (-(1 / 2 : ℝ)) < (1 / m) * ∑ j : ι, Real.exp (t * w j)) ↔
    (∃ r : ℚ, 0 ≤ (r : ℝ) ∧ (c = 0 ∨ (r : ℝ) * c < 1) ∧
      3 * (1 - (r : ℝ) * c) ^ (-(1 / 2 : ℝ)) < (1 / m) * ∑ j : ι, Real.exp ((r : ℝ) * w j)) := by
  constructor
  · rintro ⟨t, ht0, htc, hlt⟩
    let F : ℝ → ℝ := fun x ↦
      (1 / m) * ∑ j : ι, Real.exp (x * w j) - 3 * (1 - x * c) ^ (-(1 / 2 : ℝ))
    have h1tc : 0 < 1 - t * c := by
      rcases htc with rfl | h
      · simp
      · linarith
    have hF_cont : ContinuousAt F t := by
      refine ContinuousAt.sub ?_ ?_
      · exact Continuous.continuousAt
          (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
            Real.continuous_exp.comp (continuous_id.mul continuous_const)))
      · refine ContinuousAt.const_mul ?_ 3
        refine ContinuousAt.rpow_const ?_ (Or.inl h1tc.ne')
        exact (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt
    have hFt : 0 < F t := sub_pos.mpr hlt
    have hnhds : ∀ᶠ x in nhds t, 0 < F x := hF_cont.eventually (Ioi_mem_nhds hFt)
    obtain ⟨δ, hδpos, hδball⟩ := Metric.eventually_nhds_iff.mp hnhds
    let δ' : ℝ := if c = 0 then δ else min δ ((1 - t * c) / (2 * c))
    have hδ'pos : 0 < δ' := by
      by_cases hc0 : c = 0
      · simp [δ', hc0, hδpos]
      · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        simp only [δ', hc0, ite_false]
        exact lt_min hδpos (by positivity)
    obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn (show t < t + δ' by linarith)
    refine ⟨r, by linarith, ?_, ?_⟩
    · by_cases hc0 : c = 0
      · left; exact hc0
      · right
        have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        have hδ'le : δ' ≤ (1 - t * c) / (2 * c) := by simp [δ', hc0]
        have hr_le : (r : ℝ) * c < t * c + (1 - t * c) / 2 := by
          calc (r : ℝ) * c < (t + δ') * c := mul_lt_mul_of_pos_right hr_lt hcpos
            _ ≤ (t + (1 - t * c) / (2 * c)) * c :=
                mul_le_mul_of_nonneg_right (by linarith) hc
            _ = t * c + (1 - t * c) / 2 := by field_simp
        linarith
    · have hdist : dist (r : ℝ) t < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have hδ'le : δ' ≤ δ := by by_cases hc0 : c = 0 <;> simp [δ', hc0]
        linarith
      exact sub_pos.mp (hδball hdist)
  · rintro ⟨r, hr0, hrc, hlt⟩
    exact ⟨r, hr0, hrc, hlt⟩

/-- `profileEvent s n β0` is Borel measurable. -/
lemma measurableSet_profileEvent (s : Scales) (n : ℕ) {p : ℕ} (β0 : Fin p → ℝ) :
    MeasurableSet (profileEvent s n β0) := by
  set S0 := suppOf β0
  set m : ℝ := (p : ℝ) - S0.card
  suffices h : MeasurableSet (profileEvent s n β0)ᶜ from h.of_compl
  have hEq : (profileEvent s n β0)ᶜ =
      ⋃ r : ℚ,
        {X | 0 ≤ (r : ℝ) ∧
          (measQStar s β0 (colSubmatrix X S0) = 0 ∨
            2 * (r : ℝ) * s.τx ^ 2 * measQStar s β0 (colSubmatrix X S0) < 1) ∧
          3 * (1 - 2 * (r : ℝ) * s.τx ^ 2 * measQStar s β0 (colSubmatrix X S0)) ^
              (-(1 / 2 : ℝ)) <
            (1 / m) * ∑ j : {j : Fin p // j ∉ S0},
              Real.exp ((r : ℝ) * measScoreBias s β0 X j.1 ^ 2)} := by
    ext X
    simp only [mem_compl_iff, profileEvent, mem_ofPred_eq, not_forall, not_le, mem_iUnion]
    set q := measQStar s β0 (colSubmatrix X S0)
    have hq0 : 0 ≤ q := measQStar_nonneg s β0 _
    have hiff := profile_fail_iff_rat m (2 * s.τx ^ 2 * q) (by positivity)
      (fun j : {j : Fin p // j ∉ S0} ↦ measScoreBias s β0 X j.1 ^ 2)
    have hzero : (2 * s.τx ^ 2 * q = 0) ↔ q = 0 := by
      have : 2 * s.τx ^ 2 ≠ 0 := by have := s.τx_pos; positivity
      simp [this]
    have hmul : ∀ t : ℝ, t * (2 * s.τx ^ 2 * q) = 2 * t * s.τx ^ 2 * q := fun t ↦ by ring
    simp only [hzero, hmul] at hiff
    rw [← hiff]
    constructor
    · rintro ⟨t, ht0, htc, hlt⟩; exact ⟨t, ht0, htc, hlt⟩
    · rintro ⟨t, ht0, htc, hlt⟩; exact ⟨t, ht0, htc, hlt⟩
  rw [hEq]
  refine MeasurableSet.iUnion fun r ↦ ?_
  have hqm : Measurable fun X : Matrix (Fin n) (Fin p) ℝ ↦
      measQStar s β0 (colSubmatrix X S0) :=
    (measurable_measQStar s β0).comp (measurable_colSubmatrix S0)
  have h1 : MeasurableSet {X : Matrix (Fin n) (Fin p) ℝ | 0 ≤ (r : ℝ)} :=
    measurableSet_le measurable_const measurable_const
  have h2 : MeasurableSet {X : Matrix (Fin n) (Fin p) ℝ |
      measQStar s β0 (colSubmatrix X S0) = 0 ∨
      2 * (r : ℝ) * s.τx ^ 2 * measQStar s β0 (colSubmatrix X S0) < 1} :=
    (measurableSet_eq_fun hqm measurable_const).union
      (measurableSet_lt (hqm.const_mul _) measurable_const)
  have h3 : MeasurableSet {X : Matrix (Fin n) (Fin p) ℝ |
      3 * (1 - 2 * (r : ℝ) * s.τx ^ 2 * measQStar s β0 (colSubmatrix X S0)) ^
          (-(1 / 2 : ℝ)) <
        (1 / m) * ∑ j : {j : Fin p // j ∉ S0},
          Real.exp ((r : ℝ) * measScoreBias s β0 X j.1 ^ 2)} := by
    have hL : Measurable fun X : Matrix (Fin n) (Fin p) ℝ ↦
        3 * (1 - 2 * (r : ℝ) * s.τx ^ 2 * measQStar s β0 (colSubmatrix X S0)) ^ (-(1 / 2 : ℝ)) :=
      ((measurable_const.sub (hqm.const_mul _)).pow_const _).const_mul 3
    have hR : Measurable fun X : Matrix (Fin n) (Fin p) ℝ ↦
        (1 / m) * ∑ j : {j : Fin p // j ∉ S0},
          Real.exp ((r : ℝ) * measScoreBias s β0 X j.1 ^ 2) := by
      have hsum : Measurable fun X : Matrix (Fin n) (Fin p) ℝ ↦
          ∑ j : {j : Fin p // j ∉ S0}, Real.exp ((r : ℝ) * measScoreBias s β0 X j.1 ^ 2) :=
        Finset.measurable_sum Finset.univ fun j _ ↦
          (((measurable_measScoreBias s β0 j.1).pow_const 2).const_mul _).exp
      exact hsum.const_mul _
    exact measurableSet_lt hL hR
  exact h1.inter (h2.inter h3)

/-- Lemma `appI:lem:profile`(b): assuming `p - |S₀| ≥ 3` (and `n ≥ 1`), the complement of the
score-bias profile event `profileEvent s n β0` has probability at most
`89 * log(log(p - |S₀|)) / √(log(p - |S₀|))`.

Status: proved. -/
theorem scoreBias_profile (s : Scales) {n p : ℕ} (hn : 0 < n) (β0 : Fin p → ℝ)
    (hm : 3 ≤ p - (suppOf β0).card) :
    let m : ℝ := (p : ℝ) - (suppOf β0).card
    (designLaw s n p (profileEvent s n β0)ᶜ).toReal ≤
      89 * Real.log (Real.log m) / √(Real.log m) := by
  intro m
  set S0 := suppOf β0
  set mN : ℕ := p - S0.card
  have hS0_le : S0.card ≤ p := by
    have := Finset.card_le_univ S0; rwa [Fintype.card_fin] at this
  have hm_eq : (mN : ℝ) = m := Nat.cast_sub hS0_le
  have hcard : Fintype.card {j : Fin p // j ∉ S0} = mN := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  let eJ : {j : Fin p // j ∉ S0} ≃ Fin mN := Fintype.equivFinOfCardEq hcard
  have hbound0 : 0 ≤ 89 * Real.log (Real.log m) / √(Real.log m) := by
    obtain ⟨h1, h2, _⟩ := profile_log_bounds hm
    rw [hm_eq] at h1 h2
    have : 0 ≤ Real.log (Real.log m) := by linarith
    positivity
  -- Apply Fubini via `designColSplitEquiv S0`
  have hEm : MeasurableSet (profileEvent s n β0)ᶜ := (measurableSet_profileEvent s n β0).compl
  set T : Set (Matrix (Fin n) S0 ℝ × Matrix (Fin n) {j : Fin p // j ∉ S0} ℝ) :=
    (designColSplitEquiv S0).symm ⁻¹' (profileEvent s n β0)ᶜ
  have hTm : MeasurableSet T := (designColSplitEquiv S0).symm.measurable hEm
  have hpre : (profileEvent s n β0)ᶜ = designColSplitEquiv S0 ⁻¹' T := by
    ext X; simp [T]
  have hmp := measurePreserving_designColSplit s (n := n) S0
  -- Bound each `XS`-section of `T`
  have hsec : ∀ XS : Matrix (Fin n) S0 ℝ,
      designLawCols s n {j : Fin p // j ∉ S0} (Prod.mk XS ⁻¹' T) ≤
        ENNReal.ofReal (89 * Real.log (Real.log m) / √(Real.log m)) := by
    intro XS
    set q := measQStar s β0 XS
    have hq0 : 0 ≤ q := measQStar_nonneg s β0 XS
    let Lmap : Matrix (Fin n) {j : Fin p // j ∉ S0} ℝ → ({j : Fin p // j ∉ S0} → ℝ) :=
      fun XR j ↦ measScoreBias s β0 (designColMerge S0 (XS, XR)) j.1
    have hLm : Measurable Lmap :=
      measurable_pi_iff.mpr fun j ↦
        (measurable_measScoreBias s β0 j.1).comp
          ((designColSplitEquiv S0).symm.measurable.comp (measurable_const.prodMk measurable_id))
    have hlaw := scoreBias_cond_law s hn β0 XS
    have hcol_eq : ∀ XR, colSubmatrix (designColMerge S0 (XS, XR)) (suppOf β0) = XS := fun XR ↦ by
      ext i k; simp [colSubmatrix, designColMerge, S0, k.2]
    have hXR_iff : ∀ XR, XR ∈ Prod.mk XS ⁻¹' T ↔
        ∃ t : ℝ, 0 ≤ t ∧ (q = 0 ∨ 2 * t * s.τx ^ 2 * q < 1) ∧
          3 * (1 - 2 * t * s.τx ^ 2 * q) ^ (-(1 / 2 : ℝ)) <
            (1 / m) * ∑ j : {j : Fin p // j ∉ S0},
              Real.exp (t * measScoreBias s β0 (designColMerge S0 (XS, XR)) j.1 ^ 2) := by
      intro XR
      have hq_eq' :
          measQStar s β0 (colSubmatrix (designColMerge S0 (XS, XR)) (suppOf β0)) = q := by
        congr 1; exact hcol_eq XR
      simp only [mem_preimage, T, designColSplitEquiv, MeasurableEquiv.symm_mk,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk, mem_compl_iff, profileEvent,
        mem_ofPred_eq, hq_eq', not_forall, not_le]
      constructor
      · rintro ⟨t, ht0, htc, hlt⟩; exact ⟨t, ht0, htc, hlt⟩
      · rintro ⟨t, ht0, htc, hlt⟩; exact ⟨t, ht0, htc, hlt⟩
    rcases eq_or_lt_of_le hq0 with hq_eq | hq_pos
    · -- Case `q = 0`: `L_j = 0` a.s., so the bad section has measure `0`
      have hsub0 : Prod.mk XS ⁻¹' T ⊆ Lmap ⁻¹' {L | L ≠ 0} := by
        intro XR hXR hL0
        obtain ⟨t, _, _, hlt⟩ := (hXR_iff XR).mp hXR
        have hzero : ∀ j : {j : Fin p // j ∉ S0},
            measScoreBias s β0 (designColMerge S0 (XS, XR)) j.1 = 0 := fun j ↦ congrFun hL0 j
        simp only [hzero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, Finset.sum_const,
          Finset.card_univ, hcard, nsmul_eq_mul, mul_one, ← hq_eq, sub_zero, Real.one_rpow,
          hm_eq] at hlt
        have hmpos : 0 < m := by
          have : (3 : ℝ) ≤ mN := by exact_mod_cast hm
          linarith [hm_eq]
        rw [one_div, inv_mul_cancel₀ hmpos.ne'] at hlt
        norm_num at hlt
      have hdirac : (Measure.pi fun _ : {j : Fin p // j ∉ S0} ↦
            gaussianReal 0 (s.τx ^ 2 * q).toNNReal) {L | L ≠ 0} = 0 := by
        have hvar0 : (s.τx ^ 2 * q).toNNReal = 0 := by rw [← hq_eq, mul_zero, Real.toNNReal_zero]
        simp only [hvar0, gaussianReal_zero_var]
        have hsub_u : ({L : {j : Fin p // j ∉ S0} → ℝ | L ≠ 0}) ⊆
            ⋃ j : {j : Fin p // j ∉ S0}, (fun L ↦ L j) ⁻¹' ({0} : Set ℝ)ᶜ := by
          intro L hL
          by_contra h
          apply hL; funext j
          simp only [mem_iUnion, mem_preimage, mem_compl_iff, mem_singleton_iff, not_exists,
            not_not] at h
          exact h j
        refine le_antisymm ?_ zero_le
        calc (Measure.pi fun _ : {j : Fin p // j ∉ S0} ↦ Measure.dirac (0 : ℝ)) {L | L ≠ 0}
            ≤ (Measure.pi fun _ : {j : Fin p // j ∉ S0} ↦ Measure.dirac (0 : ℝ))
                (⋃ j : {j : Fin p // j ∉ S0}, (fun L ↦ L j) ⁻¹' ({0} : Set ℝ)ᶜ) :=
              measure_mono hsub_u
          _ ≤ ∑' j : {j : Fin p // j ∉ S0},
                (Measure.pi fun _ : {j : Fin p // j ∉ S0} ↦ Measure.dirac (0 : ℝ))
                  ((fun L ↦ L j) ⁻¹' ({0} : Set ℝ)ᶜ) := measure_iUnion_le _
          _ = 0 := by
              have hterm : ∀ j : {j : Fin p // j ∉ S0},
                  (Measure.pi fun _ : {j : Fin p // j ∉ S0} ↦ Measure.dirac (0 : ℝ))
                    ((fun L ↦ L j) ⁻¹' ({0} : Set ℝ)ᶜ) = 0 := fun j ↦ by
                have hmpj := measurePreserving_eval
                  (fun _ : {j : Fin p // j ∉ S0} ↦ Measure.dirac (0 : ℝ)) j
                rw [hmpj.measure_preimage (measurableSet_singleton 0).compl.nullMeasurableSet,
                  Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
                simp
              simp_rw [hterm]
              simp
      have hzero_meas : designLawCols s n {j : Fin p // j ∉ S0} (Prod.mk XS ⁻¹' T) = 0 := by
        refine le_antisymm ?_ zero_le
        calc designLawCols s n {j : Fin p // j ∉ S0} (Prod.mk XS ⁻¹' T)
            ≤ designLawCols s n {j : Fin p // j ∉ S0} (Lmap ⁻¹' {L | L ≠ 0}) :=
              measure_mono hsub0
          _ ≤ ((designLawCols s n {j : Fin p // j ∉ S0}).map Lmap) {L | L ≠ 0} :=
              Measure.le_map_apply hLm.aemeasurable _
          _ = 0 := by rw [hlaw]; exact hdirac
      rw [hzero_meas]; exact zero_le
    · -- Case `q > 0`: rescale by `(τ_x √q)⁻¹` and reindex to `Fin mN`
      set c : ℝ := s.τx * √q
      have hc_pos : 0 < c := mul_pos s.τx_pos (Real.sqrt_pos.mpr hq_pos)
      have hc2 : c ^ 2 = s.τx ^ 2 * q := by
        simp only [c, mul_pow, Real.sq_sqrt hq0]
      let Smap : ({j : Fin p // j ∉ S0} → ℝ) → (Fin mN → ℝ) :=
        fun L i ↦ c⁻¹ * L (eJ.symm i)
      have hSm : Measurable Smap :=
        measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (eJ.symm i)).const_mul _
      have hSmap_law :
          (Measure.pi fun _ : {j : Fin p // j ∉ S0} ↦
              gaussianReal 0 (s.τx ^ 2 * q).toNNReal).map Smap =
            GaussConc.stdGaussLaw (Fin mN) := by
        have hscale : (Measure.pi fun _ : {j : Fin p // j ∉ S0} ↦
              gaussianReal 0 (s.τx ^ 2 * q).toNNReal).map
              (fun L j ↦ c⁻¹ * L j) =
            Measure.pi fun _ : {j : Fin p // j ∉ S0} ↦ gaussianReal 0 1 := by
          have h1 := MeasureTheory.Measure.pi_map_pi
            (μ := fun _ : {j : Fin p // j ∉ S0} ↦ gaussianReal 0 (s.τx ^ 2 * q).toNNReal)
            (f := fun _ (x : ℝ) ↦ c⁻¹ * x)
            (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)
          rw [h1]
          congr 1; funext j
          rw [gaussianReal_map_const_mul, mul_zero]
          congr 1; ext
          simp only [NNReal.coe_mul, NNReal.coe_mk, ← hc2,
            Real.coe_toNNReal (c ^ 2) (sq_nonneg c), NNReal.coe_one, inv_pow]
          exact inv_mul_cancel₀ (pow_ne_zero 2 hc_pos.ne')
        have hcomp : Smap = MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eJ ∘ (fun L j ↦ c⁻¹ * L j) := by
          funext L i
          simp only [Function.comp_apply, Smap]
          change c⁻¹ * L (eJ.symm i) =
            Equiv.piCongrLeft (fun _ ↦ ℝ) eJ (fun j ↦ c⁻¹ * L j) i
          have h := Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) eJ (fun j ↦ c⁻¹ * L j) (eJ.symm i)
          simpa only [eJ.apply_symm_apply] using h.symm
        rw [hcomp, ← Measure.map_map (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eJ).measurable
          (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).const_mul _), hscale]
        exact (measurePreserving_piCongrLeft (fun _ : Fin mN ↦ gaussianReal 0 1) eJ).map_eq
      set Bad : Set (Fin mN → ℝ) :=
        {ζ | ∃ u : ℝ, 0 ≤ u ∧ u < 1 ∧
          3 * (1 - u) ^ (-(1 / 2 : ℝ)) <
            (1 / (mN : ℝ)) * ∑ i : Fin mN, Real.exp (u * ζ i ^ 2 / 2)}
      have hsub_bad : Prod.mk XS ⁻¹' T ⊆ (Smap ∘ Lmap) ⁻¹' Bad := by
        intro XR hXR
        obtain ⟨t, ht0, htc, hlt⟩ := (hXR_iff XR).mp hXR
        have htc' : 2 * t * s.τx ^ 2 * q < 1 := htc.resolve_left hq_pos.ne'
        refine ⟨2 * t * s.τx ^ 2 * q, by positivity, htc', ?_⟩
        simp only [Function.comp_apply, Smap, Lmap, hm_eq]
        have hsum_eq : ∑ i : Fin mN, Real.exp ((2 * t * s.τx ^ 2 * q) *
              (c⁻¹ * measScoreBias s β0 (designColMerge S0 (XS, XR)) (eJ.symm i).1) ^ 2 / 2) =
            ∑ j : {j : Fin p // j ∉ S0},
              Real.exp (t * measScoreBias s β0 (designColMerge S0 (XS, XR)) j.1 ^ 2) := by
          refine Fintype.sum_equiv eJ.symm _ _ fun i ↦ ?_
          congr 1
          rw [mul_pow, inv_pow, hc2]
          have hτ : s.τx ≠ 0 := s.τx_pos.ne'
          have hqne : q ≠ 0 := hq_pos.ne'
          field_simp
        rw [hsum_eq]
        exact hlt
      calc designLawCols s n {j : Fin p // j ∉ S0} (Prod.mk XS ⁻¹' T)
          ≤ designLawCols s n {j : Fin p // j ∉ S0} ((Smap ∘ Lmap) ⁻¹' Bad) :=
            measure_mono hsub_bad
        _ ≤ ((designLawCols s n {j : Fin p // j ∉ S0}).map (Smap ∘ Lmap)) Bad :=
            Measure.le_map_apply (hSm.comp hLm).aemeasurable Bad
        _ = GaussConc.stdGaussLaw (Fin mN) Bad := by
            rw [← Measure.map_map hSm hLm, hlaw, hSmap_law]
        _ ≤ ENNReal.ofReal (89 * Real.log (Real.log mN) / √(Real.log mN)) :=
            profile_stdGauss hm
        _ = ENNReal.ofReal (89 * Real.log (Real.log m) / √(Real.log m)) := by rw [hm_eq]
  -- Integrate over `XS` via Fubini
  have htot : designLaw s n p (profileEvent s n β0)ᶜ ≤
      ENNReal.ofReal (89 * Real.log (Real.log m) / √(Real.log m)) := by
    rw [hpre, hmp.measure_preimage hTm.nullMeasurableSet, Measure.prod_apply hTm]
    calc ∫⁻ XS, designLawCols s n {j : Fin p // j ∉ S0} (Prod.mk XS ⁻¹' T)
            ∂designLawCols s n S0
        ≤ ∫⁻ _, ENNReal.ofReal (89 * Real.log (Real.log m) / √(Real.log m))
            ∂designLawCols s n S0 := lintegral_mono hsec
      _ = ENNReal.ofReal (89 * Real.log (Real.log m) / √(Real.log m)) := by simp
  exact ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr htot).trans_eq
    (ENNReal.toReal_ofReal hbound0)

end ProfileMain

end BayesEIVR.AppI
