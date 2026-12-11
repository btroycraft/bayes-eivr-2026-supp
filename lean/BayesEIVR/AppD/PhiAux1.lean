import BayesEIVR.Conditions
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Real-variable inequalities for the gain exponent

Paper: Appendix D (`app:supermodels`), the proofs of Lemma `appD:lem:orders`(b), (f) and of
Corollary `appD:cor:phibound`.

This file contains only inequalities between real numbers; the quantities of Definition
`appD:def:phi` are defined in `AppD/Phi.lean`.

- `affine_ratio_sub`, `affine_ratio_monotoneOn_or_antitoneOn`, `affine_ratio_le_max`: a ratio of
  affine functions without a pole is monotone, so its maximum over an interval is attained at an
  endpoint (`appD:lem:orders`(b)).
- `Xi_bounds`, `Xi_le_log`: the bounds on `Ξ = log{e m} + log(e + log N) + 2` of
  `appD:lem:orders`(f).
- `log_avg_exp_nonneg`, `log_avg_exp_le`: the logarithm of an average of exponentials lies between
  the smallest and the largest exponent.
- `value_le`, `theta_choice`, `value_final`: the evaluation of the infimum that defines `φ` at
  `u' = min{(1 - θ)/(2φ^G), ℓ_g/2}` with `θ = min{½, max{t^{1/2}, Ξ⁻¹}}` (proof of
  `appD:cor:phibound`, displays `appD:eq:phib`, `appD:eq:worst-w`). Departure: the paper first
  proves `appD:eq:phib` from the convexity of `ψ` and then bounds `inf_u μ(u)`; here the point
  `u'` is inserted directly, with `1 - 2u'φ^G ≥ θ`, which gives the same final bound without the
  convexity of `ψ` (the factor of `log(1/θ)/(2Ξ)` becomes `max{1, ℓ_gφ^G/(1 - θ)}` in place of
  `ℓ_gφ^G/(1 - θ)`).
- `ratio_perturb`, `max_one_mul_le`, `four_terms_le`: removal of the tolerances from the ratio in
  `φ^G` and from `ℓ_g` (last step of the proof of `appD:cor:phibound`).
-/

namespace BayesEIVR

open Real

/-! ### Ratios of affine functions -/

/-- The increment of a ratio of affine functions. -/
lemma affine_ratio_sub {a b c d g₁ g₂ : ℝ} (h1 : 0 < c + d * g₁) (h2 : 0 < c + d * g₂) :
    (a + b * g₂) / (c + d * g₂) - (a + b * g₁) / (c + d * g₁) =
      (b * c - a * d) * (g₂ - g₁) / ((c + d * g₁) * (c + d * g₂)) := by
  rw [div_sub_div _ _ h2.ne' h1.ne', div_eq_div_iff (mul_pos h2 h1).ne' (mul_pos h1 h2).ne']
  ring

/-- A ratio of affine functions whose denominator is nondecreasing and positive at `g₀` is
monotone on `[g₀, ∞)` (`appD:lem:orders`(b)). -/
lemma affine_ratio_monotoneOn_or_antitoneOn {a b c d g₀ : ℝ} (hd : 0 ≤ d)
    (h0 : 0 < c + d * g₀) :
    MonotoneOn (fun g ↦ (a + b * g) / (c + d * g)) (Set.Ici g₀) ∨
      AntitoneOn (fun g ↦ (a + b * g) / (c + d * g)) (Set.Ici g₀) := by
  have hpos : ∀ g ∈ Set.Ici g₀, 0 < c + d * g := fun g hg ↦
    lt_of_lt_of_le h0 (by nlinarith [Set.mem_Ici.mp hg])
  rcases le_total 0 (b * c - a * d) with h | h
  · left
    intro x hx y hy hxy
    have := affine_ratio_sub (a := a) (b := b) (hpos x hx) (hpos y hy)
    have h3 : 0 ≤ (b * c - a * d) * (y - x) / ((c + d * x) * (c + d * y)) :=
      div_nonneg (mul_nonneg h (by linarith)) (mul_pos (hpos x hx) (hpos y hy)).le
    simp only
    linarith
  · right
    intro x hx y hy hxy
    have := affine_ratio_sub (a := a) (b := b) (hpos x hx) (hpos y hy)
    have h3 : (b * c - a * d) * (y - x) / ((c + d * x) * (c + d * y)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h (by linarith))
        (mul_pos (hpos x hx) (hpos y hy)).le
    simp only
    linarith

/-- The maximum of a ratio of affine functions over `[g₀, g₁]` is attained at an endpoint
(`appD:lem:orders`(b)). -/
lemma affine_ratio_le_max {a b c d g₀ g₁ g : ℝ} (hd : 0 ≤ d) (h0 : 0 < c + d * g₀)
    (hg0 : g₀ ≤ g) (hg1 : g ≤ g₁) :
    (a + b * g) / (c + d * g) ≤
      max ((a + b * g₀) / (c + d * g₀)) ((a + b * g₁) / (c + d * g₁)) := by
  rcases affine_ratio_monotoneOn_or_antitoneOn (a := a) (b := b) hd h0 with h | h
  · exact le_max_of_le_right (h (Set.mem_Ici.mpr hg0) (Set.mem_Ici.mpr (hg0.trans hg1)) hg1)
  · exact le_max_of_le_left (h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hg0) hg0)

/-! ### The denominator `Ξ` -/

/-- `appD:lem:orders`(f): for `m ≥ 1` and `log N ≥ 1`, with `Ξ = log(e m) + log(e + log N) + 2`,
`max[log(e m), log(m log N)] ≤ Ξ ≤ log(m log N) + 5`. -/
lemma Xi_bounds {m N : ℝ} (hm : 1 ≤ m) (hN : 1 ≤ log N) :
    max (log (exp 1 * m)) (log (m * log N)) ≤ log (exp 1 * m) + log (exp 1 + log N) + 2 ∧
      log (exp 1 * m) + log (exp 1 + log N) + 2 ≤ log (m * log N) + 5 := by
  have he := exp_pos 1
  have hm0 : 0 < m := by linarith
  have hl0 : 0 < log N := by linarith
  have h1 : log (exp 1 * m) = 1 + log m := by rw [log_mul he.ne' hm0.ne', log_exp]
  have h2 : log (m * log N) = log m + log (log N) := log_mul hm0.ne' hl0.ne'
  have h3 : 0 ≤ log (exp 1 + log N) := log_nonneg (by linarith [add_one_le_exp (1 : ℝ)])
  have h4 : log (log N) ≤ log (exp 1 + log N) := log_le_log hl0 (by linarith)
  have h5 : log (exp 1 + log N) ≤ log (log N) + 2 := by
    have e2 : exp 1 + 1 ≤ exp 2 := by
      have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      nlinarith [add_one_le_exp (1 : ℝ)]
    calc log (exp 1 + log N) ≤ log (log N * exp 2) :=
          log_le_log (by positivity) (by nlinarith)
      _ = log (log N) + 2 := by rw [log_mul hl0.ne' (exp_pos 2).ne', log_exp]
  have h6 : 0 ≤ log m := log_nonneg hm
  refine ⟨max_le (by linarith) (by rw [h1, h2]; linarith), by rw [h1, h2]; linarith⟩

/-- `appD:lem:orders`(f): for `1 ≤ m ≤ p`, `N ≥ 3` and `log N ≥ 1`,
`Ξ ≤ log(Np) + 5 ≤ 6 log(Np)`. -/
lemma Xi_le_log {m N p : ℝ} (hm : 1 ≤ m) (hmp : m ≤ p) (hN3 : 3 ≤ N) (hN : 1 ≤ log N) :
    log (exp 1 * m) + log (exp 1 + log N) + 2 ≤ log (N * p) + 5 ∧
      log (N * p) + 5 ≤ 6 * log (N * p) := by
  have hl0 : 0 < log N := by linarith
  have hN0 : 0 < N := by linarith
  have hm0 : 0 < m := by linarith
  have h1 : log (m * log N) ≤ log (N * p) := by
    refine log_le_log (by positivity) ?_
    have : log N ≤ N := by linarith [log_le_sub_one_of_pos hN0]
    calc m * log N ≤ p * N := mul_le_mul hmp this hl0.le (by linarith)
      _ = N * p := mul_comm _ _
  have h2 : 1 ≤ log (N * p) := by
    rw [le_log_iff_exp_le (by nlinarith)]
    have := exp_one_lt_d9
    nlinarith
  exact ⟨by linarith [(Xi_bounds hm hN).2], by linarith⟩

/-! ### Averages of exponentials -/

/-- The logarithm of an average of exponentials of nonnegative numbers is nonnegative. -/
lemma log_avg_exp_nonneg {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (c : ι → ℝ)
    (h : ∀ j ∈ S, 0 ≤ c j) : 0 ≤ log (1 / (S.card : ℝ) * ∑ j ∈ S, exp (c j)) := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  refine log_nonneg ?_
  rw [one_div, le_inv_mul_iff₀ hc, mul_one]
  calc (S.card : ℝ) = ∑ _j ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ S, exp (c j) := Finset.sum_le_sum fun j hj ↦ one_le_exp (h j hj)

/-- The logarithm of an average of exponentials is at most the largest exponent. -/
lemma log_avg_exp_le {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (c : ι → ℝ) {M : ℝ}
    (h : ∀ j ∈ S, c j ≤ M) : log (1 / (S.card : ℝ) * ∑ j ∈ S, exp (c j)) ≤ M := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hpos : 0 < 1 / (S.card : ℝ) * ∑ j ∈ S, exp (c j) :=
    mul_pos (by positivity) (Finset.sum_pos (fun j _ ↦ exp_pos _) hS)
  rw [log_le_iff_le_exp hpos, one_div, inv_mul_le_iff₀ hc]
  calc ∑ j ∈ S, exp (c j) ≤ ∑ _j ∈ S, exp M :=
        Finset.sum_le_sum fun j hj ↦ exp_le_exp.mpr (h j hj)
    _ = S.card * exp M := by simp

/-! ### The evaluation point of `appD:cor:phibound` -/

/-- `1/(1 - x) ≤ 1 + 2x` for `0 ≤ x ≤ ½`. -/
lemma one_div_one_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : 1 / (1 - x) ≤ 1 + 2 * x := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The value of the function minimized in the definition of `φ` at
`u' = min{(1 - θ)/(2φ^G), ℓ_g/2}`, when `ψ(u') ≤ 2u'Ξt/(1 - 2u'φ^G) + ½ log{1/(1 - 2u'φ^G)}`
(proof of `appD:cor:phibound`). -/
lemma value_le {ℓ φ Ξ t θ ψv : ℝ} (hℓ : 0 < ℓ) (hφ : 0 < φ) (hΞ : 0 < Ξ) (ht : 0 ≤ t)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hψ : ψv ≤ 2 * min ((1 - θ) / (2 * φ)) (ℓ / 2) * Ξ * t /
        (1 - 2 * min ((1 - θ) / (2 * φ)) (ℓ / 2) * φ)
      + 1 / 2 * log (1 / (1 - 2 * min ((1 - θ) / (2 * φ)) (ℓ / 2) * φ))) :
    ℓ / (2 * min ((1 - θ) / (2 * φ)) (ℓ / 2)) * (1 + ψv / Ξ) ≤
      max 1 (ℓ * φ / (1 - θ)) * (1 + log (1 / θ) / (2 * Ξ)) + ℓ * t / θ := by
  set u := (1 - θ) / (2 * φ) with hu
  set u' := min u (ℓ / 2) with hu'
  have hu0 : 0 < u := div_pos (by linarith) (by positivity)
  have hu'0 : 0 < u' := lt_min hu0 (by positivity)
  have huu : u' ≤ u := min_le_left _ _
  have h2uφ : 2 * u * φ = 1 - θ := by rw [hu]; field_simp
  have hθ' : θ ≤ 1 - 2 * u' * φ := by nlinarith
  have hθ'1 : 1 - 2 * u' * φ < 1 := by nlinarith
  have hθ'0 : 0 < 1 - 2 * u' * φ := lt_of_lt_of_le hθ0 hθ'
  have h1 : 2 * u' * Ξ * t / (1 - 2 * u' * φ) ≤ 2 * u' * Ξ * t / θ :=
    div_le_div_of_nonneg_left (by positivity) hθ0 hθ'
  have h2 : log (1 / (1 - 2 * u' * φ)) ≤ log (1 / θ) :=
    log_le_log (by positivity) (one_div_le_one_div_of_le hθ0 hθ')
  have hψ' : ψv ≤ 2 * u' * Ξ * t / θ + 1 / 2 * log (1 / θ) := by linarith
  have hM : ℓ / (2 * u') = max 1 (ℓ * φ / (1 - θ)) := by
    have e : ℓ * φ / (1 - θ) = ℓ / (2 * u) := by
      rw [hu]; field_simp
    rw [e]
    rcases le_total u (ℓ / 2) with h | h
    · rw [hu', min_eq_left h, max_eq_right]
      rw [le_div_iff₀ (by positivity)]; linarith
    · rw [hu', min_eq_right h, max_eq_left]
      · field_simp
      · rw [div_le_iff₀ (by positivity)]; linarith
  have hMpos : 0 < ℓ / (2 * u') := by positivity
  calc ℓ / (2 * u') * (1 + ψv / Ξ)
      ≤ ℓ / (2 * u') * (1 + (2 * u' * Ξ * t / θ + 1 / 2 * log (1 / θ)) / Ξ) := by
        gcongr
    _ = ℓ / (2 * u') * (1 + log (1 / θ) / (2 * Ξ)) + ℓ * t / θ := by
        field_simp
        ring
    _ = max 1 (ℓ * φ / (1 - θ)) * (1 + log (1 / θ) / (2 * Ξ)) + ℓ * t / θ := by rw [hM]

/-- The choice `θ = min{½, max{t^{1/2}, Ξ⁻¹}}` of the proof of `appD:cor:phibound`, for
`0 ≤ t ≤ T` and `Ξ ≥ e`: `0 < θ ≤ ½`, `θ ≤ t^{1/2} + log Ξ/Ξ`, `log(1/θ) ≤ log Ξ` and
`t/θ ≤ max{1, 2T^{1/2}} t^{1/2}`. -/
lemma theta_choice {t Ξ T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hΞ : exp 1 ≤ Ξ) :
    0 < min (1 / 2) (max (√t) Ξ⁻¹) ∧ min (1 / 2) (max (√t) Ξ⁻¹) ≤ 1 / 2 ∧
      min (1 / 2) (max (√t) Ξ⁻¹) ≤ √t + log Ξ / Ξ ∧
      log (1 / min (1 / 2) (max (√t) Ξ⁻¹)) ≤ log Ξ ∧
      t / min (1 / 2) (max (√t) Ξ⁻¹) ≤ max 1 (2 * √T) * √t := by
  have he : (2 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
  have hΞ0 : 0 < Ξ := by linarith
  have hinv : 0 < Ξ⁻¹ := inv_pos.mpr hΞ0
  have hinv2 : Ξ⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hΞ0 (by norm_num)]; linarith
  have hlog : 1 ≤ log Ξ := by rw [le_log_iff_exp_le hΞ0]; exact hΞ
  have hst : 0 ≤ √t := sqrt_nonneg t
  set θ := min (1 / 2) (max (√t) Ξ⁻¹) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (lt_max_of_lt_right hinv)
  have hθinv : Ξ⁻¹ ≤ θ := le_min hinv2 (le_max_right _ _)
  refine ⟨hθ0, min_le_left _ _, ?_, ?_, ?_⟩
  · have h1 : θ ≤ max (√t) Ξ⁻¹ := min_le_right _ _
    have h2 : max (√t) Ξ⁻¹ ≤ √t + Ξ⁻¹ := max_le (by linarith) (by linarith)
    have h3 : Ξ⁻¹ ≤ log Ξ / Ξ := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hlog hΞ0.le
    linarith
  · refine log_le_log (by positivity) ?_
    rw [one_div]
    exact (inv_le_comm₀ hθ0 hΞ0).mpr hθinv
  · have hT : 0 ≤ T := ht.trans htT
    have hsT : √t ≤ √T := sqrt_le_sqrt htT
    have htt : t = √t * √t := (mul_self_sqrt ht).symm
    rcases le_total (1 / 2) (max (√t) Ξ⁻¹) with h | h
    · rw [hθ, min_eq_left h]
      have : t / (1 / 2) = 2 * √t * √t := by rw [div_div_eq_mul_div, div_one]; linarith
      rw [this]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hsT (by norm_num)).trans (le_max_right _ _)) hst
    · have hθe : θ = max (√t) Ξ⁻¹ := by rw [hθ, min_eq_right h]
      have hge : √t ≤ θ := by rw [hθe]; exact le_max_left _ _
      rw [div_le_iff₀ hθ0]
      calc t = √t * √t := htt
        _ ≤ 1 * √t * θ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hge hst
        _ ≤ max 1 (2 * √T) * √t * θ := by
            gcongr
            exact le_max_left _ _

/-- The bound of the proof of `appD:cor:phibound` at `θ = min{½, max{t^{1/2}, Ξ⁻¹}}`:
with `Φ = max{1, ℓφ}`,
`max{1, ℓφ/(1-θ)}{1 + log(1/θ)/(2Ξ)} + ℓt/θ ≤ Φ + (2Φ + ℓ max{1, 2T^{1/2}})t^{1/2} + 3Φ log Ξ/Ξ`.
-/
lemma value_final {ℓ φ Ξ t T : ℝ} (hℓ : 0 < ℓ) (hφ : 0 < φ) (ht : 0 ≤ t) (htT : t ≤ T)
    (hΞ : exp 1 ≤ Ξ) :
    max 1 (ℓ * φ / (1 - min (1 / 2) (max (√t) Ξ⁻¹))) *
        (1 + log (1 / min (1 / 2) (max (√t) Ξ⁻¹)) / (2 * Ξ))
      + ℓ * t / min (1 / 2) (max (√t) Ξ⁻¹) ≤
    max 1 (ℓ * φ) + (2 * max 1 (ℓ * φ) + ℓ * max 1 (2 * √T)) * √t
      + 3 * max 1 (ℓ * φ) * (log Ξ / Ξ) := by
  obtain ⟨hθ0, hθ1, hθ2, hθ3, hθ4⟩ := theta_choice ht htT hΞ
  set θ := min (1 / 2) (max (√t) Ξ⁻¹)
  have hΞ0 : 0 < Ξ := by linarith [exp_pos 1]
  have hlog : 1 ≤ log Ξ := by rw [le_log_iff_exp_le hΞ0]; exact hΞ
  set lx := log Ξ / Ξ with hlx
  have hlx0 : 0 ≤ lx := div_nonneg (by linarith) hΞ0.le
  set Φ := max 1 (ℓ * φ) with hΦ
  have hΦ1 : 1 ≤ Φ := le_max_left _ _
  have hst : 0 ≤ √t := sqrt_nonneg t
  have hM : max 1 (ℓ * φ / (1 - θ)) ≤ Φ * (1 + 2 * θ) := by
    refine max_le (by nlinarith) ?_
    have h1 := one_div_one_sub_le hθ0.le hθ1
    calc ℓ * φ / (1 - θ) = ℓ * φ * (1 / (1 - θ)) := by ring
      _ ≤ ℓ * φ * (1 + 2 * θ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ Φ * (1 + 2 * θ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hL0 : 0 ≤ log (1 / θ) := log_nonneg (by rw [le_div_iff₀ hθ0]; linarith)
  have hL : log (1 / θ) / (2 * Ξ) ≤ lx / 2 := by
    rw [hlx, div_div, mul_comm Ξ 2]
    exact div_le_div_of_nonneg_right hθ3 (by positivity)
  have h1 : max 1 (ℓ * φ / (1 - θ)) * (1 + log (1 / θ) / (2 * Ξ)) ≤
      Φ * (1 + 2 * θ) * (1 + lx / 2) :=
    mul_le_mul hM (by linarith) (by positivity) (by positivity)
  have h2 : ℓ * t / θ ≤ ℓ * (max 1 (2 * √T) * √t) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hθ4 hℓ.le
  have h3 : Φ * (1 + 2 * θ) * (1 + lx / 2) ≤ Φ + 2 * Φ * √t + 3 * Φ * lx := by
    have a1 : Φ * (1 + 2 * θ) ≤ Φ + 2 * Φ * (√t + lx) := by nlinarith
    have a2 : Φ * (1 + 2 * θ) * (lx / 2) ≤ Φ * lx := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Φ) hlx0]
    nlinarith
  nlinarith

/-! ### Removing the tolerances from the ratio -/

/-- Perturbation of a ratio (proof of `appD:cor:phibound`): if `D ≥ λ > 0`, `D' = D + η` with
`η ≥ 0`, `N - N' ≤ δ` and `N' ≤ N̄`, then `N/D ≤ N'/D' + δ/λ + N̄η/λ²`. -/
lemma ratio_perturb {N N' D D' lam dN Nb eta : ℝ} (hlam : 0 < lam) (hD : lam ≤ D)
    (hD' : D' = D + eta) (heta : 0 ≤ eta) (hdN : N - N' ≤ dN) (hdN0 : 0 ≤ dN) (hN' : N' ≤ Nb)
    (hNb : 0 ≤ Nb) : N / D ≤ N' / D' + dN / lam + Nb * eta / lam ^ 2 := by
  have hD0 : 0 < D := lt_of_lt_of_le hlam hD
  have hD'0 : 0 < D' := by rw [hD']; linarith
  have hDD' : lam ≤ D' := by rw [hD']; linarith
  have e : N / D = N' / D' + (N - N') / D + N' * eta / (D * D') := by
    have : eta = D' - D := by rw [hD']; ring
    rw [this]; field_simp; ring
  have h1 : (N - N') / D ≤ dN / lam :=
    (div_le_div_of_nonneg_right hdN hD0.le).trans (div_le_div_of_nonneg_left hdN0 hlam hD)
  have h2 : N' * eta / (D * D') ≤ Nb * eta / lam ^ 2 := by
    refine div_le_div₀ (mul_nonneg hNb heta) (mul_le_mul_of_nonneg_right hN' heta)
      (by positivity) ?_
    rw [sq]; exact mul_le_mul hD hDD' hlam.le hD0.le
  linarith

/-- The first term of `appD:eq:phib` (proof of `appD:cor:phibound`): if `ℓ ≤ a²(1 + 2e)` with
`0 ≤ a ≤ 3/2`, `e ≥ 0`, and `0 ≤ φ ≤ min{F + Δ, φ̄}` with `Δ ≥ 0`, then
`max{1, ℓφ} ≤ max{1, a²F} + (9/4)Δ + (9/2)φ̄e`. -/
lemma max_one_mul_le {ℓ φ F Δ e a φb : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 3 / 2)
    (hℓ : ℓ ≤ a ^ 2 * (1 + 2 * e)) (he0 : 0 ≤ e) (hφ0 : 0 ≤ φ) (hφ : φ ≤ F + Δ) (hΔ : 0 ≤ Δ)
    (hφb : φ ≤ φb) : max 1 (ℓ * φ) ≤ max 1 (a ^ 2 * F) + 9 / 4 * Δ + 9 / 2 * φb * e := by
  have ha2 : a ^ 2 ≤ 9 / 4 := by nlinarith
  have ha20 : 0 ≤ a ^ 2 := sq_nonneg a
  have h1 : ℓ * φ ≤ a ^ 2 * (1 + 2 * e) * φ := mul_le_mul_of_nonneg_right hℓ hφ0
  have h2 : a ^ 2 * φ ≤ a ^ 2 * F + 9 / 4 * Δ := by
    have := mul_le_mul_of_nonneg_left hφ ha20
    nlinarith [mul_le_mul_of_nonneg_right ha2 hΔ]
  have h3 : a ^ 2 * (2 * e) * φ ≤ 9 / 2 * φb * e := by
    have h4 : e * φ ≤ e * φb := mul_le_mul_of_nonneg_left hφb he0
    have h5 : 0 ≤ e * φ := mul_nonneg he0 hφ0
    nlinarith
  have h6 : 0 ≤ 9 / 4 * Δ + 9 / 2 * φb * e := by
    have : 0 ≤ φb := hφ0.trans hφb
    positivity
  refine max_le ?_ ?_
  · linarith [le_max_left 1 (a ^ 2 * F)]
  · have := le_max_right 1 (a ^ 2 * F)
    nlinarith

/-- Collecting four error terms under one constant. -/
lemma four_terms_le {A1 A2 A3 A4 x1 x2 x3 x4 : ℝ} (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3)
    (hA4 : 0 ≤ A4) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) :
    A1 * (x3 + x4) + A2 * x3 + A3 * x1 + A4 * x2 ≤
      (A1 + A2 + A3 + A4) * (x1 + x2 + x3 + x4) := by
  nlinarith [mul_nonneg hA1 h1, mul_nonneg hA1 h2, mul_nonneg hA2 h1, mul_nonneg hA2 h2,
    mul_nonneg hA2 h4, mul_nonneg hA3 h2, mul_nonneg hA3 h3, mul_nonneg hA3 h4,
    mul_nonneg hA4 h1, mul_nonneg hA4 h3, mul_nonneg hA4 h4]

/-- `x ↦ log x / x` decreases on `[e, ∞)`. -/
lemma log_div_self_le {x y : ℝ} (hx : exp 1 ≤ x) (hxy : x ≤ y) : log y / y ≤ log x / x :=
  log_div_self_antitoneOn hx (hx.trans hxy) hxy

end BayesEIVR
