import BayesEIVR.AppA.NestedAux8

/-!
# Tools for the relative nested bound, IX: parameters, tails and orders

Paper: Appendix A, proof of Theorem `appA:thm:nested`, the paragraphs "Next we fix the
parameters", "We now bound the tail quantities" and "It thus remains to find the order of the
corrections".

The radii are `r₂ = ε r̄₂` and `r₁ = ε r̄₁` and the Young parameter is `t = ελ₋/(80λ₊)`
(`ε_×` of the paper). `nest_params` collects the inequalities `appA:eq:P`; `tail_small` is the
bound `appA:eq:R6` on the tail quantities; `scoreErr_sq_le` is the order of the mean-score
correction.
-/

open MeasureTheory Set Matrix

namespace BayesEIVR

namespace Scales

/-- `r̄₂ = min{1, r/4, λ₋²/(80λ₊(M₃ + 1))}`. -/
noncomputable def rb2 (r lm lp M3 : ℝ) : ℝ :=
  min (min 1 (r / 4)) (lm ^ 2 / (80 * lp * (M3 + 1)))

/-- `r̄₁ = min{λ₋r̄₂/(8λ₊), (Θ_min/(2λ₊))^{1/2}}`. -/
noncomputable def rb1 (r lm lp M3 Θ : ℝ) : ℝ :=
  min (lm * rb2 r lm lp M3 / (8 * lp)) (√(Θ / (2 * lp)))

/-- The constant `c₁` of Theorem `appA:thm:nested`. -/
noncomputable def nestedC1 (r lm lp M3 Θ : ℝ) : ℝ :=
  min (min (min (min (Θ / 4) (lm * rb1 r lm lp M3 Θ ^ 2 / 32))
    (lm ^ 3 * rb2 r lm lp M3 ^ 2 / (128 * lp ^ 2)))
    (lm ^ 5 / (128 * lp ^ 2 * (M3 + 1) ^ 2))) 1

/-- The constant `C₁` of the tail bound: the tail exponent is at least `C₁ ε²`. -/
noncomputable def etaC (r lm lp M3 Θ : ℝ) : ℝ :=
  min (min (lm * rb2 r lm lp M3 ^ 2 / 4) (Θ / 2))
    (min (3 / 4 * min Θ (lm * rb1 r lm lp M3 Θ ^ 2 / 8)) (3 / 4))

/-- The constant `C₂` of the tail bound. -/
noncomputable def tailC2 (s : Scales) (lp Cy Θ : ℝ) : ℝ :=
  max (max 1 lp) (max (lp * ((Real.exp (Cy + Θ / 2 + 2) - 1) / s.ω))
    (lp * (s.σ ^ 2 * s.τβ ^ 2)))

/-- The constant `c₃` of Theorem `appA:thm:nested`. -/
noncomputable def nestedC3 (s : Scales) (r lm lp M3 Cy Θ : ℝ) : ℝ :=
  max (max (max 3 (tailC2 s lp Cy Θ)) (1 / etaC r lm lp M3 Θ))
    (4 / (lp * rb1 r lm lp M3 Θ ^ 2))

section Params

variable {r lm lp M3 Θ : ℝ}

lemma rb2_pos (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp) (hM3 : 0 ≤ M3) :
    0 < rb2 r lm lp M3 := by
  unfold rb2
  refine lt_min (lt_min one_pos (by positivity)) (by positivity)

lemma rb1_pos (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp) (hM3 : 0 ≤ M3) (hΘ : 0 < Θ) :
    0 < rb1 r lm lp M3 Θ := by
  unfold rb1
  have := rb2_pos hr hlm hlp hM3
  refine lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))

lemma nestedC1_pos (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp) (hM3 : 0 ≤ M3) (hΘ : 0 < Θ) :
    0 < nestedC1 r lm lp M3 Θ := by
  have h1 := rb1_pos hr hlm hlp hM3 hΘ
  have h2 := rb2_pos hr hlm hlp hM3
  unfold nestedC1
  refine lt_min (lt_min (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
    (by positivity)) one_pos

lemma etaC_pos (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp) (hM3 : 0 ≤ M3) (hΘ : 0 < Θ) :
    0 < etaC r lm lp M3 Θ := by
  have h1 := rb1_pos hr hlm hlp hM3 hΘ
  have h2 := rb2_pos hr hlm hlp hM3
  unfold etaC
  refine lt_min (lt_min (by positivity) (by positivity)) (lt_min ?_ (by norm_num))
  have : 0 < min Θ (lm * rb1 r lm lp M3 Θ ^ 2 / 8) := lt_min hΘ (by positivity)
  positivity

/-- Bounds on `X = (1 + t)/(1 - ε_c) - a₀` and `Y = (1 + t⁻¹) ε_c²/(1 - ε_c)`. -/
lemma a2_aux {t εc εd : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 160) (hεc0 : 0 ≤ εc) (hεd0 : 0 ≤ εd)
    (hεdt : εd ≤ t) (hεct : εc ≤ t / 8) :
    0 ≤ (1 + t) / (1 - εc) - (1 - (εc + εd)) ∧
    (1 + t) / (1 - εc) - (1 - (εc + εd)) ≤ 3 * t ∧
    0 ≤ (1 + t⁻¹) * εc ^ 2 / (1 - εc) ∧ (1 + t⁻¹) * εc ^ 2 / (1 - εc) ≤ t := by
  have h1εc : 0 < 1 - εc := by linarith
  have h7 : t * εc ≤ 1 / 160 * εc := mul_le_mul_of_nonneg_right ht1 hεc0
  refine ⟨?_, ?_, by positivity, ?_⟩
  · have h3 : 1 ≤ (1 + t) / (1 - εc) := by rw [le_div_iff₀ h1εc]; linarith
    linarith
  · have h3 : (1 + t) / (1 - εc) ≤ 1 + 3 / 2 * t := by
      rw [div_le_iff₀ h1εc]
      have e : (1 + 3 / 2 * t) * (1 - εc) = 1 + 3 / 2 * t - εc - 3 / 2 * (t * εc) := by ring
      rw [e]; linarith
    linarith
  · rw [div_le_iff₀ h1εc]
    have h4 : (1 + t⁻¹) * εc ^ 2 ≤ (1 + t⁻¹) * (t / 8) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hεc0 hεct 2) (by positivity)
    have e : (1 + t⁻¹) * (t / 8) ^ 2 = (t + 1) * t / 64 := by field_simp; norm_num
    have h5 : t * t ≤ 1 / 160 * t := mul_le_mul_of_nonneg_right ht1 ht0.le
    have e2 : t * (1 - εc) = t - t * εc := by ring
    have e3 : (t + 1) * t / 64 = (t * t + t) / 64 := by ring
    rw [e2]; rw [e, e3] at h4
    linarith

lemma rb_bounds (hr : 0 < r) (hlm : 0 < lm) (hlmlp : lm ≤ lp) (hM3 : 0 ≤ M3) (hΘ : 0 < Θ) :
    rb2 r lm lp M3 ≤ 1 ∧ rb2 r lm lp M3 ≤ r / 4 ∧ rb1 r lm lp M3 Θ ≤ rb2 r lm lp M3 / 8 ∧
    lp * rb1 r lm lp M3 Θ ≤ lm * rb2 r lm lp M3 / 8 ∧ lp * rb1 r lm lp M3 Θ ^ 2 ≤ Θ / 2 ∧
    M3 * rb2 r lm lp M3 * (80 * lp) ≤ lm ^ 2 := by
  have hlp : 0 < lp := lt_of_lt_of_le hlm hlmlp
  have h2 := rb2_pos hr hlm hlp hM3
  have h1 := rb1_pos hr hlm hlp hM3 hΘ
  set R2 := rb2 r lm lp M3 with hR2
  set R1 := rb1 r lm lp M3 Θ with hR1
  have hR2c : R2 ≤ lm ^ 2 / (80 * lp * (M3 + 1)) := min_le_right _ _
  have hR1a : R1 ≤ lm * R2 / (8 * lp) := min_le_left _ _
  have hR1b : R1 ≤ √(Θ / (2 * lp)) := min_le_right _ _
  have hlpR1 : lp * R1 ≤ lm * R2 / 8 := by
    have := mul_le_mul_of_nonneg_left hR1a hlp.le
    have e : lp * (lm * R2 / (8 * lp)) = lm * R2 / 8 := by field_simp
    linarith
  refine ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    ?_, hlpR1, ?_, ?_⟩
  · have h3 : lm * R2 ≤ lp * R2 := mul_le_mul_of_nonneg_right hlmlp h2.le
    have h4 : lp * R1 ≤ lp * (R2 / 8) := by linarith
    exact le_of_mul_le_mul_left h4 hlp
  · have h3 : R1 ^ 2 ≤ √(Θ / (2 * lp)) ^ 2 := pow_le_pow_left₀ h1.le hR1b 2
    rw [Real.sq_sqrt (by positivity)] at h3
    have := mul_le_mul_of_nonneg_left h3 hlp.le
    have e : lp * (Θ / (2 * lp)) = Θ / 2 := by field_simp
    linarith
  · rw [le_div_iff₀ (by positivity)] at hR2c
    have h3 : R2 * (80 * lp) ≤ R2 * (80 * lp * (M3 + 1)) := by
      have : (80 : ℝ) * lp ≤ 80 * lp * (M3 + 1) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      exact mul_le_mul_of_nonneg_left this h2.le
    have h4 : M3 * (R2 * (80 * lp)) ≤ (M3 + 1) * (R2 * (80 * lp)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : (M3 + 1) * (R2 * (80 * lp)) = R2 * (80 * lp * (M3 + 1)) := by ring
    have h6 : M3 * R2 * (80 * lp) = M3 * (R2 * (80 * lp)) := by ring
    rw [h6]; linarith

/-- The parameter inequalities `appA:eq:P`, for `r₂ = ε r̄₂`, `r₁ = ε r̄₁`, `t = ελ₋/(80λ₊)`. -/
lemma nest_params (hr : 0 < r) (hlm : 0 < lm) (hlmlp : lm ≤ lp) (hM3 : 0 ≤ M3) (hΘ : 0 < Θ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    0 < ε * rb1 r lm lp M3 Θ ∧ 0 < ε * rb2 r lm lp M3 ∧ ε * rb1 r lm lp M3 Θ ≤ 1 ∧
    ε * rb1 r lm lp M3 Θ + ε * rb2 r lm lp M3 ≤ r / 2 ∧ ε * rb1 r lm lp M3 Θ ≤ r / 3 ∧
    lp * (ε * rb1 r lm lp M3 Θ) ≤ lm * (ε * rb2 r lm lp M3) / 8 ∧
    lp * (ε * rb1 r lm lp M3 Θ) ^ 2 ≤ ε ^ 2 * Θ / 2 ∧
    M3 * (ε * rb1 r lm lp M3 Θ) ≤ lm / 2 ∧
    1 - ε / 8 ≤ nestA2 lm lp M3 (ε * rb1 r lm lp M3 Θ) (ε * rb2 r lm lp M3)
      (ε * lm / (80 * lp)) ∧
    nestA2 lm lp M3 (ε * rb1 r lm lp M3 Θ) (ε * rb2 r lm lp M3) (ε * lm / (80 * lp)) ≤ 1 := by
  have hlp : 0 < lp := lt_of_lt_of_le hlm hlmlp
  have h2 := rb2_pos hr hlm hlp hM3
  have h1 := rb1_pos hr hlm hlp hM3 hΘ
  obtain ⟨hR2a, hR2b, hR1c, hlpR1, hR1sq, hM3R2⟩ := rb_bounds hr hlm hlmlp hM3 hΘ
  set R2 := rb2 r lm lp M3 with hR2
  set R1 := rb1 r lm lp M3 Θ with hR1
  set t := ε * lm / (80 * lp) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 160 := by
    rw [ht, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hε1 hlm.le
    linarith
  have hεR1 : ε * R1 ≤ ε * (R2 / 8) := mul_le_mul_of_nonneg_left hR1c hε0.le
  have hεR2 : ε * R2 ≤ 1 / 2 * R2 := mul_le_mul_of_nonneg_right hε1 h2.le
  set εd := M3 * (ε * R2) / lm with hεd
  set εc := M3 * (ε * R1) / lm with hεc
  have hεd0 : 0 ≤ εd := by positivity
  have hεc0 : 0 ≤ εc := by positivity
  have hεdt : εd ≤ t := by
    rw [hεd, ht, div_le_div_iff₀ hlm (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left hM3R2 hε0.le
    have e : M3 * (ε * R2) * (80 * lp) = ε * (M3 * R2 * (80 * lp)) := by ring
    have e' : ε * lm * lm = ε * lm ^ 2 := by ring
    rw [e, e']; exact h3
  have hεcd : εc ≤ εd / 8 := by
    rw [hεc, hεd, div_div, div_le_div_iff₀ hlm (by positivity)]
    have h3 : M3 * (ε * R1) ≤ M3 * (ε * (R2 / 8)) := mul_le_mul_of_nonneg_left hεR1 hM3
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ lm * 8)
    have e : M3 * (ε * (R2 / 8)) * (lm * 8) = M3 * (ε * R2) * lm := by ring
    linarith
  have hεct : εc ≤ t / 8 := by linarith
  obtain ⟨hX0, hX, hY0, hY⟩ := a2_aux ht0 ht1 hεc0 hεd0 hεdt hεct
  have ea0 : nestA0 lm M3 (ε * R1) (ε * R2) = 1 - (εc + εd) := by
    rw [nestA0, hεc, hεd]; ring
  have hll : 1 ≤ lp / lm := by rw [le_div_iff₀ hlm]; linarith
  have hll0 : 0 ≤ lp / lm := by positivity
  have ea2 : nestA2 lm lp M3 (ε * R1) (ε * R2) t
      = 1 - ((1 + t) / (1 - εc) - (1 - (εc + εd))) * (lp / lm)
        - (1 + t⁻¹) * εc ^ 2 / (1 - εc) := by
    unfold nestA2; rw [ea0]
  refine ⟨by positivity, by positivity, by linarith, by linarith, by linarith, ?_, ?_, ?_,
    ?_, ?_⟩
  · calc lp * (ε * R1) = ε * (lp * R1) := by ring
      _ ≤ ε * (lm * R2 / 8) := mul_le_mul_of_nonneg_left hlpR1 hε0.le
      _ = _ := by ring
  · calc lp * (ε * R1) ^ 2 = ε ^ 2 * (lp * R1 ^ 2) := by ring
      _ ≤ ε ^ 2 * (Θ / 2) := mul_le_mul_of_nonneg_left hR1sq (sq_nonneg ε)
      _ = _ := by ring
  · have e : M3 * (ε * R1) = εc * lm := by rw [hεc]; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right (by linarith : εc ≤ 1 / 2) hlm.le
    linarith
  · rw [ea2]
    have e80 : 4 * t * (lp / lm) = ε / 20 := by rw [ht]; field_simp; ring
    have h5 : ((1 + t) / (1 - εc) - (1 - (εc + εd))) * (lp / lm) ≤ 3 * t * (lp / lm) :=
      mul_le_mul_of_nonneg_right hX hll0
    have h6 : t ≤ t * (lp / lm) := le_mul_of_one_le_right ht0.le hll
    have e7 : 4 * t * (lp / lm) = 3 * t * (lp / lm) + t * (lp / lm) := by ring
    linarith
  · rw [ea2]
    have h5 : 0 ≤ ((1 + t) / (1 - εc) - (1 - (εc + εd))) * (lp / lm) := mul_nonneg hX0 hll0
    linarith

end Params

/-! ### Tail quantities -/

section Tails

lemma sqrt_le_self_of_one_le {y : ℝ} (hy : 1 ≤ y) : √y ≤ y := by
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

/-- The tail bound `appA:eq:R6`: if `nη ≥ (k + 2) log(c₃ n)` with `c₃ ≥ max{3, C₂}`, then
`4n (C₂n)^{k/2} e^{-nη} ≤ 1`. -/
lemma tail_small {c₃ C₂ η : ℝ} {n k : ℕ} (hn : 0 < n) (hc₃ : 3 ≤ c₃) (hC₂1 : 1 ≤ C₂)
    (hC₂ : C₂ ≤ c₃) (hη : ((k : ℝ) + 2) * Real.log (c₃ * n) ≤ n * η) :
    4 * (n : ℝ) * √(C₂ * n) ^ k * Real.exp (-(n * η)) ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set x := c₃ * n with hx
  have hx3 : 3 ≤ x := by rw [hx]; nlinarith
  have hx0 : 0 < x := by linarith
  have h1 : Real.exp (-(n * η)) ≤ (x ^ (k + 2))⁻¹ := by
    have h0 : Real.exp (-(n * η)) ≤ Real.exp (-(((k : ℝ) + 2) * Real.log x)) :=
      Real.exp_le_exp.mpr (by linarith)
    refine h0.trans (le_of_eq ?_)
    rw [Real.exp_neg, show ((k : ℝ) + 2) * Real.log x = ((k + 2 : ℕ) : ℝ) * Real.log x by
      push_cast; ring, Real.exp_nat_mul, Real.exp_log hx0]
  have h2 : √(C₂ * n) ≤ x := by
    have h3 : 1 ≤ C₂ * n := by nlinarith
    exact (sqrt_le_self_of_one_le h3).trans (mul_le_mul_of_nonneg_right hC₂ (by positivity))
  have h4 : √(C₂ * n) ^ k ≤ x ^ k := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 k
  have hxk : 0 < x ^ k := by positivity
  calc 4 * (n : ℝ) * √(C₂ * n) ^ k * Real.exp (-(n * η))
      ≤ 4 * n * x ^ k * (x ^ (k + 2))⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) h1 (Real.exp_pos _).le
          (by positivity)
    _ = 4 * n / x ^ 2 := by rw [pow_add]; field_simp
    _ ≤ 1 := by
        rw [div_le_one (by positivity), hx]
        have h5 : (n : ℝ) ≤ n ^ 2 := by nlinarith
        have h6 : 9 * (n : ℝ) ^ 2 ≤ (c₃ * n) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        linarith

lemma vol_term (d : ℕ) {A N : ℝ} (hA : 0 ≤ A) (hN : 0 < N) :
    ballVol d * √A ^ d ≤ √(N * A) ^ d * √(2 * Real.pi / N) ^ d := by
  have hpi := Real.pi_pos
  have h1 : ballVol d ≤ √(2 * Real.pi) ^ d := by
    have := ballVol_le_two_pi_rpow d
    rwa [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * d = d / 2 by ring]
  have e : √(N * A) ^ d * √(2 * Real.pi / N) ^ d = √(2 * Real.pi) ^ d * √A ^ d := by
    rw [← mul_pow, ← mul_pow, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2; field_simp
  rw [e]; exact mul_le_mul_of_nonneg_right h1 (by positivity)

lemma gauss_term (d : ℕ) {c N : ℝ} (hc : 0 ≤ c) (hN : 0 < N) :
    √(2 * Real.pi * c) ^ d = √(N * c) ^ d * √(2 * Real.pi / N) ^ d := by
  have hpi := Real.pi_pos
  rw [← mul_pow, ← Real.sqrt_mul (by positivity)]; congr 2; field_simp

variable {n k' k dD : ℕ} {lm lp r₁ r₂ C₂ η Cy Θ : ℝ}

lemma sqrt_pow_le_C2 (hn : 0 < n) (hC₂1 : 1 ≤ C₂) {A : ℝ}
    (hAC : lp * A ≤ C₂) {d : ℕ} (hdk : d ≤ k) :
    √((n : ℝ) * lp * A) ^ d ≤ √(C₂ * n) ^ k := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : √((n : ℝ) * lp * A) ≤ √(C₂ * n) := by
    apply Real.sqrt_le_sqrt
    have := mul_le_mul_of_nonneg_left hAC (by positivity : (0 : ℝ) ≤ n)
    linarith
  have h2 : 1 ≤ √(C₂ * n) := by
    rw [Real.one_le_sqrt]; nlinarith
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 d).trans (pow_le_pow_right₀ h2 hdk)

/-- `T_∂ ≤ 1`. -/
lemma Tbd_le_one (hn : 0 < n) (hlp : 0 < lp) (hr₁0 : 0 < r₁) (hr₁1 : r₁ ≤ 1)
    (hk'n : k' ≤ n) (hk'k : k' ≤ k) (hC₂1 : 1 ≤ C₂) (hlpC : lp ≤ C₂)
    (hη1 : η ≤ lm * r₁ ^ 2 / 8)
    (hsmall : 4 * (n : ℝ) * √(C₂ * n) ^ k * Real.exp (-(n * η)) ≤ 1) :
    NestedHyp.Tbd n k' lm lp r₁ ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  set q := √(2 * Real.pi / (n * lp)) with hq
  have hq0 : 0 < q ^ k' := by positivity
  have hv := vol_term k' (A := 1) (N := (n : ℝ) * lp) zero_le_one (by positivity)
  rw [Real.sqrt_one, one_pow, mul_one] at hv
  have hs := sqrt_pow_le_C2 (k := k) (lp := lp) hn hC₂1 (A := 1) (by linarith) hk'k
  have hr : r₁ ^ (k' - 1) ≤ 1 := pow_le_one₀ hr₁0.le hr₁1
  have hkn : (k' : ℝ) ≤ n := by exact_mod_cast hk'n
  have he : Real.exp (-(n * lm * r₁ ^ 2 / 8)) ≤ Real.exp (-(n * η)) := by
    rw [Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hη1 hn'.le
    linarith
  unfold NestedHyp.Tbd
  rw [div_le_one hq0]
  have h1 : (k' : ℝ) * r₁ ^ (k' - 1) ≤ n :=
    (mul_le_of_le_one_right (by positivity) hr).trans hkn
  calc 4 * Real.exp (-(n * lm * r₁ ^ 2 / 8)) * ballVol k' * (k' * r₁ ^ (k' - 1))
      ≤ 4 * Real.exp (-(n * η)) * (√((n : ℝ) * lp * 1) ^ k' * q ^ k') * n :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hv
          (ballVol_pos _).le (by positivity)) h1 (by positivity) (by positivity)
    _ ≤ 4 * Real.exp (-(n * η)) * (√(C₂ * n) ^ k * q ^ k') * n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hs hq0.le) (by positivity)) hn'.le
    _ = (4 * (n : ℝ) * √(C₂ * n) ^ k * Real.exp (-(n * η))) * q ^ k' := by ring
    _ ≤ 1 * q ^ k' := mul_le_mul_of_nonneg_right hsmall hq0.le
    _ = q ^ k' := one_mul _

/-- The fiber tail is at most the Gaussian lower bound `(2π/(nλ₊))^{|D|/2}`. -/
lemma Tfib_le (s : Scales) (hn : 0 < n) (hlp : 0 < lp) (hCy : 0 ≤ Cy) (hΘ : 0 < Θ)
    (hdk : dD ≤ k) (hC₂1 : 1 ≤ C₂)
    (hRC : lp * ((Real.exp (Cy + Θ / 2 + 2) - 1) / s.ω) ≤ C₂)
    (hσC : lp * (s.σ ^ 2 * s.τβ ^ 2) ≤ C₂)
    (hη1 : η ≤ min (lm * r₂ ^ 2 / 4) (Θ / 2)) (hη2 : η ≤ 1)
    (hsmall : 4 * (n : ℝ) * √(C₂ * n) ^ k * Real.exp (-(n * η)) ≤ 1) :
    Tfib s n dD lm Cy Θ r₂ ≤ √(2 * Real.pi / (n * lp)) ^ dD := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hω := s.ω_pos
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  set q := √(2 * Real.pi / (n * lp)) with hq
  have hq0 : 0 ≤ q ^ dD := by positivity
  set Rd := (Real.exp (Cy + Θ / 2 + 2) - 1) / s.ω with hRd
  have hRd0 : 0 ≤ Rd :=
    div_nonneg (by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ Cy + Θ / 2 + 2)]) hω.le
  have hv := vol_term dD (N := (n : ℝ) * lp) hRd0 (by positivity)
  have hg := gauss_term dD (c := s.σ ^ 2 * s.τβ ^ 2) (N := (n : ℝ) * lp) (by positivity)
    (by positivity)
  have hs1 := sqrt_pow_le_C2 (k := k) hn hC₂1 hRC hdk
  have hs2 := sqrt_pow_le_C2 (k := k) hn hC₂1 (A := s.σ ^ 2 * s.τβ ^ 2)
    hσC hdk
  have he1 : Real.exp (-(n * min (lm * r₂ ^ 2 / 4) (Θ / 2))) ≤ Real.exp (-(n * η)) := by
    rw [Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hη1 hn'.le
    linarith
  have he2 : Real.exp (-(n : ℝ)) ≤ Real.exp (-(n * η)) := by
    rw [Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hη2 hn'.le
    linarith
  set E := Real.exp (-(n * η)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  set P := √(C₂ * n) ^ k with hP
  have hP0 : 0 ≤ P := by positivity
  unfold Tfib
  rw [hg]
  have t1 : Real.exp (-(n * min (lm * r₂ ^ 2 / 4) (Θ / 2))) * (ballVol dD * √Rd ^ dD)
      ≤ E * (P * q ^ dD) :=
    mul_le_mul he1 (hv.trans (mul_le_mul_of_nonneg_right hs1 hq0))
      (mul_nonneg (ballVol_pos _).le (by positivity)) hE0
  have t2 : Real.exp (-(n : ℝ)) * (√((n : ℝ) * lp * (s.σ ^ 2 * s.τβ ^ 2)) ^ dD * q ^ dD)
      ≤ E * (P * q ^ dD) :=
    mul_le_mul he2 (mul_le_mul_of_nonneg_right hs2 hq0) (by positivity) hE0
  have h3 : 2 * (E * (P * q ^ dD)) ≤ (4 * (n : ℝ) * P * E) * q ^ dD := by
    have : 2 * (P * E * q ^ dD) ≤ 4 * n * (P * E * q ^ dD) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  have h4 : (4 * (n : ℝ) * P * E) * q ^ dD ≤ 1 * q ^ dD :=
    mul_le_mul_of_nonneg_right hsmall hq0
  linarith

/-- The off-core tail against the lower bound on the normalizer and the Gaussian lower bound. -/
lemma Toff_le (s : Scales) (hn : 0 < n) (hlp : 0 < lp) (hCy : 0 ≤ Cy) (hC₂1 : 1 ≤ C₂)
    {γ : ℝ} (hRC : lp * ((Real.exp (Cy + 2) - 1) / s.ω) ≤ C₂)
    (hσC : lp * (s.σ ^ 2 * s.τβ ^ 2) ≤ C₂)
    (hη1 : η ≤ min Θ (lm * r₁ ^ 2 / 8) - γ) (hη2 : η ≤ 1 - γ)
    (hsmall : 4 * (n : ℝ) * √(C₂ * n) ^ k * Real.exp (-(n * η)) ≤ 1) :
    2 * Real.exp (n * γ) * Toff s n k lm Cy Θ r₁ ≤ √(2 * Real.pi / (n * lp)) ^ k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hω := s.ω_pos
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  set q := √(2 * Real.pi / (n * lp)) with hq
  have hq0 : 0 ≤ q ^ k := by positivity
  set Rs := (Real.exp (Cy + 2) - 1) / s.ω with hRs
  have hRs0 : 0 ≤ Rs :=
    div_nonneg (by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ Cy + 2)]) hω.le
  have hv := vol_term k (N := (n : ℝ) * lp) hRs0 (by positivity)
  have hg := gauss_term k (c := s.σ ^ 2 * s.τβ ^ 2) (N := (n : ℝ) * lp) (by positivity)
    (by positivity)
  have hs1 := sqrt_pow_le_C2 (k := k) hn hC₂1 hRC le_rfl
  have hs2 := sqrt_pow_le_C2 (k := k) hn hC₂1 (A := s.σ ^ 2 * s.τβ ^ 2)
    hσC le_rfl
  set E := Real.exp (-(n * η)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  set P := √(C₂ * n) ^ k with hP
  have hP0 : 0 ≤ P := by positivity
  have he1 : Real.exp (n * γ) * Real.exp (-(n * min Θ (lm * r₁ ^ 2 / 8))) ≤ E := by
    rw [← Real.exp_add, hE, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hη1 hn'.le
    linarith
  have he2 : Real.exp (n * γ) * Real.exp (-(n : ℝ)) ≤ E := by
    rw [← Real.exp_add, hE, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hη2 hn'.le
    linarith
  unfold Toff
  rw [hg]
  have t1 : Real.exp (n * γ) * Real.exp (-(n * min Θ (lm * r₁ ^ 2 / 8)))
        * (ballVol k * √Rs ^ k) ≤ E * (P * q ^ k) :=
    mul_le_mul he1 (hv.trans (mul_le_mul_of_nonneg_right hs1 hq0))
      (mul_nonneg (ballVol_pos _).le (by positivity)) hE0
  have t2 : Real.exp (n * γ) * Real.exp (-(n : ℝ))
        * (√((n : ℝ) * lp * (s.σ ^ 2 * s.τβ ^ 2)) ^ k * q ^ k) ≤ E * (P * q ^ k) :=
    mul_le_mul he2 (mul_le_mul_of_nonneg_right hs2 hq0) (by positivity) hE0
  have h3 : 4 * (E * (P * q ^ k)) ≤ (4 * (n : ℝ) * P * E) * q ^ k := by
    have : 4 * (P * E * q ^ k) ≤ 4 * n * (P * E * q ^ k) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  have h4 : (4 * (n : ℝ) * P * E) * q ^ k ≤ 1 * q ^ k :=
    mul_le_mul_of_nonneg_right hsmall hq0
  have e : 2 * Real.exp (n * γ) * (Real.exp (-(n * min Θ (lm * r₁ ^ 2 / 8)))
        * (ballVol k * √Rs ^ k) + Real.exp (-(n : ℝ))
          * (√((n : ℝ) * lp * (s.σ ^ 2 * s.τβ ^ 2)) ^ k * q ^ k))
      = 2 * (Real.exp (n * γ) * Real.exp (-(n * min Θ (lm * r₁ ^ 2 / 8)))
          * (ballVol k * √Rs ^ k))
        + 2 * (Real.exp (n * γ) * Real.exp (-(n : ℝ))
          * (√((n : ℝ) * lp * (s.σ ^ 2 * s.τβ ^ 2)) ^ k * q ^ k)) := by ring
  rw [e]
  linarith

end Tails

/-! ### The order of the mean-score correction -/

/-- `C_μ`: `μ̄ ≤ C_μ |S'|/n`. -/
noncomputable def nestCmu (lm M3 : ℝ) : ℝ := 2 / lm * (2 * M3 / lm + 1)

/-- `c_m`: `E‖h‖² ≤ c_m |S'|/n`. -/
noncomputable def nestCm (lm M3 : ℝ) : ℝ := 4 / lm + 2 * nestCmu lm M3 ^ 2

/-- The bound on `‖H_{DS'}‖_op`. -/
noncomputable def nestClb (s : Scales) (lp Bbar : ℝ) : ℝ :=
  (1 + s.ω * Bbar ^ 2 + 2 * s.ω * Bbar) * lp

/-- Coefficient of `‖E[hhᵀ]‖_op` in `appA:eq:W`. -/
noncomputable def nestAl1 (s : Scales) (lm lp Bbar Cy : ℝ) : ℝ :=
  2 * s.ω * (nestClb s lp Bbar * Bbar) + 1 / 3 * (Bbar * (nestC3 s lp Bbar Cy * (lp / lm)))

/-- Coefficient of `‖ŝ‖ E‖h‖²` in `appA:eq:W`. -/
noncomputable def nestAl2 (s : Scales) (lm lp Bbar Cy : ℝ) : ℝ :=
  nestC4 s Bbar * (1 + s.ω * (Bbar + 1) ^ 2)
    + 1 / 6 * nestC3 s lp Bbar Cy * (2 * s.ω * (Bbar ^ 2 / lm))

/-- Coefficient of `‖L̃_D‖ E‖h‖²` in `appA:eq:W`. -/
noncomputable def nestAl3 (s : Scales) (lp Bbar Cy : ℝ) : ℝ := 1 / 6 * nestC3 s lp Bbar Cy

/-- Coefficient of `E‖h‖³` in `appA:eq:W`. -/
noncomputable def nestAl4 (s : Scales) (lm lp M4 Bbar : ℝ) : ℝ :=
  nestC4 s Bbar * (1 + s.ω * (Bbar + 1) ^ 2) * lp + M4 / 6 * (lp / lm)

/-- `C₆`: `n‖w‖² ≤ C₆ {|S'|²‖L̃_D‖²/n + (|S'|²/n²) nγ + 1/n + |S'|³/n²}`; a polynomial in `λ₋⁻¹`,
`λ₊`, `M₃`, `M₄`, `B̄`, `C_y`, `ω` and `(σ²τ_β²)⁻¹`. -/
noncomputable def nestC6 (s : Scales) (lm lp M3 M4 Bbar Cy : ℝ) : ℝ :=
  5 * (nestAl1 s lm lp Bbar Cy ^ 2 * (32 / lm ^ 2 + 8 * nestCmu lm M3 ^ 4)
    + nestAl2 s lm lp Bbar Cy ^ 2 * nestCm lm M3 ^ 2 * (2 * lp ^ 2 / lm)
    + nestAl3 s lp Bbar Cy ^ 2 * nestCm lm M3 ^ 2
    + nestAl4 s lm lp M4 Bbar ^ 2 * (32 * (200 / lm ^ 3 + nestCmu lm M3 ^ 6))
    + (lp / lm) ^ 2)

/-- The constant `c₂ = 1 + 5C₆/λ₋` of Theorem `appA:thm:nested`: a polynomial in `λ₋⁻¹`, `λ₊`,
`M₃`, `M₄`, `B̄`, `C_y`, `ω` and `(σ²τ_β²)⁻¹` with nonnegative coefficients. -/
noncomputable def nestedC2 (s : Scales) (lm lp M3 M4 Bbar Cy : ℝ) : ℝ :=
  1 + 5 * nestC6 s lm lp M3 M4 Bbar Cy / lm

section Orders

lemma pow_div_le {K N : ℝ} (hK : 0 ≤ K) (hN : 0 < N) (hKN : K ≤ N) (a b : ℕ) :
    K ^ (a + 1) / N ^ (b + 1) ≤ K ^ a / N ^ b := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ, pow_succ]
  have h1 : K ^ a * K * N ^ b ≤ K ^ a * N * N ^ b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKN (by positivity)) (by positivity)
  nlinarith

/-- Orders of the moment bounds of the core: `μ̄ ≲ |S'|/n`, `E‖h‖² ≲ |S'|/n`,
`‖E[hhᵀ]‖_op ≲ 1/n + (|S'|/n)²` and `(E‖h‖³)² ≲ (|S'|/n)³`. -/
lemma moment_orders {n k' : ℕ} {lm lp M3 r₁ : ℝ} (hk' : 1 ≤ k') (hk'n : k' ≤ n)
    (hlm : 0 < lm) (hM3 : 0 ≤ M3) (hTb0 : 0 ≤ NestedHyp.Tbd n k' lm lp r₁)
    (hTb : NestedHyp.Tbd n k' lm lp r₁ ≤ 1) :
    0 ≤ muBar n k' lm lp M3 r₁ ∧
    2 * delta2 n k' lm + 2 * muBar n k' lm lp M3 r₁ ^ 2 ≤ nestCm lm M3 * (k' / n) ∧
    4 / (n * lm) + 2 * muBar n k' lm lp M3 r₁ ^ 2
      ≤ 4 / lm / n + 2 * nestCmu lm M3 ^ 2 * ((k' : ℝ) / n) ^ 2 ∧
    (4 * (5 * (delta2 n k' lm * √(delta2 n k' lm)) + muBar n k' lm lp M3 r₁ ^ 3)) ^ 2
      ≤ 32 * (200 / lm ^ 3 + nestCmu lm M3 ^ 6) * ((k' : ℝ) / n) ^ 3 := by
  have hK1 : (1 : ℝ) ≤ k' := by exact_mod_cast hk'
  have hKN : (k' : ℝ) ≤ n := by exact_mod_cast hk'n
  have hN : (0 : ℝ) < n := by linarith
  set κ := (k' : ℝ) / n with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one hN]; exact hKN
  have hNκ : 1 / (n : ℝ) ≤ κ := by rw [hκ]; exact div_le_div_of_nonneg_right hK1 hN.le
  set δ := delta2 n k' lm with hδ
  have hδe : δ = 2 / lm * κ := by rw [hδ, delta2, hκ]; field_simp
  have hδ0 : 0 ≤ δ := by rw [hδe]; positivity
  set Tb := NestedHyp.Tbd n k' lm lp r₁ with hTbdef
  set μb := muBar n k' lm lp M3 r₁ with hμb
  set Cμ := nestCmu lm M3 with hCμ
  have hCμ0 : 0 ≤ Cμ := by rw [hCμ, nestCmu]; positivity
  have hμb0 : 0 ≤ μb := by rw [hμb, muBar]; positivity
  have hμbκ : μb ≤ Cμ * κ := by
    rw [hμb, muBar, hCμ, nestCmu, ← hδ, hδe]
    have h1 : Tb / n ≤ κ := by
      have : Tb / n ≤ 1 / n := div_le_div_of_nonneg_right hTb hN.le
      linarith
    have h2 : M3 * (2 / lm * κ) + Tb / n ≤ (2 * M3 / lm + 1) * κ := by
      have e : (2 * M3 / lm + 1) * κ = M3 * (2 / lm * κ) + κ := by ring
      rw [e]; linarith
    calc 2 / lm * (M3 * (2 / lm * κ) + Tb / n) ≤ 2 / lm * ((2 * M3 / lm + 1) * κ) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hμb2 : μb ^ 2 ≤ Cμ ^ 2 * κ ^ 2 := by
    have := pow_le_pow_left₀ hμb0 hμbκ 2
    rwa [mul_pow] at this
  have hκ2 : κ ^ 2 ≤ κ := by nlinarith
  refine ⟨hμb0, ?_, ?_, ?_⟩
  · rw [nestCm, ← hCμ, hδe]
    have h1 : Cμ ^ 2 * κ ^ 2 ≤ Cμ ^ 2 * κ := mul_le_mul_of_nonneg_left hκ2 (sq_nonneg _)
    have e : (4 / lm + 2 * Cμ ^ 2) * κ = 2 * (2 / lm * κ) + 2 * (Cμ ^ 2 * κ) := by ring
    rw [e]; linarith
  · have e : 4 / ((n : ℝ) * lm) = 4 / lm / n := by field_simp
    rw [e]
    have e2 : 2 * Cμ ^ 2 * κ ^ 2 = 2 * (Cμ ^ 2 * κ ^ 2) := by ring
    rw [e2]; linarith
  · set a := δ * √δ with ha
    have ha0 : 0 ≤ a := by positivity
    have ha2 : a ^ 2 = 8 / lm ^ 3 * κ ^ 3 := by
      rw [ha, mul_pow, Real.sq_sqrt hδ0, hδe]; field_simp; ring
    have hb2 : (μb ^ 3) ^ 2 ≤ Cμ ^ 6 * κ ^ 3 := by
      have h1 : μb ^ 6 ≤ (Cμ * κ) ^ 6 := pow_le_pow_left₀ hμb0 hμbκ 6
      have h2 : κ ^ 6 ≤ κ ^ 3 := by
        have : κ ^ 3 ≤ 1 := pow_le_one₀ hκ0.le hκ1
        have e : κ ^ 6 = κ ^ 3 * κ ^ 3 := by ring
        rw [e]; exact mul_le_of_le_one_right (by positivity) this
      calc (μb ^ 3) ^ 2 = μb ^ 6 := by ring
        _ ≤ (Cμ * κ) ^ 6 := h1
        _ = Cμ ^ 6 * κ ^ 6 := by ring
        _ ≤ Cμ ^ 6 * κ ^ 3 := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h3 : (4 * (5 * a + μb ^ 3)) ^ 2 ≤ 32 * (25 * a ^ 2 + (μb ^ 3) ^ 2) := by
      nlinarith [sq_nonneg (5 * a - μb ^ 3)]
    calc _ ≤ 32 * (25 * a ^ 2 + (μb ^ 3) ^ 2) := h3
      _ ≤ 32 * (25 * (8 / lm ^ 3 * κ ^ 3) + Cμ ^ 6 * κ ^ 3) := by rw [ha2]; linarith
      _ = _ := by ring

lemma sq_sum5_le (a b c d e : ℝ) :
    (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d),
    sq_nonneg (c - e), sq_nonneg (d - e)]

/-- `scoreErr` is at most a sum of five terms (after `g₀ ≤ λ₊`). -/
lemma scoreErr_le_sum (s : Scales) {lm lp M4 Bbar Cy m2 m3 cop Tbn g0 L : ℝ}
    (hlm : 0 < lm) (hlp : 0 < lp) (hM4 : 0 ≤ M4)
    (hB : 0 ≤ Bbar) (hCy : 0 ≤ Cy) (hm20 : 0 ≤ m2) (hm30 : 0 ≤ m3) (hcop0 : 0 ≤ cop)
    (hT0 : 0 ≤ Tbn) (hg00 : 0 ≤ g0) (hL0 : 0 ≤ L) (hg0lp : g0 ≤ lp) :
    0 ≤ scoreErr s lm lp M4 Bbar Cy m2 m3 cop Tbn g0 L ∧
    scoreErr s lm lp M4 Bbar Cy m2 m3 cop Tbn g0 L
      ≤ nestAl1 s lm lp Bbar Cy * cop + nestAl2 s lm lp Bbar Cy * (g0 * m2)
        + nestAl3 s lp Bbar Cy * (L * m2) + nestAl4 s lm lp M4 Bbar * m3 + lp / lm * Tbn := by
  have hω := s.ω_pos
  have hC30 : 0 ≤ nestC3 s lp Bbar Cy := NestedHyp.nestC3_nonneg hlp.le hCy
  have hC40 : 0 ≤ nestC4 s Bbar := by unfold nestC4; positivity
  refine ⟨by unfold scoreErr; positivity, ?_⟩
  have hCl : (1 + s.ω * Bbar ^ 2) * lp + 2 * s.ω * Bbar * g0 ≤ nestClb s lp Bbar := by
    rw [nestClb]
    have := mul_le_mul_of_nonneg_left hg0lp (by positivity : 0 ≤ 2 * s.ω * Bbar)
    linarith
  have h1 : 2 * s.ω * (cop * (((1 + s.ω * Bbar ^ 2) * lp + 2 * s.ω * Bbar * g0) * Bbar))
      ≤ 2 * s.ω * (cop * (nestClb s lp Bbar * Bbar)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hCl hB) hcop0) (by positivity)
  have e1 : nestAl1 s lm lp Bbar Cy * cop + nestAl2 s lm lp Bbar Cy * (g0 * m2)
      + nestAl3 s lp Bbar Cy * (L * m2) + nestAl4 s lm lp M4 Bbar * m3 + lp / lm * Tbn
      = 2 * s.ω * (cop * (nestClb s lp Bbar * Bbar))
      + nestC4 s Bbar * (1 + s.ω * (Bbar + 1) ^ 2) * (g0 * m2 + lp * m3) + Tbn * (lp / lm)
      + 1 / 6 * (nestC3 s lp Bbar Cy * m2) * (L + 2 * s.ω * (Bbar ^ 2 / lm) * g0)
      + 1 / 3 * (cop * (Bbar * (nestC3 s lp Bbar Cy * (lp / lm))))
      + M4 / 6 * m3 * (lp / lm) := by
    rw [nestAl1, nestAl2, nestAl3, nestAl4]; ring
  rw [e1]
  unfold scoreErr
  linarith

/-- `N cop² ≲ 1/N + K³/N²`. -/
lemma order_a {N K lm Cμ cop : ℝ} (hN : 0 < N) (hK0 : 0 ≤ K) (hKN : K ≤ N) (hlm : 0 < lm)
    (hcop0 : 0 ≤ cop) (hcop : cop ≤ 4 / lm / N + 2 * Cμ ^ 2 * (K / N) ^ 2) :
    N * cop ^ 2 ≤ (32 / lm ^ 2 + 8 * Cμ ^ 4) * (1 / N + K ^ 3 / N ^ 2) := by
  set u := 4 / lm / N with hu
  set v := 2 * Cμ ^ 2 * (K / N) ^ 2 with hv
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have h1 : cop ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
    have := pow_le_pow_left₀ hcop0 hcop 2
    nlinarith [sq_nonneg (u - v)]
  have h2 : N * (2 * u ^ 2) = 32 / lm ^ 2 * (1 / N) := by
    rw [hu]; field_simp; ring
  have h3 : N * (2 * v ^ 2) ≤ 8 * Cμ ^ 4 * (K ^ 3 / N ^ 2) := by
    have e3 : N * (2 * v ^ 2) = 8 * Cμ ^ 4 * (K ^ 4 / N ^ 3) := by
      rw [hv]; field_simp; ring
    rw [e3]
    exact mul_le_mul_of_nonneg_left (pow_div_le hK0 hN hKN 3 2) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h1 hN.le
  have h6 : 0 ≤ 32 / lm ^ 2 * (K ^ 3 / N ^ 2) := by positivity
  have h7 : 0 ≤ 8 * Cμ ^ 4 * (1 / N) := by positivity
  have e : (32 / lm ^ 2 + 8 * Cμ ^ 4) * (1 / N + K ^ 3 / N ^ 2)
      = 32 / lm ^ 2 * (1 / N) + 32 / lm ^ 2 * (K ^ 3 / N ^ 2) + 8 * Cμ ^ 4 * (1 / N)
        + 8 * Cμ ^ 4 * (K ^ 3 / N ^ 2) := by ring
  rw [e]
  linarith

/-- `N g₀² m₂² ≲ (K²/N²) Nγ` and `N L² m₂² ≲ K²L²/N`. -/
lemma order_bc {N K lm lp Cm m2 g0 L γ : ℝ} (hN : 0 < N) (hm20 : 0 ≤ m2)
    (hm2 : m2 ≤ Cm * (K / N)) (hg0γ : g0 ^ 2 ≤ 2 * lp ^ 2 / lm * γ)
    (hγ0 : 0 ≤ 2 * lp ^ 2 / lm * γ) :
    N * (g0 ^ 2 * m2 ^ 2) ≤ Cm ^ 2 * (2 * lp ^ 2 / lm) * (K ^ 2 / N ^ 2 * (N * γ)) ∧
    N * (L ^ 2 * m2 ^ 2) ≤ Cm ^ 2 * (K ^ 2 * L ^ 2 / N) := by
  have hm2sq : m2 ^ 2 ≤ Cm ^ 2 * (K / N) ^ 2 := by
    have := pow_le_pow_left₀ hm20 hm2 2
    rwa [mul_pow] at this
  constructor
  · have h1 : g0 ^ 2 * m2 ^ 2 ≤ (2 * lp ^ 2 / lm * γ) * (Cm ^ 2 * (K / N) ^ 2) :=
      mul_le_mul hg0γ hm2sq (sq_nonneg _) hγ0
    have e1 : N * ((2 * lp ^ 2 / lm * γ) * (Cm ^ 2 * (K / N) ^ 2))
        = Cm ^ 2 * (2 * lp ^ 2 / lm) * (K ^ 2 / N ^ 2 * (N * γ)) := by
      field_simp
    rw [← e1]
    exact mul_le_mul_of_nonneg_left h1 hN.le
  · have h1 : L ^ 2 * m2 ^ 2 ≤ L ^ 2 * (Cm ^ 2 * (K / N) ^ 2) :=
      mul_le_mul_of_nonneg_left hm2sq (sq_nonneg _)
    have e1 : N * (L ^ 2 * (Cm ^ 2 * (K / N) ^ 2)) = Cm ^ 2 * (K ^ 2 * L ^ 2 / N) := by
      field_simp
    rw [← e1]
    exact mul_le_mul_of_nonneg_left h1 hN.le

/-- `N m₃² ≲ K³/N²` and `N T² ≤ 1/N`. -/
lemma order_de {N K c m3 Tbn : ℝ} (hN : 0 < N) (hm3 : m3 ^ 2 ≤ c * (K / N) ^ 3)
    (hT0 : 0 ≤ Tbn) (hT : Tbn ≤ 1 / N) :
    N * m3 ^ 2 ≤ c * (K ^ 3 / N ^ 2) ∧ N * Tbn ^ 2 ≤ 1 / N := by
  constructor
  · have e1 : N * (c * (K / N) ^ 3) = c * (K ^ 3 / N ^ 2) := by field_simp
    rw [← e1]
    exact mul_le_mul_of_nonneg_left hm3 hN.le
  · have h1 : Tbn ^ 2 ≤ (1 / N) ^ 2 := pow_le_pow_left₀ hT0 hT 2
    have e1 : N * (1 / N) ^ 2 = 1 / N := by field_simp
    rw [← e1]
    exact mul_le_mul_of_nonneg_left h1 hN.le

/-- The order of the mean-score correction: `n‖w‖² ≤ C₆ {…}` (the display before the choice
of `c₂` in the proof of `appA:thm:nested`). -/
lemma scoreErr_sq_le (s : Scales) {n k' : ℕ} {lm lp M3 M4 Bbar Cy m2 m3 cop Tbn g0 L γ : ℝ}
    (hk' : 1 ≤ k') (hk'n : k' ≤ n) (hlm : 0 < lm) (hlmlp : lm ≤ lp) (hM4 : 0 ≤ M4)
    (hB : 0 ≤ Bbar) (hCy : 0 ≤ Cy) (hm20 : 0 ≤ m2) (hm30 : 0 ≤ m3) (hcop0 : 0 ≤ cop)
    (hT0 : 0 ≤ Tbn) (hg00 : 0 ≤ g0) (hL0 : 0 ≤ L) (hγ0 : 0 ≤ γ)
    (hm2 : m2 ≤ nestCm lm M3 * (k' / n))
    (hcop : cop ≤ 4 / lm / n + 2 * nestCmu lm M3 ^ 2 * ((k' : ℝ) / n) ^ 2)
    (hm3 : m3 ^ 2 ≤ 32 * (200 / lm ^ 3 + nestCmu lm M3 ^ 6) * ((k' : ℝ) / n) ^ 3)
    (hT : Tbn ≤ 1 / n) (hg0lp : g0 ≤ lp) (hg0γ : g0 ^ 2 ≤ 2 * lp ^ 2 / lm * γ) :
    n * scoreErr s lm lp M4 Bbar Cy m2 m3 cop Tbn g0 L ^ 2
      ≤ nestC6 s lm lp M3 M4 Bbar Cy
        * ((k' : ℝ) ^ 2 * L ^ 2 / n + (k' : ℝ) ^ 2 / n ^ 2 * (n * γ) + 1 / n
          + (k' : ℝ) ^ 3 / n ^ 2) := by
  have hlp : 0 < lp := lt_of_lt_of_le hlm hlmlp
  have hK1 : (1 : ℝ) ≤ k' := by exact_mod_cast hk'
  have hKN : (k' : ℝ) ≤ n := by exact_mod_cast hk'n
  have hN : (0 : ℝ) < n := by linarith
  have hK0 : (0 : ℝ) ≤ k' := by linarith
  obtain ⟨hE0, hE⟩ := scoreErr_le_sum s hlm hlp hM4 hB hCy hm20 hm30 hcop0 hT0 hg00 hL0 hg0lp
  have hNa := order_a hN hK0 hKN hlm hcop0 hcop
  obtain ⟨hNb, hNc⟩ := order_bc (L := L) hN hm20 hm2 hg0γ (by positivity)
  obtain ⟨hNd, hNe⟩ := order_de hN hm3 hT0 hT
  generalize scoreErr s lm lp M4 Bbar Cy m2 m3 cop Tbn g0 L = E at hE0 hE ⊢
  unfold nestC6
  generalize nestAl1 s lm lp Bbar Cy = A1 at hE ⊢
  generalize nestAl2 s lm lp Bbar Cy = A2 at hE ⊢
  generalize nestAl3 s lp Bbar Cy = A3 at hE ⊢
  generalize nestAl4 s lm lp M4 Bbar = A4 at hE ⊢
  generalize nestCmu lm M3 = Cμ at hNa hNd ⊢
  generalize nestCm lm M3 = Cm at hNb hNc ⊢
  generalize (n : ℝ) = N at *
  generalize (k' : ℝ) = K at *
  set t1 := K ^ 2 * L ^ 2 / N with ht1
  set t2 := K ^ 2 / N ^ 2 * (N * γ) with ht2
  set t3 := 1 / N with ht3
  set t4 := K ^ 3 / N ^ 2 with ht4
  have ht10 : 0 ≤ t1 := by positivity
  have ht20 : 0 ≤ t2 := by positivity
  have ht30 : 0 ≤ t3 := by positivity
  have ht40 : 0 ≤ t4 := by positivity
  set c1 := A1 ^ 2 * (32 / lm ^ 2 + 8 * Cμ ^ 4) with hc1
  set c2 := A2 ^ 2 * Cm ^ 2 * (2 * lp ^ 2 / lm) with hc2
  set c3 := A3 ^ 2 * Cm ^ 2 with hc3
  set c4 := A4 ^ 2 * (32 * (200 / lm ^ 3 + Cμ ^ 6)) with hc4
  set c5 := (lp / lm) ^ 2 with hc5
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  have hc30 : 0 ≤ c3 := by positivity
  have hc40 : 0 ≤ c4 := by positivity
  have hc50 : 0 ≤ c5 := by positivity
  have hsq := (pow_le_pow_left₀ hE0 hE 2).trans (sq_sum5_le _ _ _ _ _)
  have h9 := mul_le_mul_of_nonneg_left hsq hN.le
  have ha : N * (A1 * cop) ^ 2 ≤ c1 * (t3 + t4) := by
    calc N * (A1 * cop) ^ 2 = A1 ^ 2 * (N * cop ^ 2) := by ring
      _ ≤ A1 ^ 2 * ((32 / lm ^ 2 + 8 * Cμ ^ 4) * (t3 + t4)) :=
          mul_le_mul_of_nonneg_left hNa (sq_nonneg _)
      _ = _ := by ring
  have hb : N * (A2 * (g0 * m2)) ^ 2 ≤ c2 * t2 := by
    calc N * (A2 * (g0 * m2)) ^ 2 = A2 ^ 2 * (N * (g0 ^ 2 * m2 ^ 2)) := by ring
      _ ≤ A2 ^ 2 * (Cm ^ 2 * (2 * lp ^ 2 / lm) * t2) :=
          mul_le_mul_of_nonneg_left hNb (sq_nonneg _)
      _ = _ := by ring
  have hc : N * (A3 * (L * m2)) ^ 2 ≤ c3 * t1 := by
    calc N * (A3 * (L * m2)) ^ 2 = A3 ^ 2 * (N * (L ^ 2 * m2 ^ 2)) := by ring
      _ ≤ A3 ^ 2 * (Cm ^ 2 * t1) := mul_le_mul_of_nonneg_left hNc (sq_nonneg _)
      _ = _ := by ring
  have hd : N * (A4 * m3) ^ 2 ≤ c4 * t4 := by
    calc N * (A4 * m3) ^ 2 = A4 ^ 2 * (N * m3 ^ 2) := by ring
      _ ≤ A4 ^ 2 * (32 * (200 / lm ^ 3 + Cμ ^ 6) * t4) :=
          mul_le_mul_of_nonneg_left hNd (sq_nonneg _)
      _ = _ := by ring
  have he : N * (lp / lm * Tbn) ^ 2 ≤ c5 * t3 := by
    calc N * (lp / lm * Tbn) ^ 2 = (lp / lm) ^ 2 * (N * Tbn ^ 2) := by ring
      _ ≤ (lp / lm) ^ 2 * t3 := mul_le_mul_of_nonneg_left hNe (sq_nonneg _)
  set T := t1 + t2 + t3 + t4 with hT
  have b1 : c1 * (t3 + t4) ≤ c1 * T := mul_le_mul_of_nonneg_left (by rw [hT]; linarith) hc10
  have b2 : c2 * t2 ≤ c2 * T := mul_le_mul_of_nonneg_left (by rw [hT]; linarith) hc20
  have b3 : c3 * t1 ≤ c3 * T := mul_le_mul_of_nonneg_left (by rw [hT]; linarith) hc30
  have b4 : c4 * t4 ≤ c4 * T := mul_le_mul_of_nonneg_left (by rw [hT]; linarith) hc40
  have b5 : c5 * t3 ≤ c5 * T := mul_le_mul_of_nonneg_left (by rw [hT]; linarith) hc50
  have e9 : 5 * (c1 + c2 + c3 + c4 + c5) * T
      = 5 * (c1 * T + c2 * T + c3 * T + c4 * T + c5 * T) := by ring
  have e10 : N * (5 * ((A1 * cop) ^ 2 + (A2 * (g0 * m2)) ^ 2 + (A3 * (L * m2)) ^ 2
        + (A4 * m3) ^ 2 + (lp / lm * Tbn) ^ 2))
      = 5 * (N * (A1 * cop) ^ 2 + N * (A2 * (g0 * m2)) ^ 2 + N * (A3 * (L * m2)) ^ 2
        + N * (A4 * m3) ^ 2 + N * (lp / lm * Tbn) ^ 2) := by ring
  rw [e9]; rw [e10] at h9
  linarith

end Orders

end Scales

end BayesEIVR
