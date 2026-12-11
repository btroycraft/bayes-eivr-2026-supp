import BayesEIVR.AppF.MainAux1

/-!
# Explicit addition rates: helpers for Corollary `cor:regimes`

Paper: Appendix F (`appF:sec:regimes`), proof of Corollary `cor:regimes` (main.tex 5727-5786).

This file proves that under the hypotheses of Corollary `cor:regimes` (either part (a), critical
gain, or part (b), subcritical gain), the slack sequence
`ε_add = min{½, 1/log{e(p - |S₀|)}}` (`Problem.regimesEps`, set to `½` where the log is not
positive) satisfies `Slack`, B4, E2 and B3 (with `C₀ = addC0`).

Structure:
* `appF_log_cube_le`, `appF_log_two_mul_le`: elementary real inequalities (`log³ n ≤ 27 n`,
  `log(2x) ≤ x` for `x ≥ 1`).
* `Problem.regimesEps`, `Problem.regimes_B4_and_E2`, `Problem.regimes_comp_le`: the slack
  sequence, equivalence of `Ξ` and `log{e(p - |S₀|)}`, B4, E2, and boundedness of the comparison
  cost.
* `appF_regimes_theta_alg`: pure real algebra for the affine ratio difference `f(g⁺) - f(g⁻)` and
  `λ^G(θ - 1)`.
* `Problem.regimes_eval_phi`: evaluation of the infimum defining `φ` at
  `u = (1 - Ξ⁻¹)ℓ_g / (2 max{1, ℓ_g θ})`, using the Gaussian profile bound on the score biases.
* `Problem.regimes_B3_crit` and `Problem.regimes_B3_sub`: B3 in parts (a) and (b).

Departures from the paper:
* `regimesEps` is set to `½` whenever `log{e(p - |S₀|)} ≤ 0`, so that `Slack` holds at every `n`
  (as in `windowEps`); for all large `n` it equals `1/log{e(p - |S₀|)}`.
* E2 is not assumed separately: it is derived from the third rate condition via `Problem.window_a`.
* The bound `Ξ log² n / n ≤ C` uses `log³ n ≤ 27 n` directly, without passing through `n^{-1/2}`.
-/

open Filter Topology

namespace BayesEIVR

/-! ### Elementary real inequalities -/

/-- `(log n)³ ≤ 27 n` for every `n ≥ 1`. -/
lemma appF_log_cube_le {n : ℕ} (hn : 1 ≤ n) : Real.log n ^ 3 ≤ 27 * (n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set x : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hx0 : 0 < x := Real.rpow_pos_of_pos hn0 _
  have hlogx : Real.log x = Real.log n / 3 := by
    rw [Real.log_rpow hn0]; ring
  have hle : Real.log n / 3 ≤ x := by
    rw [← hlogx]
    linarith [Real.log_le_sub_one_of_pos hx0]
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn'
  have hpow := pow_le_pow_left₀ (by positivity) hle 3
  have hx3 : x ^ 3 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  rw [div_pow, hx3] at hpow
  linarith

/-- `log(2x) ≤ x` for `x ≥ 1`. -/
lemma appF_log_two_mul_le {x : ℝ} (hx : 1 ≤ x) : Real.log (2 * x) ≤ x := by
  have hx0 : 0 < x := by linarith
  rw [Real.log_le_iff_le_exp (by positivity)]
  have he : Real.exp x = Real.exp 1 * Real.exp (x - 1) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [he]
  nlinarith

/-! ### Pure algebra for `λ^G(θ - 1)` -/

/-- The affine-ratio difference and `λ^G(θ - 1)` inequality of the proof of Corollary `cor:regimes`
(main.tex 5750-5762). -/
lemma appF_regimes_theta_alg {α ω gM gP b2 q v v0 εr εm εϑ σ2 : ℝ}
    (hα : 0 < α) (hω : 0 < ω) (hgM : 0 ≤ gM) (hgMP : gM ≤ gP)
    (hb2 : 0 ≤ b2) (hq : 0 ≤ q) (hv1 : 1 ≤ v) (hveq : v = 1 + ω * b2)
    (hv01 : 1 ≤ v0) (hv0v : v0 ≤ v) (hεr : 0 ≤ εr) (hεm : 0 ≤ εm) (hεϑ : 0 ≤ εϑ)
    (hlamG : 0 < α ^ 2 * gM + α * ω + ω * ((1 - α) * ω * b2 - q) / v - ω * εr - ω * εm - εϑ) :
    let t := (1 + α * ω * b2 + q) / v + εr
    let d := (1 + α) * ω - ω * t - ω * εm - εϑ
    let lamG := α ^ 2 * gM + d
    let denP := α ^ 2 * gP + d
    let fM := (α * ω * t + α ^ 2 * (1 + α * ω * b2) * gM / v0) / lamG
    let fP := (α * ω * t + α ^ 2 * (1 + α * ω * b2) * gP / v0) / denP
    let θ := max fM fP + α ^ 2 * σ2 / (v0 * lamG)
    lamG = α ^ 2 * gM + α * ω + ω * ((1 - α) * ω * b2 - q) / v - ω * εr - ω * εm - εϑ ∧
    lamG ≤ α ^ 2 * gM + (1 + α) * ω ∧
    lamG * (θ - 1) ≤
      α ^ 2 / v0 * (σ2 - gM * q) +
      ((1 + α) * ω + α ^ 2 * gM) * max (q - (1 - α) * ω * b2) 0 +
      α ^ 2 * gM * (v - v0) + (1 + α) * ω * εr + ω * εm + εϑ +
      α ^ 2 * (1 + α * ω * b2) * ((1 + α) * ω) / lamG * (gP - gM) := by
  intro t d lamG denP fM fP θ
  have hvpos : 0 < v := by linarith
  have hv0pos : 0 < v0 := by linarith
  have hlamEq : lamG = α ^ 2 * gM + α * ω + ω * ((1 - α) * ω * b2 - q) / v -
      ω * εr - ω * εm - εϑ := by
    simp only [lamG, d, t]
    rw [hveq]
    have hvne : 1 + ω * b2 ≠ 0 := by linarith
    field_simp [hvne]
    ring
  have hlamPos : 0 < lamG := by rw [hlamEq]; exact hlamG
  have ht0 : 0 ≤ t := by simp only [t]; positivity
  have hd_le : d ≤ (1 + α) * ω := by
    simp only [d]
    have : 0 ≤ ω * t := by positivity
    have : 0 ≤ ω * εm := by positivity
    linarith
  have hlamUp : lamG ≤ α ^ 2 * gM + (1 + α) * ω := by
    simp only [lamG]; linarith
  have hdenP : lamG ≤ denP := by
    simp only [lamG, denP]
    nlinarith [sq_nonneg α]
  have hdenPpos : 0 < denP := lt_of_lt_of_le hlamPos hdenP
  -- bound on `fP - fM`
  set A := α * ω * t
  set B' := α ^ 2 * (1 + α * ω * b2) / v0
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B' := by positivity
  have hBle : B' ≤ α ^ 2 * (1 + α * ω * b2) := div_le_self (by positivity) hv01
  have hfsub : fP - fM = (B' * d - A * α ^ 2) * (gP - gM) / (lamG * denP) := by
    have h1 : fP = (A + B' * gP) / (d + α ^ 2 * gP) := by
      simp only [fP, A, B', denP]; ring
    have h2 : fM = (A + B' * gM) / (d + α ^ 2 * gM) := by
      simp only [fM, A, B', lamG]; ring
    rw [h1, h2]
    have heq := affine_ratio_sub (a := A) (b := B') (c := d) (d := α ^ 2) (g₁ := gM) (g₂ := gP)
      (by linarith [show d + α ^ 2 * gM = lamG by simp only [lamG]; ring])
      (by linarith [show d + α ^ 2 * gP = denP by simp only [denP]; ring])
    rw [heq]
    congr 1; simp only [lamG, denP]; ring
  have hK0 : 0 ≤ α ^ 2 * (1 + α * ω * b2) * ((1 + α) * ω) := by positivity
  have hdiff : fP - fM ≤ α ^ 2 * (1 + α * ω * b2) * ((1 + α) * ω) / lamG ^ 2 * (gP - gM) := by
    rw [hfsub]
    have hnum : B' * d - A * α ^ 2 ≤ α ^ 2 * (1 + α * ω * b2) * ((1 + α) * ω) := by
      have h1 : B' * d ≤ B' * ((1 + α) * ω) := mul_le_mul_of_nonneg_left hd_le hB0
      have h2 : B' * ((1 + α) * ω) ≤ α ^ 2 * (1 + α * ω * b2) * ((1 + α) * ω) :=
        mul_le_mul_of_nonneg_right hBle (by positivity)
      have h3 : 0 ≤ A * α ^ 2 := by positivity
      linarith
    have hden_ge : lamG ^ 2 ≤ lamG * denP := by nlinarith
    have hprod_le : (B' * d - A * α ^ 2) * (gP - gM) ≤
        α ^ 2 * (1 + α * ω * b2) * ((1 + α) * ω) * (gP - gM) :=
      mul_le_mul_of_nonneg_right hnum (by linarith)
    calc (B' * d - A * α ^ 2) * (gP - gM) / (lamG * denP)
        ≤ α ^ 2 * (1 + α * ω * b2) * ((1 + α) * ω) * (gP - gM) / (lamG * denP) :=
          div_le_div_of_nonneg_right hprod_le (mul_pos hlamPos hdenPpos).le
      _ ≤ α ^ 2 * (1 + α * ω * b2) * ((1 + α) * ω) * (gP - gM) / lamG ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg hK0 (by linarith)) (pow_pos hlamPos 2) hden_ge
      _ = α ^ 2 * (1 + α * ω * b2) * ((1 + α) * ω) / lamG ^ 2 * (gP - gM) := by ring
  have hmax : max fM fP ≤ fM + α ^ 2 * (1 + α * ω * b2) * ((1 + α) * ω) / lamG ^ 2 * (gP - gM) := by
    refine max_le ?_ (by linarith)
    have : 0 ≤ α ^ 2 * (1 + α * ω * b2) * ((1 + α) * ω) / lamG ^ 2 * (gP - gM) :=
      mul_nonneg (div_nonneg hK0 (sq_nonneg _)) (by linarith)
    linarith
  -- exact identity at `gM`
  have hbase : lamG * (fM + α ^ 2 * σ2 / (v0 * lamG) - 1) =
      α ^ 2 / v0 * (σ2 - gM * q) +
      (1 + α) * ω * (q - (1 - α) * ω * b2) / v +
      α ^ 2 * gM * (q - (1 - α) * ω * b2) / v0 +
      α ^ 2 * gM * (v - v0) / v0 + (1 + α) * ω * εr + ω * εm + εϑ := by
    have hcancel : lamG * (fM + α ^ 2 * σ2 / (v0 * lamG) - 1) =
        α * ω * t + α ^ 2 * (1 + α * ω * b2) * gM / v0 + α ^ 2 * σ2 / v0 - lamG := by
      have h1 : lamG * fM = α * ω * t + α ^ 2 * (1 + α * ω * b2) * gM / v0 :=
        mul_div_cancel₀ _ hlamPos.ne'
      have h2 : lamG * (α ^ 2 * σ2 / (v0 * lamG)) = α ^ 2 * σ2 / v0 := by
        field_simp [hv0pos.ne', hlamPos.ne']
      linarith
    rw [hcancel]
    simp only [lamG, d, t]
    field_simp [hvpos.ne', hv0pos.ne']
    rw [hveq]
    ring
  refine ⟨hlamEq, hlamUp, ?_⟩
  have h1 : lamG * (θ - 1) ≤ lamG * (fM + α ^ 2 * σ2 / (v0 * lamG) - 1) +
      α ^ 2 * (1 + α * ω * b2) * ((1 + α) * ω) / lamG * (gP - gM) := by
    have hθ : θ - 1 ≤ (fM + α ^ 2 * σ2 / (v0 * lamG) - 1) +
        α ^ 2 * (1 + α * ω * b2) * ((1 + α) * ω) / lamG ^ 2 * (gP - gM) := by
      simp only [θ]; linarith
    have hm := mul_le_mul_of_nonneg_left hθ hlamPos.le
    have hmul : lamG * (α ^ 2 * (1 + α * ω * b2) * ((1 + α) * ω) / lamG ^ 2 * (gP - gM)) =
        α ^ 2 * (1 + α * ω * b2) * ((1 + α) * ω) / lamG * (gP - gM) := by
      field_simp [hlamPos.ne']
    linarith
  have hpos_part : 0 ≤ max (q - (1 - α) * ω * b2) 0 := le_max_right _ _
  have hq_v : (q - (1 - α) * ω * b2) / v ≤ max (q - (1 - α) * ω * b2) 0 :=
    (div_le_div_of_nonneg_right (le_max_left _ _) hvpos.le).trans (div_le_self hpos_part hv1)
  have hq_v0 : (q - (1 - α) * ω * b2) / v0 ≤ max (q - (1 - α) * ω * b2) 0 :=
    (div_le_div_of_nonneg_right (le_max_left _ _) hv0pos.le).trans (div_le_self hpos_part hv01)
  have hdv : (v - v0) / v0 ≤ v - v0 := div_le_self (by linarith) hv01
  have ht1 : (1 + α) * ω * (q - (1 - α) * ω * b2) / v ≤
      (1 + α) * ω * max (q - (1 - α) * ω * b2) 0 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hq_v (by positivity)
  have ht2 : α ^ 2 * gM * (q - (1 - α) * ω * b2) / v0 ≤
      α ^ 2 * gM * max (q - (1 - α) * ω * b2) 0 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hq_v0 (by positivity)
  have ht3 : α ^ 2 * gM * (v - v0) / v0 ≤ α ^ 2 * gM * (v - v0) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdv (by positivity)
  linarith

namespace Problem

variable (P : Problem) (s : Scales)

/-! ### The slack sequence, `Ξ`, B4, E2 and the comparison cost -/

/-- The slack `ε_add = min{½, 1/log{e(p - |S₀|)}}` of Corollary `cor:regimes`, set to `½` where
`log{e(p - |S₀|)} ≤ 0` so that `Slack` holds at every `n`. -/
noncomputable def regimesEps (n : ℕ) : ℝ :=
  if 0 < Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) then
    min (1 / 2) (1 / Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)))
  else 1 / 2

lemma regimesEps_slack : Slack P.regimesEps := fun n ↦ by
  unfold regimesEps
  split_ifs with h
  · exact ⟨lt_min (by norm_num) (by positivity), min_le_left _ _⟩
  · norm_num

lemma regimesEps_eventually (hA1 : P.A1) :
    ∀ᶠ n in atTop, P.regimesEps n = 1 / Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) := by
  filter_upwards [phi_orders_f hA1] with n hf
  have hL : 2 ≤ Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) :=
    (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans hf.1
  unfold regimesEps
  rw [ite_eq_left (by linarith), min_eq_right]
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- Under A1 and the first rate condition of Corollary `cor:regimes`, `0 < C_R` and
`log{e(p - |S₀|)} ≤ Ξ ≤ (C_R + 3) log{e(p - |S₀|)}` with `Ξ ≥ 2` eventually, and `Ξ → ∞`. -/
lemma regimes_Xi_bounds {CR : ℝ} (hA1 : P.A1)
    (hr1 : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (Real.exp (Real.exp 1) * (n : ℝ))) ≤
        CR * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) :
    0 < CR ∧ Tendsto P.Xi atTop atTop ∧
      ∀ᶠ n in atTop,
        Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ P.Xi n ∧
        P.Xi n ≤ (CR + 3) * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ∧
        2 ≤ P.Xi n := by
  have hev_base : ∀ᶠ n in atTop,
      Real.exp 1 ≤ Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ∧
      1 ≤ Real.log (Real.log (Real.exp (Real.exp 1) * n)) ∧
      Real.log (Real.exp 1 + Real.log n) = Real.log (Real.log (Real.exp (Real.exp 1) * n)) ∧
      Real.log (Real.log (Real.exp (Real.exp 1) * n)) ≤
        CR * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) := by
    filter_upwards [phi_orders_f hA1, hr1, eventually_ge_atTop 1] with n hf h1 hn1
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn'
    have hge := gainLevel_eq (by omega : 0 < n)
    unfold gainLevel at hge
    have h1ge : 1 ≤ Real.log (Real.exp 1 + Real.log n) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 + Real.log n) := Real.log_le_log (Real.exp_pos 1) (by linarith)
    exact ⟨hf.1, by rw [← hge]; exact h1ge, hge, h1⟩
  have hCR : 0 < CR := by
    obtain ⟨n, hL, h1, -, hle⟩ := hev_base.exists
    have hL0 : 0 < Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) :=
      lt_of_lt_of_le (Real.exp_pos 1) hL
    by_contra h
    push Not at h
    nlinarith
  have hL_top : Tendsto (fun n ↦ Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) atTop atTop :=
    Real.tendsto_log_atTop.comp (hA1.2.const_mul_atTop (Real.exp_pos 1))
  have hbounds : ∀ᶠ n in atTop,
      Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ P.Xi n ∧
      P.Xi n ≤ (CR + 3) * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ∧
      2 ≤ P.Xi n := by
    filter_upwards [hev_base] with n ⟨hL, h1, hge, hle⟩
    have hL1 : 1 ≤ Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) :=
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans hL
    have hXi_eq : P.Xi n = Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) +
        Real.log (Real.exp 1 + Real.log n) + 2 := rfl
    rw [hXi_eq, hge]
    refine ⟨by linarith, by nlinarith, by linarith⟩
  exact ⟨hCR, tendsto_atTop_mono' atTop (hbounds.mono fun _ h ↦ h.1) hL_top, hbounds⟩

/-- Under A1, A2 and the rate conditions of Corollary `cor:regimes`, `regimesEps` satisfies `Slack`,
B4, and E2 (`ϑ → 0`). -/
lemma regimes_B4_and_E2 {CR : ℝ} (hA1 : P.A1)
    (hB4_1 : Tendsto (fun n ↦ ((P.s0 n : ℝ) + P.sbar n) * Real.log (Real.exp 1 * n) *
      Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ^ 2 / n) atTop (𝓝 0))
    (hr1 : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (Real.exp (Real.exp 1) * (n : ℝ))) ≤
        CR * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)))
    (hr2 : ∀ᶠ n in atTop, P.ρ n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ^ 2 ≤ CR)
    (hr3 : ∀ᶠ n in atTop,
      Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) * ((P.s0 n : ℝ) + Real.log n) *
        P.ϑ s n ^ 2 ≤ CR) :
    Slack P.regimesEps ∧ P.B4 s P.regimesEps ∧ P.E2 s := by
  have hslack := P.regimesEps_slack
  obtain ⟨hCR, -, -⟩ := P.regimes_Xi_bounds hA1 hr1
  have hB4a : Tendsto (fun n ↦ ((P.s0 n : ℝ) + P.sbar n) * Real.log (Real.exp 1 * n) /
      (n * P.regimesEps n ^ 2)) atTop (𝓝 0) := by
    refine hB4_1.congr' ?_
    filter_upwards [P.regimesEps_eventually hA1] with n hε
    rw [hε]
    field_simp
  have hL_top : Tendsto (fun n ↦ Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) atTop atTop :=
    Real.tendsto_log_atTop.comp (hA1.2.const_mul_atTop (Real.exp_pos 1))
  have hslog_top : Tendsto (fun n : ℕ ↦ (P.s0 n : ℝ) + Real.log n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp; linarith [Nat.cast_nonneg (α := ℝ) (P.s0 n)])
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hdom : Tendsto (fun n : ℕ ↦ CR / ((P.s0 n : ℝ) + Real.log n) +
      CR / Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop hslog_top).add
      (tendsto_const_nhds.div_atTop hL_top)
  have hB4b : Tendsto (fun n ↦ (P.ϑ s n ^ 2 + P.ρ n) / P.regimesEps n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [P.eventually_ρ_nonneg' hA1] with n hρ
      exact div_nonneg (add_nonneg (sq_nonneg _) hρ) (hslack n).1.le
    · filter_upwards [P.regimesEps_eventually hA1, phi_orders_f hA1, hr2, hr3, hA1.1,
        eventually_ge_atTop 1] with n hε hf h2 h3 hA hn1
      have hL0 : 0 < Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) :=
        lt_of_lt_of_le (Real.exp_pos 1) hf.1
      have hsl0 : 0 < (P.s0 n : ℝ) + Real.log n := by
        have : (1 : ℝ) ≤ P.s0 n := by exact_mod_cast hA.1
        have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
        linarith
      rw [hε, one_div, div_inv_eq_mul, add_mul]
      have t1 : P.ϑ s n ^ 2 * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤
          CR / ((P.s0 n : ℝ) + Real.log n) := by
        rw [le_div_iff₀ hsl0]; linarith
      have t2 : P.ρ n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤
          CR / Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) := by
        rw [le_div_iff₀ hL0]
        linarith [show P.ρ n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) *
            Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) =
            P.ρ n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ^ 2 by ring]
      linarith
  exact ⟨hslack, ⟨hB4a, hB4b⟩, (P.window_a s hA1 hslack hB4b).1⟩

/-- The comparison cost of B3 is bounded by a constant under the rate conditions of Corollary
`cor:regimes` (main.tex 5737-5742). -/
lemma regimes_comp_le {B κ ε₀ r CR : ℝ} (hA1 : P.A1) (hA2 : P.A2)
    (hr1 : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (Real.exp (Real.exp 1) * (n : ℝ))) ≤
        CR * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)))
    (hr2 : ∀ᶠ n in atTop, P.ρ n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ^ 2 ≤ CR)
    (hr3 : ∀ᶠ n in atTop,
      Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) * ((P.s0 n : ℝ) + Real.log n) *
        P.ϑ s n ^ 2 ≤ CR)
    (hr4 : ∀ᶠ n in atTop,
      (P.s0 n : ℝ) * ((P.s0 n : ℝ) + Real.log n) *
        Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR * n) :
    ∃ Ccomp : ℝ, ∀ᶠ n in atTop,
      s.addC0 B κ ε₀ r / P.regimesEps n * ((P.s0 n : ℝ) + Real.log n) *
        (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n) ≤ Ccomp := by
  obtain ⟨hCR, -, -⟩ := P.regimes_Xi_bounds hA1 hr1
  obtain ⟨-, -, hord⟩ := orders_a hA1 hA2
  refine ⟨|s.addC0 B κ ε₀ r| * (5 * CR + √(27 * CR)), ?_⟩
  filter_upwards [P.regimesEps_eventually hA1, phi_orders_f hA1, hord, hr2, hr3, hr4, hA1.1,
    eventually_ge_atTop 2] with n hε hf ho h2 h3 h4 hA hn2
  obtain ⟨hs1, hss, hsp, -⟩ := hA
  set L := Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hf.1
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hs1' : (1 : ℝ) ≤ P.s0 n := by exact_mod_cast hs1
  have hps1 : (1 : ℝ) ≤ (P.p n : ℝ) - P.s0 n := by
    have : P.s0 n + 1 ≤ P.p n := by omega
    have : (P.s0 n : ℝ) + 1 ≤ P.p n := by exact_mod_cast this
    linarith
  have hp_le : (P.p n : ℝ) ≤ 2 * P.s0 n * ((P.p n : ℝ) - P.s0 n) := by nlinarith
  have hlognp : Real.log ((n : ℝ) * P.p n) ≤ Real.log n + P.s0 n + L := by
    have hp0 : (0 : ℝ) < P.p n := by linarith
    have h1 : Real.log ((n : ℝ) * P.p n) ≤
        Real.log ((n : ℝ) * (2 * P.s0 n * ((P.p n : ℝ) - P.s0 n))) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hp_le hn0.le)
    have h2' : Real.log ((n : ℝ) * (2 * P.s0 n * ((P.p n : ℝ) - P.s0 n))) =
        Real.log n + Real.log (2 * P.s0 n) + Real.log ((P.p n : ℝ) - P.s0 n) := by
      rw [Real.log_mul hn0.ne' (by positivity), Real.log_mul (by positivity) (by linarith)]
      ring
    have h3' : Real.log (2 * P.s0 n) ≤ P.s0 n := appF_log_two_mul_le hs1'
    have h4' : Real.log ((P.p n : ℝ) - P.s0 n) ≤ L := by
      change Real.log ((P.p n : ℝ) - P.s0 n) ≤ Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
      rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]; linarith
    linarith
  have h_core : L * ((P.s0 n : ℝ) + Real.log n) *
      (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n) ≤ 5 * CR + √(27 * CR) := by
    have hstep1 : L * ((P.s0 n : ℝ) + Real.log n) *
        (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n) ≤
        L * ((P.s0 n : ℝ) + Real.log n) * P.ϑ s n ^ 2 +
        2 * ((P.s0 n : ℝ) * ((P.s0 n : ℝ) + Real.log n) * L / n) +
        ((P.s0 n : ℝ) + Real.log n) / n * L ^ 2 +
        (P.s0 n : ℝ) * ((P.s0 n : ℝ) + Real.log n) * L / n +
        L * Real.log n ^ 2 / n := by
      have hdiv : ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n ≤
          (2 * P.s0 n + Real.log n + L) / n :=
        div_le_div_of_nonneg_right (by linarith) hn0.le
      have hm := mul_le_mul_of_nonneg_left (add_le_add_left hdiv (P.ϑ s n ^ 2))
        (by positivity : (0 : ℝ) ≤ L * ((P.s0 n : ℝ) + Real.log n))
      have hsq_le : L * Real.log n * P.s0 n / n ≤
          (P.s0 n : ℝ) * ((P.s0 n : ℝ) + Real.log n) * L / n := by
        refine div_le_div_of_nonneg_right ?_ hn0.le
        nlinarith [sq_nonneg (P.s0 n : ℝ)]
      have heq : L * ((P.s0 n : ℝ) + Real.log n) *
          (P.ϑ s n ^ 2 + (2 * P.s0 n + Real.log n + L) / n) =
          L * ((P.s0 n : ℝ) + Real.log n) * P.ϑ s n ^ 2 +
          2 * ((P.s0 n : ℝ) * ((P.s0 n : ℝ) + Real.log n) * L / n) +
          ((P.s0 n : ℝ) + Real.log n) / n * L ^ 2 +
          L * Real.log n * P.s0 n / n + L * Real.log n ^ 2 / n := by ring
      linarith
    have h4' : (P.s0 n : ℝ) * ((P.s0 n : ℝ) + Real.log n) * L / n ≤ CR := by
      rw [div_le_iff₀ hn0]; exact h4
    have hρ' : ((P.s0 n : ℝ) + Real.log n) / n * L ^ 2 ≤ CR := by
      have hle : ((P.s0 n : ℝ) + Real.log n) / n ≤ P.ρ n := by
        rw [div_le_iff₀ hn0, mul_comm]; exact ho.1
      calc ((P.s0 n : ℝ) + Real.log n) / n * L ^ 2 ≤ P.ρ n * L ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ ≤ CR := h2
    have hlast : L * Real.log n ^ 2 / n ≤ √(27 * CR) := by
      have hlog_div : Real.log n / n ≤ P.ρ n := by
        rw [div_le_iff₀ hn0, mul_comm]; linarith [ho.1]
      have hsq : (L * Real.log n ^ 2 / n) ^ 2 ≤ 27 * CR := by
        have he : (L * Real.log n ^ 2 / n) ^ 2 =
            (Real.log n / n * L ^ 2) * (Real.log n ^ 3 / n) := by field_simp
        rw [he]
        have ha : Real.log n / n * L ^ 2 ≤ CR :=
          (mul_le_mul_of_nonneg_right hlog_div (sq_nonneg _)).trans h2
        have hb : Real.log n ^ 3 / n ≤ 27 := by
          rw [div_le_iff₀ hn0]; exact appF_log_cube_le (by omega)
        have ha0 : 0 ≤ Real.log n / n * L ^ 2 := by positivity
        have hb0 : 0 ≤ Real.log n ^ 3 / n := by positivity
        nlinarith
      exact Real.le_sqrt_of_sq_le hsq
    linarith
  have hcore0 : 0 ≤ L * ((P.s0 n : ℝ) + Real.log n) *
      (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n) := by
    have hnp1 : (1 : ℝ) ≤ (n : ℝ) * P.p n := by nlinarith
    have hlnp0 : 0 ≤ Real.log ((n : ℝ) * P.p n) := Real.log_nonneg hnp1
    positivity
  have hrewrite : s.addC0 B κ ε₀ r / P.regimesEps n * ((P.s0 n : ℝ) + Real.log n) *
      (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n) =
      s.addC0 B κ ε₀ r * (L * ((P.s0 n : ℝ) + Real.log n) *
        (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n)) := by
    rw [hε, one_div, div_inv_eq_mul]; ring
  rw [hrewrite]
  calc s.addC0 B κ ε₀ r * (L * ((P.s0 n : ℝ) + Real.log n) *
        (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n))
      ≤ |s.addC0 B κ ε₀ r| * (L * ((P.s0 n : ℝ) + Real.log n) *
          (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hcore0
    _ ≤ |s.addC0 B κ ε₀ r| * (5 * CR + √(27 * CR)) :=
        mul_le_mul_of_nonneg_left h_core (abs_nonneg _)

/-! ### Evaluation of `φ` at the single order `u` -/

/-- Evaluation of the infimum defining `φ` at `u = (1 - Ξ⁻¹)ℓ_g / (2 max{1, ℓ_g θ})` using the
Gaussian profile of the score biases (main.tex 5770-5776). -/
lemma regimes_eval_phi {κ B ε₀ r r₃ CF δ CR σ2 θ : ℝ} {εadd : ℕ → ℝ} {n : ℕ}
    (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) (hadd : 0 < εadd n)
    (hfin : P.phiFinite s κ B ε₀ r CF n) (hXi2 : 2 ≤ P.Xi n) (hσ0 : 0 ≤ σ2)
    (hθeq : θ = P.phiG s κ B ε₀ r CF n +
      s.α ^ 2 * σ2 / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n))
    (hprof : ∀ s' : ℝ, 0 ≤ s' → 2 * s' * σ2 < 1 →
      1 / ((P.p n : ℝ) - P.s0 n) *
        ∑ j ∈ (P.θ n).suppᶜ, Real.exp (s' * s.scoreBias (P.θ n) j ^ 2) ≤
      Real.exp CR * (1 - 2 * s' * σ2) ^ (-(1 / 2 : ℝ))) :
    let ℓ := P.ellG s κ B ε₀ CF εadd n
    let Ξ := P.Xi n
    let u := (1 - Ξ⁻¹) * ℓ / (2 * max 1 (ℓ * θ))
    0 < 1 - 2 * u * θ ∧ Ξ⁻¹ ≤ 1 - 2 * u * θ ∧
    0 ≤ P.psiG s κ B ε₀ r CF n u ∧
    P.psiG s κ B ε₀ r CF n u ≤ CR - 1 / 2 * Real.log (1 - 2 * u * θ) ∧
    (P.gainExp s κ B ε₀ r CF εadd n - 1) * Ξ ≤
      P.psiG s κ B ε₀ r CF n u +
        (max 1 (ℓ * θ) / (1 - Ξ⁻¹) - 1) * (Ξ + P.psiG s κ B ε₀ r CF n u) := by
  intro ℓ Ξ u
  obtain ⟨hφG, hψ0, -, hge, -⟩ := h.phi_basic hadd hfin
  have hΞ0 : 0 < Ξ := by linarith
  have h1Xi : 0 < 1 - Ξ⁻¹ := by
    have : Ξ⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hΞ0 (by norm_num)]; linarith
    linarith
  have hlamG : 0 < P.lamG s κ B ε₀ r CF n := lt_of_lt_of_le h.lam_pos hfin.2
  have hv0 : 0 < P.vZero s κ B ε₀ r n := lt_of_lt_of_le one_pos h.vZero_bounds.1
  have hℓ : 1 ≤ ℓ := by
    simp only [ℓ, ellG]
    have hem0 := h.epsMinus_nonneg
    have hem1 := hfin.1
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hℓ0 : 0 < ℓ := by linarith
  have hφθ : P.phiG s κ B ε₀ r CF n ≤ θ := by
    rw [hθeq]
    have : 0 ≤ s.α ^ 2 * σ2 / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n) := by positivity
    linarith
  have hθ0 : 0 < θ := lt_of_lt_of_le hφG hφθ
  have hm1 : 1 ≤ max 1 (ℓ * θ) := le_max_left _ _
  have hm0 : 0 < max 1 (ℓ * θ) := by linarith
  have hu0 : 0 < u := by simp only [u]; positivity
  have h2uθ : 2 * u * θ ≤ 1 - Ξ⁻¹ := by
    have heq : 2 * u * θ = (1 - Ξ⁻¹) * ((ℓ * θ) / max 1 (ℓ * θ)) := by
      simp only [u]; field_simp [hm0.ne']
    rw [heq]
    have hrat : (ℓ * θ) / max 1 (ℓ * θ) ≤ 1 := (div_le_one hm0).2 (le_max_right _ _)
    nlinarith
  have h1uθ_ge : Ξ⁻¹ ≤ 1 - 2 * u * θ := by linarith
  have h1uθ_pos : 0 < 1 - 2 * u * θ := lt_of_lt_of_le (inv_pos.mpr hΞ0) h1uθ_ge
  have h1uφ_ge : 1 - 2 * u * θ ≤ 1 - 2 * u * P.phiG s κ B ε₀ r CF n := by nlinarith
  have h1uφ_pos : 0 < 1 - 2 * u * P.phiG s κ B ε₀ r CF n := lt_of_lt_of_le h1uθ_pos h1uφ_ge
  have hu_lt : u < 1 / (2 * P.phiG s κ B ε₀ r CF n) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hu_le : u ≤ ℓ / 2 := by
    simp only [u]
    have h1 : (1 - Ξ⁻¹) * ℓ ≤ 1 * ℓ := by
      refine mul_le_mul_of_nonneg_right ?_ hℓ0.le
      linarith [inv_pos.mpr hΞ0]
    have h2 : (1 - Ξ⁻¹) * ℓ / (2 * max 1 (ℓ * θ)) ≤ (1 - Ξ⁻¹) * ℓ / (2 * 1) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    linarith
  have hψ_nonneg : 0 ≤ P.psiG s κ B ε₀ r CF n u := hψ0 u hu0 hu_lt
  -- profile bound at `s'`
  set s' := u * s.α ^ 2 /
    (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n * (1 - 2 * u * P.phiG s κ B ε₀ r CF n))
  have hs'0 : 0 ≤ s' := by simp only [s']; positivity
  have h1s' : 1 - 2 * s' * σ2 = (1 - 2 * u * θ) / (1 - 2 * u * P.phiG s κ B ε₀ r CF n) := by
    have h1 : 2 * s' * σ2 =
        2 * u * (s.α ^ 2 * σ2 / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n)) /
          (1 - 2 * u * P.phiG s κ B ε₀ r CF n) := by
      simp only [s']; field_simp [hv0.ne', hlamG.ne', h1uφ_pos.ne']
    rw [h1, hθeq]
    field_simp [h1uφ_pos.ne']
    ring
  have h1s'_pos : 0 < 1 - 2 * s' * σ2 := by rw [h1s']; exact div_pos h1uθ_pos h1uφ_pos
  have hprof_s' := hprof s' hs'0 (by linarith)
  have hsum_pos : 0 < 1 / ((P.p n : ℝ) - P.s0 n) *
      ∑ j ∈ (P.θ n).suppᶜ, Real.exp (s' * s.scoreBias (P.θ n) j ^ 2) := by
    have hm : (0 : ℝ) < (P.p n : ℝ) - P.s0 n := by
      have : (P.s0 n : ℝ) < P.p n := by exact_mod_cast lt_of_le_of_lt h.hsbar h.hp
      linarith
    have hne : ((P.θ n).suppᶜ).Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < ((P.θ n).suppᶜ.card : ℕ) := by rw [P.card_compl_supp n]; exact hm
      exact_mod_cast this
    exact mul_pos (by positivity) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne)
  have hpsi_le : P.psiG s κ B ε₀ r CF n u ≤ CR - 1 / 2 * Real.log (1 - 2 * u * θ) := by
    have hlog := Real.log_le_log hsum_pos hprof_s'
    rw [Real.log_mul (Real.exp_pos CR).ne' (Real.rpow_pos_of_pos h1s'_pos _).ne',
      Real.log_exp, Real.log_rpow h1s'_pos, h1s',
      Real.log_div h1uθ_pos.ne' h1uφ_pos.ne'] at hlog
    have harg : ∀ j, u * s.α ^ 2 * s.scoreBias (P.θ n) j ^ 2 /
        (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n * (1 - 2 * u * P.phiG s κ B ε₀ r CF n)) =
        s' * s.scoreBias (P.θ n) j ^ 2 := fun j ↦ by simp only [s']; ring
    unfold psiG
    simp_rw [harg]
    linarith only [hlog]
  -- infimum evaluation
  have hφ_le : P.gainExp s κ B ε₀ r CF εadd n ≤
      ℓ / (2 * u) * (1 + P.psiG s κ B ε₀ r CF n u / Ξ) :=
    csInf_le ⟨1, hge⟩ ⟨u, hu0, hu_lt, hu_le, rfl⟩
  have hratio : ℓ / (2 * u) = max 1 (ℓ * θ) / (1 - Ξ⁻¹) := by
    simp only [u]; field_simp [hℓ0.ne', h1Xi.ne', hm0.ne']
  have hfinal : (P.gainExp s κ B ε₀ r CF εadd n - 1) * Ξ ≤
      P.psiG s κ B ε₀ r CF n u +
        (max 1 (ℓ * θ) / (1 - Ξ⁻¹) - 1) * (Ξ + P.psiG s κ B ε₀ r CF n u) := by
    have hm := mul_le_mul_of_nonneg_right hφ_le hΞ0.le
    have hident : ℓ / (2 * u) * (1 + P.psiG s κ B ε₀ r CF n u / Ξ) * Ξ - Ξ =
        P.psiG s κ B ε₀ r CF n u +
          (max 1 (ℓ * θ) / (1 - Ξ⁻¹) - 1) * (Ξ + P.psiG s κ B ε₀ r CF n u) := by
      rw [hratio]; field_simp [hΞ0.ne']; ring
    linarith only [hm, hident]
  exact ⟨h1uθ_pos, h1uθ_ge, hψ_nonneg, hpsi_le, hfinal⟩

/-! ### Bounds on `θ` and `φ`, yielding B3 in both regimes -/

set_option maxHeartbeats 800000 in
/-- Under the standing hypotheses of Corollary `cor:regimes`, the tolerances and `ℓ_g - 1` are
`O(1/Ξ)`, and `λ^G(θ - 1) ≤ α²(σ_L² - g⁻ q⋆)/v₀ + C/Ξ`. -/
lemma regimes_tol_and_theta {B κ ε₀ r r₃ CF CR : ℝ} {δD σLsq : ℕ → ℝ}
    (hA1 : P.A1) (hA2 : P.A2) (hC1 : P.C1 B) (hcal : P.Calibration s B κ ε₀ r r₃ δD)
    (hE1 : P.E1 s CF) (hE2 : P.E2 s)
    (hr1 : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (Real.exp (Real.exp 1) * (n : ℝ))) ≤
        CR * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)))
    (hr2 : ∀ᶠ n in atTop, P.ρ n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ^ 2 ≤ CR)
    (hr3 : ∀ᶠ n in atTop,
      Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) * ((P.s0 n : ℝ) + Real.log n) *
        P.ϑ s n ^ 2 ≤ CR)
    (hg : ∀ᶠ n in atTop,
      (P.gPlus s n - P.gMinus s n) * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR)
    (hq : ∀ᶠ n in atTop,
      max (s.qStar (P.θ n) - (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n))) 0 *
        Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR * s.v (s.betaStar (P.θ n))) :
    ∃ Cell Cth : ℝ, 0 ≤ Cell ∧ 0 ≤ Cth ∧
      ∀ᶠ n in atTop,
        P.PhiHyp s κ B ε₀ r r₃ CF (δD n) n ∧
        P.phiFinite s κ B ε₀ r CF n ∧
        1 / 2 * (ε₀ * (s.α * s.τx ^ 2)) ≤ P.lamG s κ B ε₀ r CF n ∧
        P.lamG s κ B ε₀ r CF n ≤ s.α ^ 2 * (s.τx ^ 2 + κ) + (1 + s.α) * s.ω ∧
        1 ≤ P.ellG s κ B ε₀ CF P.regimesEps n ∧
        P.ellG s κ B ε₀ CF P.regimesEps n ≤ 1 + Cell / P.Xi n ∧
        P.lamG s κ B ε₀ r CF n *
          (P.phiG s κ B ε₀ r CF n +
            s.α ^ 2 * σLsq n / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n) - 1) ≤
          s.α ^ 2 / P.vZero s κ B ε₀ r n * (σLsq n - P.gMinus s n * s.qStar (P.θ n)) +
          Cth / P.Xi n := by
  obtain ⟨hCR, -, hXi⟩ := P.regimes_Xi_bounds hA1 hr1
  have hcal' := hcal
  obtain ⟨hε₀, -, hr, -, hD1, -⟩ := hcal
  have hB0 : 0 ≤ B := by obtain ⟨n, hn⟩ := hC1.exists; exact (Real.sqrt_nonneg _).trans hn
  have hκ := hD1.1
  have hα := s.α_pos
  have hω := s.ω_pos
  have hτ := s.τx_pos
  set CX := CR + 3
  have hCX : 0 < CX := by positivity
  set sCR := √CR
  have hsCR : 0 ≤ sCR := Real.sqrt_nonneg _
  set lam0 := 1 / 2 * (ε₀ * (s.α * s.τx ^ 2))
  have hlam0 : 0 < lam0 := by positivity
  set ordC := s.ordC κ B ε₀
  set resC := s.epsResC κ B ε₀ r
  set emC := s.epsMinusC κ B ε₀ CF
  set eϑC := s.epsThetaC κ B ε₀ r CF
  have hphiE := eventually_phiHyp hA1 hA2 hC1 hcal' hE1
  obtain ⟨n0, hn0⟩ := hphiE.exists
  have hordC : 0 ≤ ordC := hn0.ordC_nonneg
  have hresC : 0 ≤ resC := hn0.epsResC_nonneg
  have hemC : 0 ≤ emC := hn0.epsMinusC_nonneg
  have heϑC : 0 ≤ eϑC := hn0.epsThetaC_nonneg
  have hBr : 0 ≤ B + r := hn0.Br_nonneg
  set Cell := 3 * CX + 2 * emC * sCR * CX + 6 * emC * sCR * CX ^ 2 / 2
  set Cth := ((1 + s.α) * s.ω + s.α ^ 2 * (s.τx ^ 2 + κ)) *
      (CR * (1 + s.ω * (B + r) ^ 2) * CX) +
    s.α ^ 2 * (s.τx ^ 2 + κ) * (2 * s.ω * (B + r) * ordC * sCR * CX) +
    (1 + s.α) * s.ω * (resC * sCR * CX) +
    s.ω * (ordC * sCR * CX) +
    eϑC * (CR + sCR) * CX +
    s.α ^ 2 * (1 + s.α * s.ω * (B + r) ^ 2) * ((1 + s.α) * s.ω) / lam0 * (CR * CX)
  refine ⟨Cell, Cth, by unfold Cell; positivity, by unfold Cth; positivity, ?_⟩
  filter_upwards [hphiE, eventually_phiFinite hA1 hA2 hC1 hcal' hE1 hE2,
    (phi_orders_c hA1 hA2 hC1 hcal' hE1).2 hE2, P.regimesEps_eventually hA1,
    hXi, hr2, hr3, hg, hq, hA1.1, eventually_ge_atTop 1]
    with n hP hfin hlamc hε hXin h2 h3 hgn hqn hA hn1
  obtain ⟨hL_le_Xi, hXi_le, hXi2⟩ := hXin
  set L := Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
  have hL0 : 0 < L := by linarith [hP.hL]
  have hXi0 : 0 < P.Xi n := by linarith
  have hLinv : 1 / L ≤ CX / P.Xi n := by
    rw [div_le_div_iff₀ hL0 hXi0]; linarith
  -- tolerance bounds in terms of `1 / Ξ`
  have hsρ_le : √(P.ρ n) ≤ sCR * CX / P.Xi n := by
    have h1 : √(P.ρ n) * L ≤ sCR := by
      have : (√(P.ρ n) * L) ^ 2 = P.ρ n * L ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hP.rho_nonneg]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have h2' : √(P.ρ n) ≤ sCR / L := (le_div_iff₀ hL0).2 h1
    calc √(P.ρ n) ≤ sCR * (1 / L) := by rw [mul_one_div]; exact h2'
      _ ≤ sCR * (CX / P.Xi n) := mul_le_mul_of_nonneg_left hLinv hsCR
      _ = sCR * CX / P.Xi n := by ring
  have hϑ2_le : P.ϑ s n ^ 2 ≤ CR * CX / P.Xi n := by
    have hsl : (1 : ℝ) ≤ (P.s0 n : ℝ) + Real.log n := by
      have : (1 : ℝ) ≤ P.s0 n := by exact_mod_cast hA.1
      have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
      linarith
    have h1 : L * P.ϑ s n ^ 2 ≤ CR := by
      have : L * 1 * P.ϑ s n ^ 2 ≤ L * ((P.s0 n : ℝ) + Real.log n) * P.ϑ s n ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsl hL0.le) (sq_nonneg _)
      linarith
    have h2' : P.ϑ s n ^ 2 ≤ CR / L := (le_div_iff₀ hL0).2 (by linarith)
    calc P.ϑ s n ^ 2 ≤ CR * (1 / L) := by rw [mul_one_div]; exact h2'
      _ ≤ CR * (CX / P.Xi n) := mul_le_mul_of_nonneg_left hLinv hCR.le
      _ = CR * CX / P.Xi n := by ring
  have hεb_le : P.epsB s κ B ε₀ n ≤ ordC * sCR * CX / P.Xi n := by
    calc P.epsB s κ B ε₀ n ≤ ordC * √(P.ρ n) := hP.epsB_le
      _ ≤ ordC * (sCR * CX / P.Xi n) := mul_le_mul_of_nonneg_left hsρ_le hordC
      _ = ordC * sCR * CX / P.Xi n := by ring
  have hεres_le : P.epsRes s κ B ε₀ r n ≤ resC * sCR * CX / P.Xi n := by
    calc P.epsRes s κ B ε₀ r n ≤ resC * √(P.ρ n) := hP.epsRes_le
      _ ≤ resC * (sCR * CX / P.Xi n) := mul_le_mul_of_nonneg_left hsρ_le hresC
      _ = resC * sCR * CX / P.Xi n := by ring
  have hεmom_le : P.epsMom s κ B n ≤ ordC * sCR * CX / P.Xi n := by
    calc P.epsMom s κ B n ≤ ordC * √(P.ρ n) := hP.hmom
      _ ≤ ordC * (sCR * CX / P.Xi n) := mul_le_mul_of_nonneg_left hsρ_le hordC
      _ = ordC * sCR * CX / P.Xi n := by ring
  have hεm_le : P.epsMinus s κ B ε₀ CF n ≤ emC * sCR * CX / P.Xi n := by
    calc P.epsMinus s κ B ε₀ CF n ≤ emC * √(P.ρ n) := hP.epsMinus_le
      _ ≤ emC * (sCR * CX / P.Xi n) := mul_le_mul_of_nonneg_left hsρ_le hemC
      _ = emC * sCR * CX / P.Xi n := by ring
  have hεϑ_le : P.epsTheta s κ B ε₀ r CF n ≤ eϑC * (CR + sCR) * CX / P.Xi n := by
    have hρs := hP.rho_le_sqrt
    calc P.epsTheta s κ B ε₀ r CF n ≤ eϑC * (P.ϑ s n ^ 2 + P.ρ n) := hP.epsTheta_bounds.2
      _ ≤ eϑC * (CR * CX / P.Xi n + sCR * CX / P.Xi n) :=
          mul_le_mul_of_nonneg_left (by linarith) heϑC
      _ = eϑC * (CR + sCR) * CX / P.Xi n := by ring
  have hg_diff : P.gPlus s n - P.gMinus s n ≤ CR * CX / P.Xi n := by
    have h1 : P.gPlus s n - P.gMinus s n ≤ CR / L := (le_div_iff₀ hL0).2 hgn
    calc P.gPlus s n - P.gMinus s n ≤ CR * (1 / L) := by rw [mul_one_div]; exact h1
      _ ≤ CR * (CX / P.Xi n) := mul_le_mul_of_nonneg_left hLinv hCR.le
      _ = CR * CX / P.Xi n := by ring
  have hq_diff : max (s.qStar (P.θ n) - (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n))) 0 ≤
      CR * (1 + s.ω * (B + r) ^ 2) * CX / P.Xi n := by
    have hvle := hP.vZero_bounds.2.2
    have h1 : max (s.qStar (P.θ n) - (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n))) 0 ≤
        CR * s.v (s.betaStar (P.θ n)) / L := (le_div_iff₀ hL0).2 hqn
    calc max (s.qStar (P.θ n) - (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n))) 0
        ≤ CR * (1 + s.ω * (B + r) ^ 2) * (1 / L) := by
          rw [mul_one_div]
          exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvle hCR.le) hL0.le)
      _ ≤ CR * (1 + s.ω * (B + r) ^ 2) * (CX / P.Xi n) :=
          mul_le_mul_of_nonneg_left hLinv (by positivity)
      _ = CR * (1 + s.ω * (B + r) ^ 2) * CX / P.Xi n := by ring
  -- bound on `ℓ_g`
  have hℓ_ge : 1 ≤ P.ellG s κ B ε₀ CF P.regimesEps n := by
    unfold ellG
    have h1 := (P.regimesEps_slack n).1
    have h2 := hP.epsMinus_nonneg
    have h3 := hfin.1
    rw [le_div_iff₀ (by linarith only [h3])]
    nlinarith only [h1, h2, h3]
  have hℓ_le : P.ellG s κ B ε₀ CF P.regimesEps n ≤ 1 + Cell / P.Xi n := by
    unfold ellG
    have h1 := one_div_one_sub_le hP.epsMinus_nonneg hfin.1
    have h2' : (1 + P.regimesEps n) ^ 2 ≤ 1 + 3 * P.regimesEps n := by
      have ha := (P.regimesEps_slack n).1
      have hb := (P.regimesEps_slack n).2
      nlinarith only [ha, hb]
    have h3' : P.regimesEps n ≤ CX / P.Xi n := by rw [hε]; exact hLinv
    have h4' : (1 + P.regimesEps n) ^ 2 / (1 - P.epsMinus s κ B ε₀ CF n) ≤
        (1 + 3 * (CX / P.Xi n)) * (1 + 2 * (emC * sCR * CX / P.Xi n)) := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul (by linarith only [h2', h3']) (h1.trans (by linarith only [hεm_le]))
        (div_nonneg zero_le_one (by linarith only [hfin.1])) (by positivity)
    have hXi_inv : 1 / P.Xi n ^ 2 ≤ 1 / (2 * P.Xi n) := by
      rw [div_le_div_iff₀ (pow_pos hXi0 2) (by linarith only [hXi0])]
      nlinarith only [hXi2, hXi0]
    have hprod : 3 * (CX / P.Xi n) * (2 * (emC * sCR * CX / P.Xi n)) ≤
        6 * emC * sCR * CX ^ 2 / 2 / P.Xi n := by
      have he : 3 * (CX / P.Xi n) * (2 * (emC * sCR * CX / P.Xi n)) =
          6 * emC * sCR * CX ^ 2 * (1 / P.Xi n ^ 2) := by ring
      have he2 : 6 * emC * sCR * CX ^ 2 / 2 / P.Xi n =
          6 * emC * sCR * CX ^ 2 * (1 / (2 * P.Xi n)) := by ring
      rw [he, he2]
      exact mul_le_mul_of_nonneg_left hXi_inv (by positivity)
    refine h4'.trans ?_
    have hmul : (1 + 3 * (CX / P.Xi n)) * (1 + 2 * (emC * sCR * CX / P.Xi n)) =
        1 + 3 * (CX / P.Xi n) + 2 * (emC * sCR * CX / P.Xi n) +
          3 * (CX / P.Xi n) * (2 * (emC * sCR * CX / P.Xi n)) := by ring
    have hexp : 1 + Cell / P.Xi n = 1 + 3 * (CX / P.Xi n) + 2 * (emC * sCR * CX / P.Xi n) +
        6 * emC * sCR * CX ^ 2 / 2 / P.Xi n := by simp only [Cell]; ring
    linarith only [hmul, hprod, hexp]
  -- apply `appF_regimes_theta_alg`
  have halg := appF_regimes_theta_alg (α := s.α) (ω := s.ω) (gM := P.gMinus s n)
    (gP := P.gPlus s n) (b2 := sqNorm (s.betaStar (P.θ n))) (q := s.qStar (P.θ n))
    (v := s.v (s.betaStar (P.θ n))) (v0 := P.vZero s κ B ε₀ r n)
    (εr := P.epsRes s κ B ε₀ r n) (εm := P.epsMom s κ B n)
    (εϑ := P.epsTheta s κ B ε₀ r CF n) (σ2 := σLsq n)
    hα hω ((P.θ n).gMinus_nonneg s (P.sbar n)) ((P.θ n).gMinus_le_gPlus s (P.sbar n))
    (sqNorm_nonneg _) (P.qStar_nonneg s n) (s.one_le_v _) rfl
    hP.vZero_bounds.1 hP.vZero_bounds.2.1 hP.epsRes_nonneg hP.hmom0 hP.epsTheta_nonneg
    (lt_of_lt_of_le hlam0 hlamc.1)
  obtain ⟨hlamEq, hlamUp, hθalg⟩ := halg
  have hgM_le : P.gMinus s n ≤ s.τx ^ 2 + κ :=
    ((P.θ n).gMinus_le_gPlus s (P.sbar n)).trans hP.gbounds.2
  have hlamUp' : P.lamG s κ B ε₀ r CF n ≤ s.α ^ 2 * (s.τx ^ 2 + κ) + (1 + s.α) * s.ω := by
    have h1 : P.lamG s κ B ε₀ r CF n ≤ s.α ^ 2 * P.gMinus s n + (1 + s.α) * s.ω :=
      le_of_eq_of_le hlamEq.symm hlamUp
    have hα2 : 0 ≤ s.α ^ 2 := sq_nonneg s.α
    nlinarith only [h1, hgM_le, hα2]
  refine ⟨hP, hfin, hlamc.1, hlamUp', hℓ_ge, hℓ_le, ?_⟩
  -- assemble the bound on `lamG * (θ - 1)`
  have hvv0 : s.v (s.betaStar (P.θ n)) - P.vZero s κ B ε₀ r n ≤
      2 * s.ω * (B + r) * P.epsB s κ B ε₀ n := by
    have h1 : s.v (s.betaStar (P.θ n)) - 2 * s.ω * (B + r) * P.epsB s κ B ε₀ n ≤
        P.vZero s κ B ε₀ r n := le_max_right _ _
    linarith only [h1]
  have hmatch : P.lamG s κ B ε₀ r CF n *
      (P.phiG s κ B ε₀ r CF n +
        s.α ^ 2 * σLsq n / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n) - 1) ≤
      s.α ^ 2 / P.vZero s κ B ε₀ r n * (σLsq n - P.gMinus s n * s.qStar (P.θ n)) +
      ((1 + s.α) * s.ω + s.α ^ 2 * P.gMinus s n) *
        max (s.qStar (P.θ n) - (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n))) 0 +
      s.α ^ 2 * P.gMinus s n * (s.v (s.betaStar (P.θ n)) - P.vZero s κ B ε₀ r n) +
      (1 + s.α) * s.ω * P.epsRes s κ B ε₀ r n + s.ω * P.epsMom s κ B n +
      P.epsTheta s κ B ε₀ r CF n +
      s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))) * ((1 + s.α) * s.ω) /
        P.lamG s κ B ε₀ r CF n * (P.gPlus s n - P.gMinus s n) := by
    -- match `gainRatio` and `gainDen` with the let-bindings of `halg`
    have hdenP_eq : P.gainDen s κ B ε₀ r CF n (P.gPlus s n) =
        s.α ^ 2 * P.gPlus s n + ((1 + s.α) * s.ω -
          s.ω * ((1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) /
            s.v (s.betaStar (P.θ n)) + P.epsRes s κ B ε₀ r n) -
          s.ω * P.epsMom s κ B n - P.epsTheta s κ B ε₀ r CF n) := by
      unfold gainDen
      have hv : s.v (s.betaStar (P.θ n)) = 1 + s.ω * sqNorm (s.betaStar (P.θ n)) := rfl
      have hvne : (s.v (s.betaStar (P.θ n))) ≠ 0 := (s.v_pos _).ne'
      field_simp [hvne]; rw [hv]; ring
    have hlamG_eq : P.lamG s κ B ε₀ r CF n =
        s.α ^ 2 * P.gMinus s n + ((1 + s.α) * s.ω -
          s.ω * ((1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) /
            s.v (s.betaStar (P.θ n)) + P.epsRes s κ B ε₀ r n) -
          s.ω * P.epsMom s κ B n - P.epsTheta s κ B ε₀ r CF n) := hlamEq.symm
    change _ ≤ _
    simpa only [phiG, gainRatio, gainDen_gMinus, hdenP_eq, hlamG_eq] using hθalg
  refine hmatch.trans ?_
  have hgM0 : 0 ≤ P.gMinus s n := (P.θ n).gMinus_nonneg s (P.sbar n)
  have hα2 : 0 ≤ s.α ^ 2 := sq_nonneg s.α
  have h1 : ((1 + s.α) * s.ω + s.α ^ 2 * P.gMinus s n) *
      max (s.qStar (P.θ n) - (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n))) 0 ≤
      ((1 + s.α) * s.ω + s.α ^ 2 * (s.τx ^ 2 + κ)) *
        (CR * (1 + s.ω * (B + r) ^ 2) * CX / P.Xi n) :=
    mul_le_mul (by nlinarith only [hgM_le, hα2]) hq_diff (le_max_right _ _) (by positivity)
  have h2' : s.α ^ 2 * P.gMinus s n * (s.v (s.betaStar (P.θ n)) - P.vZero s κ B ε₀ r n) ≤
      s.α ^ 2 * (s.τx ^ 2 + κ) * (2 * s.ω * (B + r) * (ordC * sCR * CX / P.Xi n)) :=
    mul_le_mul (by nlinarith only [hgM_le, hα2])
      (hvv0.trans (mul_le_mul_of_nonneg_left hεb_le (by positivity)))
      (by linarith only [hP.vZero_bounds.2.1]) (by positivity)
  have h3' : (1 + s.α) * s.ω * P.epsRes s κ B ε₀ r n ≤
      (1 + s.α) * s.ω * (resC * sCR * CX / P.Xi n) :=
    mul_le_mul_of_nonneg_left hεres_le (by positivity)
  have h4' : s.ω * P.epsMom s κ B n ≤ s.ω * (ordC * sCR * CX / P.Xi n) :=
    mul_le_mul_of_nonneg_left hεmom_le hω.le
  have h5' : s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))) * ((1 + s.α) * s.ω) /
        P.lamG s κ B ε₀ r CF n * (P.gPlus s n - P.gMinus s n) ≤
      s.α ^ 2 * (1 + s.α * s.ω * (B + r) ^ 2) * ((1 + s.α) * s.ω) / lam0 *
        (CR * CX / P.Xi n) := by
    have hnum : s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))) * ((1 + s.α) * s.ω) ≤
        s.α ^ 2 * (1 + s.α * s.ω * (B + r) ^ 2) * ((1 + s.α) * s.ω) := by
      have hsqb := hP.sqNorm_betaStar_le
      have hαω : 0 ≤ s.α * s.ω := mul_nonneg hα.le hω.le
      have h1 : 1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) ≤ 1 + s.α * s.ω * (B + r) ^ 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqb hαω)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hα2) (by positivity)
    have hfrac : s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))) * ((1 + s.α) * s.ω) /
          P.lamG s κ B ε₀ r CF n ≤
        s.α ^ 2 * (1 + s.α * s.ω * (B + r) ^ 2) * ((1 + s.α) * s.ω) / lam0 :=
      div_le_div₀ (by positivity) hnum hlam0 hlamc.1
    exact mul_le_mul hfrac hg_diff (sub_nonneg.2 ((P.θ n).gMinus_le_gPlus s (P.sbar n)))
      (by positivity)
  have hCth_eq : Cth / P.Xi n =
      ((1 + s.α) * s.ω + s.α ^ 2 * (s.τx ^ 2 + κ)) *
        (CR * (1 + s.ω * (B + r) ^ 2) * CX / P.Xi n) +
      s.α ^ 2 * (s.τx ^ 2 + κ) * (2 * s.ω * (B + r) * (ordC * sCR * CX / P.Xi n)) +
      (1 + s.α) * s.ω * (resC * sCR * CX / P.Xi n) +
      s.ω * (ordC * sCR * CX / P.Xi n) +
      eϑC * (CR + sCR) * CX / P.Xi n +
      s.α ^ 2 * (1 + s.α * s.ω * (B + r) ^ 2) * ((1 + s.α) * s.ω) / lam0 *
        (CR * CX / P.Xi n) := by
    simp only [Cth]; ring
  linarith only [h1, h2', h3', h4', hεϑ_le, h5', hCth_eq]

set_option maxHeartbeats 800000 in
/-- B3 holds in the critical regime of Corollary `cor:regimes`(a) (main.tex 5763-5785). -/
lemma regimes_B3_crit {B κ ε₀ r r₃ CF CR : ℝ} {δD σLsq : ℕ → ℝ}
    (hA1 : P.A1) (hA2 : P.A2) (hC1 : P.C1 B) (hcal : P.Calibration s B κ ε₀ r r₃ δD)
    (hE1 : P.E1 s CF) (hE2 : P.E2 s)
    (hr1 : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (Real.exp (Real.exp 1) * (n : ℝ))) ≤
        CR * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)))
    (hr2 : ∀ᶠ n in atTop, P.ρ n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ^ 2 ≤ CR)
    (hr3 : ∀ᶠ n in atTop,
      Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) * ((P.s0 n : ℝ) + Real.log n) *
        P.ϑ s n ^ 2 ≤ CR)
    (hr4 : ∀ᶠ n in atTop,
      (P.s0 n : ℝ) * ((P.s0 n : ℝ) + Real.log n) *
        Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR * n)
    (hg : ∀ᶠ n in atTop,
      (P.gPlus s n - P.gMinus s n) * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR)
    (hq : ∀ᶠ n in atTop,
      max (s.qStar (P.θ n) - (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n))) 0 *
        Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR * s.v (s.betaStar (P.θ n)))
    (hσ0 : ∀ᶠ n in atTop, 0 ≤ σLsq n)
    (hprof : ∀ᶠ n in atTop, ∀ s' : ℝ, 0 ≤ s' → 2 * s' * σLsq n < 1 →
      1 / ((P.p n : ℝ) - P.s0 n) *
        ∑ j ∈ (P.θ n).suppᶜ, Real.exp (s' * s.scoreBias (P.θ n) j ^ 2) ≤
      Real.exp CR * (1 - 2 * s' * σLsq n) ^ (-(1 / 2 : ℝ)))
    (hcrit : ∀ᶠ n in atTop,
      σLsq n ≤ P.gMinus s n * s.qStar (P.θ n) *
        (1 + CR / Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))))
    (hW : Tendsto (fun n ↦ P.W s n - Real.log ((P.p n : ℝ) - P.s0 n) -
      Real.log (Real.log ((P.p n : ℝ) - P.s0 n)) / 2) atTop atTop) :
    P.B3 s κ B ε₀ r CF P.regimesEps (s.addC0 B κ ε₀ r) := by
  obtain ⟨hCR, -, hXi⟩ := P.regimes_Xi_bounds hA1 hr1
  obtain ⟨Ccomp, hcomp⟩ := P.regimes_comp_le s (B := B) (κ := κ) (ε₀ := ε₀) (r := r) hA1 hA2
    hr1 hr2 hr3 hr4
  obtain ⟨Cell, Cth, hCell, hCth, htol⟩ := P.regimes_tol_and_theta s (σLsq := σLsq) hA1 hA2 hC1
    hcal hE1 hE2 hr1 hr2 hr3 hg hq
  obtain ⟨hε₀, -, hr, -, hD1, -⟩ := hcal
  have hB0 : 0 ≤ B := by obtain ⟨n, hn⟩ := hC1.exists; exact (Real.sqrt_nonneg _).trans hn
  have hκ := hD1.1
  have hα := s.α_pos
  have hτ := s.τx_pos
  set CX := CR + 3
  set lam0 := 1 / 2 * (ε₀ * (s.α * s.τx ^ 2))
  have hlam0 : 0 < lam0 := by positivity
  set Cq := (s.τx ^ 2 + κ) * (B + s.α * (B + r)) ^ 2
  set Cθ := (s.α ^ 2 * ((s.τx ^ 2 + κ) * Cq * CR * CX) + Cth) / lam0
  have hCθ : 0 ≤ Cθ := by unfold Cθ Cq CX; positivity
  set C1a := Cell + Cθ + Cell * Cθ / 2
  set C2a := C1a + 2 + C1a
  set Ca := CR + C2a * (1 + CR / 2 + 1 / 2) + Real.log (2 * CX) / 2
  have hmain : ∀ᶠ n in atTop,
      P.W s n - Real.log ((P.p n : ℝ) - P.s0 n) -
        Real.log (Real.log ((P.p n : ℝ) - P.s0 n)) / 2 - (Ca + Ccomp) ≤
      P.Omega s κ B ε₀ r CF P.regimesEps (s.addC0 B κ ε₀ r) n := by
    filter_upwards [htol, hcomp, hXi, phi_orders_f hA1, hσ0, hprof, hcrit,
      hA1.2.eventually_ge_atTop (Real.exp 1)] with n htn hcn hXin hf hσn hpr hcr hps
    obtain ⟨hP, hfin, hlamGe, -, hℓ1, hℓle, hθle⟩ := htn
    obtain ⟨hL_le_Xi, hXi_le, hXi2⟩ := hXin
    have hXi0 : 0 < P.Xi n := by linarith
    set L := Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
    have hL0 : 0 < L := by linarith [hP.hL]
    -- bound `θ ≤ 1 + Cθ / Ξ`
    set θ := P.phiG s κ B ε₀ r CF n +
      s.α ^ 2 * σLsq n / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n)
    have hq_le : s.qStar (P.θ n) ≤ Cq :=
      (s.betaStar_bounds (P.θ n) hP.hn hP.hB hP.hκ hP.hδ0 hP.hδ hP.hD1 hP.hr hP.hε
        hP.hD2).2.2.2
    have hgM_le : P.gMinus s n ≤ s.τx ^ 2 + κ :=
      ((P.θ n).gMinus_le_gPlus s (P.sbar n)).trans hP.gbounds.2
    have hgM0 : 0 ≤ P.gMinus s n := (P.θ n).gMinus_nonneg s (P.sbar n)
    have hq0 : 0 ≤ s.qStar (P.θ n) := P.qStar_nonneg s n
    have hσdiff : σLsq n - P.gMinus s n * s.qStar (P.θ n) ≤
        (s.τx ^ 2 + κ) * Cq * CR * CX / P.Xi n := by
      have h1 : σLsq n - P.gMinus s n * s.qStar (P.θ n) ≤
          P.gMinus s n * s.qStar (P.θ n) * (CR / L) := by linarith
      have h2 : P.gMinus s n * s.qStar (P.θ n) ≤ (s.τx ^ 2 + κ) * Cq :=
        mul_le_mul hgM_le hq_le hq0 (by positivity)
      have h3 : CR / L ≤ CR * CX / P.Xi n := by
        rw [div_le_div_iff₀ hL0 hXi0]; nlinarith
      calc σLsq n - P.gMinus s n * s.qStar (P.θ n)
          ≤ P.gMinus s n * s.qStar (P.θ n) * (CR / L) := h1
        _ ≤ ((s.τx ^ 2 + κ) * Cq) * (CR * CX / P.Xi n) :=
            mul_le_mul h2 h3 (by positivity) (by positivity)
        _ = (s.τx ^ 2 + κ) * Cq * CR * CX / P.Xi n := by ring
    have hθ_bound : θ ≤ 1 + Cθ / P.Xi n := by
      have hv01 := hP.vZero_bounds.1
      have hterm1 : s.α ^ 2 / P.vZero s κ B ε₀ r n * (σLsq n - P.gMinus s n * s.qStar (P.θ n)) ≤
          s.α ^ 2 * ((s.τx ^ 2 + κ) * Cq * CR * CX / P.Xi n) := by
        have h1 : s.α ^ 2 / P.vZero s κ B ε₀ r n * (σLsq n - P.gMinus s n * s.qStar (P.θ n)) ≤
            s.α ^ 2 / P.vZero s κ B ε₀ r n * ((s.τx ^ 2 + κ) * Cq * CR * CX / P.Xi n) :=
          mul_le_mul_of_nonneg_left hσdiff (by positivity)
        have h2 : s.α ^ 2 / P.vZero s κ B ε₀ r n ≤ s.α ^ 2 := div_le_self (sq_nonneg _) hv01
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      have hlam_mul : P.lamG s κ B ε₀ r CF n * (θ - 1) ≤ lam0 * (Cθ / P.Xi n) := by
        have he : lam0 * (Cθ / P.Xi n) =
            s.α ^ 2 * ((s.τx ^ 2 + κ) * Cq * CR * CX / P.Xi n) + Cth / P.Xi n := by
          simp only [Cθ]; field_simp [hlam0.ne']
        linarith only [hθle, hterm1, he]
      rcases le_or_gt (θ - 1) 0 with hle | hgt
      · have h0 : 0 ≤ Cθ / P.Xi n := by positivity
        linarith only [hle, h0]
      · have h1 : lam0 * (θ - 1) ≤ P.lamG s κ B ε₀ r CF n * (θ - 1) :=
          mul_le_mul_of_nonneg_right hlamGe hgt.le
        have h2 : θ - 1 ≤ Cθ / P.Xi n := le_of_mul_le_mul_left (h1.trans hlam_mul) hlam0
        linarith only [h2]
    -- evaluate `φ` at `u`
    have hev := P.regimes_eval_phi s (εadd := P.regimesEps) (θ := θ) hP (P.regimesEps_slack n).1
      hfin hXi2 hσn rfl hpr
    obtain ⟨h1uθ, hXi_inv_le, hψ0, hψle, hφXi⟩ := hev
    set ℓ := P.ellG s κ B ε₀ CF P.regimesEps n
    set u := (1 - (P.Xi n)⁻¹) * ℓ / (2 * max 1 (ℓ * θ))
    have hψ_log : P.psiG s κ B ε₀ r CF n u ≤ CR + 1 / 2 * Real.log (P.Xi n) := by
      have hlog : Real.log (P.Xi n)⁻¹ ≤ Real.log (1 - 2 * u * θ) :=
        Real.log_le_log (inv_pos.mpr hXi0) hXi_inv_le
      rw [Real.log_inv] at hlog
      linarith only [hψle, hlog]
    have hC1a0 : 0 ≤ C1a := by unfold C1a; positivity
    have hmax_le : max 1 (ℓ * θ) ≤ 1 + C1a / P.Xi n := by
      refine max_le ?_ ?_
      · have h0 : 0 ≤ C1a / P.Xi n := by positivity
        linarith only [h0]
      · have hθ0 : 0 ≤ θ := by
          have h1 := (hP.phi_basic (P.regimesEps_slack n).1 hfin).1
          have h2 : 0 < P.lamG s κ B ε₀ r CF n := lt_of_lt_of_le hlam0 hlamGe
          have h3 : 0 < P.vZero s κ B ε₀ r n := lt_of_lt_of_le one_pos hP.vZero_bounds.1
          have h4 : 0 ≤ s.α ^ 2 * σLsq n / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n) := by
            positivity
          simp only [θ]; linarith only [h1, h4]
        have h1 : ℓ * θ ≤ (1 + Cell / P.Xi n) * (1 + Cθ / P.Xi n) :=
          mul_le_mul hℓle hθ_bound hθ0 (by positivity)
        have hsq : Cell / P.Xi n * (Cθ / P.Xi n) ≤ Cell * Cθ / 2 / P.Xi n := by
          have he : Cell / P.Xi n * (Cθ / P.Xi n) = Cell * Cθ / P.Xi n ^ 2 := by ring
          have he2 : Cell * Cθ / 2 / P.Xi n = Cell * Cθ / (2 * P.Xi n) := by ring
          rw [he, he2]
          exact div_le_div_of_nonneg_left (mul_nonneg hCell hCθ) (by linarith only [hXi0])
            (by nlinarith only [hXi2, hXi0])
        have hmul : (1 + Cell / P.Xi n) * (1 + Cθ / P.Xi n) =
            1 + Cell / P.Xi n + Cθ / P.Xi n + Cell / P.Xi n * (Cθ / P.Xi n) := by ring
        have hexp : 1 + C1a / P.Xi n = 1 + Cell / P.Xi n + Cθ / P.Xi n +
            Cell * Cθ / 2 / P.Xi n := by simp only [C1a]; ring
        linarith only [h1, hmul, hsq, hexp]
    have hfac_le : max 1 (ℓ * θ) / (1 - (P.Xi n)⁻¹) - 1 ≤ C2a / P.Xi n := by
      have hXi_inv : (P.Xi n)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ hXi0 (by norm_num)]; linarith only [hXi2]
      have h1 : 1 / (1 - (P.Xi n)⁻¹) ≤ 1 + 2 / P.Xi n := by
        have := one_div_one_sub_le (inv_nonneg.mpr hXi0.le) hXi_inv
        rwa [show 2 * (P.Xi n)⁻¹ = 2 / P.Xi n by ring] at this
      have h2 : max 1 (ℓ * θ) / (1 - (P.Xi n)⁻¹) ≤ (1 + C1a / P.Xi n) * (1 + 2 / P.Xi n) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul hmax_le h1 (div_nonneg zero_le_one (by linarith only [hXi_inv]))
          (add_nonneg zero_le_one (div_nonneg hC1a0 hXi0.le))
      have hsq : C1a / P.Xi n * (2 / P.Xi n) ≤ C1a / P.Xi n := by
        have : 2 / P.Xi n ≤ 1 := (div_le_one hXi0).2 hXi2
        have h3 : 0 ≤ C1a / P.Xi n := div_nonneg hC1a0 hXi0.le
        nlinarith only [this, h3]
      have hmul : (1 + C1a / P.Xi n) * (1 + 2 / P.Xi n) =
          1 + C1a / P.Xi n + 2 / P.Xi n + C1a / P.Xi n * (2 / P.Xi n) := by ring
      have hexp : C2a / P.Xi n = C1a / P.Xi n + 2 / P.Xi n + C1a / P.Xi n := by
        simp only [C2a]; ring
      linarith only [h2, hmul, hsq, hexp]
    have hlog_div : Real.log (P.Xi n) / P.Xi n ≤ 1 := by
      rw [div_le_one hXi0]; linarith only [Real.log_le_sub_one_of_pos hXi0]
    have hrem : (max 1 (ℓ * θ) / (1 - (P.Xi n)⁻¹) - 1) *
        (P.Xi n + P.psiG s κ B ε₀ r CF n u) ≤ C2a * (1 + CR / 2 + 1 / 2) := by
      have hC2a : 0 ≤ C2a := by simp only [C2a]; linarith only [hC1a0]
      have h1 : (max 1 (ℓ * θ) / (1 - (P.Xi n)⁻¹) - 1) * (P.Xi n + P.psiG s κ B ε₀ r CF n u) ≤
          (C2a / P.Xi n) * (P.Xi n + (CR + 1 / 2 * Real.log (P.Xi n))) :=
        mul_le_mul hfac_le (by linarith only [hψ_log]) (by linarith only [hXi0, hψ0])
          (div_nonneg hC2a hXi0.le)
      have h2 : (C2a / P.Xi n) * (P.Xi n + (CR + 1 / 2 * Real.log (P.Xi n))) =
          C2a * (1 + CR / P.Xi n + 1 / 2 * (Real.log (P.Xi n) / P.Xi n)) := by
        field_simp [hXi0.ne']; ring
      have h3 : CR / P.Xi n ≤ CR / 2 :=
        div_le_div_of_nonneg_left hCR.le (by norm_num) hXi2
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [h3, hlog_div]) hC2a)
    -- `log Ξ ≤ log(2 CX) + log log(p - |S₀|)`
    have hlogps_ge : 1 ≤ Real.log ((P.p n : ℝ) - P.s0 n) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hps
    have hL_le2 : L ≤ 2 * Real.log ((P.p n : ℝ) - P.s0 n) := by
      change Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ _
      rw [Real.log_mul (Real.exp_pos 1).ne' (lt_of_lt_of_le (Real.exp_pos 1) hps).ne',
        Real.log_exp]
      linarith only [hlogps_ge]
    have hlogXi : Real.log (P.Xi n) ≤
        Real.log (2 * CX) + Real.log (Real.log ((P.p n : ℝ) - P.s0 n)) := by
      have hCX0 : 0 < CX := by unfold CX; positivity
      calc Real.log (P.Xi n) ≤ Real.log (CX * (2 * Real.log ((P.p n : ℝ) - P.s0 n))) :=
            Real.log_le_log hXi0 (hXi_le.trans (mul_le_mul_of_nonneg_left hL_le2 hCX0.le))
        _ = Real.log (2 * CX) + Real.log (Real.log ((P.p n : ℝ) - P.s0 n)) := by
            rw [show CX * (2 * Real.log ((P.p n : ℝ) - P.s0 n)) =
              (2 * CX) * Real.log ((P.p n : ℝ) - P.s0 n) by ring,
              Real.log_mul (by positivity) (by linarith only [hlogps_ge])]
    have hφ_Xi_le : (P.gainExp s κ B ε₀ r CF P.regimesEps n - 1) * P.Xi n ≤
        Real.log (Real.log ((P.p n : ℝ) - P.s0 n)) / 2 + Ca := by
      have hCa_def : Ca = CR + C2a * (1 + CR / 2 + 1 / 2) + Real.log (2 * CX) / 2 := rfl
      linarith only [hφXi, hψ_log, hrem, hlogXi, hCa_def]
    have hφ1 : 1 ≤ P.gainExp s κ B ε₀ r CF P.regimesEps n :=
      (hP.phi_basic (P.regimesEps_slack n).1 hfin).2.2.2.2
    have hφ_log : (P.gainExp s κ B ε₀ r CF P.regimesEps n - 1) *
        Real.log (((P.p n : ℝ) - P.s0 n) * Real.log n) ≤
        (P.gainExp s κ B ε₀ r CF P.regimesEps n - 1) * P.Xi n :=
      mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hf.2.1) (by linarith only [hφ1])
    unfold Omega
    linarith only [hφ_log, hφ_Xi_le, hcn]
  exact tendsto_atTop_mono' atTop hmain (hW.atTop_add (tendsto_const_nhds (x := -(Ca + Ccomp))))

/-- B3 holds in the subcritical regime of Corollary `cor:regimes`(b) (main.tex 5766-5785). -/
lemma regimes_B3_sub {B κ ε₀ r r₃ CF CR η : ℝ} {δD σLsq : ℕ → ℝ}
    (hA1 : P.A1) (hA2 : P.A2) (hC1 : P.C1 B) (hcal : P.Calibration s B κ ε₀ r r₃ δD)
    (hE1 : P.E1 s CF) (hE2 : P.E2 s)
    (hr1 : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (Real.exp (Real.exp 1) * (n : ℝ))) ≤
        CR * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)))
    (hr2 : ∀ᶠ n in atTop, P.ρ n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ^ 2 ≤ CR)
    (hr3 : ∀ᶠ n in atTop,
      Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) * ((P.s0 n : ℝ) + Real.log n) *
        P.ϑ s n ^ 2 ≤ CR)
    (hr4 : ∀ᶠ n in atTop,
      (P.s0 n : ℝ) * ((P.s0 n : ℝ) + Real.log n) *
        Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR * n)
    (hg : ∀ᶠ n in atTop,
      (P.gPlus s n - P.gMinus s n) * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR)
    (hq : ∀ᶠ n in atTop,
      max (s.qStar (P.θ n) - (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n))) 0 *
        Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR * s.v (s.betaStar (P.θ n)))
    (hσ0 : ∀ᶠ n in atTop, 0 ≤ σLsq n)
    (hprof : ∀ᶠ n in atTop, ∀ s' : ℝ, 0 ≤ s' → 2 * s' * σLsq n < 1 →
      1 / ((P.p n : ℝ) - P.s0 n) *
        ∑ j ∈ (P.θ n).suppᶜ, Real.exp (s' * s.scoreBias (P.θ n) j ^ 2) ≤
      Real.exp CR * (1 - 2 * s' * σLsq n) ^ (-(1 / 2 : ℝ)))
    (hη : 0 < η)
    (hsub : ∀ᶠ n in atTop, σLsq n ≤ P.gMinus s n * s.qStar (P.θ n) - η)
    (hW : Tendsto (fun n ↦ P.W s n - Real.log ((P.p n : ℝ) - P.s0 n)) atTop atTop) :
    P.B3 s κ B ε₀ r CF P.regimesEps (s.addC0 B κ ε₀ r) := by
  obtain ⟨hCR, hXi_top, hXi⟩ := P.regimes_Xi_bounds hA1 hr1
  obtain ⟨Ccomp, hcomp⟩ := P.regimes_comp_le s (B := B) (κ := κ) (ε₀ := ε₀) (r := r) hA1 hA2
    hr1 hr2 hr3 hr4
  obtain ⟨Cell, Cth, hCell, hCth, htol⟩ := P.regimes_tol_and_theta s (σLsq := σLsq) hA1 hA2 hC1
    hcal hE1 hE2 hr1 hr2 hr3 hg hq
  obtain ⟨hε₀, -, hr, -, hD1, -⟩ := hcal
  have hκ := hD1.1
  have hα := s.α_pos
  have hω := s.ω_pos
  have hτ := s.τx_pos
  set Vmax := 1 + s.ω * (B + r) ^ 2
  have hVmax : 0 < Vmax := by positivity
  set lamMaxG := s.α ^ 2 * (s.τx ^ 2 + κ) + (1 + s.α) * s.ω
  have hlamMaxG : 0 < lamMaxG := by positivity
  set C1 := s.α ^ 2 / (2 * Vmax * lamMaxG)
  have hC1pos : 0 < C1 := by positivity
  set Cψ := max (CR - 1 / 2 * Real.log (C1 * η / 2)) 0
  set Cb := 2 * Cψ + 2
  have hXith1 : ∀ᶠ n in atTop, Cth / P.Xi n ≤ s.α ^ 2 * η / (2 * Vmax) := by
    have h0 : Tendsto (fun n ↦ Cth / P.Xi n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hXi_top
    exact h0.eventually (Iic_mem_nhds (by positivity))
  have hXith2 : ∀ᶠ n in atTop, Cell / P.Xi n ≤ C1 * η / 2 := by
    have h0 : Tendsto (fun n ↦ Cell / P.Xi n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hXi_top
    exact h0.eventually (Iic_mem_nhds (by positivity))
  have hmain : ∀ᶠ n in atTop,
      P.W s n - Real.log ((P.p n : ℝ) - P.s0 n) - (Cb + Ccomp) ≤
      P.Omega s κ B ε₀ r CF P.regimesEps (s.addC0 B κ ε₀ r) n := by
    filter_upwards [htol, hcomp, hXi, phi_orders_f hA1, hσ0, hprof, hsub, hXith1, hXith2]
      with n htn hcn hXin hf hσn hpr hsb hx1 hx2
    obtain ⟨hP, hfin, hlamGe, hlamUp, hℓ1, hℓle, hθle⟩ := htn
    obtain ⟨-, -, hXi2⟩ := hXin
    have hXi0 : 0 < P.Xi n := by linarith
    have hlamP : 0 < P.lamG s κ B ε₀ r CF n := lt_of_lt_of_le (by positivity) hlamGe
    set θ := P.phiG s κ B ε₀ r CF n +
      s.α ^ 2 * σLsq n / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n)
    -- `θ ≤ 1 - C1 * η`
    have hθ_sub : θ ≤ 1 - C1 * η := by
      have hv0_le : P.vZero s κ B ε₀ r n ≤ Vmax :=
        hP.vZero_bounds.2.1.trans hP.vZero_bounds.2.2
      have hv0_pos : 0 < P.vZero s κ B ε₀ r n := lt_of_lt_of_le one_pos hP.vZero_bounds.1
      have h1 : s.α ^ 2 / P.vZero s κ B ε₀ r n * (σLsq n - P.gMinus s n * s.qStar (P.θ n)) ≤
          -(s.α ^ 2 * η / Vmax) := by
        have ha : s.α ^ 2 / P.vZero s κ B ε₀ r n * (σLsq n - P.gMinus s n * s.qStar (P.θ n)) ≤
            s.α ^ 2 / P.vZero s κ B ε₀ r n * (-η) :=
          mul_le_mul_of_nonneg_left (by linarith only [hsb]) (by positivity)
        have hb : s.α ^ 2 / Vmax ≤ s.α ^ 2 / P.vZero s κ B ε₀ r n :=
          div_le_div_of_nonneg_left (sq_nonneg _) hv0_pos hv0_le
        have hc : s.α ^ 2 / P.vZero s κ B ε₀ r n * (-η) ≤ -(s.α ^ 2 * η / Vmax) := by
          have hmul1 : s.α ^ 2 / Vmax * η ≤ s.α ^ 2 / P.vZero s κ B ε₀ r n * η :=
            mul_le_mul_of_nonneg_right hb hη.le
          have hmul2 : s.α ^ 2 / Vmax * η = s.α ^ 2 * η / Vmax := by ring
          have hmul3 : s.α ^ 2 / P.vZero s κ B ε₀ r n * (-η) =
              -(s.α ^ 2 / P.vZero s κ B ε₀ r n * η) := by ring
          linarith only [hmul1, hmul2, hmul3]
        exact ha.trans hc
      have h2 : P.lamG s κ B ε₀ r CF n * (θ - 1) ≤ -(s.α ^ 2 * η / (2 * Vmax)) := by
        have he : s.α ^ 2 * η / Vmax = 2 * (s.α ^ 2 * η / (2 * Vmax)) := by
          field_simp [hVmax.ne']
        linarith only [hθle, h1, hx1, he]
      have h3 : θ - 1 ≤ 0 := by
        by_contra hc; push Not at hc
        have hpos1 : 0 < P.lamG s κ B ε₀ r CF n * (θ - 1) := mul_pos hlamP hc
        have hpos2 : 0 < s.α ^ 2 * η / (2 * Vmax) := by positivity
        linarith only [h2, hpos1, hpos2]
      have h4 : lamMaxG * (θ - 1) ≤ P.lamG s κ B ε₀ r CF n * (θ - 1) := by
        nlinarith only [hlamUp, h3]
      have h5 : lamMaxG * (θ - 1) ≤ lamMaxG * (-(C1 * η)) := by
        have he : lamMaxG * (-(C1 * η)) = -(s.α ^ 2 * η / (2 * Vmax)) := by
          simp only [C1]; field_simp [hlamMaxG.ne', hVmax.ne']
        linarith only [h2, h4, he]
      have h6 := le_of_mul_le_mul_left h5 hlamMaxG
      linarith only [h6]
    -- evaluate `φ` at `u`
    have hev := P.regimes_eval_phi s (εadd := P.regimesEps) (θ := θ) hP (P.regimesEps_slack n).1
      hfin hXi2 hσn rfl hpr
    obtain ⟨h1uθ, -, hψ0, hψle, hφXi⟩ := hev
    set ℓ := P.ellG s κ B ε₀ CF P.regimesEps n
    set u := (1 - (P.Xi n)⁻¹) * ℓ / (2 * max 1 (ℓ * θ))
    have hθ0 : 0 ≤ θ := by
      have h1 := (hP.phi_basic (P.regimesEps_slack n).1 hfin).1
      have h2 : 0 < P.vZero s κ B ε₀ r n := lt_of_lt_of_le one_pos hP.vZero_bounds.1
      have h3 : 0 ≤ s.α ^ 2 * σLsq n / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n) := by
        positivity
      simp only [θ]; linarith only [h1, h3]
    have hℓθ : ℓ * θ ≤ 1 - C1 * η / 2 := by
      have h1 : ℓ * θ ≤ (1 + Cell / P.Xi n) * (1 - C1 * η) :=
        mul_le_mul hℓle hθ_sub hθ0 (by positivity)
      have h2 : (1 + Cell / P.Xi n) * (1 - C1 * η) =
          1 - C1 * η + Cell / P.Xi n - (Cell / P.Xi n) * (C1 * η) := by ring
      have h3 : 0 ≤ (Cell / P.Xi n) * (C1 * η) := by positivity
      linarith only [h1, h2, h3, hx2]
    have hmax1 : max 1 (ℓ * θ) = 1 := max_eq_left (by linarith only [hℓθ, mul_pos hC1pos hη])
    have h1uθ_ge : C1 * η / 2 ≤ 1 - 2 * u * θ := by
      have h2u : 2 * u * θ = (1 - (P.Xi n)⁻¹) * (ℓ * θ) := by
        simp only [u, hmax1]; ring
      have hle : (1 - (P.Xi n)⁻¹) * (ℓ * θ) ≤ ℓ * θ := by
        have h0 : 0 ≤ (P.Xi n)⁻¹ * (ℓ * θ) :=
          mul_nonneg (inv_nonneg.mpr hXi0.le) (mul_nonneg (by linarith only [hℓ1]) hθ0)
        linarith only [h0]
      linarith only [h2u, hle, hℓθ]
    have hψC : P.psiG s κ B ε₀ r CF n u ≤ Cψ := by
      have hlog : Real.log (C1 * η / 2) ≤ Real.log (1 - 2 * u * θ) :=
        Real.log_le_log (by positivity) h1uθ_ge
      exact (hψle.trans (by linarith only [hlog])).trans (le_max_left _ _)
    have hfac : max 1 (ℓ * θ) / (1 - (P.Xi n)⁻¹) - 1 ≤ 2 / P.Xi n := by
      rw [hmax1]
      have h1 := one_div_one_sub_le (inv_nonneg.mpr hXi0.le)
        (by rw [inv_le_comm₀ hXi0 (by norm_num)]; linarith only [hXi2] : (P.Xi n)⁻¹ ≤ 1 / 2)
      have h2 : 2 * (P.Xi n)⁻¹ = 2 / P.Xi n := by ring
      linarith only [h1, h2]
    have hφ_Xi_le : (P.gainExp s κ B ε₀ r CF P.regimesEps n - 1) * P.Xi n ≤ Cb := by
      have h1 : (max 1 (ℓ * θ) / (1 - (P.Xi n)⁻¹) - 1) *
          (P.Xi n + P.psiG s κ B ε₀ r CF n u) ≤ (2 / P.Xi n) * (P.Xi n + Cψ) :=
        mul_le_mul hfac (by linarith only [hψC]) (by linarith only [hXi0, hψ0]) (by positivity)
      have h2 : (2 / P.Xi n) * (P.Xi n + Cψ) = 2 + 2 / P.Xi n * Cψ := by
        field_simp [hXi0.ne']
      have h3 : 2 / P.Xi n * Cψ ≤ Cψ := by
        have hCψ0 : 0 ≤ Cψ := le_max_right _ _
        have h4 : 2 / P.Xi n ≤ 1 := (div_le_one hXi0).2 hXi2
        nlinarith only [hCψ0, h4]
      have hCb_def : Cb = 2 * Cψ + 2 := rfl
      linarith only [hφXi, hψC, h1, h2, h3, hCb_def]
    have hφ1 : 1 ≤ P.gainExp s κ B ε₀ r CF P.regimesEps n :=
      (hP.phi_basic (P.regimesEps_slack n).1 hfin).2.2.2.2
    have hφ_log : (P.gainExp s κ B ε₀ r CF P.regimesEps n - 1) *
        Real.log (((P.p n : ℝ) - P.s0 n) * Real.log n) ≤
        (P.gainExp s κ B ε₀ r CF P.regimesEps n - 1) * P.Xi n :=
      mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hf.2.1) (by linarith only [hφ1])
    unfold Omega
    linarith only [hφ_log, hφ_Xi_le, hcn]
  exact tendsto_atTop_mono' atTop hmain (hW.atTop_add (tendsto_const_nhds (x := -(Cb + Ccomp))))

end Problem

end BayesEIVR
