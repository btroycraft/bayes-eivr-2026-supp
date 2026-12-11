import BayesEIVR.AppI.GaussianAux1
import BayesEIVR.AppI.Curv
import BayesEIVR.AppI.Coherence
import BayesEIVR.AppF.Main

/-!
# Appendix I: Corollary `cor:gaussian` (The Gaussian design)

Paper: Section 4, Corollary `cor:gaussian` (The Gaussian design; `main.tex`, lines 1416--1427);
Appendix I, Subsection `appI:sec:proof` (`main.tex`, lines 6170--6240).

In the Gaussian design (`GaussProblem`), the entries of `X₀ ∈ ℝ^{n×p}` are i.i.d.
`N(0, τ_x² σ²)` (`designLaw s n (G.p n)`), independent of the noise `(ε, E)` (`noiseLaw n (G.p n)`).
Under the standing assumptions `G.Setting`, `G.C1 B`, the rate conditions `G1`--`G3` (with `C_R`),
`Λ ≥ 0` and `|S₀|(Λ + log |S₀|)/n → 0`, fixed `ε ∈ (0, 1]`, the addition threshold
`W - log(p - |S₀|) - ½ log log(p - |S₀|) → ∞`, `|S₀| = o(n min_{j ∈ S₀} β₀ⱼ²)`, and the beta-min
condition `½ (α τ_x² / (1 + ω ‖β₀‖²)) n min_{j ∈ S₀} β₀ⱼ² ≥ (1 + ε) thr(W, log |S₀|, 1)`
eventually:
1. The Borel design events `𝒟_n = gaussianEvent s B G n` satisfy `P{X₀ ∈ 𝒟_n} → 1`.
2. Every sequence of deterministic designs `X` with `X n ∈ 𝒟_n` for all large `n` satisfies all
   hypotheses of Theorem `thm:capped` (`Problem.capped`) other than B3 (with `ε / 2` in C2 and
   slack `P.regimesEps` in B4) and all hypotheses of Corollary `cor:regimes`(a) (`Problem.regimes`),
   with explicit constants `designKappa s B`, `ε₀ = 1/2`, `designR s B`, `designR3 s B`,
   `designCF s B`, `gaussCR s B CR`, and `ε / 2`, depending only on `s`, `B`, `CR` and `ε`.
3. Consequently, under the joint product law `(designLaw s n (G.p n)).prod (noiseLaw n (G.p n))`
   of `(X₀, ε, E)`, `Π(S₀ | Y, Z, 𝒞) →_P 1`, i.e., for every `δ > 0`,
   `P{Π(S₀ | Y, Z, 𝒞) < 1 - δ} → 0`.

## Main results

* `gaussCR`: explicit constant `C_R'` for Corollary `cor:regimes`(a), depending only on `s`, `B`
  and `CR`.
* `gaussian_C2unif`: uniform verification of `eq:C2-unif` with margin `ε / 2` on `designEvent`.
* `gaussian_regimes_hyp`: verification of all hypotheses of `Problem.capped` other than B3 and all
  hypotheses of `Problem.regimes`(a) for any design sequence eventually in `gaussianEvent`.
* `gaussian_design`: Corollary `cor:gaussian`.

## Departures

* All constants in the hypotheses of `Problem.capped` and `Problem.regimes`(a) are given as
  explicit closed forms (`designKappa s B`, `1 / 2`, `designR s B`, `designR3 s B`, `designCF s B`,
  `gaussCR s B CR`, `ε / 2`) depending only on `s`, `B`, `CR` and `ε` (stronger than existential
  quantification before the design sequence).
* The standing assumptions `G.Setting` (`1 ≤ |S₀| ≤ s̄ < p`, `2|S₀| ≤ p` eventually) and
  `G.C1 B` (`‖β₀‖ ≤ B` eventually) of Section 4 are explicit hypotheses; A0 is built into
  `capClass`.
* `min_{j ∈ S₀} β₀ⱼ²` is written `G.betaMin n ^ 2`, which `GaussProblem.betaMin_sq_eq` proves equal
  to `⨅ j : G.S0 n, G.β0 n j ^ 2` for every `n`.
* The slack sequence in B4 is `P.regimesEps` (`min{½, 1/log{e(p - |S₀|)}}`, set to `½` where the
  log is nonpositive so `Slack` holds at every `n`; it depends only on `G.p`, `G.s0` and equals
  `1/log{e(p - |S₀|)}` eventually).
* The design event `𝒟_n = gaussianEvent s B G n` uses `designEventMeas` (the constructive Borel
  selection `measBetaStar` from `Select.lean`) so that `𝒟_n` is Borel measurable at every `n`, and
  agrees with `designEvent ∩ profileEvent` for all large `n` (`gaussianEvent_eq_inter`).
* Convergence in probability under the joint law `(designLaw s n (G.p n)).prod (noiseLaw n (G.p n))`
  is stated as `∀ δ > 0, P{Π(S₀ | Y, Z, 𝒞) < 1 - δ} → 0` in `ℝ≥0∞`, matching `Problem.capped` and
  `Problem.regimes`; the event is proved Borel measurable (`measurableSet_badJoint`), and the
  transfer uses `Measure.prod_apply` and `sSup` in `ℝ≥0∞`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Matrix Set

namespace BayesEIVR.AppI

/-! ### Explicit constant `C_R'` and helper bounds -/

section Helpers

/-- Explicit constant `C_R'` for Corollary `cor:regimes`(a) in the proof of Corollary
`cor:gaussian` (`main.tex`, lines 6223--6233), depending only on `s`, `B` and `CR`. -/
noncomputable def gaussCR (s : Scales) (B CR : ℝ) : ℝ :=
  max (max (2 * CR) (56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * CR))
    (max (max (72 * s.τx ^ 2 * √CR) (72 * √CR))
      (max (designC s B * √CR) (Real.log 3)))

private lemma designC_nonneg (s : Scales) {B : ℝ} (hB0 : 0 ≤ B) : 0 ≤ designC s B := by
  unfold designC popPerturbC
  have hC20 := s.calC2_nonneg B
  have hC30 : 0 ≤ s.calC3 B := by
    unfold Scales.calC3
    have := s.ω_pos; have := s.α_pos; have := s.τx_pos; have := s.σ_pos; have := s.τβ_pos
    positivity
  have h1α : 0 ≤ 1 - s.α := by linarith [s.α_lt_one]
  have := s.α_pos; have := s.ω_pos; have := s.τx_pos; have := s.σ_pos; have := s.τβ_pos
  positivity

private lemma designC5_nonneg (s : Scales) {B : ℝ} (hB0 : 0 ≤ B) : 0 ≤ designC5 s B := by
  unfold designC5
  have hC20 := s.calC2_nonneg B
  have hC30 : 0 ≤ s.calC3 B := by
    unfold Scales.calC3
    have := s.ω_pos; have := s.α_pos; have := s.τx_pos; have := s.σ_pos; have := s.τβ_pos
    positivity
  have := s.τx_pos
  positivity

private lemma curvC_nonneg (s : Scales) {B : ℝ} (hB0 : 0 ≤ B) : 0 ≤ curvC s B :=
  (designC_nonneg s hB0).trans (le_max_left _ _)

/-- Elementary bound: `log y ≤ 2 √y` for `y > 0`. -/
private lemma log_le_two_mul_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * √y := by
  have hs : 0 < √y := Real.sqrt_pos.mpr hy
  have h1 : Real.log y = 2 * Real.log (√y) := by
    conv_lhs => rw [← Real.sq_sqrt hy.le]
    rw [Real.log_pow]; push_cast; ring
  have h2 : Real.log (√y) ≤ √y - 1 := Real.log_le_sub_one_of_pos hs
  linarith

/-- `log log(e^e n) / log n → 0` as `n → ∞`. -/
private lemma tendsto_log_log_exp_exp_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (Real.exp (Real.exp 1) * n)) / Real.log n)
      atTop (𝓝 0) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdom : Tendsto (fun n : ℕ ↦ 2 * √2 / √(Real.log n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlog_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h1 := one_le_log_log_exp_exp_mul (by omega : 1 ≤ n)
    have h2 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    positivity
  · filter_upwards [eventually_ge_atTop 2, hlog_top.eventually_ge_atTop (Real.exp 1)] with n hn hge
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (Real.exp_pos 1) hge
    have hinner : Real.log (Real.exp (Real.exp 1) * n) = Real.exp 1 + Real.log n := by
      rw [Real.log_mul (Real.exp_pos _).ne' hn'.ne', Real.log_exp]
    have hle2 : Real.exp 1 + Real.log n ≤ 2 * Real.log n := by linarith
    have hpos : 0 < Real.exp 1 + Real.log n := by linarith [Real.exp_pos 1]
    have hs_pos : 0 < √(Real.log n) := Real.sqrt_pos.mpr hlog_pos
    have hsq : √(Real.log n) * √(Real.log n) = Real.log n := Real.mul_self_sqrt hlog_pos.le
    rw [hinner]
    calc Real.log (Real.exp 1 + Real.log n) / Real.log n
        ≤ (2 * √(Real.exp 1 + Real.log n)) / Real.log n :=
          div_le_div_of_nonneg_right (log_le_two_mul_sqrt hpos) hlog_pos.le
      _ ≤ (2 * √(2 * Real.log n)) / Real.log n :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle2) (by norm_num)) hlog_pos.le
      _ = 2 * √2 / √(Real.log n) := by
          rw [Real.sqrt_mul zero_le_two]
          calc 2 * (√2 * √(Real.log n)) / Real.log n
              = 2 * √2 * √(Real.log n) / (√(Real.log n) * √(Real.log n)) := by rw [hsq]; ring
            _ = 2 * √2 / √(Real.log n) := mul_div_mul_right _ _ hs_pos.ne'

/-- Under `W - log(p - |S₀|) - ½ log log(p - |S₀|) → ∞`, eventually
`½ log{e(p - |S₀|)} ≤ W` (`main.tex`, line 6190). -/
private lemma eventually_half_log_le_W {s : Scales} {CR : ℝ} {G : GaussProblem}
    (hSet : G.Setting) (hG1 : G.G1 CR) (hG3 : G.G3)
    (hW : Tendsto (fun n ↦ G.W s n - Real.log ((G.p n : ℝ) - G.s0 n) -
      Real.log (Real.log ((G.p n : ℝ) - G.s0 n)) / 2) atTop atTop) :
    ∀ᶠ n in atTop,
      (1 / 2 : ℝ) * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ≤ G.W s n := by
  have hp_sub : Tendsto (fun n ↦ (G.p n : ℝ) - G.s0 n) atTop atTop :=
    ((gaussian_rates_a hSet hG1 hG3).1 (fun _ ↦ 0)).1.2
  filter_upwards [hp_sub.eventually_ge_atTop (Real.exp 1), hW.eventually_ge_atTop 1] with n hm hWn
  have hm_pos : 0 < (G.p n : ℝ) - G.s0 n := lt_of_lt_of_le (Real.exp_pos 1) hm
  have hlog_ge1 : 1 ≤ Real.log ((G.p n : ℝ) - G.s0 n) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((G.p n : ℝ) - G.s0 n) := Real.log_le_log (Real.exp_pos 1) hm
  have hloglog0 : 0 ≤ Real.log (Real.log ((G.p n : ℝ) - G.s0 n)) := Real.log_nonneg hlog_ge1
  have hlog_eq : Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) =
      1 + Real.log ((G.p n : ℝ) - G.s0 n) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm_pos.ne', Real.log_exp]
  rw [hlog_eq]
  linarith

end Helpers

/-! ### Uniform verification of Condition C2 (`eq:C2-unif`) with margin `ε / 2` -/

section C2Verify

/-- Fixed-`n` core of `gaussian_C2unif`: given the curvature, variance-ratio and `h_D` bounds at
parameters `η₁, η₂, η₃`, deduce `C2unifAt θ w (ε / 2)`. -/
private lemma c2unif_fixed {s : Scales} {n p sbar : ℕ} (θ : Truth n p)
    {B κ δ r w ε η₁ η₂ η₃ : ℝ}
    (hn : 0 < n) (hs0_1 : 1 ≤ θ.supp.card) (hs0_sb : θ.supp.card ≤ sbar)
    (hB : √(sqNorm θ.β0) ≤ B) (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδτ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hrad : s.RadiusCond B r) (hD2 : s.D2 θ B κ (1 / 2) δ r)
    (hdist : √(sqNorm (s.betaStar θ - restr θ.supp θ.β0)) ≤ s.hD θ B κ δ r)
    (hW_pos : 0 < w) (hε : 0 < ε) (hb_pos : 0 < θ.betaMin)
    (hη1_le : η₁ ≤ 1 / 2) (hη2_le : η₂ ≤ 1 / 2) (hη3_0 : 0 ≤ η₃)
    (hmarg : (1 + ε / 2) * (1 + η₃) ^ 2 ≤ (1 - η₂) * (1 - η₁) ^ 2 * (1 + ε))
    (hhD_le : s.hD θ B κ δ r ≤ η₁ * θ.betaMin)
    (hlam_ge : (1 - η₂) * (s.α * s.τx ^ 2 / (1 + s.ω * sqNorm θ.β0)) ≤
      lamMin (s.popHess θ θ.supp (s.betaStar θ)))
    (hnu_le : s.nuBarSq θ ≤ 1 + η₃)
    (hbn : (1 + ε) * thr w (Real.log θ.supp.card) 1 ≤
      (1 / 2) * (s.α * s.τx ^ 2 / (1 + s.ω * sqNorm θ.β0)) * (n : ℝ) * θ.betaMin ^ 2) :
    s.C2unifAt θ w (ε / 2) := by
  intro O hO hOS
  have hα := s.α_pos
  have hω := s.ω_pos
  have hτ2 : 0 < s.τx ^ 2 := pow_pos s.τx_pos 2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hℓ0 : 0 ≤ Real.log θ.supp.card := Real.log_nonneg (by exact_mod_cast hs0_1)
  have h1η2 : 0 < 1 - η₂ := by linarith only [hη2_le]
  have h1η1 : 0 ≤ 1 - η₁ := by linarith only [hη1_le]
  have hv_pos : 0 < 1 + s.ω * sqNorm θ.β0 := by have := sqNorm_nonneg θ.β0; positivity
  have hlam_pos : 0 < lamMin (s.popHess θ θ.supp (s.betaStar θ)) :=
    lt_of_lt_of_le (by positivity) hlam_ge
  -- Lower bound on `DeltaO θ O`
  have hDelta_ge : (1 - η₂) * (1 - η₁) ^ 2 * (1 + ε) *
      thr w (Real.log θ.supp.card) 1 ≤ s.DeltaO θ O := by
    set H := s.popHess θ θ.supp (s.betaStar θ)
    have hH : Hᵀ = H := s.popHess_transpose θ _ _
    have hpos : ∀ x, lamMin H * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x) := fun x ↦ lamMin_mul_le_quad H x
    have hup : ∀ x, x ⬝ᵥ (H *ᵥ x) ≤ (∑ i, ∑ j, |H i j|) * sqNorm x :=
      fun x ↦ le_of_abs_le (abs_quad_le H x)
    have hschur : lamMin H * sqNorm (s.betaStarO θ O) ≤
        s.betaStarO θ O ⬝ᵥ (s.omissionCurv₀ θ O *ᵥ s.betaStarO θ O) :=
      (omitCurv_bounds (fun j : θ.supp ↦ (j : Fin p) ∈ O) hH hlam_pos hpos hup
        (s.betaStarO θ O)).1
    have hsqO : (O.card : ℝ) * ((1 - η₁) * θ.betaMin) ^ 2 ≤ sqNorm (s.betaStarO θ O) := by
      have h1 := s.sqNorm_betaStarO_ge θ hOS hdist
      have h2 : (1 - η₁) * θ.betaMin ≤ max (θ.betaMin - s.hD θ B κ δ r) 0 :=
        le_trans (by linarith only [hhD_le]) (le_max_left _ _)
      have h3 : ((1 - η₁) * θ.betaMin) ^ 2 ≤ max (θ.betaMin - s.hD θ B κ δ r) 0 ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg h1η1 hb_pos.le) h2 2
      exact (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans h1
    have hc_pos : (0 : ℝ) < O.card := by exact_mod_cast hO.card_pos
    have hD1_le : (1 - η₂) * (1 - η₁) ^ 2 *
        ((1 / 2) * (s.α * s.τx ^ 2 / (1 + s.ω * sqNorm θ.β0)) * (n : ℝ) * θ.betaMin ^ 2) ≤
        s.DeltaO θ O := by
      unfold Scales.DeltaO
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * O.card)]
      have hprod : lamMin H * ((O.card : ℝ) * ((1 - η₁) * θ.betaMin) ^ 2) ≤
          s.betaStarO θ O ⬝ᵥ (s.omissionCurv₀ θ O *ᵥ s.betaStarO θ O) :=
        (mul_le_mul_of_nonneg_left hsqO hlam_pos.le).trans hschur
      have hmul_n := mul_le_mul_of_nonneg_left hprod hn'.le
      have hfac_nn : 0 ≤ (n : ℝ) * ((O.card : ℝ) * ((1 - η₁) * θ.betaMin) ^ 2) :=
        mul_nonneg hn'.le (mul_nonneg hc_pos.le (sq_nonneg _))
      have hlam_mul := mul_le_mul_of_nonneg_right hlam_ge hfac_nn
      have heqA : (1 - η₂) * (1 - η₁) ^ 2 *
          ((1 / 2) * (s.α * s.τx ^ 2 / (1 + s.ω * sqNorm θ.β0)) * (n : ℝ) * θ.betaMin ^ 2) *
          (2 * O.card) =
          (1 - η₂) * (s.α * s.τx ^ 2 / (1 + s.ω * sqNorm θ.β0)) *
            ((n : ℝ) * ((O.card : ℝ) * ((1 - η₁) * θ.betaMin) ^ 2)) := by ring
      have heqB : (n : ℝ) * (lamMin H * ((O.card : ℝ) * ((1 - η₁) * θ.betaMin) ^ 2)) =
          lamMin H * ((n : ℝ) * ((O.card : ℝ) * ((1 - η₁) * θ.betaMin) ^ 2)) := by ring
      linarith only [hmul_n, hlam_mul, heqA, heqB]
    have hcoeff_nn : 0 ≤ (1 - η₂) * (1 - η₁) ^ 2 := mul_nonneg h1η2.le (sq_nonneg _)
    calc (1 - η₂) * (1 - η₁) ^ 2 * (1 + ε) * thr w (Real.log θ.supp.card) 1
        = (1 - η₂) * (1 - η₁) ^ 2 * ((1 + ε) * thr w (Real.log θ.supp.card) 1) := by ring
      _ ≤ (1 - η₂) * (1 - η₁) ^ 2 *
            ((1 / 2) * (s.α * s.τx ^ 2 / (1 + s.ω * sqNorm θ.β0)) *
              (n : ℝ) * θ.betaMin ^ 2) := mul_le_mul_of_nonneg_left hbn hcoeff_nn
      _ ≤ s.DeltaO θ O := hD1_le
  -- Upper bound on `thr(w, |O|⁻¹ log C(|S₀|, |O|), ν_O)`
  have hthr1_ge := le_thr hW_pos hℓ0 one_pos
  have hthr1_nn : 0 ≤ thr w (Real.log θ.supp.card) 1 := by linarith only [hthr1_ge, hW_pos, hℓ0]
  have hthr_le : thr w (Real.log (θ.supp.card.choose O.card) / O.card) (s.nu θ O) ≤
      (1 + η₃) ^ 2 * thr w (Real.log θ.supp.card) 1 := by
    have hprop := ((s.prop_C2 θ hn hB hκ hδ0 hδτ hD1 hrad (by norm_num) hD2
      hs0_sb hW_pos).1 O hO hOS).2.1
    have hnuBar_le : s.nuBar θ ≤ 1 + η₃ := by
      unfold Scales.nuBar
      have hsq : 1 + η₃ ≤ (1 + η₃) ^ 2 := by nlinarith only [hη3_0]
      calc √(s.nuBarSq θ) ≤ √((1 + η₃) ^ 2) := Real.sqrt_le_sqrt (hnu_le.trans hsq)
        _ = 1 + η₃ := Real.sqrt_sq (by linarith only [hη3_0])
    have hmono : thr w (Real.log θ.supp.card) (s.nuBar θ) ≤
        thr w (Real.log θ.supp.card) (1 + η₃) :=
      thr_mono_ν hW_pos hℓ0 (Real.sqrt_nonneg _) hnuBar_le
    have hinc := sqrt_thr_nu_le hW_pos hℓ0 one_pos (show (1 : ℝ) ≤ 1 + η₃ by linarith only [hη3_0])
    have hℓ_le : Real.log θ.supp.card ≤ thr w (Real.log θ.supp.card) 1 := by
      linarith only [hthr1_ge, hW_pos]
    have hsqrt_le : √(thr w (Real.log θ.supp.card) (1 + η₃)) ≤
        (1 + η₃) * √(thr w (Real.log θ.supp.card) 1) := by
      have h1 : √(Real.log θ.supp.card) ≤ √(thr w (Real.log θ.supp.card) 1) :=
        Real.sqrt_le_sqrt hℓ_le
      have h2 := mul_le_mul_of_nonneg_left h1 hη3_0
      linarith only [hinc, h2]
    have hthr_nn : 0 ≤ thr w (Real.log θ.supp.card) (1 + η₃) := by
      have := le_thr hW_pos hℓ0 (by linarith only [hη3_0] : (0 : ℝ) < 1 + η₃)
      linarith only [this, hW_pos, hℓ0]
    have hsq_thr : thr w (Real.log θ.supp.card) (1 + η₃) ≤
        (1 + η₃) ^ 2 * thr w (Real.log θ.supp.card) 1 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rwa [Real.sq_sqrt hthr_nn, mul_pow, Real.sq_sqrt hthr1_nn] at h
    exact (hprop.trans hmono).trans hsq_thr
  calc (1 + ε / 2) * thr w (Real.log (θ.supp.card.choose O.card) / O.card) (s.nu θ O)
      ≤ (1 + ε / 2) * ((1 + η₃) ^ 2 * thr w (Real.log θ.supp.card) 1) :=
        mul_le_mul_of_nonneg_left hthr_le (by linarith only [hε])
    _ = ((1 + ε / 2) * (1 + η₃) ^ 2) * thr w (Real.log θ.supp.card) 1 := by ring
    _ ≤ ((1 - η₂) * (1 - η₁) ^ 2 * (1 + ε)) * thr w (Real.log θ.supp.card) 1 :=
        mul_le_mul_of_nonneg_right hmarg hthr1_nn
    _ ≤ s.DeltaO θ O := hDelta_ge

/-- Verification of Condition C2 in its uniform form `eq:C2-unif` with margin `ε / 2`, uniformly
over `X ∈ designEvent s B G n` for all large `n` (`main.tex`, lines 6200--6221).

Status: proved. -/
theorem gaussian_C2unif {s : Scales} {B CR ε : ℝ} {G : GaussProblem}
    (hSet : G.Setting) (hC1 : G.C1 B) (hG1 : G.G1 CR) (hG3 : G.G3)
    (hΛ : ∀ᶠ n in atTop, 0 ≤ s.Λ (G.πn n))
    (hε : 0 < ε)
    (hs0_o : (fun n ↦ (G.s0 n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) * G.betaMin n ^ 2))
    (hbeta : ∀ᶠ n in atTop,
      (1 + ε) * thr (G.W s n) (Real.log (G.s0 n)) 1 ≤
        (1 / 2) * (s.α * s.τx ^ 2 / (1 + s.ω * sqNorm (G.β0 n))) *
          (n : ℝ) * G.betaMin n ^ 2) :
    ∀ᶠ n in atTop, ∀ X ∈ designEvent s B G n,
      s.C2unifAt (G.truth n X) (G.W s n) (ε / 2) := by
  have hB0 : 0 ≤ B := G.B_nonneg_of_C1 hC1
  have hα := s.α_pos
  have hω := s.ω_pos
  have hτ2 : 0 < s.τx ^ 2 := pow_pos s.τx_pos 2
  have hκ := designKappa_pos s B
  have hr_eq := rCal_designKappa s B
  have hrad : s.RadiusCond B (designR s B) := by
    rw [← hr_eq]; exact (s.rCal_props hκ.le).1
  have hC5_0 : 0 ≤ designC5 s B := designC5_nonneg s hB0
  have hcurv0 : 0 ≤ curvC s B := curvC_nonneg s hB0
  -- Lower bound `n b² ≥ (1 + ε) log n / (α τ_x²)` and positivity `b > 0`
  have hnb_ge : ∀ᶠ n : ℕ in atTop,
      0 < G.W s n ∧ 0 < G.betaMin n ∧
      (1 + ε) * Real.log n / (s.α * s.τx ^ 2) ≤ (n : ℝ) * G.betaMin n ^ 2 := by
    filter_upwards [eventually_ge_atTop 2, hSet, hΛ, hbeta] with n hn ⟨hs0_1, _, _, _⟩ hΛn hbn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hW_ge : Real.log n / 2 ≤ G.W s n := by unfold GaussProblem.W; linarith
    have hW_pos : 0 < G.W s n := by linarith
    have hℓ0 : 0 ≤ Real.log (G.s0 n) := Real.log_nonneg (by exact_mod_cast hs0_1)
    have hthr_ge : G.W s n ≤ thr (G.W s n) (Real.log (G.s0 n)) 1 := by
      linarith [le_thr hW_pos hℓ0 one_pos]
    have hv1 : 1 ≤ 1 + s.ω * sqNorm (G.β0 n) := by
      have := sqNorm_nonneg (G.β0 n); nlinarith
    have hfrac : s.α * s.τx ^ 2 / (1 + s.ω * sqNorm (G.β0 n)) ≤ s.α * s.τx ^ 2 :=
      div_le_self (by positivity) hv1
    have hnb_nn : 0 ≤ (n : ℝ) * G.betaMin n ^ 2 := by positivity
    have h1 : (1 + ε) * (Real.log n / 2) ≤
        (1 / 2) * (s.α * s.τx ^ 2) * ((n : ℝ) * G.betaMin n ^ 2) :=
      calc (1 + ε) * (Real.log n / 2)
          ≤ (1 + ε) * thr (G.W s n) (Real.log (G.s0 n)) 1 :=
            mul_le_mul_of_nonneg_left (hW_ge.trans hthr_ge) (by linarith)
        _ ≤ (1 / 2) * (s.α * s.τx ^ 2 / (1 + s.ω * sqNorm (G.β0 n))) *
              (n : ℝ) * G.betaMin n ^ 2 := hbn
        _ = (1 / 2) * (s.α * s.τx ^ 2 / (1 + s.ω * sqNorm (G.β0 n))) *
              ((n : ℝ) * G.betaMin n ^ 2) := by ring
        _ ≤ (1 / 2) * (s.α * s.τx ^ 2) * ((n : ℝ) * G.betaMin n ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (by norm_num)) hnb_nn
    have h2 : (1 + ε) * Real.log n / (s.α * s.τx ^ 2) ≤ (n : ℝ) * G.betaMin n ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hnb_pos : 0 < (n : ℝ) * G.betaMin n ^ 2 := lt_of_lt_of_le (by positivity) h2
    have hb_sq_pos : 0 < G.betaMin n ^ 2 := pos_of_mul_pos_right hnb_pos hn'.le
    have hb_pos : 0 < G.betaMin n := by
      rcases (G.betaMin_nonneg n).lt_or_eq with hlt | heq
      · exact hlt
      · rw [← heq, zero_pow two_ne_zero] at hb_sq_pos; exact absurd hb_sq_pos (lt_irrefl 0)
    exact ⟨hW_pos, hb_pos, h2⟩
  -- Deterministic sequences `η₁, η₂, η₃ → 0`
  let η₁ : ℕ → ℝ := fun n ↦
    designC5 s B * √(((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) /
      ((n : ℝ) * G.betaMin n ^ 2))
  let η₂ : ℕ → ℝ := fun n ↦
    curvC s B * (1 + s.ω * B ^ 2) / (s.α * s.τx ^ 2) * √(((G.s0 n : ℝ) + Real.log n) / n)
  let η₃ : ℕ → ℝ := fun n ↦ curvC s B * √(((G.s0 n : ℝ) + Real.log n) / n)
  have hη₁_lim : Tendsto η₁ atTop (𝓝 0) := by
    have hs0_lim : Tendsto (fun n ↦ (G.s0 n : ℝ) / ((n : ℝ) * G.betaMin n ^ 2)) atTop (𝓝 0) :=
      hs0_o.tendsto_div_nhds_zero
    have hll_lim : Tendsto (fun n : ℕ ↦
        Real.log (Real.log (Real.exp (Real.exp 1) * n)) / ((n : ℝ) * G.betaMin n ^ 2))
        atTop (𝓝 0) := by
      have hdom : Tendsto (fun n : ℕ ↦
          (s.α * s.τx ^ 2 / (1 + ε)) *
            (Real.log (Real.log (Real.exp (Real.exp 1) * n)) / Real.log n)) atTop (𝓝 0) := by
        simpa using tendsto_log_log_exp_exp_div_log.const_mul (s.α * s.τx ^ 2 / (1 + ε))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have := one_le_log_log_exp_exp_mul (by omega : 1 ≤ n)
        positivity
      · filter_upwards [eventually_ge_atTop 2, hnb_ge] with n hn ⟨_, _, hnb⟩
        have h1 := one_le_log_log_exp_exp_mul (by omega : 1 ≤ n)
        have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        have hden : 0 < (1 + ε) * Real.log n / (s.α * s.τx ^ 2) := by positivity
        calc Real.log (Real.log (Real.exp (Real.exp 1) * n)) / ((n : ℝ) * G.betaMin n ^ 2)
            ≤ Real.log (Real.log (Real.exp (Real.exp 1) * n)) /
                ((1 + ε) * Real.log n / (s.α * s.τx ^ 2)) :=
              div_le_div_of_nonneg_left (by linarith) hden hnb
          _ = (s.α * s.τx ^ 2 / (1 + ε)) *
                (Real.log (Real.log (Real.exp (Real.exp 1) * n)) / Real.log n) := by
              field_simp
    have hsum : Tendsto (fun n : ℕ ↦
        ((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) /
          ((n : ℝ) * G.betaMin n ^ 2)) atTop (𝓝 0) := by
      simpa [add_div] using hs0_lim.add hll_lim
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hsum
    rw [Real.sqrt_zero] at hsq
    simpa [η₁] using hsq.const_mul (designC5 s B)
  have hrate2 := (gaussian_rates_a hSet hG1 hG3).2.2.1
  have hsq_rate : Tendsto (fun n ↦ √(((G.s0 n : ℝ) + Real.log n) / n)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hrate2
    rwa [Real.sqrt_zero] at h
  have hη₂_lim : Tendsto η₂ atTop (𝓝 0) := by
    simpa [η₂] using hsq_rate.const_mul (curvC s B * (1 + s.ω * B ^ 2) / (s.α * s.τx ^ 2))
  have hη₃_lim : Tendsto η₃ atTop (𝓝 0) := by
    simpa [η₃] using hsq_rate.const_mul (curvC s B)
  have hmargin : ∀ᶠ n in atTop,
      η₁ n ≤ 1 / 2 ∧ η₂ n ≤ 1 / 2 ∧
      (1 + ε / 2) * (1 + η₃ n) ^ 2 ≤ (1 - η₂ n) * (1 - η₁ n) ^ 2 * (1 + ε) := by
    have h1 := (tendsto_order.1 hη₁_lim).2 (1 / 2) (by norm_num)
    have h2 := (tendsto_order.1 hη₂_lim).2 (1 / 2) (by norm_num)
    have hdiff : Tendsto (fun n ↦
        (1 - η₂ n) * (1 - η₁ n) ^ 2 * (1 + ε) - (1 + ε / 2) * (1 + η₃ n) ^ 2)
        atTop (𝓝 (ε / 2)) := by
      have ha : Tendsto (fun n ↦ (1 - η₂ n) * (1 - η₁ n) ^ 2 * (1 + ε))
          atTop (𝓝 ((1 - 0) * (1 - 0) ^ 2 * (1 + ε))) :=
        ((tendsto_const_nhds.sub hη₂_lim).mul ((tendsto_const_nhds.sub hη₁_lim).pow 2)).mul
          tendsto_const_nhds
      have hb : Tendsto (fun n ↦ (1 + ε / 2) * (1 + η₃ n) ^ 2)
          atTop (𝓝 ((1 + ε / 2) * (1 + 0) ^ 2)) :=
        tendsto_const_nhds.mul ((tendsto_const_nhds.add hη₃_lim).pow 2)
      have hsub := ha.sub hb
      convert hsub using 1
      congr 1; ring
    have h3 := (tendsto_order.1 hdiff).1 0 (by linarith)
    filter_upwards [h1, h2, h3] with n h1n h2n h3n
    exact ⟨h1n.le, h2n.le, by linarith⟩
  -- Combine uniformly over `X ∈ designEvent s B G n`
  filter_upwards [design_clauses12_ident (s := s) hSet hC1 hG1 hG3,
    (design_det (s := s) hSet hC1 hG1 hG3).1,
    gaussian_curv (s := s) hSet hC1 hG1 hG3,
    hnb_ge, hbeta, hmargin] with n
    ⟨hn, hs0_1, hs0_sb, _, _, hB, hδ0, _, hδτ, _, _, hident⟩
    ⟨_, _, _, hdet⟩ hcurv ⟨hW_pos, hb_pos, _⟩ hbn ⟨hη1_le, hη2_le, hmarg⟩
  intro X hX
  let θ := G.truth n X
  have hdetX := hdet X hX
  have hcurvX := hcurv X hX
  obtain ⟨hD1, _, _, _, hD2, _, _, _, hdist, _⟩ := hident X hX.1 hX.2.1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hhD_le : s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) ≤
      η₁ n * θ.betaMin := by
    have hcal0 : 0 ≤ s.calErr θ := Real.sqrt_nonneg _
    have h5 := hdetX.2.2.2.2.2.2.2.2.2.2.2
    have hhD : s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) ≤
        designC5 s B *
          √(((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) / n) := by
      linarith only [h5, hcal0]
    have hll1 : 1 ≤ Real.log (Real.log (Real.exp (Real.exp 1) * n)) :=
      one_le_log_log_exp_exp_mul hn
    have hnum_nn : 0 ≤ (G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n)) := by
      have : (0 : ℝ) ≤ G.s0 n := Nat.cast_nonneg _
      linarith only [this, hll1]
    have hsq_eq : √(((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) / n) =
        √(((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) /
          ((n : ℝ) * G.betaMin n ^ 2)) * G.betaMin n := by
      rw [Real.sqrt_div hnum_nn, Real.sqrt_div hnum_nn, Real.sqrt_mul hn'.le,
        Real.sqrt_sq hb_pos.le]
      field_simp [hb_pos.ne']
    calc s.hD θ B (designKappa s B) (designDelta s G n) (designR s B)
        ≤ designC5 s B *
            (√(((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) /
              ((n : ℝ) * G.betaMin n ^ 2)) * G.betaMin n) := by rwa [← hsq_eq]
      _ = η₁ n * θ.betaMin := by
          change _ = η₁ n * G.betaMin n
          simp only [η₁]; ring
  have hlam_ge : (1 - η₂ n) * (s.α * s.τx ^ 2 / (1 + s.ω * sqNorm θ.β0)) ≤
      lamMin (s.popHess θ θ.supp (s.betaStar θ)) := by
    have hsq_le : sqNorm (G.β0 n) ≤ B ^ 2 := Scales.sqNorm_le_of_sqrt_le' hB
    have hv_le : 1 + s.ω * sqNorm (G.β0 n) ≤ 1 + s.ω * B ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq_le hω.le; linarith only [this]
    have hv_pos : 0 < 1 + s.ω * sqNorm (G.β0 n) := by have := sqNorm_nonneg (G.β0 n); positivity
    have hratio : 1 ≤ (1 + s.ω * B ^ 2) / (1 + s.ω * sqNorm (G.β0 n)) :=
      (one_le_div hv_pos).mpr hv_le
    have hterm : curvC s B * √(((G.s0 n : ℝ) + Real.log n) / n) ≤
        η₂ n * (s.α * s.τx ^ 2 / (1 + s.ω * sqNorm (G.β0 n))) := by
      have heq : η₂ n * (s.α * s.τx ^ 2 / (1 + s.ω * sqNorm (G.β0 n))) =
          curvC s B * √(((G.s0 n : ℝ) + Real.log n) / n) *
            ((1 + s.ω * B ^ 2) / (1 + s.ω * sqNorm (G.β0 n))) := by
        simp only [η₂]
        have hτne : s.τx ≠ 0 := s.τx_pos.ne'
        have hαne : s.α ≠ 0 := hα.ne'
        field_simp [hαne, hτne, hv_pos.ne']
      rw [heq]
      exact le_mul_of_one_le_right (mul_nonneg hcurv0 (Real.sqrt_nonneg _)) hratio
    have h1 := hcurvX.1
    have heq2 : (1 - η₂ n) * (s.α * s.τx ^ 2 / (1 + s.ω * sqNorm (G.β0 n))) =
        s.α * s.τx ^ 2 / (1 + s.ω * sqNorm (G.β0 n)) -
          η₂ n * (s.α * s.τx ^ 2 / (1 + s.ω * sqNorm (G.β0 n))) := by ring
    change (1 - η₂ n) * (s.α * s.τx ^ 2 / (1 + s.ω * sqNorm (G.β0 n))) ≤
      lamMin (s.popHess (G.truth n X) (G.S0 n) (s.betaStar (G.truth n X)))
    linarith only [h1, hterm, heq2]
  exact c2unif_fixed θ hn hs0_1 hs0_sb hB hκ.le hδ0 hδτ.le hD1 hrad hD2 hdist
    hW_pos hε hb_pos hη1_le hη2_le (mul_nonneg hcurv0 (Real.sqrt_nonneg _))
    hmarg hhD_le hlam_ge hcurvX.2 hbn

end C2Verify

/-! ### Verification of all hypotheses of `Problem.capped` and `Problem.regimes`(a) -/

section DeterministicHyp

/-- Every deterministic design sequence `X` eventually in `gaussianEvent s B G n` satisfies all
hypotheses of Theorem `thm:capped` (`Problem.capped`) other than B3 (with `ε / 2` in C2 and
`P.regimesEps` in B4) and all hypotheses of Corollary `cor:regimes`(a) (`Problem.regimes`), with
explicit constants `designKappa s B`, `1 / 2`, `designR s B`, `designR3 s B`, `designCF s B`,
`gaussCR s B CR` and `ε / 2` (`main.tex`, lines 6188--6234).

Status: proved. -/
theorem gaussian_regimes_hyp {s : Scales} {B CR ε : ℝ} {G : GaussProblem}
    (hSet : G.Setting) (hC1 : G.C1 B) (hG1 : G.G1 CR) (hG2 : G.G2 CR) (hG3 : G.G3)
    (hΛ : ∀ᶠ n in atTop, 0 ≤ s.Λ (G.πn n))
    (hB1 : Tendsto (fun n ↦ (G.s0 n : ℝ) * (s.Λ (G.πn n) + Real.log (G.s0 n)) / n) atTop (𝓝 0))
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hW : Tendsto (fun n ↦ G.W s n - Real.log ((G.p n : ℝ) - G.s0 n) -
      Real.log (Real.log ((G.p n : ℝ) - G.s0 n)) / 2) atTop atTop)
    (hs0_o : (fun n ↦ (G.s0 n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) * G.betaMin n ^ 2))
    (hbeta : ∀ᶠ n in atTop,
      (1 + ε) * thr (G.W s n) (Real.log (G.s0 n)) 1 ≤
        (1 / 2) * (s.α * s.τx ^ 2 / (1 + s.ω * sqNorm (G.β0 n))) *
          (n : ℝ) * G.betaMin n ^ 2)
    (X : ∀ n, Matrix (Fin n) (Fin (G.p n)) ℝ)
    (hX : ∀ᶠ n in atTop, X n ∈ gaussianEvent s B G n) :
    let P := G.toProblem X
    let CR' := gaussCR s B CR
    let σLsq : ℕ → ℝ := fun n ↦ s.τx ^ 2 * s.qStar (P.θ n)
    P.A1 ∧ P.A2 ∧ P.B1 s ∧ P.B2 s ∧
    Problem.Slack P.regimesEps ∧ P.B4 s P.regimesEps ∧
    P.C1 B ∧ P.C2 s (ε / 2) ∧
    P.Calibration s B (designKappa s B) (1 / 2) (designR s B) (designR3 s B) (designDelta s G) ∧
    P.E1 s (designCF s B) ∧ P.E2 s ∧ P.E3 s ∧
    Tendsto (fun n ↦ ((P.s0 n : ℝ) + P.sbar n) * Real.log (Real.exp 1 * n) *
      Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ^ 2 / n) atTop (𝓝 0) ∧
    (∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (Real.exp (Real.exp 1) * (n : ℝ))) ≤
        CR' * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) ∧
    (∀ᶠ n in atTop, P.ρ n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ^ 2 ≤ CR') ∧
    (∀ᶠ n in atTop,
      Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) * ((P.s0 n : ℝ) + Real.log n) *
        P.ϑ s n ^ 2 ≤ CR') ∧
    (∀ᶠ n in atTop,
      (P.s0 n : ℝ) * ((P.s0 n : ℝ) + Real.log n) *
        Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR' * n) ∧
    (∀ᶠ n in atTop,
      (P.gPlus s n - P.gMinus s n) * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR') ∧
    (∀ᶠ n in atTop,
      max (s.qStar (P.θ n) - (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n))) 0 *
        Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR' * s.v (s.betaStar (P.θ n))) ∧
    (∀ᶠ n in atTop, 0 ≤ σLsq n) ∧
    (∀ᶠ n in atTop, ∀ s' : ℝ, 0 ≤ s' → 2 * s' * σLsq n < 1 →
      1 / ((P.p n : ℝ) - P.s0 n) *
        ∑ j ∈ (P.θ n).suppᶜ, Real.exp (s' * s.scoreBias (P.θ n) j ^ 2) ≤
      Real.exp CR' * (1 - 2 * s' * σLsq n) ^ (-(1 / 2 : ℝ))) ∧
    (∀ᶠ n in atTop,
      σLsq n ≤ P.gMinus s n * s.qStar (P.θ n) *
        (1 + CR' / Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)))) ∧
    Tendsto (fun n ↦ P.W s n - Real.log ((P.p n : ℝ) - P.s0 n) -
      Real.log (Real.log ((P.p n : ℝ) - P.s0 n)) / 2) atTop atTop := by
  intro P CR' σLsq
  have hB0 : 0 ≤ B := G.B_nonneg_of_C1 hC1
  have hCR_pos : 0 < CR := CR_pos_of_G1 hG1
  have hκ := designKappa_pos s B
  have hdesC0 : 0 ≤ designC s B := designC_nonneg s hB0
  -- Split `X n ∈ gaussianEvent` into `designEvent` and `profileEvent` eventually
  have hX_des : ∀ᶠ n in atTop, X n ∈ designEvent s B G n := by
    filter_upwards [hX, gaussianEvent_eq_inter (s := s) hSet hC1 hG1 hG3] with n hXn heq
    rw [heq] at hXn; exact hXn.1
  have hX_prof : ∀ᶠ n in atTop, X n ∈ profileEvent s n (G.β0 n) := by
    filter_upwards [hX, gaussianEvent_eq_inter (s := s) hSet hC1 hG1 hG3] with n hXn heq
    rw [heq] at hXn; exact hXn.2
  -- Basic conditions from `design_det`, `gaussian_rates`, `gaussian_E3`, `gaussian_C2unif`
  obtain ⟨hA1, hA2, hC1P, hcal, hE1, _⟩ := (design_det (s := s) hSet hC1 hG1 hG3).2 X hX_des
  have hB1P : P.B1 s := ⟨hΛ, hB1⟩
  have hB2P : P.B2 s := (gaussian_rates_b hSet hG1 hG2).2.2 s hΛ X
  have hW_half := eventually_half_log_le_W (s := s) hSet hG1 hG3 hW
  have hE3P : P.E3 s := (gaussian_E3 hSet hC1 hG1 hG2 hG3 hW_half).2 X hX_des
  have hC2unifP : P.C2unif s (ε / 2) := by
    refine ⟨by linarith, by linarith, ?_⟩
    filter_upwards [gaussian_C2unif hSet hC1 hG1 hG3 hΛ hε hs0_o hbeta, hX_des] with n hc hXn
    exact hc (X n) hXn
  have hC2P : P.C2 s (ε / 2) := P.C2_of_unif s (P.W_pos_of_B1 s hB1P) hC2unifP
  -- Inequalities for `CR' = gaussCR s B CR`
  have hCR_2 : 2 * CR ≤ CR' := (le_max_left _ _).trans (le_max_left _ _)
  have hCR_1 : CR ≤ CR' := (by linarith : CR ≤ 2 * CR).trans hCR_2
  have hCR_ϑ : 56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * CR ≤ CR' :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hCR_g : 72 * s.τx ^ 2 * √CR ≤ CR' :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hCR_crit : 72 * √CR ≤ CR' :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hCR_q : designC s B * √CR ≤ CR' :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCR_log3 : Real.log 3 ≤ CR' :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  -- First half of B4
  have hB4_1 : Tendsto (fun n ↦ ((P.s0 n : ℝ) + P.sbar n) * Real.log (Real.exp 1 * n) *
      Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ^ 2 / n) atTop (𝓝 0) := by
    have h := (gaussian_rates_a hSet hG1 hG3).2.2.2.1
    refine h.congr fun n ↦ ?_
    change ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ^ 2 *
        Real.log (Real.exp 1 * n) / n =
      ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * n) *
        Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ^ 2 / n
    ring
  -- Four rate conditions of `Problem.regimes`
  have hrb := (gaussian_rates_b hSet hG1 hG2).1
  have hr1 : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (Real.exp (Real.exp 1) * (n : ℝ))) ≤
        CR' * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) := by
    filter_upwards [hrb, hSet] with n h ⟨_, h2, h3, h4⟩
    have hL1 : 1 ≤ Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) :=
      (log_ep_bounds (lt_of_le_of_lt h2 h3) h4).1
    exact h.1.trans (mul_le_mul_of_nonneg_right hCR_2 (by linarith))
  have hr2 : ∀ᶠ n in atTop,
      P.ρ n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ^ 2 ≤ CR' := by
    filter_upwards [hrb] with n h
    exact h.2.1.trans hCR_1
  have hr3 : ∀ᶠ n in atTop,
      Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) * ((P.s0 n : ℝ) + Real.log n) *
        P.ϑ s n ^ 2 ≤ CR' := by
    filter_upwards [eventually_ge_atTop 1, hSet, hrb, (design_det (s := s) hSet hC1 hG1 hG3).1,
      hX_des] with n hn ⟨_, h2, h3, h4⟩ h ⟨_, _, _, hdet⟩ hXn
    have hL1 : 1 ≤ Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) :=
      (log_ep_bounds (lt_of_le_of_lt h2 h3) h4).1
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hϑ2 : P.ϑ s n ^ 2 ≤ 56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * G.ρ n :=
      (hdet (X n) hXn).2.2.2.2.2.2.2.2.1
    have hS0 : 0 ≤ Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) *
        ((G.s0 n : ℝ) + Real.log n) := by positivity
    calc Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) * ((P.s0 n : ℝ) + Real.log n) *
            P.ϑ s n ^ 2
        ≤ Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) * ((G.s0 n : ℝ) + Real.log n) *
            (56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * G.ρ n) :=
          mul_le_mul_of_nonneg_left hϑ2 hS0
      _ = 56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) *
            (G.ρ n * ((G.s0 n : ℝ) + Real.log n) *
              Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n))) := by ring
      _ ≤ 56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * CR :=
          mul_le_mul_of_nonneg_left h.2.2.1 (by positivity)
      _ ≤ CR' := hCR_ϑ
  have hr4 : ∀ᶠ n in atTop,
      (P.s0 n : ℝ) * ((P.s0 n : ℝ) + Real.log n) *
        Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR' * n := by
    filter_upwards [eventually_ge_atTop 1, hSet, hrb] with n hn ⟨_, h2, h3, h4⟩ h
    have hL1 : 1 ≤ Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) :=
      (log_ep_bounds (lt_of_le_of_lt h2 h3) h4).1
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hle : (G.s0 n : ℝ) * ((G.s0 n : ℝ) + Real.log n) ≤ ((G.s0 n : ℝ) + Real.log n) ^ 2 := by
      nlinarith
    have hL0 : 0 ≤ Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) := by linarith only [hL1]
    calc (P.s0 n : ℝ) * ((P.s0 n : ℝ) + Real.log n) *
            Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
        ≤ ((G.s0 n : ℝ) + Real.log n) ^ 2 *
            Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) :=
          mul_le_mul_of_nonneg_right hle hL0
      _ ≤ CR * n := h.2.2.2.1
      _ ≤ CR' * n := mul_le_mul_of_nonneg_right hCR_1 (Nat.cast_nonneg n)
  -- Slack, B4 and E2 via `regimes_B4_and_E2`
  obtain ⟨hslack, hB4P, hE2P⟩ := P.regimes_B4_and_E2 s hA1 hB4_1 hr1 hr2 hr3
  -- Inactive Gram bounds `τ_x² - δ_D ≤ g⁻ ≤ g⁺ ≤ τ_x² + δ_D` and `δ_D * L ≤ 36 τ_x² √CR`
  have hg_core : ∀ᶠ n in atTop,
      s.τx ^ 2 - designDelta s G n ≤ P.gMinus s n ∧
      P.gPlus s n ≤ s.τx ^ 2 + designDelta s G n ∧
      designDelta s G n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤
        36 * s.τx ^ 2 * √CR := by
    filter_upwards [eventually_ge_atTop 1, hSet, hrb, (design_det (s := s) hSet hC1 hG1 hG3).1,
      hX_des] with n hn ⟨hs0_1, hs0_sb, hsb_p, h2s0_p⟩ h ⟨_, _, hδ_ub, _⟩ hXn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ⟨hL1, _, h2L⟩ := log_ep_bounds (lt_of_le_of_lt hs0_sb hsb_p) h2s0_p
    set L := Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n))
    have hL0 : 0 ≤ L := by linarith
    -- Clause (i) gives `(τ_x² - δ_D) I ⪯ G_U ⪯ (τ_x² + δ_D) I` for all `U ∈ 𝒰`
    have hD1_sym : ∀ U ∈ (P.θ n).calU (P.sbar n), ∀ v : Fin (P.p n) → ℝ, (∀ j ∉ U, v j = 0) →
        (s.τx ^ 2 - designDelta s G n) * sqNorm v ≤ v ⬝ᵥ ((P.θ n).G s *ᵥ v) ∧
          v ⬝ᵥ ((P.θ n).G s *ᵥ v) ≤ (s.τx ^ 2 + designDelta s G n) * sqNorm v := by
      intro U hU v hv
      have hop := hXn.1 U (card_le_designD (X n) hU)
      set w := restr U v
      have hvw : v ⬝ᵥ ((P.θ n).G s *ᵥ v) = w ⬝ᵥ ((P.θ n).Gblk s U U *ᵥ w) :=
        (quad_restr ((P.θ n).G s) hv).symm
      have hsq : sqNorm w = sqNorm v := sqNorm_restr hv
      have hsymm : ((P.θ n).Gblk s U U - s.τx ^ 2 • (1 : Matrix U U ℝ))ᵀ =
          (P.θ n).Gblk s U U - s.τx ^ 2 • 1 := by
        rw [transpose_sub, transpose_smul, transpose_one, Truth.Gblk, transpose_submatrix,
          (P.θ n).G_transpose s]
      have habs : |w ⬝ᵥ (((P.θ n).Gblk s U U - s.τx ^ 2 • 1) *ᵥ w)| ≤
          designDelta s G n * sqNorm w := by
        have hb := abs_bilin_le_opNormSym hsymm w w
        rw [mul_assoc, Real.mul_self_sqrt (sqNorm_nonneg w)] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right hop (sqNorm_nonneg w))
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        ← sqNorm_eq_dot] at habs
      rw [hvw, ← hsq]
      have ⟨hl, hu⟩ := abs_le.mp habs
      exact ⟨by linarith, by linarith⟩
    have hgm_gp := (P.θ n).gMinus_gPlus_D1 s (hs0_1.trans hs0_sb)
      (lt_of_le_of_lt hs0_sb hsb_p) hD1_sym
    -- `δ_D * L ≤ 36 τ_x² √CR`
    have hδL : designDelta s G n * L ≤ 36 * s.τx ^ 2 * √CR := by
      have hrad_le : ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n * L ^ 2 ≤
          4 * CR := by
        have h1 : ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) * L ^ 2 ≤
            2 * (((G.s0 n : ℝ) + G.sbar n) * L ^ 3) := by
          have : 0 ≤ ((G.s0 n : ℝ) + G.sbar n) * L ^ 2 := by positivity
          nlinarith [h2L]
        have h2 : 2 * (((G.s0 n : ℝ) + G.sbar n) * L ^ 3) ≤ 4 * CR * n := by
          linarith [h.2.2.2.2.2]
        rw [div_mul_eq_mul_div, div_le_iff₀ hn']
        linarith
      have hsqrt_mul : √(((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n) * L ≤
          2 * √CR := by
        have hLp0 : 0 ≤ Real.log (Real.exp 1 * G.p n) := by linarith [(log_ep_bounds
          (lt_of_le_of_lt hs0_sb hsb_p) h2s0_p).2.1]
        rw [← Real.sqrt_sq hL0, ← Real.sqrt_mul (by positivity)]
        calc √(((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n * L ^ 2)
            ≤ √(4 * CR) := Real.sqrt_le_sqrt hrad_le
          _ = 2 * √CR := by
              have h4 : √(4 : ℝ) = 2 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
      calc designDelta s G n * L
          ≤ (18 * s.τx ^ 2 * √(((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n)) *
              L := mul_le_mul_of_nonneg_right hδ_ub hL0
        _ = 18 * s.τx ^ 2 *
              (√(((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n) * L) := by ring
        _ ≤ 18 * s.τx ^ 2 * (2 * √CR) :=
            mul_le_mul_of_nonneg_left hsqrt_mul (by positivity)
        _ = 36 * s.τx ^ 2 * √CR := by ring
    exact ⟨hgm_gp.1, hgm_gp.2, hδL⟩
  have hg : ∀ᶠ n in atTop,
      (P.gPlus s n - P.gMinus s n) * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR' := by
    filter_upwards [hg_core, hSet] with n ⟨hgm, hgp, hδL⟩ ⟨_, h2, h3, h4⟩
    have hL0 : 0 ≤ Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) := by
      linarith [(log_ep_bounds (lt_of_le_of_lt h2 h3) h4).1]
    have hdiff : P.gPlus s n - P.gMinus s n ≤ 2 * designDelta s G n := by linarith
    calc (P.gPlus s n - P.gMinus s n) * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
        ≤ (2 * designDelta s G n) * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) :=
          mul_le_mul_of_nonneg_right hdiff hL0
      _ = 2 * (designDelta s G n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) := by ring
      _ ≤ 2 * (36 * s.τx ^ 2 * √CR) := mul_le_mul_of_nonneg_left hδL (by norm_num)
      _ = 72 * s.τx ^ 2 * √CR := by ring
      _ ≤ CR' := hCR_g
  -- Residual-variance bound `hq`
  have hq : ∀ᶠ n in atTop,
      max (s.qStar (P.θ n) - (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n))) 0 *
        Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR' * s.v (s.betaStar (P.θ n)) := by
    filter_upwards [eventually_ge_atTop 1, hSet, hrb, (design_det (s := s) hSet hC1 hG1 hG3).1,
      design_clauses12_ident (s := s) hSet hC1 hG1 hG3, hX_des] with n hn ⟨_, h2, h3, h4⟩ h
      ⟨_, _, _, hdet⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, hident⟩ hXn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hL1 : 1 ≤ Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) :=
      (log_ep_bounds (lt_of_le_of_lt h2 h3) h4).1
    have hL0 : 0 ≤ Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) := by linarith
    have hv_pos : 0 < s.v (s.betaStar (P.θ n)) := s.v_pos _
    let θ := G.truth n (X n)
    have h5 := (hdet (X n) hXn).2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, hdist, _⟩ := hident (X n) hXn.1 hXn.2.1
    have hcal0 : 0 ≤ s.calErr θ := Real.sqrt_nonneg _
    have hhD0 : 0 ≤ s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) :=
      (Real.sqrt_nonneg _).trans hdist
    have hq0 : 0 ≤ |s.qStar θ - (1 - s.α) ^ 2 * s.τx ^ 2 * sqNorm θ.β0| := abs_nonneg _
    have hH0 : 0 ≤ opNormSym (s.popHess θ (G.S0 n) (s.betaStar θ) -
        matchedHess s (restr (G.S0 n) (G.β0 n))) := opNormSym_nonneg _
    have hq_div : |s.qStar θ - (1 - s.α) * s.ω * sqNorm (s.betaStar θ)| /
        s.v (s.betaStar θ) ≤ designC s B * √(((G.s0 n : ℝ) + Real.log n) / n) := by
      linarith only [h5, hcal0, hhD0, hq0, hH0]
    have hmax_le : max (s.qStar (P.θ n) - (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n))) 0 ≤
        designC s B * √(((G.s0 n : ℝ) + Real.log n) / n) * s.v (s.betaStar (P.θ n)) := by
      have habs := (div_le_iff₀ hv_pos).mp hq_div
      exact max_le ((le_abs_self _).trans habs) (by positivity)
    have hsqrt_L : √(((G.s0 n : ℝ) + Real.log n) / n) *
        Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ≤ √CR := by
      rw [← Real.sqrt_sq hL0, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ hn']
      exact h.2.2.2.2.1
    calc max (s.qStar (P.θ n) - (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n))) 0 *
            Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
        ≤ (designC s B * √(((G.s0 n : ℝ) + Real.log n) / n) * s.v (s.betaStar (P.θ n))) *
            Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) :=
          mul_le_mul_of_nonneg_right hmax_le hL0
      _ = designC s B * (√(((G.s0 n : ℝ) + Real.log n) / n) *
            Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n))) * s.v (s.betaStar (P.θ n)) := by ring
      _ ≤ (designC s B * √CR) * s.v (s.betaStar (P.θ n)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_L hdesC0) hv_pos.le
      _ ≤ CR' * s.v (s.betaStar (P.θ n)) := mul_le_mul_of_nonneg_right hCR_q hv_pos.le
  -- Nonnegativity of `q⋆` and `σLsq`
  have hqStar_nn : ∀ n, 0 ≤ s.qStar (P.θ n) := fun n ↦ by
    unfold Scales.qStar
    set v := restr (P.θ n).supp (P.θ n).β0 - s.α • s.betaStar (P.θ n)
    have hz : ∀ j ∉ (P.θ n).supp, extZero v j = 0 := fun j hj ↦ extZero_of_not_mem v hj
    have hquad := quad_restr ((P.θ n).G s) hz
    rw [restr_extZero] at hquad
    rw [Truth.Gblk, hquad]
    exact (P.θ n).dot_G_nonneg s _
  have hσ0 : ∀ᶠ n in atTop, 0 ≤ σLsq n :=
    Eventually.of_forall fun n ↦ mul_nonneg (sq_nonneg s.τx) (hqStar_nn n)
  -- Gaussian score-bias profile `hprof` from `profileEvent_iff_scoreBias`
  have hprof : ∀ᶠ n in atTop, ∀ s' : ℝ, 0 ≤ s' → 2 * s' * σLsq n < 1 →
      1 / ((P.p n : ℝ) - P.s0 n) *
        ∑ j ∈ (P.θ n).suppᶜ, Real.exp (s' * s.scoreBias (P.θ n) j ^ 2) ≤
      Real.exp CR' * (1 - 2 * s' * σLsq n) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [design_clauses12_ident (s := s) hSet hC1 hG1 hG3, hX_des, hX_prof] with n
      ⟨hn, _, _, _, _, _, _, _, _, _, _, hident⟩ hXn hXp
    obtain ⟨_, _, _, _, _, _, _, huniq, _, _⟩ := hident (X n) hXn.1 hXn.2.1
    have hiff := (profileEvent_iff_scoreBias s hn (G.β0 n) (X n) huniq).mp hXp
    intro s' hs' hlt
    have hlt' : 2 * s' * s.τx ^ 2 * s.qStar (G.truth n (X n)) < 1 := by
      change 2 * s' * (s.τx ^ 2 * s.qStar (G.truth n (X n))) < 1 at hlt
      linarith only [hlt]
    have hbound := hiff s' hs' (Or.inr hlt')
    have hsum_eq : ∑ j ∈ (P.θ n).suppᶜ, Real.exp (s' * s.scoreBias (P.θ n) j ^ 2) =
        ∑ j : {j : Fin (G.p n) // j ∉ suppOf (G.β0 n)},
          Real.exp (s' * s.scoreBias ⟨X n, G.β0 n⟩ j.1 ^ 2) := by
      let e : ↥((P.θ n).suppᶜ) ≃ {j : Fin (G.p n) // j ∉ suppOf (G.β0 n)} :=
        { toFun := fun j ↦ ⟨j.1, Finset.mem_compl.mp j.2⟩
          invFun := fun j ↦ ⟨j.1, Finset.mem_compl.mpr j.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Finset.sum_coe_sort ((P.θ n).suppᶜ)]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have h3le : (3 : ℝ) ≤ Real.exp CR' := by
      calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp CR' := Real.exp_le_exp.mpr hCR_log3
    have hrpow_nn : 0 ≤ (1 - 2 * s' * σLsq n) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg (by linarith) _
    rw [hsum_eq]
    have hmul_eq : 2 * s' * s.τx ^ 2 * s.qStar ⟨X n, G.β0 n⟩ = 2 * s' * σLsq n := by
      simp only [σLsq, P, GaussProblem.toProblem, GaussProblem.truth]; ring
    rw [hmul_eq] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right h3le hrpow_nn)
  -- Critical-gain inequality `hcrit`
  have hcrit : ∀ᶠ n in atTop,
      σLsq n ≤ P.gMinus s n * s.qStar (P.θ n) *
        (1 + CR' / Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) := by
    have hL_top : Tendsto (fun n ↦ Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) atTop atTop :=
      Real.tendsto_log_atTop.comp (hA1.2.const_mul_atTop (Real.exp_pos 1))
    filter_upwards [hg_core, hL_top.eventually_ge_atTop (max 1 (72 * √CR))] with n
      ⟨hgm, _, hδL⟩ hLge
    set L := Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
    have hL_pos : 0 < L := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hLge)
    have hL_72 : 72 * √CR ≤ L := (le_max_right _ _).trans hLge
    have hτ2 : 0 < s.τx ^ 2 := pow_pos s.τx_pos 2
    set x := 36 * √CR / L
    have hx0 : 0 ≤ x := by positivity
    have hx_half : x ≤ 1 / 2 := by
      simp only [x]; rw [div_le_iff₀ hL_pos]; linarith
    have hgm_ge : s.τx ^ 2 * (1 - x) ≤ P.gMinus s n := by
      have hδ_le : designDelta s G n ≤ s.τx ^ 2 * x := by
        simp only [x]
        rw [show s.τx ^ 2 * (36 * √CR / L) = 36 * s.τx ^ 2 * √CR / L by ring, le_div_iff₀ hL_pos]
        exact hδL
      linarith only [hgm, hδ_le]
    have h1_le : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
    have hτ_le : s.τx ^ 2 ≤ P.gMinus s n * (1 + CR' / L) := by
      have h2x_le : 2 * x ≤ CR' / L := by
        simp only [x]
        rw [show 2 * (36 * √CR / L) = 72 * √CR / L by ring]
        exact div_le_div_of_nonneg_right hCR_crit hL_pos.le
      have hgm_nn : 0 ≤ P.gMinus s n := (P.θ n).gMinus_nonneg s (P.sbar n)
      calc s.τx ^ 2 = s.τx ^ 2 * 1 := (mul_one _).symm
        _ ≤ s.τx ^ 2 * ((1 - x) * (1 + 2 * x)) := mul_le_mul_of_nonneg_left h1_le hτ2.le
        _ = (s.τx ^ 2 * (1 - x)) * (1 + 2 * x) := by ring
        _ ≤ P.gMinus s n * (1 + 2 * x) := mul_le_mul_of_nonneg_right hgm_ge (by linarith)
        _ ≤ P.gMinus s n * (1 + CR' / L) := mul_le_mul_of_nonneg_left (by linarith) hgm_nn
    calc σLsq n = s.τx ^ 2 * s.qStar (P.θ n) := rfl
      _ ≤ (P.gMinus s n * (1 + CR' / L)) * s.qStar (P.θ n) :=
          mul_le_mul_of_nonneg_right hτ_le (hqStar_nn n)
      _ = P.gMinus s n * s.qStar (P.θ n) * (1 + CR' / L) := by ring
  exact ⟨hA1, hA2, hB1P, hB2P, hslack, hB4P, hC1P, hC2P, hcal, hE1, hE2P, hE3P,
    hB4_1, hr1, hr2, hr3, hr4, hg, hq, hσ0, hprof, hcrit, hW⟩

end DeterministicHyp

/-! ### Corollary `cor:gaussian` (The Gaussian design) -/

section MainCorollary

/-- Corollary `cor:gaussian` (The Gaussian design; Section 4, `main.tex`, lines 1416--1427;
proof in Appendix I, `main.tex`, lines 6172--6240).

Under the standing assumptions `G.Setting` and `G.C1 B`, the rate conditions `G1`--`G3` (with `CR`),
`Λ ≥ 0`, `|S₀|(Λ + log |S₀|)/n → 0`, fixed `ε ∈ (0, 1]`, the addition threshold
`W - log(p - |S₀|) - ½ log log(p - |S₀|) → ∞`, `|S₀| = o(n min_{j ∈ S₀} β₀ⱼ²)`, and
`½ (α τ_x² / (1 + ω ‖β₀‖²)) n min_{j ∈ S₀} β₀ⱼ² ≥ (1 + ε) thr(W, log |S₀|, 1)` eventually:
1. The Borel design events `𝒟_n = gaussianEvent s B G n` satisfy `P{X₀ ∈ 𝒟_n} → 1`.
2. Every sequence of deterministic designs `X` with `X n ∈ 𝒟_n` for all large `n` satisfies all
   hypotheses of Theorem `thm:capped` (`Problem.capped`) other than B3 (with `ε / 2` in C2 and
   `P.regimesEps` in B4) and all hypotheses of Corollary `cor:regimes`(a) (`Problem.regimes`), with
   explicit constants `designKappa s B`, `1 / 2`, `designR s B`, `designR3 s B`, `designCF s B`,
   `gaussCR s B CR` and `ε / 2` depending only on `s`, `B`, `CR` and `ε`.
3. Consequently, `Π(S₀ | Y, Z, 𝒞) →_P 1` under the joint law of `(X₀, ε, E)`: for every `δ > 0`,
   `((designLaw s n (G.p n)).prod (noiseLaw n (G.p n))) {Π(S₀ | Y, Z, 𝒞) < 1 - δ} → 0`.

Status: proved. -/
theorem gaussian_design {s : Scales} {B CR ε : ℝ} {G : GaussProblem}
    (hSet : G.Setting) (hC1 : G.C1 B) (hG1 : G.G1 CR) (hG2 : G.G2 CR) (hG3 : G.G3)
    (hΛ : ∀ᶠ n in atTop, 0 ≤ s.Λ (G.πn n))
    (hB1 : Tendsto (fun n ↦ (G.s0 n : ℝ) * (s.Λ (G.πn n) + Real.log (G.s0 n)) / n) atTop (𝓝 0))
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hW : Tendsto (fun n ↦ G.W s n - Real.log ((G.p n : ℝ) - G.s0 n) -
      Real.log (Real.log ((G.p n : ℝ) - G.s0 n)) / 2) atTop atTop)
    (hs0_o : (fun n ↦ (G.s0 n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) * G.betaMin n ^ 2))
    (hbeta : ∀ᶠ n in atTop,
      (1 + ε) * thr (G.W s n) (Real.log (G.s0 n)) 1 ≤
        (1 / 2) * (s.α * s.τx ^ 2 / (1 + s.ω * sqNorm (G.β0 n))) *
          (n : ℝ) * G.betaMin n ^ 2) :
    (∀ n, MeasurableSet (gaussianEvent s B G n)) ∧
    Tendsto (fun n ↦ designLaw s n (G.p n) (gaussianEvent s B G n)) atTop (𝓝 1) ∧
    (∀ X : ∀ n, Matrix (Fin n) (Fin (G.p n)) ℝ,
      (∀ᶠ n in atTop, X n ∈ gaussianEvent s B G n) →
      let P := G.toProblem X
      let CR' := gaussCR s B CR
      let σLsq : ℕ → ℝ := fun n ↦ s.τx ^ 2 * s.qStar (P.θ n)
      P.A1 ∧ P.A2 ∧ P.B1 s ∧ P.B2 s ∧
      Problem.Slack P.regimesEps ∧ P.B4 s P.regimesEps ∧
      P.C1 B ∧ P.C2 s (ε / 2) ∧
      P.Calibration s B (designKappa s B) (1 / 2) (designR s B) (designR3 s B)
        (designDelta s G) ∧
      P.E1 s (designCF s B) ∧ P.E2 s ∧ P.E3 s ∧
      Tendsto (fun n ↦ ((P.s0 n : ℝ) + P.sbar n) * Real.log (Real.exp 1 * n) *
        Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ^ 2 / n) atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop,
        Real.log (Real.log (Real.exp (Real.exp 1) * (n : ℝ))) ≤
          CR' * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) ∧
      (∀ᶠ n in atTop, P.ρ n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ^ 2 ≤ CR') ∧
      (∀ᶠ n in atTop,
        Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) * ((P.s0 n : ℝ) + Real.log n) *
          P.ϑ s n ^ 2 ≤ CR') ∧
      (∀ᶠ n in atTop,
        (P.s0 n : ℝ) * ((P.s0 n : ℝ) + Real.log n) *
          Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR' * n) ∧
      (∀ᶠ n in atTop,
        (P.gPlus s n - P.gMinus s n) * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR') ∧
      (∀ᶠ n in atTop,
        max (s.qStar (P.θ n) - (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n))) 0 *
          Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR' * s.v (s.betaStar (P.θ n))) ∧
      (∀ᶠ n in atTop, 0 ≤ σLsq n) ∧
      (∀ᶠ n in atTop, ∀ s' : ℝ, 0 ≤ s' → 2 * s' * σLsq n < 1 →
        1 / ((P.p n : ℝ) - P.s0 n) *
          ∑ j ∈ (P.θ n).suppᶜ, Real.exp (s' * s.scoreBias (P.θ n) j ^ 2) ≤
        Real.exp CR' * (1 - 2 * s' * σLsq n) ^ (-(1 / 2 : ℝ))) ∧
      (∀ᶠ n in atTop,
        σLsq n ≤ P.gMinus s n * s.qStar (P.θ n) *
          (1 + CR' / Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)))) ∧
      Tendsto (fun n ↦ P.W s n - Real.log ((P.p n : ℝ) - P.s0 n) -
        Real.log (Real.log ((P.p n : ℝ) - P.s0 n)) / 2) atTop atTop) ∧
    ∀ δ > 0, Tendsto (fun n ↦ ((designLaw s n (G.p n)).prod (noiseLaw n (G.p n)))
      {z | s.posterior (s.data (G.truth n z.1) z.2) (G.πn n)
        (capClass (G.p n) (G.sbar n)) (G.S0 n) < 1 - δ}) atTop (𝓝 0) := by
  obtain ⟨-, h𝒟_compl, h𝒟_one⟩ := gaussianEvent_prob_tendsto (s := s) hSet hC1 hG1 hG3
  have hdet_hyp := fun X hX ↦
    gaussian_regimes_hyp hSet hC1 hG1 hG2 hG3 hΛ hB1 hε hε1 hW hs0_o hbeta X hX
  refine ⟨measurableSet_gaussianEvent s B G, h𝒟_one, hdet_hyp, fun δ hδ ↦ ?_⟩
  refine tendsto_joint_prob_zero_of_designEvent s G (gaussianEvent s B G)
    (measurableSet_gaussianEvent s B G) h𝒟_compl δ fun X hX ↦ ?_
  obtain ⟨hA1, hA2, hB1P, hB2P, -, -, hC1P, hC2P, hcal, hE1, -, hE3P,
    hB4_1, hr1, hr2, hr3, hr4, hg, hq, hσ0, hprof, hcrit, hWP⟩ := hdet_hyp X hX
  exact ((G.toProblem X).regimes s hA1 hA2 hB1P hB2P hB4_1 hC1P hC2P hcal hE1 hE3P
    hr1 hr2 hr3 hr4 hg hq hσ0 hprof).1 hcrit hWP δ hδ

end MainCorollary

end BayesEIVR.AppI
