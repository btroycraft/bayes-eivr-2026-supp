import BayesEIVR.AppF.MainAux2
import BayesEIVR.AppF.MainAux3

/-!
# Strong selection consistency, explicit addition rates, prior schedule, and calibrated design

Paper:
* Section 4 (`thm:capped`, main.tex 1178-1187) and Appendix F (`app:capped`, main.tex 5683-5711):
  Theorem `thm:capped` (Strong selection consistency), formalized as `Problem.capped`;
* Appendix F (`app:capped`, main.tex 5716-5725):
  Corollary `appF:cor:grouped` (Selection under a grouped omission rate), formalized as
  `Problem.capped_grouped`;
* Section 4 (`cor:regimes`, main.tex 1255-1279) and Appendix F (`appF:sec:regimes`,
  main.tex 5727-5786):
  Corollary `cor:regimes` (Explicit addition rates), parts (a) and (b), formalized as
  `Problem.regimes`;
* Section 4 (`cor:schedule`, main.tex 1337-1350) and Appendix D (main.tex 4908-4952):
  Corollary `cor:schedule` (A prior schedule matching regression), formalized as `Problem.schedule`
  (with the post-corollary readings in `Problem.schedule_readings` and the explicit probability
  `Scales.schedulePi` in `AppF/MainAux1.lean`);
* Appendix F (`appF:sec:regimes`, main.tex 5792-5835):
  Lemma `appF:lem:calibrated` (A calibrated design), formalized as `Problem.calibrated_design`.

Helper files:
* `AppF/MainAux1.lean`: exact bound `1 - Π(S₀ | Y, Z, 𝒞) ≤ ∑_{S ∈ 𝒞 \ {S₀}} Π(S)/Π(S₀)`,
  convergence in probability via outer measure (`appF_tendsto_prob_one`), constant `Scales.cappedC`,
  and the prior-schedule helpers (`Scales.scheduleGamma`, `Scales.schedulePi`,
  `Problem.schedule_B1`, `Problem.schedule_readings`).
* `AppF/MainAux2.lean`: the slack `Problem.regimesEps` and verification of B4, E2 and B3 in both
  regimes of Corollary `cor:regimes`.
* `AppF/MainAux3.lean`: fixed-`n` bounds and explicit constants `Scales.calDesignKh`,
  `Scales.calDesignC1`, `Scales.calDesignC2` for Lemma `appF:lem:calibrated`.

Departures from the paper:
* **Explicit constants.** In `Problem.capped_grouped`, `Problem.capped` and `Problem.schedule`, the
  constant `C₀` in B3 is `s.addC0 B κ ε₀ r` (from `AppD/Addsum.lean`) and the failure-probability
  constant `C` is `s.cappedC B κ ε₀ r CF = 259 + exp(s.addC5 B κ ε₀ r CF / 2)`; both are explicit
  closed forms fixed before `P`. In `Problem.calibrated_design`(a), the `O(1/n)` constants are the
  explicit closed forms `s.calDesignC1 B ε₀ r` and `s.calDesignC2 B ε₀ r` (which do not even depend
  on `b`).
* **Convergence in probability.** `Π(S₀ | Y, Z, 𝒞) →_P 1` is formulated via outer measure under
  `noiseLaw`, i.e., `∀ δ > 0, Tendsto (fun n ↦ noiseLaw n (P.p n) {ω | Π(S₀ | Y, Z, 𝒞) < 1 - δ})
  atTop (𝓝 0)`, matching the library's conventions.
* **Corollary `cor:regimes`.** Condition E2 is not assumed separately, since it is implied by the
  rate conditions (via `Problem.regimes_B4_and_E2`). The variance proxy is a sequence `σLsq : ℕ → ℝ`
  with `∀ᶠ n, 0 ≤ σLsq n`, and the profile domain `0 ≤ s' → 2 * s' * σLsq n < 1` uniformly covers
  both `σLsq n > 0` and `σLsq n = 0` (where `(1 - 2 * s' * 0)^{-1/2} = 1`).
* **Corollary `cor:schedule`.** Condition B1 is derived from A1, A2 and `ζ ≤ log(e p)` (as in the
  paper's proof) rather than assumed. The hypothesis `ζ → ∞` is not needed for the corollary itself
  (it is used for the post-corollary readings proved in `Problem.schedule_readings`). The schedule
  is stated via `log((1 - π_n) / π_n) = s.scheduleGamma n (P.p n) (ζ n)` for all large `n`; the
  explicit prior `π_n = s.schedulePi n (P.p n) (ζ n) ∈ (0, 1)` attains this identity at every `n`
  (`Scales.schedulePi_spec`).
* **Lemma `appF:lem:calibrated`.** Part (b) states the hypotheses of Corollary `cor:regimes` for
  every fixed `C_R > 0` (the residual-variance bound `C₁ ρ ≤ C_R` requires `C_R > 0`, which
  Corollary `cor:regimes` already forces from its first rate condition). In the final selection
  claim, E1 is derived with `C_F = 0` from `L_j = 0`, so it is not listed among the remaining
  hypotheses.
-/

open MeasureTheory Matrix Filter Topology Asymptotics

namespace BayesEIVR

namespace Problem

variable (P : Problem) (s : Scales)

/-- Corollary `appF:cor:grouped` (Selection under a grouped omission rate; Appendix F,
main.tex 5716-5725). Under A0 (`𝒞 = capClass`), A1-A2, B1-B4 (with `C₀ = s.addC0 B κ ε₀ r` in
B3), C1, Condition `cond:calibration`, E1-E3, and a grouping `g` with `max_k log |𝒫_k| = o(W)`
satisfying the grouped omission rate `appE:eq:grouped` at margin `ε ∈ (0, 1]` for all large `n`,
there are events `E_n` and a deterministic sequence `d_n → 0` such that, for all large `n`,
`P₀{E_nᶜ} ≤ C(1/log n + e^{-Ω/2} + e^{-W^{1/2}/2})` with `C = s.cappedC B κ ε₀ r CF`, and on `E_n`,
`1 - Π(S₀ | Y, Z, 𝒞) ≤ ∑_{S ∈ 𝒞 \ {S₀}} Π(S | Y, Z)/Π(S₀ | Y, Z) ≤ d_n`.
In particular `Π(S₀ | Y, Z, 𝒞) →_P 1`.

Status: proved. -/
theorem capped_grouped {B κ ε₀ r r₃ CF ε : ℝ} {δD εadd : ℕ → ℝ}
    {ι : Type} [DecidableEq ι] (g : ∀ n, Finset (Fin (P.p n)) → ι)
    (hA1 : P.A1) (hA2 : P.A2) (hB1 : P.B1 s) (hB2 : P.B2 s)
    (hB3 : P.B3 s κ B ε₀ r CF εadd (s.addC0 B κ ε₀ r))
    (hslack : Slack εadd) (hB4 : P.B4 s εadd)
    (hC1 : P.C1 B) (hcal : P.Calibration s B κ ε₀ r r₃ δD)
    (hE1 : P.E1 s CF) (hE2 : P.E2 s) (hE3 : P.E3 s)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hmax : (fun n ↦ (P.θ n).maxLogGroups (g n)) =o[atTop] P.W s)
    (hgroup : ∀ᶠ n in atTop, s.GroupedAt (P.θ n) (P.W s n) ε (g n)) :
    ∃ (E : ∀ n, Set (Noise n (P.p n))) (d : ℕ → ℝ),
      Tendsto d atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,
        noiseLaw n (P.p n) (E n)ᶜ ≤ ENNReal.ofReal
          (s.cappedC B κ ε₀ r CF *
            (1 / Real.log n +
              Real.exp (-P.Omega s κ B ε₀ r CF εadd (s.addC0 B κ ε₀ r) n / 2) +
              Real.exp (-√(P.W s n) / 2))) ∧
        ∀ ω ∈ E n,
          1 - s.posterior (s.data (P.θ n) ω) (P.πn n)
              (capClass (P.p n) (P.sbar n)) (P.θ n).supp ≤
            ∑ S ∈ (capClass (P.p n) (P.sbar n)).erase (P.θ n).supp,
              s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ S /
                s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ (P.θ n).supp ∧
          ∑ S ∈ (capClass (P.p n) (P.sbar n)).erase (P.θ n).supp,
              s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ S /
                s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ (P.θ n).supp ≤ d n) ∧
      ∀ δ > 0, Tendsto (fun n ↦ noiseLaw n (P.p n)
        {ω | s.posterior (s.data (P.θ n) ω) (P.πn n)
          (capClass (P.p n) (P.sbar n)) (P.θ n).supp < 1 - δ}) atTop (𝓝 0) := by
  obtain ⟨a, b, ha, hb, hom⟩ :=
    Problem.omission_sum s B κ ε₀ r r₃ CF P δD hA1 hA2 hC1 hcal hE1 hB1 hB2 hE3
  obtain ⟨E', -, hE'⟩ := hom ι g ε εadd hε hε1 hslack hB4.2 hmax hgroup
  obtain ⟨C₀, c₅, Cadd, hC₀, hc₅, hCadd, hadd⟩ := Problem.addsum s B κ ε₀ r r₃ CF
  subst hC₀; subst hc₅; subst hCadd
  obtain ⟨Eadd, hEadd_sub, hEadd_prob, hEadd_b, hEadd_c⟩ :=
    hadd P δD εadd hA1 hA2 hC1 hcal hE1 hE2 hslack hB4.1
  obtain ⟨hε₀, -, hr, -, hD1, hD23⟩ := hcal
  have hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r := hD23.mono fun _ h ↦ h.1
  have hgeo := eventually_geoHyp hA1 hA2 hC1 hD1 hr hε₀ hD2
  set C₀ := s.addC0 B κ ε₀ r
  set c₅ := s.addC5 B κ ε₀ r CF
  set Ω := P.Omega s κ B ε₀ r CF εadd C₀
  set E : ∀ n, Set (Noise n (P.p n)) := fun n ↦ E' n ∩ Eadd n
  set d : ℕ → ℝ := fun n ↦ (1 + a n) * (1.6 * Real.exp (-((Ω n - c₅) / 2))) + b n
  have hΩ_sub : Tendsto (fun n ↦ Ω n - c₅) atTop atTop := by
    simpa [sub_eq_add_neg] using hB3.atTop_add (tendsto_const_nhds (x := -c₅))
  have hΩ_exp : Tendsto (fun n ↦ Real.exp (-((Ω n - c₅) / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hΩ_sub.atTop_div_const two_pos))
  have hd : Tendsto d atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ 1 + a n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ha
    have h2 : Tendsto (fun n ↦ 1.6 * Real.exp (-((Ω n - c₅) / 2))) atTop (𝓝 0) := by
      simpa using hΩ_exp.const_mul (1.6 : ℝ)
    simpa [d] using (h1.mul h2).add hb
  have hΩ_ge : ∀ᶠ n in atTop, c₅ + 2 ≤ Ω n := hB3.eventually_ge_atTop (c₅ + 2)
  have ha_ge : ∀ᶠ n in atTop, 0 ≤ 1 + a n :=
    (ha.eventually (Ici_mem_nhds (by norm_num : (-1 : ℝ) < 0))).mono fun _ h ↦ by linarith
  have hev : ∀ᶠ n in atTop,
      noiseLaw n (P.p n) (E n)ᶜ ≤ ENNReal.ofReal
        (s.cappedC B κ ε₀ r CF *
          (1 / Real.log n + Real.exp (-Ω n / 2) + Real.exp (-√(P.W s n) / 2))) ∧
      ∀ ω ∈ E n,
        1 - s.posterior (s.data (P.θ n) ω) (P.πn n)
            (capClass (P.p n) (P.sbar n)) (P.θ n).supp ≤
          ∑ S ∈ (capClass (P.p n) (P.sbar n)).erase (P.θ n).supp,
            s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ S /
              s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ (P.θ n).supp ∧
        ∑ S ∈ (capClass (P.p n) (P.sbar n)).erase (P.θ n).supp,
            s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ S /
              s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ (P.θ n).supp ≤ d n := by
    filter_upwards [hE', hEadd_prob, hEadd_b, hEadd_c, hgeo, hΩ_ge, ha_ge, hA1.1,
      eventually_ge_atTop 2] with n hEn hprob_add hb_add hc_add hgn hΩn han hA hn2
    constructor
    · have hcompl : (E n)ᶜ = (E' n)ᶜ ∪ (Eadd n)ᶜ := Set.compl_inter (E' n) (Eadd n)
      have hlog0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have h1nn : 0 ≤ 183 * (1 / Real.log n + Real.exp (-√(P.W s n) / 2)) := by positivity
      have h2nn : 0 ≤ (76 + Real.exp (c₅ / 2)) * (1 / Real.log n + Real.exp (-Ω n / 2)) := by
        positivity
      calc noiseLaw n (P.p n) (E n)ᶜ
          = noiseLaw n (P.p n) ((E' n)ᶜ ∪ (Eadd n)ᶜ) := by rw [hcompl]
        _ ≤ noiseLaw n (P.p n) (E' n)ᶜ + noiseLaw n (P.p n) (Eadd n)ᶜ := measure_union_le _ _
        _ ≤ ENNReal.ofReal (183 * (1 / Real.log n + Real.exp (-√(P.W s n) / 2))) +
            ENNReal.ofReal ((76 + Real.exp (c₅ / 2)) * (1 / Real.log n + Real.exp (-Ω n / 2))) :=
            add_le_add hEn.1 hprob_add
        _ = ENNReal.ofReal (183 * (1 / Real.log n + Real.exp (-√(P.W s n) / 2)) +
            (76 + Real.exp (c₅ / 2)) * (1 / Real.log n + Real.exp (-Ω n / 2))) :=
            (ENNReal.ofReal_add h1nn h2nn).symm
        _ ≤ ENNReal.ofReal (s.cappedC B κ ε₀ r CF *
            (1 / Real.log n + Real.exp (-Ω n / 2) + Real.exp (-√(P.W s n) / 2))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hdiff : s.cappedC B κ ε₀ r CF *
                (1 / Real.log n + Real.exp (-Ω n / 2) + Real.exp (-√(P.W s n) / 2)) -
                (183 * (1 / Real.log n + Real.exp (-√(P.W s n) / 2)) +
                  (76 + Real.exp (c₅ / 2)) * (1 / Real.log n + Real.exp (-Ω n / 2))) =
                183 * Real.exp (-Ω n / 2) +
                  (76 + Real.exp (c₅ / 2)) * Real.exp (-√(P.W s n) / 2) := by
              unfold Scales.cappedC; simp only [c₅]; ring
            have hpos1 : 0 ≤ 183 * Real.exp (-Ω n / 2) := by positivity
            have hpos2 : 0 ≤ (76 + Real.exp (c₅ / 2)) * Real.exp (-√(P.W s n) / 2) := by
              positivity
            linarith only [hdiff, hpos1, hpos2]
    · intro ω hω
      obtain ⟨hω', hωa⟩ := hω
      have hn : 0 < n := by omega
      have hS0 : (P.θ n).supp ∈ capClass (P.p n) (P.sbar n) := by
        simp only [capClass, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hA.2.1
      refine ⟨s.one_sub_posterior_le_sum_odds hn (s.data (P.θ n) ω) (P.πn n)
        (capClass (P.p n) (P.sbar n)) hS0, ?_⟩
      have hsum_le :
          ∑ A ∈ (P.θ n).addSets (P.sbar n),
              Real.exp (εadd n / 2 * (n * s.gain (P.θ n) (s.data (P.θ n) ω) A)) *
                (s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ ((P.θ n).supp ∪ A) /
                  s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ (P.θ n).supp) ≤
            ∑ A ∈ (P.θ n).addSets (P.sbar n),
              P.addR s B κ ε₀ r εadd n (s.data (P.θ n) ω) A := by
        refine Finset.sum_le_sum fun A hA' ↦ ?_
        obtain ⟨hAsub, hA1', hAs⟩ := Truth.mem_addSets.1 hA'
        have hAdisj : Disjoint A (P.θ n).supp :=
          Finset.disjoint_left.2 fun j hj hjS ↦ (Finset.mem_compl.1 (hAsub hj)) hjS
        rw [← Problem.addMinJ hgn ((hEadd_sub n).1 hωa) hA']
        exact hb_add ω hωa A hAdisj hA1' hAs Finset.univ (Finset.mem_univ _) (Finset.mem_univ _)
      have hsum_all := hsum_le.trans (hc_add hΩn ω hωa).1
      exact (hEn.2 ω hω').trans (add_le_add (mul_le_mul_of_nonneg_left hsum_all han) le_rfl)
  set f : ℕ → ℝ := fun n ↦ s.cappedC B κ ε₀ r CF *
    (1 / Real.log n + Real.exp (-Ω n / 2) + Real.exp (-√(P.W s n) / 2))
  have hf : Tendsto f atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / Real.log n) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n ↦ Real.exp (-Ω n / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp hB3).atBot_div_const two_pos)
    have hW_top : Tendsto (P.W s) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_
        ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos)
      filter_upwards [hB1.1] with n hΛ
      simp only [Function.comp_apply, Problem.W]
      linarith
    have h3 : Tendsto (fun n ↦ Real.exp (-√(P.W s n) / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp hW_top)).atBot_div_const
          two_pos)
    simpa [f] using ((h1.add h2).add h3).const_mul (s.cappedC B κ ε₀ r CF)
  refine ⟨E, d, hd, hev, appF_tendsto_prob_one P s E f d hf hd (hev.mono fun _ h ↦ h.1)
    (hev.mono fun _ h ω hω ↦ (h.2 ω hω).1.trans (h.2 ω hω).2)⟩

/-- Theorem `thm:capped` (Strong selection consistency; Section 4, main.tex 1178-1187; proof in
Appendix F, main.tex 5693-5711). Assume A0 (`𝒞 = capClass`), A1-A2, B1-B4 (with
`C₀ = s.addC0 B κ ε₀ r` in B3), C1-C2, Condition `cond:calibration`, and E1-E3. Then there are
events `E_n` and a deterministic sequence `d_n → 0` such that, for all large `n`,
`P₀{E_nᶜ} ≤ C(1/log n + e^{-Ω/2} + e^{-W^{1/2}/2})` with `C = s.cappedC B κ ε₀ r CF`, and on `E_n`,
`1 - Π(S₀ | Y, Z, 𝒞) ≤ ∑_{S ∈ 𝒞 \ {S₀}} Π(S | Y, Z)/Π(S₀ | Y, Z) ≤ d_n`.
In particular `Π(S₀ | Y, Z, 𝒞) →_P 1`.

Status: proved. -/
theorem capped {B κ ε₀ r r₃ CF ε : ℝ} {δD εadd : ℕ → ℝ}
    (hA1 : P.A1) (hA2 : P.A2) (hB1 : P.B1 s) (hB2 : P.B2 s)
    (hB3 : P.B3 s κ B ε₀ r CF εadd (s.addC0 B κ ε₀ r))
    (hslack : Slack εadd) (hB4 : P.B4 s εadd)
    (hC1 : P.C1 B) (hC2 : P.C2 s ε) (hcal : P.Calibration s B κ ε₀ r r₃ δD)
    (hE1 : P.E1 s CF) (hE2 : P.E2 s) (hE3 : P.E3 s) :
    ∃ (E : ∀ n, Set (Noise n (P.p n))) (d : ℕ → ℝ),
      Tendsto d atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,
        noiseLaw n (P.p n) (E n)ᶜ ≤ ENNReal.ofReal
          (s.cappedC B κ ε₀ r CF *
            (1 / Real.log n +
              Real.exp (-P.Omega s κ B ε₀ r CF εadd (s.addC0 B κ ε₀ r) n / 2) +
              Real.exp (-√(P.W s n) / 2))) ∧
        ∀ ω ∈ E n,
          1 - s.posterior (s.data (P.θ n) ω) (P.πn n)
              (capClass (P.p n) (P.sbar n)) (P.θ n).supp ≤
            ∑ S ∈ (capClass (P.p n) (P.sbar n)).erase (P.θ n).supp,
              s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ S /
                s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ (P.θ n).supp ∧
          ∑ S ∈ (capClass (P.p n) (P.sbar n)).erase (P.θ n).supp,
              s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ S /
                s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ (P.θ n).supp ≤ d n) ∧
      ∀ δ > 0, Tendsto (fun n ↦ noiseLaw n (P.p n)
        {ω | s.posterior (s.data (P.θ n) ω) (P.πn n)
          (capClass (P.p n) (P.sbar n)) (P.θ n).supp < 1 - δ}) atTop (𝓝 0) := by
  have hcal' := hcal
  obtain ⟨hε₀, -, hr, -, hD1, hD23⟩ := hcal'
  obtain ⟨hcount, -, hmax⟩ :=
    P.count s hA1 hC1 hε₀ hr hD1 (hD23.mono fun _ h ↦ h.1) hB1.1 hC2
  exact P.capped_grouped s (ε := ε / 2) (P.countGrouping s B κ ε₀ r ε) hA1 hA2 hB1 hB2 hB3
    hslack hB4 hC1 hcal hE1 hE2 hE3 (by linarith [hC2.1]) (by linarith [hC2.2.1]) hmax
    (hcount.mono fun _ h ↦ h.1)

/-- Corollary `cor:regimes` (Explicit addition rates; Section 4, main.tex 1255-1279; proof in
Appendix F, main.tex 5727-5786). Assume the conditions of Theorem `thm:capped` other than B3 and
the second half of B4 (E2 is derived), with `ε_add = 1/log{e(p - |S₀|)}` in the first half of B4,
together with the four rate conditions, the near-scalar inactive Gram and residual-variance
conditions, and the Gaussian score-bias profile with variance proxy `σ_L² ≥ 0`.
(a) *Critical gain:* if `σ_L² ≤ g⁻ q⋆ (1 + C_R / log{e(p - |S₀|)})`, then
`W - log(p - |S₀|) - ½ log log(p - |S₀|) → ∞` implies `Π(S₀ | Y, Z, 𝒞) →_P 1`.
(b) *Subcritical gain:* if `σ_L² ≤ g⁻ q⋆ - η` for a fixed `η > 0`, then
`W - log(p - |S₀|) → ∞` implies `Π(S₀ | Y, Z, 𝒞) →_P 1`.

Status: proved. -/
theorem regimes {B κ ε₀ r r₃ CF ε CR : ℝ} {δD σLsq : ℕ → ℝ}
    (hA1 : P.A1) (hA2 : P.A2) (hB1 : P.B1 s) (hB2 : P.B2 s)
    (hB4_1 : Tendsto (fun n ↦ ((P.s0 n : ℝ) + P.sbar n) * Real.log (Real.exp 1 * n) *
      Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ^ 2 / n) atTop (𝓝 0))
    (hC1 : P.C1 B) (hC2 : P.C2 s ε) (hcal : P.Calibration s B κ ε₀ r r₃ δD)
    (hE1 : P.E1 s CF) (hE3 : P.E3 s)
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
      Real.exp CR * (1 - 2 * s' * σLsq n) ^ (-(1 / 2 : ℝ))) :
    -- (a) Critical gain
    ((∀ᶠ n in atTop,
        σLsq n ≤ P.gMinus s n * s.qStar (P.θ n) *
          (1 + CR / Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)))) →
      Tendsto (fun n ↦ P.W s n - Real.log ((P.p n : ℝ) - P.s0 n) -
        Real.log (Real.log ((P.p n : ℝ) - P.s0 n)) / 2) atTop atTop →
      ∀ δ > 0, Tendsto (fun n ↦ noiseLaw n (P.p n)
        {ω | s.posterior (s.data (P.θ n) ω) (P.πn n)
          (capClass (P.p n) (P.sbar n)) (P.θ n).supp < 1 - δ}) atTop (𝓝 0)) ∧
    -- (b) Subcritical gain
    (∀ η : ℝ, 0 < η →
      (∀ᶠ n in atTop, σLsq n ≤ P.gMinus s n * s.qStar (P.θ n) - η) →
      Tendsto (fun n ↦ P.W s n - Real.log ((P.p n : ℝ) - P.s0 n)) atTop atTop →
      ∀ δ > 0, Tendsto (fun n ↦ noiseLaw n (P.p n)
        {ω | s.posterior (s.data (P.θ n) ω) (P.πn n)
          (capClass (P.p n) (P.sbar n)) (P.θ n).supp < 1 - δ}) atTop (𝓝 0)) := by
  obtain ⟨hslack, hB4, hE2⟩ := P.regimes_B4_and_E2 s hA1 hB4_1 hr1 hr2 hr3
  constructor
  · intro hcrit hW
    have hB3 := P.regimes_B3_crit s hA1 hA2 hC1 hcal hE1 hE2 hr1 hr2 hr3 hr4 hg hq hσ0 hprof
      hcrit hW
    obtain ⟨_, _, _, _, hprob⟩ :=
      P.capped s hA1 hA2 hB1 hB2 hB3 hslack hB4 hC1 hC2 hcal hE1 hE2 hE3
    exact hprob
  · intro η hη hsub hW
    have hB3 := P.regimes_B3_sub s hA1 hA2 hC1 hcal hE1 hE2 hr1 hr2 hr3 hr4 hg hq hσ0 hprof
      hη hsub hW
    obtain ⟨_, _, _, _, hprob⟩ :=
      P.capped s hA1 hA2 hB1 hB2 hB3 hslack hB4 hC1 hC2 hcal hE1 hE2 hE3
    exact hprob

/-- Corollary `cor:schedule` (A prior schedule matching regression; Section 4, main.tex 1337-1350;
proof in Appendix D, main.tex 4908-4952). For the prior schedule
`log((1 - π_n) / π_n) = max{-log(√(2π) σ τ_β), log p + ½ log log(e p) - ½ log n + ζ}`
(attained by `s.schedulePi n (P.p n) (ζ n) ∈ (0, 1)`) with `ζ ≤ log(e p)`:
`Λ ≥ 0`, and when the second branch is active
`W = log p + ½ log log(e p) + ζ + log(√(2π) σ τ_β)`; moreover, under the conditions of Theorem
`thm:capped` other than B3 (B1 is derived), the full conclusion of Theorem `thm:capped` holds
whenever `ζ + ½ log log(e p) - (φ - 1) log{(p - |S₀|) log n} - (C₀ / ε_add)(|S₀| + log n)
{ϑ² + (|S₀| + log(np)) / n} → ∞`. (The post-corollary readings are in `Problem.schedule_readings`.)

Status: proved. -/
theorem schedule {B κ ε₀ r r₃ CF ε : ℝ} {δD εadd ζ : ℕ → ℝ}
    (hA1 : P.A1) (hA2 : P.A2) (hB2 : P.B2 s) (hslack : Slack εadd) (hB4 : P.B4 s εadd)
    (hC1 : P.C1 B) (hC2 : P.C2 s ε) (hcal : P.Calibration s B κ ε₀ r r₃ δD)
    (hE1 : P.E1 s CF) (hE2 : P.E2 s) (hE3 : P.E3 s)
    (hζ_le : ∀ᶠ n in atTop, ζ n ≤ Real.log (Real.exp 1 * P.p n))
    (hπ : ∀ᶠ n in atTop, Real.log ((1 - P.πn n) / P.πn n) = s.scheduleGamma n (P.p n) (ζ n))
    (hgain : Tendsto (fun n ↦ ζ n + Real.log (Real.log (Real.exp 1 * P.p n)) / 2 -
      (P.gainExp s κ B ε₀ r CF εadd n - 1) * Real.log (((P.p n : ℝ) - P.s0 n) * Real.log n) -
      s.addC0 B κ ε₀ r / εadd n * ((P.s0 n : ℝ) + Real.log n) *
        (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n)) atTop atTop) :
    (∀ᶠ n in atTop, 0 ≤ s.Λ (P.πn n)) ∧
    (∀ᶠ n in atTop,
      -Real.log (Real.sqrt (2 * Real.pi) * s.σ * s.τβ) ≤
          Real.log (P.p n) + Real.log (Real.log (Real.exp 1 * P.p n)) / 2 -
            Real.log n / 2 + ζ n →
        P.W s n = Real.log (P.p n) + Real.log (Real.log (Real.exp 1 * P.p n)) / 2 + ζ n +
          Real.log (Real.sqrt (2 * Real.pi) * s.σ * s.τβ)) ∧
    ∃ (E : ∀ n, Set (Noise n (P.p n))) (d : ℕ → ℝ),
      Tendsto d atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,
        noiseLaw n (P.p n) (E n)ᶜ ≤ ENNReal.ofReal
          (s.cappedC B κ ε₀ r CF *
            (1 / Real.log n +
              Real.exp (-P.Omega s κ B ε₀ r CF εadd (s.addC0 B κ ε₀ r) n / 2) +
              Real.exp (-√(P.W s n) / 2))) ∧
        ∀ ω ∈ E n,
          1 - s.posterior (s.data (P.θ n) ω) (P.πn n)
              (capClass (P.p n) (P.sbar n)) (P.θ n).supp ≤
            ∑ S ∈ (capClass (P.p n) (P.sbar n)).erase (P.θ n).supp,
              s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ S /
                s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ (P.θ n).supp ∧
          ∑ S ∈ (capClass (P.p n) (P.sbar n)).erase (P.θ n).supp,
              s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ S /
                s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ (P.θ n).supp ≤ d n) ∧
      ∀ δ > 0, Tendsto (fun n ↦ noiseLaw n (P.p n)
        {ω | s.posterior (s.data (P.θ n) ω) (P.πn n)
          (capClass (P.p n) (P.sbar n)) (P.θ n).supp < 1 - δ}) atTop (𝓝 0) := by
  have hB1 : P.B1 s := P.schedule_B1 s hA1 hA2 hπ hζ_le
  set c := Real.log (Real.sqrt (2 * Real.pi) * s.σ * s.τβ)
  have hB3 : P.B3 s κ B ε₀ r CF εadd (s.addC0 B κ ε₀ r) := by
    refine tendsto_atTop_mono' atTop ?_ (hgain.atTop_add (tendsto_const_nhds (x := c)))
    filter_upwards [hπ, hA1.1] with n hπn hA
    have hWle := (s.schedule_W_facts hπn).2.2.1
    have hps0 : (0 : ℝ) < (P.p n : ℝ) - P.s0 n := by
      have : (P.s0 n : ℝ) < P.p n := by exact_mod_cast lt_of_le_of_lt hA.2.1 hA.2.2.1
      linarith
    have hlog_le : Real.log ((P.p n : ℝ) - P.s0 n) ≤ Real.log (P.p n) :=
      Real.log_le_log hps0 (by linarith [Nat.cast_nonneg (α := ℝ) (P.s0 n)])
    change _ + c ≤ P.Omega s κ B ε₀ r CF εadd (s.addC0 B κ ε₀ r) n
    unfold Omega Problem.W
    linarith
  exact ⟨hπ.mono fun _ hn ↦ (s.schedule_W_facts hn).1,
    hπ.mono fun _ hn ↦ (s.schedule_W_facts hn).2.2.2,
    P.capped s hA1 hA2 hB1 hB2 hB3 hslack hB4 hC1 hC2 hcal hE1 hE2 hE3⟩

/-- Lemma `appF:lem:calibrated` (A calibrated design; Appendix F, main.tex 5792-5835).
Assume A1, A2, C1 and Condition `cond:calibration`, and suppose that for all large `n`,
`G_U = τ_x² I` for every `U ∈ 𝒰` and `‖β₀‖ ≥ b` for a fixed `b > 0`. Then for all large `n`:
(a) the residual-variance ratio is `1 + O(1/n)` (with explicit constant `s.calDesignC1 B ε₀ r`),
and the ratio of score variance to working curvature at `g = τ_x²` differs from
`1 - α(1 - α)ω‖β⋆‖² / v(β⋆)` by at most `s.calDesignC2 B ε₀ r / n` and is at most
`1 - α(1 - α)ω b² / {8[1 + ω(B + r)²]}`;
(b) `ϑ = 0`, `L_j = 0` for every `j ∉ S₀`, `g⁻ = g⁺ = τ_x²`, and for every fixed `C_R > 0`, the
hypotheses of Corollary `cor:regimes` on `g±`, on the residual variance, on the Gaussian profile
with `σ_L = 0`, on `ϑ`, and of part (b) with `η = τ_x⁴ (1 - α)² b² / 4` all hold.
Consequently, under the remaining hypotheses of Corollary `cor:regimes`, `W - log(p - |S₀|) → ∞`
implies `Π(S₀ | Y, Z, 𝒞) →_P 1`.

Status: proved. -/
theorem calibrated_design {B κ ε₀ r r₃ b : ℝ} {δD : ℕ → ℝ}
    (hA1 : P.A1) (hA2 : P.A2) (hC1 : P.C1 B) (hcal : P.Calibration s B κ ε₀ r r₃ δD)
    (hG : ∀ᶠ n in atTop, ∀ U ∈ (P.θ n).calU (P.sbar n),
      (P.θ n).Gblk s U U = s.τx ^ 2 • (1 : Matrix U U ℝ))
    (hb : 0 < b) (hβb : ∀ᶠ n in atTop, b ≤ √(sqNorm (P.θ n).β0)) :
    -- (a)
    (∀ᶠ n in atTop,
      |(1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) /
          s.v (s.betaStar (P.θ n)) - 1| ≤ s.calDesignC1 B ε₀ r / n ∧
      |(s.α * s.ω * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) +
          s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))) * s.τx ^ 2) /
        (s.v (s.betaStar (P.θ n)) * (s.α ^ 2 * s.τx ^ 2 + s.α * s.ω) +
          s.ω * ((1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n)) - s.qStar (P.θ n))) -
        (1 - s.α * (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n)) / s.v (s.betaStar (P.θ n)))| ≤
        s.calDesignC2 B ε₀ r / n ∧
      (s.α * s.ω * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) +
          s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))) * s.τx ^ 2) /
        (s.v (s.betaStar (P.θ n)) * (s.α ^ 2 * s.τx ^ 2 + s.α * s.ω) +
          s.ω * ((1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n)) - s.qStar (P.θ n))) ≤
        1 - s.α * (1 - s.α) * s.ω * b ^ 2 / (8 * (1 + s.ω * (B + r) ^ 2))) ∧
    -- (b)
    (∀ᶠ n in atTop,
      P.ϑ s n = 0 ∧
      (∀ j ∉ (P.θ n).supp, s.scoreBias (P.θ n) j = 0) ∧
      P.gMinus s n = s.τx ^ 2 ∧
      P.gPlus s n = s.τx ^ 2 ∧
      0 ≤ P.gMinus s n * s.qStar (P.θ n) - s.τx ^ 4 * (1 - s.α) ^ 2 * b ^ 2 / 4) ∧
    (∀ CR : ℝ, 0 < CR →
      (∀ᶠ n in atTop,
        (P.gPlus s n - P.gMinus s n) * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR) ∧
      (∀ᶠ n in atTop,
        max (s.qStar (P.θ n) - (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n))) 0 *
          Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR * s.v (s.betaStar (P.θ n))) ∧
      (∀ᶠ n in atTop, ∀ s' : ℝ, 0 ≤ s' → 2 * s' * (0 : ℝ) < 1 →
        1 / ((P.p n : ℝ) - P.s0 n) *
          ∑ j ∈ (P.θ n).suppᶜ, Real.exp (s' * s.scoreBias (P.θ n) j ^ 2) ≤
        Real.exp CR * (1 - 2 * s' * (0 : ℝ)) ^ (-(1 / 2 : ℝ))) ∧
      (∀ᶠ n in atTop,
        Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) * ((P.s0 n : ℝ) + Real.log n) *
          P.ϑ s n ^ 2 ≤ CR)) ∧
    -- Consequently, under the remaining hypotheses of Corollary `cor:regimes`
    (∀ {ε CR : ℝ}, P.B1 s → P.B2 s →
      Tendsto (fun n ↦ ((P.s0 n : ℝ) + P.sbar n) * Real.log (Real.exp 1 * n) *
        Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ^ 2 / n) atTop (𝓝 0) →
      P.C2 s ε → P.E3 s →
      (∀ᶠ n : ℕ in atTop,
        Real.log (Real.log (Real.exp (Real.exp 1) * (n : ℝ))) ≤
          CR * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) →
      (∀ᶠ n in atTop, P.ρ n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ^ 2 ≤ CR) →
      (∀ᶠ n in atTop,
        (P.s0 n : ℝ) * ((P.s0 n : ℝ) + Real.log n) *
          Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR * n) →
      Tendsto (fun n ↦ P.W s n - Real.log ((P.p n : ℝ) - P.s0 n)) atTop atTop →
      ∀ δ > 0, Tendsto (fun n ↦ noiseLaw n (P.p n)
        {ω | s.posterior (s.data (P.θ n) ω) (P.πn n)
          (capClass (P.p n) (P.sbar n)) (P.θ n).supp < 1 - δ}) atTop (𝓝 0)) := by
  have hcal' := hcal
  obtain ⟨hε₀, -, hr, -, ⟨hκ, hD1ev⟩, hD23⟩ := hcal
  have hB0 : 0 ≤ B := by obtain ⟨n, hn⟩ := hC1.exists; exact (Real.sqrt_nonneg _).trans hn
  have hα := s.α_pos
  have hα1 := s.α_lt_one
  have h1α : 0 < 1 - s.α := by linarith
  have hω := s.ω_pos
  have hτ := s.τx_pos
  have hr0 : 0 < r := hr.1
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall1 : ∀ᶠ n : ℕ in atTop,
      s.ω * (s.calDesignC1 B ε₀ r / (n : ℝ)) / (s.α * s.τx ^ 2) ≤ 1 / 2 := by
    have hc1 : Tendsto (fun n : ℕ ↦ s.calDesignC1 B ε₀ r / (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := s.calDesignC1 B ε₀ r)).div_atTop hnat
    have ht : Tendsto (fun n : ℕ ↦ s.ω * (s.calDesignC1 B ε₀ r / (n : ℝ)) / (s.α * s.τx ^ 2))
        atTop (𝓝 0) := by
      simpa using (hc1.const_mul s.ω).div_const (s.α * s.τx ^ 2)
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hsmall2 : ∀ᶠ n : ℕ in atTop, s.calDesignKh B ε₀ / (n : ℝ) ≤ b / 2 :=
    ((tendsto_const_nhds (x := s.calDesignKh B ε₀)).div_atTop hnat).eventually
      (Iic_mem_nhds (by positivity : (0 : ℝ) < b / 2))
  have hsmall3 : ∀ᶠ n : ℕ in atTop,
      s.calDesignC2 B ε₀ r / (n : ℝ) ≤
        s.α * (1 - s.α) * s.ω * b ^ 2 / (8 * (1 + s.ω * (B + r) ^ 2)) :=
    ((tendsto_const_nhds (x := s.calDesignC2 B ε₀ r)).div_atTop hnat).eventually
      (Iic_mem_nhds (by positivity :
        0 < s.α * (1 - s.α) * s.ω * b ^ 2 / (8 * (1 + s.ω * (B + r) ^ 2))))
  have hsmall4 : ∀ᶠ n : ℕ in atTop,
      s.α * (s.calDesignKh B ε₀ / (n : ℝ)) ≤ (1 - s.α) * b / 2 := by
    have hkh : Tendsto (fun n : ℕ ↦ s.calDesignKh B ε₀ / (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := s.calDesignKh B ε₀)).div_atTop hnat
    have ht : Tendsto (fun n : ℕ ↦ s.α * (s.calDesignKh B ε₀ / (n : ℝ))) atTop (𝓝 0) := by
      simpa using hkh.const_mul s.α
    exact ht.eventually (Iic_mem_nhds (by positivity : 0 < (1 - s.α) * b / 2))
  -- part (a)
  have ha_ev : ∀ᶠ n in atTop,
      |(1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) /
          s.v (s.betaStar (P.θ n)) - 1| ≤ s.calDesignC1 B ε₀ r / n ∧
      |(s.α * s.ω * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) +
          s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))) * s.τx ^ 2) /
        (s.v (s.betaStar (P.θ n)) * (s.α ^ 2 * s.τx ^ 2 + s.α * s.ω) +
          s.ω * ((1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n)) - s.qStar (P.θ n))) -
        (1 - s.α * (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n)) / s.v (s.betaStar (P.θ n)))| ≤
        s.calDesignC2 B ε₀ r / n ∧
      (s.α * s.ω * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) +
          s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))) * s.τx ^ 2) /
        (s.v (s.betaStar (P.θ n)) * (s.α ^ 2 * s.τx ^ 2 + s.α * s.ω) +
          s.ω * ((1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n)) - s.qStar (P.θ n))) ≤
        1 - s.α * (1 - s.α) * s.ω * b ^ 2 / (8 * (1 + s.ω * (B + r) ^ 2)) := by
    filter_upwards [hC1, hD1ev, hD23, hG, hβb, hsmall1, hsmall2, hsmall3, eventually_ge_atTop 1]
      with n hB hD hD2 hGn hβbn h1n h2n h3n hn1
    have hn : 0 < n := by omega
    have hGS := hGn _ ((P.θ n).supp_mem_calU (P.sbar n))
    obtain ⟨he_le, hratio_fn⟩ :=
      s.calDesign_a_fixed (P.θ n) hn hB hκ hD.1 hD.2.1.le hD.2.2 hr hε₀ hD2.1 hGS
    have hratio_le := hratio_fn h1n
    obtain ⟨-, -, hhD_le⟩ := s.calDesign_hD_le (P.θ n) hn hB hε₀ hD2.1 hGS
    obtain ⟨⟨-, -, hdist, hDr⟩, -, -⟩ :=
      s.identification (P.θ n) hn hB hκ hD.1 hD.2.1.le hD.2.2 hr hε₀ hD2.1
    have hβstar_ge : b / 2 ≤ √(sqNorm (s.betaStar (P.θ n))) := by
      have htri := sqrt_sqNorm_add_le (s.betaStar (P.θ n))
        (restr (P.θ n).supp (P.θ n).β0 - s.betaStar (P.θ n))
      rw [add_sub_cancel, sqNorm_restr ((P.θ n).β0_zero_off subset_rfl),
        Scales.sqNorm_sub_comm'] at htri
      linarith
    have hβstar_le : √(sqNorm (s.betaStar (P.θ n))) ≤ B + r := by
      have htri := sqrt_sqNorm_add_le (restr (P.θ n).supp (P.θ n).β0)
        (s.betaStar (P.θ n) - restr (P.θ n).supp (P.θ n).β0)
      rw [add_sub_cancel, sqNorm_restr ((P.θ n).β0_zero_off subset_rfl)] at htri
      linarith
    have hsq_ge : b ^ 2 / 4 ≤ sqNorm (s.betaStar (P.θ n)) := by
      have hsq := pow_le_pow_left₀ (by positivity) hβstar_ge 2
      rw [Real.sq_sqrt (sqNorm_nonneg _)] at hsq
      linarith
    have hv_le : s.v (s.betaStar (P.θ n)) ≤ 1 + s.ω * (B + r) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hβstar_le 2
      rw [Real.sq_sqrt (sqNorm_nonneg _)] at hsq
      unfold Scales.v
      nlinarith only [hω, hsq]
    have hsub_ge : s.α * (1 - s.α) * s.ω * b ^ 2 / (4 * (1 + s.ω * (B + r) ^ 2)) ≤
        s.α * (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n)) / s.v (s.betaStar (P.θ n)) := by
      have heq : s.α * (1 - s.α) * s.ω * (b ^ 2 / 4) / (1 + s.ω * (B + r) ^ 2) =
          s.α * (1 - s.α) * s.ω * b ^ 2 / (4 * (1 + s.ω * (B + r) ^ 2)) := by
        rw [← mul_div_assoc, div_div]
      rw [← heq]
      exact div_le_div₀ (mul_nonneg (by positivity) (sqNorm_nonneg _))
        (mul_le_mul_of_nonneg_left hsq_ge (by positivity)) (s.v_pos _) hv_le
    have hup := (abs_le.1 hratio_le).2
    have hhalf : 2 * (s.α * (1 - s.α) * s.ω * b ^ 2 / (8 * (1 + s.ω * (B + r) ^ 2))) =
        s.α * (1 - s.α) * s.ω * b ^ 2 / (4 * (1 + s.ω * (B + r) ^ 2)) := by
      rw [← mul_div_assoc,
        show (8 : ℝ) * (1 + s.ω * (B + r) ^ 2) = 2 * (4 * (1 + s.ω * (B + r) ^ 2)) by ring,
        mul_div_mul_left _ _ two_ne_zero]
    exact ⟨he_le, hratio_le, by linarith only [hup, hsub_ge, h3n, hhalf]⟩
  -- part (b), design identities and subcriticality
  have hb_ev : ∀ᶠ n in atTop,
      P.ϑ s n = 0 ∧
      (∀ j ∉ (P.θ n).supp, s.scoreBias (P.θ n) j = 0) ∧
      P.gMinus s n = s.τx ^ 2 ∧
      P.gPlus s n = s.τx ^ 2 ∧
      0 ≤ P.gMinus s n * s.qStar (P.θ n) - s.τx ^ 4 * (1 - s.α) ^ 2 * b ^ 2 / 4 := by
    filter_upwards [hA1.1, hC1, hD1ev, hD23, hG, hβb, hsmall4, eventually_ge_atTop 1]
      with n hA hB hD hD2 hGn hβbn h4n hn1
    have hn : 0 < n := by omega
    have hGS := hGn _ ((P.θ n).supp_mem_calU (P.sbar n))
    obtain ⟨-, -, hhD_le⟩ := s.calDesign_hD_le (P.θ n) hn hB hε₀ hD2.1 hGS
    have hhD : s.α * s.hD (P.θ n) B κ (δD n) r ≤ (1 - s.α) * b / 2 :=
      (mul_le_mul_of_nonneg_left hhD_le hα.le).trans h4n
    obtain ⟨hϑ, hL, hgM, hgP, hq⟩ := s.calDesign_b_fixed (P.θ n) hn hA.1 hA.2.1 hA.2.2.1
      hB hκ hD.1 hD.2.1.le hD.2.2 hr hε₀ hD2.1 hGn hb hβbn hhD
    refine ⟨hϑ, hL, hgM, hgP, ?_⟩
    change 0 ≤ (P.θ n).gMinus s (P.sbar n) * s.qStar (P.θ n) -
      s.τx ^ 4 * (1 - s.α) ^ 2 * b ^ 2 / 4
    rw [hgM]
    have hm := mul_le_mul_of_nonneg_left hq (sq_nonneg s.τx)
    have heq : s.τx ^ 2 * (s.τx ^ 2 * (1 - s.α) ^ 2 * b ^ 2 / 4) =
        s.τx ^ 4 * (1 - s.α) ^ 2 * b ^ 2 / 4 := by ring
    linarith only [hm, heq]
  -- part (b), `cor:regimes` hypotheses for every `CR > 0`
  have hb_reg : ∀ CR : ℝ, 0 < CR →
      (∀ᶠ n in atTop,
        (P.gPlus s n - P.gMinus s n) * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR) ∧
      (∀ᶠ n in atTop,
        max (s.qStar (P.θ n) - (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n))) 0 *
          Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ CR * s.v (s.betaStar (P.θ n))) ∧
      (∀ᶠ n in atTop, ∀ s' : ℝ, 0 ≤ s' → 2 * s' * (0 : ℝ) < 1 →
        1 / ((P.p n : ℝ) - P.s0 n) *
          ∑ j ∈ (P.θ n).suppᶜ, Real.exp (s' * s.scoreBias (P.θ n) j ^ 2) ≤
        Real.exp CR * (1 - 2 * s' * (0 : ℝ)) ^ (-(1 / 2 : ℝ))) ∧
      (∀ᶠ n in atTop,
        Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) * ((P.s0 n : ℝ) + Real.log n) *
          P.ϑ s n ^ 2 ≤ CR) := by
    intro CR hCR
    obtain ⟨hρ0, -, hord⟩ := orders_a hA1 hA2
    have hC1ρ : ∀ᶠ n in atTop, s.calDesignC1 B ε₀ r * P.ρ n ≤ CR := by
      have ht : Tendsto (fun n ↦ s.calDesignC1 B ε₀ r * P.ρ n) atTop (𝓝 0) := by
        simpa using hρ0.const_mul (s.calDesignC1 B ε₀ r)
      exact ht.eventually (Iic_mem_nhds hCR)
    refine ⟨?_, ?_, ?_, ?_⟩
    · filter_upwards [hb_ev] with n h
      rw [h.2.2.1, h.2.2.2.1, sub_self, zero_mul]
      exact hCR.le
    · filter_upwards [ha_ev, hord, eventually_orders hA1, hC1ρ, eventually_ge_atTop 1]
        with n ha ho hev hcr hn1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hv0 : 0 < s.v (s.betaStar (P.θ n)) := s.v_pos _
      have hL0 : 0 ≤ Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) := by linarith [hev.1]
      have hq_eq : s.qStar (P.θ n) - (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n)) =
          s.v (s.betaStar (P.θ n)) *
            ((1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) /
              s.v (s.betaStar (P.θ n)) - 1) := by
        rw [mul_sub, mul_div_cancel₀ _ hv0.ne', mul_one]
        unfold Scales.v
        ring
      have hmax_le : max (s.qStar (P.θ n) - (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n))) 0 ≤
          s.v (s.betaStar (P.θ n)) * (s.calDesignC1 B ε₀ r / n) := by
        refine max_le ?_ (mul_nonneg hv0.le (div_nonneg (s.calDesignC1_nonneg B ε₀ r) hn0.le))
        rw [hq_eq]
        exact mul_le_mul_of_nonneg_left ((abs_le.1 ha.1).2) hv0.le
      have hLdiv : Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) / n ≤ P.ρ n := by
        rw [div_le_iff₀ hn0, mul_comm (P.ρ n)]; exact ho.2.2
      calc max (s.qStar (P.θ n) - (1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n))) 0 *
            Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
          ≤ s.v (s.betaStar (P.θ n)) * (s.calDesignC1 B ε₀ r / n) *
              Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) :=
            mul_le_mul_of_nonneg_right hmax_le hL0
        _ = (s.calDesignC1 B ε₀ r * (Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) / n)) *
              s.v (s.betaStar (P.θ n)) := by ring
        _ ≤ (s.calDesignC1 B ε₀ r * P.ρ n) * s.v (s.betaStar (P.θ n)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hLdiv (s.calDesignC1_nonneg B ε₀ r)) hv0.le
        _ ≤ CR * s.v (s.betaStar (P.θ n)) := mul_le_mul_of_nonneg_right hcr hv0.le
    · filter_upwards [hb_ev, hA1.1] with n h hA s' _ _
      have hps0 : (0 : ℝ) < (P.p n : ℝ) - P.s0 n := by
        have : (P.s0 n : ℝ) < P.p n := by exact_mod_cast lt_of_le_of_lt hA.2.1 hA.2.2.1
        linarith
      have hsum : ∑ j ∈ (P.θ n).suppᶜ, Real.exp (s' * s.scoreBias (P.θ n) j ^ 2) =
          (P.p n : ℝ) - P.s0 n := by
        calc ∑ j ∈ (P.θ n).suppᶜ, Real.exp (s' * s.scoreBias (P.θ n) j ^ 2)
            = ∑ _j ∈ (P.θ n).suppᶜ, (1 : ℝ) :=
              Finset.sum_congr rfl fun j hj ↦ by
                rw [h.2.1 j (Finset.mem_compl.1 hj)]; simp
          _ = ((P.θ n).suppᶜ.card : ℝ) := by simp
          _ = (P.p n : ℝ) - P.s0 n := P.card_compl_supp n
      rw [hsum, one_div, inv_mul_cancel₀ hps0.ne']
      simp only [mul_zero, sub_zero, Real.one_rpow, mul_one]
      exact Real.one_le_exp hCR.le
    · filter_upwards [hb_ev] with n h
      rw [h.1]
      simp only [sq, mul_zero]
      exact hCR.le
  refine ⟨ha_ev, hb_ev, hb_reg, ?_⟩
  -- Consequently: invoke Corollary `cor:regimes`(b)
  intro ε CR hB1 hB2 hB4_1 hC2 hE3 hr1 hr2 hr4 hW
  obtain ⟨hCR, -, -⟩ := P.regimes_Xi_bounds hA1 hr1
  obtain ⟨hg, hq, hprof, hr3⟩ := hb_reg CR hCR
  have hE1 : P.E1 s 0 := by
    filter_upwards [hb_ev] with n h j hj
    rw [h.2.1 j hj]
    simp
  exact (P.regimes s (σLsq := fun _ ↦ 0) hA1 hA2 hB1 hB2 hB4_1 hC1 hC2 hcal' hE1 hE3
    hr1 hr2 hr3 hr4 hg hq (Eventually.of_forall fun _ ↦ le_rfl) hprof).2
    (s.τx ^ 4 * (1 - s.α) ^ 2 * b ^ 2 / 4) (by positivity)
    (hb_ev.mono fun _ h ↦ h.2.2.2.2) hW

end Problem

end BayesEIVR
