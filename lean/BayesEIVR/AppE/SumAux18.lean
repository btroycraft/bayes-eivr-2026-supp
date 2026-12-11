import BayesEIVR.AppE.SumAux17

/-!
# The omission part of the capped sum: the numerical conditions for all large `n`

Paper: Appendix E, proof of Proposition `appE:prop:sum`: every numerical condition used at a fixed
`n` (in `OsumCtx.display`, `osum_EP_prob`, `osum_markov`) holds for all large `n` under the
hypotheses of the proposition (`Problem.osum_eventual`), and the deterministic remainders tend to
zero (`Problem.osum_RF_tendsto`).
-/

open MeasureTheory Matrix Filter Topology Set Asymptotics

namespace BayesEIVR

namespace Problem

variable {P : Problem} {s : Scales}

/-- `ε_Θ → 0` (Lemma `appB:lem:orders`(a), (c)). -/
theorem osum_epsTh_tendsto (hA1 : P.A1) (hA2 : P.A2) (hB1 : P.B1 s) :
    Tendsto (P.osumEpsTh s) atTop (𝓝 0) := by
  obtain ⟨hρ, -, -⟩ := orders_a hA1 hA2
  have h := (hρ.add (orders_c_lim s hA1 hA2 hB1)).sqrt
  simp only [add_zero, Real.sqrt_zero] at h
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  unfold osumEpsTh; ring_nf

/-- The rank-free remainder tends to zero. -/
theorem osum_RF_tendsto (hA1 : P.A1) (hA2 : P.A2) (hB1 : P.B1 s) {B κ ε₀ r CF : ℝ}
    (hε : 0 < ε₀) (hκ : 0 ≤ κ) :
    Tendsto (P.osumRF s B κ ε₀ r CF) atTop (𝓝 0) := by
  sorry

/-- The factor `1 - ε^{tc}` tends to one and `ε^{sh}` satisfies `λ₊ε_ψ ≤ ε^{sh}ε_add`, `ε^{sh} ∈ (0, 1]`,
for all large `n`. -/
theorem osum_ctc_facts (hA1 : P.A1) (hA2 : P.A2) {B κ ε₀ r r₃ CF : ℝ} {δD : ℕ → ℝ}
    (hC1 : P.C1 B) (hcal : P.Calibration s B κ ε₀ r r₃ δD) (hB1 : P.B1 s) (hE3 : P.E3 s)
    {εadd : ℕ → ℝ} (hslack : Slack εadd)
    (hB4 : Tendsto (fun n ↦ (P.ϑ s n ^ 2 + P.ρ n) / εadd n) atTop (𝓝 0)) :
    Tendsto (P.osumCtc s B κ ε₀ r CF εadd) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, 0 < P.osumEpsSh s B κ ε₀ r CF εadd n ∧
        P.osumEpsSh s B κ ε₀ r CF εadd n ≤ 1 ∧
        s.lamPlus B κ * P.osumEpsPsiN s B κ ε₀ r CF n ≤
          P.osumEpsSh s B κ ε₀ r CF εadd n * εadd n ∧
        0 < P.osumCtc s B κ ε₀ r CF εadd n ∧ P.osumCtc s B κ ε₀ r CF εadd n ≤ 1 ∧
        0 ≤ s.osumFTh B κ ε₀ (P.epsMom s κ B n) (P.osumEpsTh s n) := by
  sorry

/-- The margin `appE:eq:margin` for all large `n`, uniformly in the omitted set: under the grouped
omission rate with `ε > 0`, `max_k log|𝒫_k| = o(W)`, `1 - ε^{tc} → 1`, `η_W → 0` and
`ε^G = o(W^{1/2})`. -/
theorem osum_margin_eventually (hA1 : P.A1) (hA2 : P.A2) {B κ ε₀ r r₃ CF : ℝ} {δD : ℕ → ℝ}
    (hC1 : P.C1 B) (hcal : P.Calibration s B κ ε₀ r r₃ δD) (hB1 : P.B1 s) (hB2 : P.B2 s)
    (hE3 : P.E3 s) {ι : Type} [DecidableEq ι] (g : ∀ n, Finset (Fin (P.p n)) → ι) {ε : ℝ}
    {εadd : ℕ → ℝ} (hε : 0 < ε) (hslack : Slack εadd)
    (hB4 : Tendsto (fun n ↦ (P.ϑ s n ^ 2 + P.ρ n) / εadd n) atTop (𝓝 0))
    (hmax : (fun n ↦ (P.θ n).maxLogGroups (g n)) =o[atTop] P.W s)
    (hgroup : ∀ᶠ n in atTop, s.GroupedAt (P.θ n) (P.W s n) ε (g n)) :
    ∀ᶠ n in atTop, (∀ O ∈ Scales.osumOs (P.θ n), 0 < s.DeltaO (P.θ n) O ∧ 0 < s.nu (P.θ n) O) ∧
      ∀ O ∈ Scales.osumOs (P.θ n),
        √(2 * thr ((1 + 2 * P.osumEta s B κ ε₀ r CF n) * P.W s n)
          (Scales.osumEll (P.θ n) (g n) (osumXl n) O) (s.nu (P.θ n) O)) ≤
          √(P.osumCtc s B κ ε₀ r CF εadd n) *
            (√(2 * s.DeltaO (P.θ n) O) - √(s.lamPlus B κ) * P.osumEpsG s B κ ε₀ r n) := by
  sorry

set_option maxHeartbeats 1000000 in
-- several eventual inequalities
/-- The size conditions of Theorem `appA:thm:omit` and `8(c₃ + c₄K_L)s̄ ≤ ε^{om}λ₋n`, for all
large `n`. -/
theorem osum_size_eventually (hA1 : P.A1) (hA2 : P.A2) (hB1 : P.B1 s) (hE3 : P.E3 s)
    {B κ ε₀ r CF : ℝ} (hB : 0 ≤ B) (hε : 0 < ε₀) (hr : 0 < r) (hκ : 0 ≤ κ) :
    ∀ᶠ n in atTop, (P.sbar n : ℝ) ≤ s.osumc2 B κ ε₀ r * n ∧
      s.osumc7 B κ ε₀ r * ((((P.θ n).supp.card : ℝ) + P.sbar n) + 2) *
        Real.log (s.osumc7 B κ ε₀ r * n) ≤ n ∧
      8 * (s.osumc3 B κ ε₀ r + s.osumc4 B κ ε₀ r * s.osumKL B κ ε₀ r) * P.sbar n ≤
        P.osumEpsOm s B κ ε₀ r CF n * s.lamMinus ε₀ B * n ∧
      4 * ((P.θ n).supp.card : ℝ) ≤ n * s.lamPlus B κ * (r / 2) ^ 2 := by
  have hlm := s.lamMinus_pos hε B
  have hlp := s.lamPlus_pos (B := B) hκ
  have hM3 := s.M3_nonneg (B := B) hκ
  have hCy : 0 ≤ s.osumCy B κ := by unfold Scales.osumCy; positivity
  obtain ⟨hc2, -, -⟩ := Scales.omitC2_props s hr hlm hlp hM3 (by linarith : 0 ≤ B + r) hCy
  have h7 : 3 ≤ s.osumc7 B κ ε₀ r := Scales.three_le_omitC7 s
  obtain ⟨-, hc3, hc4, -, -⟩ := Scales.om_consts_pos s hr hlm hlp hM3 (by linarith : 0 ≤ B + r) hCy
  set K := s.osumc3 B κ ε₀ r + s.osumc4 B κ ε₀ r * s.osumKL B κ ε₀ r
  have hKL : 0 ≤ s.osumKL B κ ε₀ r := by
    unfold Scales.osumKL Scales.osumK1 Scales.osumIota
    have := s.σ_pos; have := s.τβ_pos; have := s.ω_pos; positivity
  have hK : 0 ≤ K := add_nonneg hc3.le (mul_nonneg hc4.le hKL)
  set c7 := s.osumc7 B κ ε₀ r
  obtain ⟨hρ, h2, hle⟩ := orders_a hA1 hA2
  have tsb := osum_sb_div_n hA1 hA2
  set Kc := 3 * c7 * (1 + |Real.log c7|)
  have hKc : 0 < Kc := by unfold Kc; positivity
  have hs0n : Tendsto (fun n ↦ (P.s0 n : ℝ) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hρ
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [hle, eventually_ge_atTop 1] with n h hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ this]
    have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn); nlinarith [h.1]
  have hq := tsb.sqrt
  simp only [Real.sqrt_zero] at hq
  filter_upwards [tsb.eventually (Iic_mem_nhds hc2),
    h2.eventually (Iic_mem_nhds (inv_pos.2 hKc)),
    hq.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < s.lamMinus ε₀ B / (8 * K + 1))),
    tsb.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < s.lamMinus ε₀ B / (16 * K + 1))),
    hs0n.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < s.lamPlus B κ * r ^ 2 / 16)),
    eventually_ge_atTop 1, hA1.1] with n k1 k2 k3 k4 k5 hn hA
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsb0 : (0 : ℝ) ≤ P.sbar n := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [div_le_iff₀ hn'] at k1
  · have hlogc : Real.log (c7 * n) ≤ (1 + |Real.log c7|) * Real.log (Real.exp 1 * n) := by
      rw [Real.log_mul (by linarith) hn'.ne', Real.log_mul (Real.exp_pos 1).ne' hn'.ne',
        Real.log_exp]
      have := Real.log_nonneg hn1; have := le_abs_self (Real.log c7)
      nlinarith [abs_nonneg (Real.log c7)]
    have hs1 : (1 : ℝ) ≤ P.s0 n := by exact_mod_cast hA.1
    have hsum : (((P.θ n).supp.card : ℝ) + P.sbar n) + 2 ≤ 3 * ((P.s0 n : ℝ) + P.sbar n) := by
      have e : ((P.θ n).supp.card : ℝ) = P.s0 n := rfl
      rw [e]; linarith
    have hl0 : 0 ≤ Real.log (Real.exp 1 * n) := Real.log_nonneg (by
      have := Real.add_one_le_exp (1 : ℝ); nlinarith)
    have k2' : ((P.s0 n : ℝ) + P.sbar n) * Real.log (Real.exp 1 * n) ≤ Kc⁻¹ * n := by
      rwa [div_le_iff₀ hn'] at k2
    have hlc0 : 0 ≤ Real.log (c7 * n) := Real.log_nonneg (by nlinarith)
    calc c7 * ((((P.θ n).supp.card : ℝ) + P.sbar n) + 2) * Real.log (c7 * n)
        ≤ c7 * (3 * ((P.s0 n : ℝ) + P.sbar n)) * ((1 + |Real.log c7|) *
            Real.log (Real.exp 1 * n)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum (by linarith)) hlogc hlc0 (by positivity)
      _ = Kc * (((P.s0 n : ℝ) + P.sbar n) * Real.log (Real.exp 1 * n)) := by unfold Kc; ring
      _ ≤ Kc * (Kc⁻¹ * n) := mul_le_mul_of_nonneg_left k2' hKc.le
      _ = n := by field_simp
  · -- the quadratic absorption
    set e := P.osumEpsOm s B κ ε₀ r CF n
    have hmin : min (1 / 2) √((P.sbar n : ℝ) / n) ≤ e := by
      unfold e osumEpsOm
      refine min_le_min le_rfl ?_
      have : 0 ≤ √(P.osumX s B κ ε₀ r CF n / P.osumV s n) := Real.sqrt_nonneg _
      have : 0 ≤ (√(P.osumV s n))⁻¹ := by positivity
      linarith
    rcases min_cases (1 / 2 : ℝ) √((P.sbar n : ℝ) / n) with h | h
    · rw [h.1] at hmin
      have hd : (0 : ℝ) ≤ P.sbar n / n := by positivity
      have k4' : P.sbar n / n * (16 * K + 1) ≤ s.lamMinus ε₀ B := by
        rwa [le_div_iff₀ (by positivity)] at k4
      have hsb : (P.sbar n : ℝ) = P.sbar n / n * n := by field_simp
      have hlmn : 0 ≤ s.lamMinus ε₀ B * n := by positivity
      calc 8 * K * P.sbar n = (P.sbar n / n * (16 * K)) * n / 2 := by field_simp; ring
        _ ≤ (P.sbar n / n * (16 * K + 1)) * n / 2 := by
            have := mul_le_mul_of_nonneg_left (by linarith : 16 * K ≤ 16 * K + 1) hd
            have := mul_le_mul_of_nonneg_right this hn'.le
            linarith
        _ ≤ s.lamMinus ε₀ B * n / 2 := by
            have := mul_le_mul_of_nonneg_right k4' hn'.le; linarith
        _ = 1 / 2 * (s.lamMinus ε₀ B * n) := by ring
        _ ≤ e * (s.lamMinus ε₀ B * n) := mul_le_mul_of_nonneg_right hmin hlmn
        _ = e * s.lamMinus ε₀ B * n := by ring
    · rw [h.1] at hmin
      set q := √((P.sbar n : ℝ) / n)
      have hq0 : 0 ≤ q := Real.sqrt_nonneg _
      have hsq : P.sbar n = q * √((P.sbar n : ℝ) * n) := by
        rw [← Real.sqrt_mul (by positivity), show (P.sbar n : ℝ) / n * (P.sbar n * n) =
          (P.sbar n) ^ 2 by field_simp, Real.sqrt_sq hsb0]
      have hsq2 : q * n = √((P.sbar n : ℝ) * n) := by
        rw [show (n : ℝ) = √((n : ℝ) ^ 2) from (Real.sqrt_sq hn'.le).symm, ← Real.sqrt_mul
          (by positivity), Real.sqrt_sq hn'.le]
        congr 1; field_simp
      have k3' : 8 * K * q ≤ s.lamMinus ε₀ B := by
        have k3'' : q * (8 * K + 1) ≤ s.lamMinus ε₀ B := by
          rwa [le_div_iff₀ (by positivity)] at k3
        have := mul_le_mul_of_nonneg_left (by linarith : 8 * K ≤ 8 * K + 1) hq0
        linarith
      have hS : 0 ≤ √((P.sbar n : ℝ) * n) := Real.sqrt_nonneg _
      calc 8 * K * P.sbar n = 8 * K * (q * √((P.sbar n : ℝ) * n)) := by rw [← hsq]
        _ = 8 * K * q * √((P.sbar n : ℝ) * n) := by ring
        _ ≤ s.lamMinus ε₀ B * √((P.sbar n : ℝ) * n) := mul_le_mul_of_nonneg_right k3' hS
        _ = q * s.lamMinus ε₀ B * n := by rw [← hsq2]; ring
        _ ≤ e * s.lamMinus ε₀ B * n := by
            have := mul_le_mul_of_nonneg_right hmin (by positivity : 0 ≤ s.lamMinus ε₀ B * n)
            linarith
  · rw [div_le_iff₀ hn'] at k5
    have e : ((P.θ n).supp.card : ℝ) = P.s0 n := rfl
    rw [e]
    have : s.lamPlus B κ * r ^ 2 / 16 * n * 4 = n * s.lamPlus B κ * (r / 2) ^ 2 := by ring
    linarith

/-- The numerical conditions of the proof of Proposition `appE:prop:sum`, for all large `n`. -/
theorem osum_eventual (hA1 : P.A1) (hA2 : P.A2) {B κ ε₀ r r₃ CF : ℝ} {δD : ℕ → ℝ}
    (hC1 : P.C1 B) (hcal : P.Calibration s B κ ε₀ r r₃ δD) (hB1 : P.B1 s) (hB2 : P.B2 s)
    (hE3 : P.E3 s) {ι : Type} [DecidableEq ι] (g : ∀ n, Finset (Fin (P.p n)) → ι) {ε : ℝ}
    {εadd : ℕ → ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hslack : Slack εadd)
    (hB4 : Tendsto (fun n ↦ (P.ϑ s n ^ 2 + P.ρ n) / εadd n) atTop (𝓝 0))
    (hmax : (fun n ↦ (P.θ n).maxLogGroups (g n)) =o[atTop] P.W s)
    (hgroup : ∀ᶠ n in atTop, s.GroupedAt (P.θ n) (P.W s n) ε (g n)) :
    ∀ᶠ n in atTop,
      (0 ≤ s.Λ (P.πn n) ∧ 1 ≤ (P.θ n).supp.card ∧
        4 * ((P.θ n).supp.card : ℝ) ≤ n * s.lamPlus B κ * (r / 2) ^ 2) ∧
      (P.osumEpsTh s n ≤ s.osumc1 B κ ε₀ r ∧ P.osumEpsTh s n < s.osumTm B ε₀ r ∧
        0 ≤ s.osumFTh B κ ε₀ (P.epsMom s κ B n) (P.osumEpsTh s n)) ∧
      ((P.sbar n : ℝ) ≤ s.osumc2 B κ ε₀ r * n ∧
        s.osumc7 B κ ε₀ r * ((((P.θ n).supp.card : ℝ) + P.sbar n) + 2) *
          Real.log (s.osumc7 B κ ε₀ r * n) ≤ n) ∧
      (0 < P.osumEpsOm s B κ ε₀ r CF n ∧ P.osumEpsOm s B κ ε₀ r CF n ≤ 1 ∧
        8 * (s.osumc3 B κ ε₀ r + s.osumc4 B κ ε₀ r * s.osumKL B κ ε₀ r) * P.sbar n ≤
          P.osumEpsOm s B κ ε₀ r CF n * s.lamMinus ε₀ B * n) ∧
      (0 < P.osumEpsSh s B κ ε₀ r CF εadd n ∧ P.osumEpsSh s B κ ε₀ r CF εadd n ≤ 1 ∧
        s.lamPlus B κ * P.osumEpsPsiN s B κ ε₀ r CF n ≤
          P.osumEpsSh s B κ ε₀ r CF εadd n * εadd n) ∧
      (0 < osumXl n ∧ osumXl n ≤ n ∧ 0 ≤ P.osumEpsG s B κ ε₀ r n) ∧
      (0 < P.osumCtc s B κ ε₀ r CF εadd n ∧ P.osumCtc s B κ ε₀ r CF εadd n ≤ 1) ∧
      (∀ O ∈ Scales.osumOs (P.θ n), 0 < s.DeltaO (P.θ n) O ∧ 0 < s.nu (P.θ n) O) ∧
      (∀ O ∈ Scales.osumOs (P.θ n),
        √(2 * thr ((1 + 2 * P.osumEta s B κ ε₀ r CF n) * P.W s n)
          (Scales.osumEll (P.θ n) (g n) (osumXl n) O) (s.nu (P.θ n) O)) ≤
          √(P.osumCtc s B κ ε₀ r CF εadd n) *
            (√(2 * s.DeltaO (P.θ n) O) - √(s.lamPlus B κ) * P.osumEpsG s B κ ε₀ r n)) ∧
      (0 < P.W s n ∧ 0 ≤ P.osumEta s B κ ε₀ r CF n ∧
        2 * P.osumUpsN s B κ ε₀ r CF n + √(P.W s n) ≤ P.osumEta s B κ ε₀ r CF n * P.W s n ∧
        max (Real.log (s.lamPlus B κ)) 0 / 2 + P.osumEomN s B κ ε₀ r CF n ≤
          P.osumEta s B κ ε₀ r CF n * P.W s n) ∧
      (P.epsB s κ B ε₀ n ≤ r / 4 ∧ 0 ≤ P.osumGmax s B κ ε₀ r CF n ∧ 2 ≤ n) := by
  have hcal' := hcal
  obtain ⟨hε₀, -, hr, -, hD1, -⟩ := hcal
  obtain ⟨n0, hn0⟩ := hC1.exists
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hn0
  obtain ⟨-, -, -, hεb⟩ := orders_b s hA1 hA2 (κ := κ) hε₀ hB0
  have hεbE : ∀ᶠ n in atTop, P.epsB s κ B ε₀ n ≤ r / 4 :=
    hεb.eventually (Iic_mem_nhds (by linarith [hr.1]))
  have hΘt := osum_epsTh_tendsto hA1 hA2 hB1
  have hc1 : 0 < s.osumc1 B κ ε₀ r := by
    unfold Scales.osumc1
    exact Scales.omitC1_pos hr.1 (s.lamMinus_pos hε₀ B) (s.lamPlus_pos hD1.1) (s.M3_nonneg hD1.1)
      (by unfold Scales.osumTm; have := s.DeltaM_pos (B := B) hr.1; positivity)
  have hTm : 0 < s.osumTm B ε₀ r := by
    unfold Scales.osumTm; have := s.DeltaM_pos (B := B) hr.1; positivity
  obtain ⟨-, -, hη⟩ := osum_eta_facts (CF := CF) hA1 hA2 hB1 hE3 hB0 hε₀ hr.1 hD1.1
  obtain ⟨-, hctc⟩ := osum_ctc_facts (CF := CF) hA1 hA2 hC1 hcal' hB1 hE3 hslack hB4
  have hcg := s.gainC1_nonneg (B := B) (κ := κ) (r := r) (CF := CF) hε₀
  filter_upwards [hB1.1, hA1.1, hΘt.eventually (Iio_mem_nhds (lt_min hc1 hTm)),
    osum_size_eventually (CF := CF) hA1 hA2 hB1 hE3 hB0 hε₀ hr.1 hD1.1, hη, hctc,
    osum_margin_eventually (CF := CF) hA1 hA2 hC1 hcal' hB1 hB2 hE3 g hε hslack hB4 hmax hgroup,
    hεbE, P.eventually_ρ_nonneg' hA1, eventually_ge_atTop 16] with
    n hΛ hA hΘ hsz hηn hsh hmg heb hρ hn16
  obtain ⟨h1, -, -, -⟩ := hA
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hlog1 : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hx0 : 0 < osumXl n := Real.log_pos hlog1
  have hxn : osumXl n ≤ n := by
    unfold osumXl
    have h1 : Real.log (Real.log n) ≤ Real.log n := Real.log_le_self (by linarith)
    have h2 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    linarith
  have hεG : 0 ≤ P.osumEpsG s B κ ε₀ r n := by
    unfold osumEpsG Scales.decompC2
    have := dirC1_nonneg (s := s) (B := B) hD1.1 hε₀
    have := s.decompK0_nonneg B κ r
    have := s.decompK1_nonneg (κ := κ) hB0 hr.1.le hε₀
    have : (0 : ℝ) ≤ P.s0 n := Nat.cast_nonneg _
    have := Real.log_nonneg (show (1 : ℝ) ≤ n by linarith)
    positivity
  obtain ⟨hsz1, hsz2, hsz3, hsz4⟩ := hsz
  obtain ⟨hom0, hom1, -, -, hW0, hη0, hηW2, hηW⟩ := hηn
  obtain ⟨hsh0, hsh1, hpsi, hc0, hc1', hfΘ⟩ := hsh
  refine ⟨⟨hΛ, h1, hsz4⟩, ⟨(lt_min_iff.1 hΘ).1.le, (lt_min_iff.1 hΘ).2, hfΘ⟩, ⟨hsz1, hsz2⟩,
    ⟨hom0, by linarith, hsz3⟩, ⟨hsh0, hsh1, hpsi⟩, ⟨hx0, hxn, hεG⟩, ⟨hc0, hc1'⟩, hmg.1, hmg.2,
    ⟨hW0, hη0, hηW2, hηW⟩, ⟨heb, ?_, by omega⟩⟩
  unfold osumGmax; positivity

end Problem

end BayesEIVR
