import BayesEIVR.AppE.SumAux14

/-!
# The omission part of the capped sum: the orders under E3

Paper: Appendix E, proof of Proposition `appE:prop:sum` (main.tex 5435-5462). Under A1, A2, C1,
the calibration condition, B1 and E3: `X/V → 0` (`Problem.osum_X_div_V`), with
`X = s̄²a₁²/n + s̄⁴a₂²/n³` and `V = W + log|S₀|`.
-/

open MeasureTheory Matrix Filter Topology Set Asymptotics

namespace BayesEIVR

namespace Problem

variable {P : Problem} {s : Scales}

lemma osum_sb_div_n (hA1 : P.A1) (hA2 : P.A2) :
    Tendsto (fun n ↦ (P.sbar n : ℝ) / n) atTop (𝓝 0) := by
  obtain ⟨-, h2, -⟩ := orders_a hA1 hA2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 ≤ Real.log (Real.exp 1 * n) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    linarith [Real.log_nonneg hn']
  have : (P.sbar n : ℝ) ≤ ((P.s0 n : ℝ) + P.sbar n) * Real.log (Real.exp 1 * n) := by
    have : (0 : ℝ) ≤ P.s0 n := Nat.cast_nonneg _
    nlinarith [Nat.cast_nonneg (α := ℝ) (P.sbar n)]
  exact div_le_div_of_nonneg_right this (by positivity)

/-- `X/V → 0` under E3. -/
theorem osum_X_div_V (hA1 : P.A1) (hA2 : P.A2) (hB1 : P.B1 s) (hE3 : P.E3 s)
    {B κ ε₀ r CF : ℝ} (hB : 0 ≤ B) (hε : 0 < ε₀) (hr : 0 < r) (hκ : 0 ≤ κ) :
    Tendsto (fun n ↦ P.osumX s B κ ε₀ r CF n / P.osumV s n) atTop (𝓝 0) := by
  obtain ⟨Ka, Kb, hKa, hKb, ha⟩ := osum_a12_le (P := P) (s := s) (CF := CF) hA1 hA2 hB hε hr hκ
  obtain ⟨-, hW⟩ := osum_W_facts hA1 hB1
  obtain ⟨e1, e2, e3, e4⟩ := hE3
  have t1 := e1.tendsto_div_nhds_zero
  have t2 := e2.tendsto_div_nhds_zero
  have t3 := e3.tendsto_div_nhds_zero
  have t4 := e4.tendsto_div_nhds_zero
  have tsb := osum_sb_div_n hA1 hA2
  have hlim := ((((t1.add t2).add ((tsb.pow 2).const_mul 2)).add t3).add t4).const_mul
    (4 * Ka ^ 2 + 3 * Kb ^ 2)
  simp only [mul_zero, add_zero, zero_pow two_ne_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hW, eventually_ge_atTop 1, ha] with n hw hn h
    have hV : 0 ≤ P.osumV s n := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn); linarith [hw.1, hw.2.1]
    refine div_nonneg ?_ hV
    unfold osumX
    have := h.1; have := h.2.2.1
    positivity
  · filter_upwards [hW, eventually_ge_atTop 2, ha, hA1.1, P.eventually_ρ_nonneg' hA1] with
      n hw hn h hA hρ
    obtain ⟨h1, hss, -, hsn⟩ := hA
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hV : 0 < P.osumV s n := by linarith [hw.1, hw.2.1]
    have hsbn : (P.sbar n : ℝ) ≤ n := by exact_mod_cast (show P.sbar n ≤ n by omega)
    have hX := osum_X_bound (sb := (P.sbar n : ℝ)) (n := (n : ℝ)) (V := P.osumV s n)
      (s0 := (P.s0 n : ℝ)) (L := Real.log n) hn1 hV (by linarith [hw.1, hw.2.1])
      (Nat.cast_nonneg _) hsbn (Nat.cast_nonneg _) hlog.le (P.ϑ₀_nonneg s n) (P.ϑ_nonneg s n)
      hρ h.1 h.2.1 h.2.2.1 h.2.2.2 hKa hKb
    unfold osumX
    refine hX.trans (le_of_eq ?_)
    unfold osumV
    ring_nf

end Problem

end BayesEIVR
