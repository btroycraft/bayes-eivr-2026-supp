import BayesEIVR.AppE.SumAux15

/-!
# The omission part of the capped sum: the omission costs are `o(W)`

Paper: Appendix E, proof of Proposition `appE:prop:sum` (main.tex 5448-5462 and 5602-5604):
`ε^{om} → 0`, `e^{om} = o(W)`, `Υ^{om} = o(W)`, and the rate
`η_W = (2Υ^{om} + ½log₊λ₊ + e^{om} + W^{1/2})/W` tends to zero (`Problem.osumEta`).

Departure: `η_W` has `2Υ^{om}` in place of the paper's `4Υ^{om}` (sufficient for
`appE:eq:om-Rbar`).
-/

open MeasureTheory Matrix Filter Topology Set Asymptotics

namespace BayesEIVR

namespace Problem

variable (P : Problem) (s : Scales)

/-- `e^{om}` at the problem sequence. -/
noncomputable def osumEomN (B κ ε₀ r CF : ℝ) (n : ℕ) : ℝ :=
  s.osumEom B κ ε₀ r n (P.sbar n) (P.osumA1n s B κ ε₀ r CF n) (P.osumA2n s B κ n)
    (P.osumEpsOm s B κ ε₀ r CF n)

/-- `Υ^{om}` at the problem sequence. -/
noncomputable def osumUpsN (B κ ε₀ r CF : ℝ) (n : ℕ) : ℝ :=
  s.osumUps B κ ε₀ r n (P.osumEpsOm s B κ ε₀ r CF n)

/-- `η_W = (2Υ^{om} + ½log₊λ₊ + e^{om} + W^{1/2})/W`. -/
noncomputable def osumEta (B κ ε₀ r CF : ℝ) (n : ℕ) : ℝ :=
  (2 * P.osumUpsN s B κ ε₀ r CF n + max (Real.log (s.lamPlus B κ)) 0 / 2 +
    P.osumEomN s B κ ε₀ r CF n + √(P.W s n)) / P.W s n

variable {P s}

set_option maxHeartbeats 1000000 in
-- several limits
/-- The orders of `ε^{om}`, `e^{om}`, `Υ^{om}` and `η_W`. -/
theorem osum_eta_facts (hA1 : P.A1) (hA2 : P.A2) (hB1 : P.B1 s) (hE3 : P.E3 s)
    {B κ ε₀ r CF : ℝ} (hB : 0 ≤ B) (hε : 0 < ε₀) (hr : 0 < r) (hκ : 0 ≤ κ) :
    Tendsto (P.osumEpsOm s B κ ε₀ r CF) atTop (𝓝 0) ∧
      Tendsto (P.osumEta s B κ ε₀ r CF) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0 < P.osumEpsOm s B κ ε₀ r CF n ∧ P.osumEpsOm s B κ ε₀ r CF n ≤ 1 / 2 ∧
        0 ≤ P.osumEomN s B κ ε₀ r CF n ∧ 0 ≤ P.osumUpsN s B κ ε₀ r CF n ∧
        0 < P.W s n ∧ 0 ≤ P.osumEta s B κ ε₀ r CF n ∧
        2 * P.osumUpsN s B κ ε₀ r CF n + √(P.W s n) ≤ P.osumEta s B κ ε₀ r CF n * P.W s n ∧
        max (Real.log (s.lamPlus B κ)) 0 / 2 + P.osumEomN s B κ ε₀ r CF n ≤
          P.osumEta s B κ ε₀ r CF n * P.W s n := by
  obtain ⟨hWt, hW⟩ := osum_W_facts hA1 hB1
  have hXV := osum_X_div_V (CF := CF) hA1 hA2 hB1 hE3 hB hε hr hκ
  have tsb := osum_sb_div_n hA1 hA2
  have hVt : Tendsto (P.osumV s) atTop atTop :=
    tendsto_atTop_mono' atTop (hW.mono fun n h ↦ h.2.1) hWt
  have hlm := s.lamMinus_pos hε B
  -- `ε^{om} → 0`
  have hsum : Tendsto (fun n ↦ √(P.osumX s B κ ε₀ r CF n / P.osumV s n) +
      √((P.sbar n : ℝ) / n) + (√(P.osumV s n))⁻¹) atTop (𝓝 0) := by
    have := ((hXV.sqrt.add tsb.sqrt).add (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp hVt)))
    simpa using this
  have hεom : Tendsto (P.osumEpsOm s B κ ε₀ r CF) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_
      (Eventually.of_forall fun n ↦ min_le_right _ _)
    filter_upwards [hW, eventually_ge_atTop 2] with n h hn
    exact le_min (by norm_num) (by positivity)
  -- the costs
  set c45 := max (s.osumc4 B κ ε₀ r ^ 2) (s.osumc5 B κ ε₀ r ^ 2)
  have hc45 : 0 ≤ c45 := (sq_nonneg _).trans (le_max_left _ _)
  have heom : Tendsto (fun n ↦ P.osumEomN s B κ ε₀ r CF n / P.W s n) atTop (𝓝 0) := by
    have hlim := ((hXV.const_mul 2).add hXV.sqrt).const_mul (6 * c45 / s.lamMinus ε₀ B)
    simp only [mul_zero, add_zero, Real.sqrt_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [hW, eventually_ge_atTop 2] with n h hn
      refine div_nonneg ?_ (by linarith [Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)])
      unfold osumEomN Scales.osumEom
      have : 0 < P.osumEpsOm s B κ ε₀ r CF n := lt_min (by norm_num) (by
        have : 0 < P.osumV s n := by
          linarith [Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)]
        positivity)
      positivity
    · filter_upwards [hW, eventually_ge_atTop 2] with n h hn
      have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
      have hWp : 0 < P.W s n := by linarith
      have hVp : 0 < P.osumV s n := by linarith
      set X := P.osumX s B κ ε₀ r CF n
      set V := P.osumV s n
      set e := P.osumEpsOm s B κ ε₀ r CF n
      have he : 0 < e := lt_min (by norm_num) (by positivity)
      have hX0 : 0 ≤ X := by
        unfold X osumX; positivity
      have hcase : e = 1 / 2 ∨ √(X / V) ≤ e := by
        rcases min_cases (1 / 2 : ℝ) (√(X / V) + √((P.sbar n : ℝ) / n) + (√V)⁻¹) with h | h
        · exact Or.inl h.1
        · right; rw [show e = _ from h.1]
          have : 0 ≤ √((P.sbar n : ℝ) / n) + (√V)⁻¹ := by positivity
          linarith
      have hb := osum_div_eps_le hX0 hVp hcase
      have hE : P.osumEomN s B κ ε₀ r CF n ≤ 2 * c45 / s.lamMinus ε₀ B * (X / e) := by
        unfold osumEomN Scales.osumEom
        have k : s.osumc4 B κ ε₀ r ^ 2 * ((P.sbar n : ℝ) ^ 2 * P.osumA1n s B κ ε₀ r CF n ^ 2 / n) +
            s.osumc5 B κ ε₀ r ^ 2 * ((P.sbar n : ℝ) ^ 4 * P.osumA2n s B κ n ^ 2 / (n : ℝ) ^ 3) ≤
            c45 * X := by
          unfold X osumX
          have := mul_le_mul_of_nonneg_right (le_max_left (s.osumc4 B κ ε₀ r ^ 2)
            (s.osumc5 B κ ε₀ r ^ 2)) (by positivity : (0 : ℝ) ≤
              (P.sbar n : ℝ) ^ 2 * P.osumA1n s B κ ε₀ r CF n ^ 2 / n)
          have := mul_le_mul_of_nonneg_right (le_max_right (s.osumc4 B κ ε₀ r ^ 2)
            (s.osumc5 B κ ε₀ r ^ 2)) (by positivity : (0 : ℝ) ≤
              (P.sbar n : ℝ) ^ 4 * P.osumA2n s B κ n ^ 2 / (n : ℝ) ^ 3)
          linarith
        calc 2 / (s.lamMinus ε₀ B * e) * _ ≤ 2 / (s.lamMinus ε₀ B * e) * (c45 * X) :=
              mul_le_mul_of_nonneg_left k (by positivity)
          _ = _ := by field_simp
      have hVW : V ≤ 3 * P.W s n := h.2.2
      rw [div_le_iff₀ hWp]
      have k1 : X / e ≤ 2 * X + √(X * V) := hb
      have k2 : √(X * V) = √(X / V) * V := by
        rw [show X * V = X / V * V ^ 2 by field_simp, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hVp.le]
      have k3 : 2 * X = 2 * (X / V) * V := by field_simp
      have hK : 0 ≤ 2 * c45 / s.lamMinus ε₀ B := by positivity
      have := mul_le_mul_of_nonneg_left k1 hK
      rw [k2, k3] at this
      have hXV0 : 0 ≤ 2 * (X / V) + √(X / V) := by positivity
      have h4 := mul_le_mul_of_nonneg_left hVW (mul_nonneg hK hXV0)
      have e5 : 2 * c45 / s.lamMinus ε₀ B * (2 * (X / V) * V + √(X / V) * V) =
          2 * c45 / s.lamMinus ε₀ B * (2 * (X / V) + √(X / V)) * V := by ring
      have e6 : 2 * c45 / s.lamMinus ε₀ B * (2 * (X / V) + √(X / V)) * (3 * P.W s n) =
          6 * c45 / s.lamMinus ε₀ B * (2 * (X / V) + √(X / V)) * P.W s n := by ring
      linarith
  have hWinv : Tendsto (fun n ↦ (P.W s n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hWt
  have hWsq : Tendsto (fun n ↦ (√(P.W s n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hWt)
  set c6 := s.osumc6 B κ ε₀ r
  have hups : Tendsto (fun n ↦ P.osumUpsN s B κ ε₀ r CF n / P.W s n) atTop (𝓝 0) := by
    have hlim := (hWinv.const_mul (4 * c6 ^ 2 / s.lamMinus ε₀ B + Real.log 4)).add
      (hWsq.const_mul (2 * c6 ^ 2 / s.lamMinus ε₀ B * √3))
    simp only [mul_zero, add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [hW, eventually_ge_atTop 2] with n h hn
      have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
      have hV : 0 < P.osumV s n := by linarith [h.1, h.2.1]
      have he : 0 < P.osumEpsOm s B κ ε₀ r CF n := lt_min (by norm_num) (by positivity)
      refine div_nonneg ?_ (by linarith [h.1])
      unfold osumUpsN Scales.osumUps
      have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
      positivity
    · filter_upwards [hW, eventually_ge_atTop 2] with n h hn
      have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hWp : 0 < P.W s n := by linarith [h.1]
      have hV : 0 < P.osumV s n := by linarith [h.1, h.2.1]
      set e := P.osumEpsOm s B κ ε₀ r CF n
      have he : 0 < e := lt_min (by norm_num) (by positivity)
      have hinv : e⁻¹ ≤ 2 + √(P.osumV s n) := by
        rcases min_cases (1 / 2 : ℝ) (√(P.osumX s B κ ε₀ r CF n / P.osumV s n) +
          √((P.sbar n : ℝ) / n) + (√(P.osumV s n))⁻¹) with hm | hm
        · rw [show e = 1 / 2 from hm.1]; norm_num
        · have k : (√(P.osumV s n))⁻¹ ≤ e := by
            rw [show e = _ from hm.1]
            have : 0 ≤ √(P.osumX s B κ ε₀ r CF n / P.osumV s n) + √((P.sbar n : ℝ) / n) := by
              positivity
            linarith
          have := inv_anti₀ (by positivity) k
          rw [inv_inv] at this; linarith
      have hsV : √(P.osumV s n) ≤ √3 * √(P.W s n) := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt h.2.2
      have hU : P.osumUpsN s B κ ε₀ r CF n ≤ 2 * c6 ^ 2 / s.lamMinus ε₀ B * (2 + √3 * √(P.W s n))
          + Real.log 4 := by
        unfold osumUpsN Scales.osumUps
        have k1 : 2 * c6 ^ 2 / (s.lamMinus ε₀ B * e * n) ≤ 2 * c6 ^ 2 / s.lamMinus ε₀ B * e⁻¹ := by
          have e0 : 2 * c6 ^ 2 / (s.lamMinus ε₀ B * e * n) =
              2 * c6 ^ 2 / s.lamMinus ε₀ B * e⁻¹ * (1 / n) := by field_simp
          rw [e0]
          exact mul_le_of_le_one_right (by positivity)
            (by rw [div_le_one (by positivity)]; exact hn1)
        have k2 := mul_le_mul_of_nonneg_left (hinv.trans
          (by linarith : 2 + √(P.osumV s n) ≤ 2 + √3 * √(P.W s n)))
          (by positivity : (0 : ℝ) ≤ 2 * c6 ^ 2 / s.lamMinus ε₀ B)
        have k3 := k1.trans k2
        exact add_le_add k3 le_rfl
      rw [div_le_iff₀ hWp]
      have hsW : (√(P.W s n))⁻¹ * P.W s n = √(P.W s n) := by
        have hs : 0 < √(P.W s n) := Real.sqrt_pos.2 hWp
        rw [inv_mul_eq_div, div_eq_iff hs.ne', Real.mul_self_sqrt hWp.le]
      have e1 : ((4 * c6 ^ 2 / s.lamMinus ε₀ B + Real.log 4) * (P.W s n)⁻¹ +
          2 * c6 ^ 2 / s.lamMinus ε₀ B * √3 * (√(P.W s n))⁻¹) * P.W s n =
          4 * c6 ^ 2 / s.lamMinus ε₀ B + Real.log 4 + 2 * c6 ^ 2 / s.lamMinus ε₀ B * √3 *
            √(P.W s n) := by
        rw [add_mul, mul_assoc, inv_mul_cancel₀ hWp.ne', mul_one, mul_assoc _ _ (P.W s n), hsW]
      rw [e1]
      have : 2 * c6 ^ 2 / s.lamMinus ε₀ B * (2 + √3 * √(P.W s n)) =
          4 * c6 ^ 2 / s.lamMinus ε₀ B + 2 * c6 ^ 2 / s.lamMinus ε₀ B * √3 * √(P.W s n) := by
        ring
      linarith
  have hη : Tendsto (P.osumEta s B κ ε₀ r CF) atTop (𝓝 0) := by
    have hlim := (((hups.const_mul 2).add (hWinv.const_mul
      (max (Real.log (s.lamPlus B κ)) 0 / 2))).add heom).add hWsq
    simp only [mul_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hW, eventually_ge_atTop 2] with n h hn
    have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
    have hWp : 0 < P.W s n := by linarith [h.1]
    unfold osumEta
    have hsW : (√(P.W s n))⁻¹ = √(P.W s n) / P.W s n := by
      field_simp; rw [Real.sq_sqrt hWp.le]
    rw [hsW]; field_simp
  refine ⟨hεom, hη, ?_⟩
  filter_upwards [hW, eventually_ge_atTop 2] with n h hn
  have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  have hWp : 0 < P.W s n := by linarith [h.1]
  have hV : 0 < P.osumV s n := by linarith [h.1, h.2.1]
  have he : 0 < P.osumEpsOm s B κ ε₀ r CF n := lt_min (by norm_num) (by positivity)
  have hE0 : 0 ≤ P.osumEomN s B κ ε₀ r CF n := by
    unfold osumEomN Scales.osumEom; positivity
  have hU0 : 0 ≤ P.osumUpsN s B κ ε₀ r CF n := by
    unfold osumUpsN Scales.osumUps
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); positivity
  have hm0 : 0 ≤ max (Real.log (s.lamPlus B κ)) 0 / 2 := by
    have := le_max_right (Real.log (s.lamPlus B κ)) 0; linarith
  have hηW : P.osumEta s B κ ε₀ r CF n * P.W s n = 2 * P.osumUpsN s B κ ε₀ r CF n +
      max (Real.log (s.lamPlus B κ)) 0 / 2 + P.osumEomN s B κ ε₀ r CF n + √(P.W s n) := by
    unfold osumEta; field_simp
  refine ⟨he, min_le_left _ _, hE0, hU0, hWp, ?_, ?_, ?_⟩
  · unfold osumEta; positivity
  · rw [hηW]; linarith
  · rw [hηW]; have := Real.sqrt_nonneg (P.W s n); linarith

end Problem

end BayesEIVR
