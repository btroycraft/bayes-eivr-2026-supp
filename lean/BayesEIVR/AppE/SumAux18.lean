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

/-- `ε_ψ ≲ ϑ² + ρ` for all large `n` (Appendix E, proof of Proposition `appE:prop:sum`,
main.tex 5533-5534). -/
lemma osum_epsPsi_le (hA1 : P.A1) (hA2 : P.A2) {B κ ε₀ r CF : ℝ} (hB : 0 ≤ B) (hε : 0 < ε₀)
    (hr : 0 < r) (hκ : 0 ≤ κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      0 ≤ P.osumEpsPsiN s B κ ε₀ r CF n ∧
      P.osumEpsPsiN s B κ ε₀ r CF n ≤ K * (P.ϑ s n ^ 2 + P.ρ n) := by
  set lm := s.lamMinus ε₀ B
  have hlm : 0 < lm := s.lamMinus_pos hε B
  have hlp : 0 < s.lamPlus B κ := s.lamPlus_pos (B := B) hκ
  have hM3 : 0 ≤ s.M3 B κ := s.M3_nonneg (B := B) hκ
  have hcg : 0 ≤ s.gainC1 B κ ε₀ r CF := s.gainC1_nonneg hε
  have hω := s.ω_pos
  have hα := s.α_pos
  set C := s.ordC κ B ε₀
  have hC : 0 ≤ C := by
    unfold C Scales.ordC; have := s.lamMinus_pos hε B; have := s.τz_pos; positivity
  set K1 := 2 * s.α ^ 4
  set K2 := 2 * (21 * s.ω * C) ^ 2 +
    4 * (2 * s.ω * (B + r) * s.lamPlus B κ + s.M3 B κ) ^ 2 * s.gainC1 B κ ε₀ r CF / lm
  set K := 4 * max K1 K2 / lm ^ 3
  have hK1 : 0 ≤ K1 := by unfold K1; positivity
  have hK2 : 0 ≤ K2 := by unfold K2; positivity
  refine ⟨K, by unfold K; positivity, ?_⟩
  filter_upwards [orders_b_explicit (s := s) hA1 hA2 (κ := κ) hε hB,
    P.eventually_ρ_nonneg' hA1] with n ho hρ
  obtain ⟨⟨-, hεM0, -⟩, -, -, hM⟩ := ho
  have hϑ : 0 ≤ P.ϑ s n := P.ϑ_nonneg s n
  set ϑ := P.ϑ s n
  set ρ := P.ρ n
  set eM := P.epsMom s κ B n
  have hsρ2 : √ρ ^ 2 = ρ := Real.sq_sqrt hρ
  refine ⟨?_, ?_⟩
  · unfold osumEpsPsiN Scales.osumEpsPsi osumGmax; positivity
  · unfold osumEpsPsiN Scales.osumEpsPsi Scales.osumThp osumGmax
    have h1 : 0 ≤ s.α ^ 2 * ϑ + s.ω * eM + 20 * s.ω * eM := by positivity
    have h2 : s.α ^ 2 * ϑ + s.ω * eM + 20 * s.ω * eM ≤ s.α ^ 2 * ϑ + 21 * s.ω * C * √ρ := by
      have := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 21 * s.ω)
      linarith
    have h3 : (s.α ^ 2 * ϑ + s.ω * eM + 20 * s.ω * eM) ^ 2 ≤
        K1 * ϑ ^ 2 + 2 * (21 * s.ω * C) ^ 2 * ρ := by
      have hs := pow_le_pow_left₀ h1 h2 2
      have hsq : (s.α ^ 2 * ϑ + 21 * s.ω * C * √ρ) ^ 2 ≤
          2 * (s.α ^ 2 * ϑ) ^ 2 + 2 * (21 * s.ω * C * √ρ) ^ 2 := by
        nlinarith [sq_nonneg (s.α ^ 2 * ϑ - 21 * s.ω * C * √ρ)]
      have e1 : 2 * (s.α ^ 2 * ϑ) ^ 2 = K1 * ϑ ^ 2 := by unfold K1; ring
      have e2 : 2 * (21 * s.ω * C * √ρ) ^ 2 = 2 * (21 * s.ω * C) ^ 2 * ρ := by
        rw [mul_pow, hsρ2]; ring
      linarith
    have e3 : 2 * (2 * s.ω * (B + r) * s.lamPlus B κ + s.M3 B κ) ^ 2 *
        (2 * s.gainC1 B κ ε₀ r CF * ρ) / lm =
        (4 * (2 * s.ω * (B + r) * s.lamPlus B κ + s.M3 B κ) ^ 2 *
          s.gainC1 B κ ε₀ r CF / lm) * ρ := by ring
    have h4 : (s.α ^ 2 * ϑ + s.ω * eM + 20 * s.ω * eM) ^ 2 +
        2 * (2 * s.ω * (B + r) * s.lamPlus B κ + s.M3 B κ) ^ 2 *
          (2 * s.gainC1 B κ ε₀ r CF * ρ) / lm ≤
        max K1 K2 * (ϑ ^ 2 + ρ) := by
      have k1 := mul_le_mul_of_nonneg_right (le_max_left K1 K2) (sq_nonneg ϑ)
      have k2 := mul_le_mul_of_nonneg_right (le_max_right K1 K2) hρ
      have : K1 * ϑ ^ 2 + K2 * ρ ≤ max K1 K2 * (ϑ ^ 2 + ρ) := by linarith
      have : K1 * ϑ ^ 2 + 2 * (21 * s.ω * C) ^ 2 * ρ +
          4 * (2 * s.ω * (B + r) * s.lamPlus B κ + s.M3 B κ) ^ 2 *
            s.gainC1 B κ ε₀ r CF / lm * ρ = K1 * ϑ ^ 2 + K2 * ρ := by unfold K2; ring
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 4 / lm ^ 3)
    have e4 : 4 * ((s.α ^ 2 * ϑ + s.ω * eM + 20 * s.ω * eM) ^ 2 +
        2 * (2 * s.ω * (B + r) * s.lamPlus B κ + s.M3 B κ) ^ 2 *
          (2 * s.gainC1 B κ ε₀ r CF * ρ) / lm) / lm ^ 3 =
        4 / lm ^ 3 * ((s.α ^ 2 * ϑ + s.ω * eM + 20 * s.ω * eM) ^ 2 +
        2 * (2 * s.ω * (B + r) * s.lamPlus B κ + s.M3 B κ) ^ 2 *
          (2 * s.gainC1 B κ ε₀ r CF * ρ) / lm) := by ring
    have e5 : 4 / lm ^ 3 * (max K1 K2 * (ϑ ^ 2 + ρ)) = K * (ϑ ^ 2 + ρ) := by unfold K; ring
    linarith

/-- `(log log n) / W → 0` under A1 and B1 (since `W ≥ ½ log n`). -/
lemma osum_xl_div_W_tendsto (hA1 : P.A1) (hB1 : P.B1 s) :
    Tendsto (fun n ↦ osumXl n / P.W s n) atTop (𝓝 0) := by
  obtain ⟨-, hW⟩ := osum_W_facts hA1 hB1
  have hlogt : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ 4 * (√(Real.log n))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hlogt)).const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hW, eventually_ge_atTop 16] with n hw hn
    have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog1 : 1 < Real.log n := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hx0 : 0 < osumXl n := Real.log_pos hlog1
    have hWp : 0 < P.W s n := by linarith [hw.1]
    exact div_nonneg hx0.le hWp.le
  · filter_upwards [hW, eventually_ge_atTop 16] with n hw hn
    have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog1 : 1 < Real.log n := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hlog0 : 0 < Real.log n := by linarith
    have hs : 0 < √(Real.log n) := Real.sqrt_pos.2 hlog0
    have hWp : 0 < P.W s n := by linarith [hw.1]
    have hxl : osumXl n ≤ 2 * √(Real.log n) := by
      have h1 : Real.log (Real.log n) = 2 * Real.log (√(Real.log n)) := by
        rw [Real.log_sqrt hlog0.le]; ring
      unfold osumXl
      rw [h1]
      linarith [Real.log_le_sub_one_of_pos hs]
    have hdiv : osumXl n / P.W s n ≤ osumXl n / (Real.log n / 2) :=
      div_le_div_of_nonneg_left (Real.log_pos hlog1).le (by linarith) hw.1
    refine hdiv.trans ?_
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log n / 2)]
    have e : 4 * (√(Real.log n))⁻¹ * (Real.log n / 2) = 2 * √(Real.log n) := by
      set u := √(Real.log n)
      have hu : u ^ 2 = Real.log n := Real.sq_sqrt hlog0.le
      rw [← hu]
      have hu0 : u ≠ 0 := hs.ne'
      field_simp
      ring
    linarith

/-- `ε^G / W^{1/2} → 0` under A1, B1 and B2 (Appendix E, proof of Proposition `appE:prop:sum`,
main.tex 5536-5537). -/
lemma osum_epsG_div_sqrtW_tendsto (hA1 : P.A1) (hB1 : P.B1 s) (hB2 : P.B2 s) {B κ ε₀ r : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε₀) (hr : 0 < r) (hκ : 0 ≤ κ) :
    Tendsto (fun n ↦ P.osumEpsG s B κ ε₀ r n / √(P.W s n)) atTop (𝓝 0) := by
  obtain ⟨-, hW⟩ := osum_W_facts hA1 hB1
  have hc2 : 0 ≤ s.decompC2 B κ ε₀ r := by
    unfold Scales.decompC2
    have := dirC1_nonneg (s := s) (B := B) hκ hε
    have := s.decompK0_nonneg B κ r
    have := s.decompK1_nonneg (κ := κ) hB hr.le hε
    positivity
  have hxlW := osum_xl_div_W_tendsto hA1 hB1
  have hB2' : Tendsto (fun n ↦ (((P.s0 n : ℝ) + Real.log n) ^ 2 / n) / P.W s n) atTop (𝓝 0) :=
    hB2.tendsto_div_nhds_zero
  have hlim : Tendsto (fun n ↦ s.decompC2 B κ ε₀ r *
      (√(osumXl n / P.W s n) +
        2 * √((((P.s0 n : ℝ) + Real.log n) ^ 2 / n) / P.W s n))) atTop (𝓝 0) := by
    have h1 := hxlW.sqrt
    have h2 := hB2'.sqrt.const_mul 2
    simpa using (h1.add h2).const_mul (s.decompC2 B κ ε₀ r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hW, eventually_ge_atTop 16] with n hw hn
    have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog1 : 1 < Real.log n := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hx0 : 0 < osumXl n := Real.log_pos hlog1
    have hWp : 0 < P.W s n := by linarith [hw.1]
    have hεG : 0 ≤ P.osumEpsG s B κ ε₀ r n := by
      unfold osumEpsG
      have : (0 : ℝ) ≤ P.s0 n := Nat.cast_nonneg _
      positivity
    exact div_nonneg hεG (Real.sqrt_nonneg _)
  · filter_upwards [hW, eventually_ge_atTop 16] with n hw hn
    have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hlog1 : 1 < Real.log n := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hx0 : 0 < osumXl n := Real.log_pos hlog1
    have hWp : 0 < P.W s n := by linarith [hw.1]
    have hs0 : (0 : ℝ) ≤ P.s0 n := Nat.cast_nonneg _
    have hxl_le : osumXl n ≤ P.s0 n + Real.log n := by
      unfold osumXl
      linarith [Real.log_le_self (by linarith : (0 : ℝ) ≤ Real.log n)]
    have e1 : √(osumXl n) / √(P.W s n) = √(osumXl n / P.W s n) :=
      (Real.sqrt_div hx0.le _).symm
    have e2 : ((P.s0 n + Real.log n) / √(n : ℝ)) / √(P.W s n) =
        √((((P.s0 n : ℝ) + Real.log n) ^ 2 / n) / P.W s n) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
        Real.sqrt_sq (by linarith)]
    have hmid : (osumXl n / √(n : ℝ)) / √(P.W s n) ≤
        ((P.s0 n + Real.log n) / √(n : ℝ)) / √(P.W s n) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hxl_le (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    unfold osumEpsG
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc2
    rw [add_div, add_div, e1, ← e2]
    linarith

/-- `ν_O ≤ √(propC2C)` under the fixed-`n` hypotheses `GeoHyp` (Lemma `appC:lem:sandwich`). -/
lemma osum_nu_le_sqrt_propC2C {n p sbar : ℕ} {θ : Truth n p} {B κ δ ε₀ r x ε : ℝ}
    (geo : s.GeoHyp θ sbar B κ δ ε₀ r x ε) {O : Finset (Fin p)} (hO : O.Nonempty) :
    s.nu θ O ≤ √(s.propC2C B κ ε₀ r) := by
  obtain ⟨⟨-, -⟩, ⟨hνO, hνc⟩, -, -⟩ :=
    s.sandwich_lemma θ geo.hn geo.hB geo.hκ geo.hδ0 geo.hδ geo.hD1 geo.hr geo.hε geo.hD2
  refine (hνO O hO).trans (Real.sqrt_le_sqrt (hνc.trans ?_))
  have hα := s.α_pos
  have hω := s.ω_pos
  have hε := geo.hε
  have hc1 := s.sandwichC1_nonneg (B := B) (r := r) geo.hκ
  have ha : 0 < s.α * s.τx ^ 2 := mul_pos hα (pow_pos s.τx_pos 2)
  have hden : 0 < ε₀ * (s.α * s.τx ^ 2) / (2 * (1 + s.ω * B ^ 2)) := by positivity
  have h1 : s.sandwichC1 B κ r / s.lamD θ B κ δ r ≤
      s.sandwichC1 B κ r / (ε₀ * (s.α * s.τx ^ 2) / (2 * (1 + s.ω * B ^ 2))) :=
    div_le_div_of_nonneg_left hc1 hden geo.hD2.2.1
  have e : s.sandwichC1 B κ r / (ε₀ * (s.α * s.τx ^ 2) / (2 * (1 + s.ω * B ^ 2))) =
      2 * (1 + s.ω * B ^ 2) * s.sandwichC1 B κ r / (ε₀ * s.α * s.τx ^ 2) := by
    field_simp
  unfold Scales.propC2C
  linarith

/-- The rank-free remainder tends to zero. -/
theorem osum_RF_tendsto (hA1 : P.A1) (hA2 : P.A2) (hB1 : P.B1 s) {B κ ε₀ r CF : ℝ}
    (hε : 0 < ε₀) (hκ : 0 ≤ κ) :
    Tendsto (P.osumRF s B κ ε₀ r CF) atTop (𝓝 0) := by
  have hlp : 0 < s.lamPlus B κ := s.lamPlus_pos (B := B) hκ
  have hcg : 0 ≤ s.gainC1 B κ ε₀ r CF := s.gainC1_nonneg hε
  have hK6 : 0 ≤ Real.log (s.osumK6 B κ) := Real.log_nonneg (le_max_right _ _)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set cL := |Real.log (s.lamPlus B κ / (2 * Real.pi))| / 2
  set K := Real.log 2 + 3 + 2 * s.gainC1 B κ ε₀ r CF + Real.log (s.osumK6 B κ) + cL
  have hK : 0 ≤ K := by unfold K cL; positivity
  have hΘt := osum_epsTh_tendsto hA1 hA2 hB1
  obtain ⟨-, -, hord⟩ := orders_a hA1 hA2
  obtain ⟨-, hW⟩ := osum_W_facts hA1 hB1
  set E : ℕ → ℝ := fun n ↦
    P.s0 n * Real.log 2 + P.sbar n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) +
      (P.s0 n * s.Λ (P.πn n) - n * (P.osumEpsTh s n - P.osumGmax s B κ ε₀ r CF n) +
        P.sbar n * Real.log (s.osumK6 B κ) +
        P.s0 n / 2 * Real.log (n * s.lamPlus B κ / (2 * Real.pi)) + 2 * Real.log 2)
  have hbot : Tendsto (fun n : ℕ ↦ -√(n : ℝ) / 4) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).atBot_div_const (by norm_num : (0 : ℝ) < 4)
  have hE : Tendsto E atTop atBot := by
    refine tendsto_atBot_mono' atTop ?_ hbot
    filter_upwards [eventually_orders hA1, hB1.1, hord, hW,
      hΘt.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * (K + 1)))),
      eventually_ge_atTop 64] with n hEO hΛ hO hw hΘ hn64
    obtain ⟨hL1, -, -, -, hlog0, hs1, -, hn1⟩ := hEO
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    have hn64' : (64 : ℝ) ≤ n := by exact_mod_cast hn64
    have hs0_1 : (1 : ℝ) ≤ P.s0 n := by exact_mod_cast hs1
    have hlogs0 : 0 ≤ Real.log (P.s0 n) := Real.log_nonneg hs0_1
    have hsb0 : (0 : ℝ) ≤ P.sbar n := Nat.cast_nonneg _
    set eT := P.osumEpsTh s n
    have heT0 : 0 ≤ eT := Real.sqrt_nonneg _
    have hnρ1 : 1 ≤ (n : ℝ) * P.ρ n := by linarith [hO.1]
    have hρ0 : 0 ≤ P.ρ n := (mul_nonneg_iff_of_pos_left hn').1 (by linarith)
    have hW0 : 0 ≤ P.W s n := by linarith [hw.1]
    have hS0V : 0 ≤ (P.s0 n : ℝ) * (P.W s n + Real.log (P.s0 n)) := by positivity
    have hneT2 : (n : ℝ) * eT ^ 2 = n * P.ρ n + P.s0 n * (P.W s n + Real.log (P.s0 n)) := by
      unfold eT osumEpsTh
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    have hnρ_le : (n : ℝ) * P.ρ n ≤ n * eT ^ 2 := by linarith
    have hs0V_le : (P.s0 n : ℝ) * (P.W s n + Real.log (P.s0 n)) ≤ n * eT ^ 2 := by linarith
    have hs0_le : (P.s0 n : ℝ) ≤ n * eT ^ 2 := by linarith [hO.1]
    have hsb_le : (P.sbar n : ℝ) ≤ n * eT ^ 2 := by
      have : (P.sbar n : ℝ) ≤ P.sbar n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) :=
        le_mul_of_one_le_right hsb0 hL1
      linarith [hO.2.1]
    -- bound each positive term of `E n` by a multiple of `n e_Θ²`
    have t1 : P.s0 n * Real.log 2 ≤ Real.log 2 * (n * eT ^ 2) := by
      rw [mul_comm (P.s0 n : ℝ)]; exact mul_le_mul_of_nonneg_left hs0_le hlog2
    have t2 : P.sbar n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ n * eT ^ 2 :=
      hO.2.1.trans hnρ_le
    have t3 : P.s0 n * s.Λ (P.πn n) ≤ n * eT ^ 2 := by
      have : s.Λ (P.πn n) ≤ P.W s n + Real.log (P.s0 n) := by unfold W; linarith
      exact (mul_le_mul_of_nonneg_left this (by linarith)).trans hs0V_le
    have t4 : (n : ℝ) * P.osumGmax s B κ ε₀ r CF n ≤
        (2 * s.gainC1 B κ ε₀ r CF) * (n * eT ^ 2) := by
      unfold osumGmax
      have e : (n : ℝ) * (2 * s.gainC1 B κ ε₀ r CF * P.ρ n) =
          2 * s.gainC1 B κ ε₀ r CF * (n * P.ρ n) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hnρ_le (by positivity)
    have t5 : P.sbar n * Real.log (s.osumK6 B κ) ≤ Real.log (s.osumK6 B κ) * (n * eT ^ 2) := by
      rw [mul_comm (P.sbar n : ℝ)]; exact mul_le_mul_of_nonneg_left hsb_le hK6
    have t6 : P.s0 n / 2 * Real.log (n * s.lamPlus B κ / (2 * Real.pi)) ≤
        (1 + cL) * (n * eT ^ 2) := by
      have hdiv : (n : ℝ) * s.lamPlus B κ / (2 * Real.pi) =
          n * (s.lamPlus B κ / (2 * Real.pi)) := by ring
      rw [hdiv, Real.log_mul hn'.ne' (by positivity)]
      have a1 : P.s0 n / 2 * Real.log n ≤ n * eT ^ 2 := by
        have e : (P.s0 n : ℝ) / 2 * Real.log n = P.s0 n * (Real.log n / 2) := by ring
        rw [e]
        exact (mul_le_mul_of_nonneg_left (by linarith [hw.1] : Real.log n / 2 ≤
          P.W s n + Real.log (P.s0 n)) (by linarith)).trans hs0V_le
      have a2 : P.s0 n / 2 * Real.log (s.lamPlus B κ / (2 * Real.pi)) ≤ cL * (n * eT ^ 2) := by
        have h1 : Real.log (s.lamPlus B κ / (2 * Real.pi)) / 2 ≤ cL :=
          div_le_div_of_nonneg_right (le_abs_self _) (by norm_num)
        have e : (P.s0 n : ℝ) / 2 * Real.log (s.lamPlus B κ / (2 * Real.pi)) =
            P.s0 n * (Real.log (s.lamPlus B κ / (2 * Real.pi)) / 2) := by ring
        rw [e]
        calc (P.s0 n : ℝ) * (Real.log (s.lamPlus B κ / (2 * Real.pi)) / 2)
            ≤ P.s0 n * cL := mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = cL * P.s0 n := by ring
          _ ≤ cL * (n * eT ^ 2) := mul_le_mul_of_nonneg_left hs0_le (by unfold cL; positivity)
      linarith
    have hE_le : E n ≤ -(n * eT) * (1 - K * eT) + 2 * Real.log 2 := by
      have hKsum : K * (n * eT ^ 2) = Real.log 2 * (n * eT ^ 2) + n * eT ^ 2 + n * eT ^ 2 +
          2 * s.gainC1 B κ ε₀ r CF * (n * eT ^ 2) + Real.log (s.osumK6 B κ) * (n * eT ^ 2) +
          (1 + cL) * (n * eT ^ 2) := by unfold K; ring
      have hfac : K * (n * eT ^ 2) - n * eT = -(n * eT) * (1 - K * eT) := by ring
      unfold E
      linarith
    have hKeT : K * eT ≤ 1 / 2 := by
      have h1 : eT * (2 * (K + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hΘ
      have h2 : 2 * K * eT ≤ eT * (2 * (K + 1)) := by
        have := mul_le_mul_of_nonneg_right (by linarith : 2 * K ≤ 2 * (K + 1)) heT0
        linarith
      linarith
    have hneT_ge : √(n : ℝ) ≤ n * eT := by
      have h1 : (n : ℝ) ≤ (n * eT) ^ 2 := by
        rw [mul_pow, show (n : ℝ) ^ 2 * eT ^ 2 = n * (n * eT ^ 2) by ring]
        exact le_mul_of_one_le_right hn'.le (by linarith)
      exact Real.sqrt_le_iff.2 ⟨mul_nonneg hn'.le heT0, h1⟩
    have hhalf : -(n * eT) * (1 - K * eT) ≤ -(n * eT) / 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : 1 / 2 ≤ 1 - K * eT)
        (mul_nonneg hn'.le heT0)
      linarith
    have hlog2_le : 2 * Real.log 2 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h8 : (8 : ℝ) ≤ √(n : ℝ) := by
      rw [show (8 : ℝ) = √64 by norm_num]
      exact Real.sqrt_le_sqrt hn64'
    linarith
  exact Real.tendsto_exp_atBot.comp hE

set_option maxHeartbeats 1000000 in
-- several factor limits and eventual bounds
/-- The factor `1 - ε^{tc}` tends to one and `ε^{sh}` satisfies `λ₊ε_ψ ≤ ε^{sh}ε_add`,
`ε^{sh} ∈ (0, 1]`, for all large `n`. -/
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
  obtain ⟨hε₀, -, hr, -, hD1, -⟩ := hcal
  obtain ⟨n0, hn0⟩ := hC1.exists
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hn0
  have hlm : 0 < s.lamMinus ε₀ B := s.lamMinus_pos hε₀ B
  have hlp : 0 < s.lamPlus B κ := s.lamPlus_pos (B := B) hD1.1
  have hM3 : 0 ≤ s.M3 B κ := s.M3_nonneg (B := B) hD1.1
  have hcg : 0 ≤ s.gainC1 B κ ε₀ r CF := s.gainC1_nonneg hε₀
  have hω := s.ω_pos
  obtain ⟨hρ, -, -⟩ := orders_a hA1 hA2
  obtain ⟨-, -, hmom_lim, heb_lim⟩ := orders_b s hA1 hA2 (κ := κ) hε₀ hB0
  have hΘ_lim := osum_epsTh_tendsto hA1 hA2 hB1
  have hϑ_lim := (P.window_a s hA1 hslack hB4).1
  obtain ⟨hεom_lim, -, hη_ev⟩ := osum_eta_facts (CF := CF) hA1 hA2 hB1 hE3 hB0 hε₀ hr.1 hD1.1
  -- factor 1: `1 - ε^{om} → 1`
  have hf_om : Tendsto (fun n ↦ 1 - P.osumEpsOm s B κ ε₀ r CF n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hεom_lim
  -- factor 2: `f_Θ → 1`
  have hf_Th : Tendsto (fun n ↦ s.osumFTh B κ ε₀ (P.epsMom s κ B n) (P.osumEpsTh s n))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ (20 * s.ω * P.epsMom s κ B n +
        s.M3 B κ * √(2 * P.osumEpsTh s n / s.lamMinus ε₀ B)) / s.lamMinus ε₀ B) atTop (𝓝 0) := by
      have a1 := hmom_lim.const_mul (20 * s.ω)
      have a2 := (((hΘ_lim.const_mul 2).div_const (s.lamMinus ε₀ B)).sqrt).const_mul (s.M3 B κ)
      simpa using (a1.add a2).div_const (s.lamMinus ε₀ B)
    simpa [Scales.osumFTh] using tendsto_const_nhds.sub h1
  -- factor 3: `f₁ → 1`
  have hf_1 : Tendsto (fun n ↦ s.osumF1 B κ ε₀ (P.epsMom s κ B n) (P.epsB s κ B ε₀ n)
      (P.osumGmax s B κ ε₀ r CF n)) atTop (𝓝 1) := by
    have hgm : Tendsto (P.osumGmax s B κ ε₀ r CF) atTop (𝓝 0) := by
      unfold osumGmax
      simpa using hρ.const_mul (2 * s.gainC1 B κ ε₀ r CF)
    have hden : Tendsto (fun n ↦ 1 + s.lamPlus B κ * (10 * s.ω * P.epsMom s κ B n +
        s.M3 B κ * (P.epsB s κ B ε₀ n + √(2 * P.osumGmax s B κ ε₀ r CF n / s.lamMinus ε₀ B))) /
        s.lamMinus ε₀ B ^ 2) atTop (𝓝 1) := by
      have a1 := hmom_lim.const_mul (10 * s.ω)
      have a2 := (heb_lim.add (((hgm.const_mul 2).div_const (s.lamMinus ε₀ B)).sqrt)).const_mul
        (s.M3 B κ)
      have a3 := ((a1.add a2).const_mul (s.lamPlus B κ)).div_const (s.lamMinus ε₀ B ^ 2)
      simpa using tendsto_const_nhds.add a3
    simpa [Scales.osumF1] using hden.inv₀ one_ne_zero
  -- factor 4: `f₂ → 1`
  have hf_2 : Tendsto (fun n ↦ s.osumF2 B κ ε₀ r (P.ϑ s n)) atTop (𝓝 1) := by
    have hden : Tendsto (fun n ↦ 1 + s.lamPlus B κ * s.osumKxi B r ^ 2 * P.ϑ s n ^ 2 /
        s.lamMinus ε₀ B ^ 3) atTop (𝓝 1) := by
      have a1 := ((hϑ_lim.pow 2).const_mul (s.lamPlus B κ * s.osumKxi B r ^ 2)).div_const
        (s.lamMinus ε₀ B ^ 3)
      simpa using tendsto_const_nhds.add a1
    simpa [Scales.osumF2] using hden.inv₀ one_ne_zero
  -- `λ₊ε_ψ/ε_add → 0` and `ε^{sh} → 0`
  obtain ⟨Kψ, hKψ, hψ_ev⟩ := osum_epsPsi_le (CF := CF) hA1 hA2 hB0 hε₀ hr.1 hD1.1
  have hpsi_lim : Tendsto (fun n ↦ s.lamPlus B κ * P.osumEpsPsiN s B κ ε₀ r CF n / εadd n)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hB4.const_mul (s.lamPlus B κ * Kψ)) ?_ ?_
    · filter_upwards [hψ_ev] with n h
      have := (hslack n).1
      exact div_nonneg (mul_nonneg hlp.le h.1) this.le
    · filter_upwards [hψ_ev] with n h
      have h1 := mul_le_mul_of_nonneg_left h.2 hlp.le
      have h2 := div_le_div_of_nonneg_right h1 (hslack n).1.le
      calc s.lamPlus B κ * P.osumEpsPsiN s B κ ε₀ r CF n / εadd n
          ≤ s.lamPlus B κ * (Kψ * (P.ϑ s n ^ 2 + P.ρ n)) / εadd n := h2
        _ = s.lamPlus B κ * Kψ * ((P.ϑ s n ^ 2 + P.ρ n) / εadd n) := by ring
  have hinvlog : Tendsto (fun n : ℕ ↦ 1 / Real.log (Real.exp 1 * n)) atTop (𝓝 0) := by
    have hlogt : Tendsto (fun n : ℕ ↦ Real.log (Real.exp 1 * n)) atTop atTop :=
      Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (Real.exp_pos 1))
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hlogt
  set S : ℕ → ℝ := fun n ↦ s.lamPlus B κ * P.osumEpsPsiN s B κ ε₀ r CF n / εadd n +
    1 / Real.log (Real.exp 1 * n)
  have hS_lim : Tendsto S atTop (𝓝 0) := by simpa [S] using hpsi_lim.add hinvlog
  have hsh_eq : P.osumEpsSh s B κ ε₀ r CF εadd =ᶠ[atTop] S := by
    filter_upwards [hS_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n h
    unfold osumEpsSh
    exact min_eq_right h
  have hsh_lim : Tendsto (P.osumEpsSh s B κ ε₀ r CF εadd) atTop (𝓝 0) :=
    hS_lim.congr' hsh_eq.symm
  -- factor 5: `1 - ε^{sh} → 1`
  have hf_sh : Tendsto (fun n ↦ 1 - P.osumEpsSh s B κ ε₀ r CF εadd n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hsh_lim
  -- product limit `1 - ε^{tc} → 1`
  have hctc_lim : Tendsto (P.osumCtc s B κ ε₀ r CF εadd) atTop (𝓝 1) := by
    unfold osumCtc
    simpa using (((hf_om.mul hf_Th).mul hf_1).mul hf_2).mul hf_sh
  refine ⟨hctc_lim, ?_⟩
  filter_upwards [hη_ev, orders_b_explicit (s := s) hA1 hA2 (κ := κ) hε₀ hB0,
    P.eventually_ρ_nonneg' hA1, hψ_ev, hsh_eq,
    hf_Th.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 1] with n hη ho hρ hψ hsheq hfTh_pos hn1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlog_en : 1 ≤ Real.log (Real.exp 1 * n) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
    linarith [Real.log_nonneg hn']
  have hinv_pos : 0 < 1 / Real.log (Real.exp 1 * n) := by positivity
  have hεadd := (hslack n).1
  have hsh_pos : 0 < P.osumEpsSh s B κ ε₀ r CF εadd n := by
    rw [hsheq]; unfold S
    have : 0 ≤ s.lamPlus B κ * P.osumEpsPsiN s B κ ε₀ r CF n / εadd n :=
      div_nonneg (mul_nonneg hlp.le hψ.1) hεadd.le
    linarith
  have hsh_half : P.osumEpsSh s B κ ε₀ r CF εadd n ≤ 1 / 2 := min_le_left _ _
  have hpsi_le : s.lamPlus B κ * P.osumEpsPsiN s B κ ε₀ r CF n ≤
      P.osumEpsSh s B κ ε₀ r CF εadd n * εadd n := by
    rw [← div_le_iff₀ hεadd, hsheq]
    unfold S; linarith
  -- each factor of `osumCtc` lies in `(0, 1]`
  have h1_pos : 0 < 1 - P.osumEpsOm s B κ ε₀ r CF n := by linarith [hη.2.1]
  have h1_le : 1 - P.osumEpsOm s B κ ε₀ r CF n ≤ 1 := by linarith [hη.1]
  have h2_pos : 0 < s.osumFTh B κ ε₀ (P.epsMom s κ B n) (P.osumEpsTh s n) := by linarith
  have h2_le : s.osumFTh B κ ε₀ (P.epsMom s κ B n) (P.osumEpsTh s n) ≤ 1 := by
    unfold Scales.osumFTh
    have : 0 ≤ (20 * s.ω * P.epsMom s κ B n +
        s.M3 B κ * √(2 * P.osumEpsTh s n / s.lamMinus ε₀ B)) / s.lamMinus ε₀ B := by
      have := ho.1.2.1; positivity
    linarith
  have h3_ge : 1 ≤ 1 + s.lamPlus B κ * (10 * s.ω * P.epsMom s κ B n +
      s.M3 B κ * (P.epsB s κ B ε₀ n + √(2 * P.osumGmax s B κ ε₀ r CF n / s.lamMinus ε₀ B))) /
      s.lamMinus ε₀ B ^ 2 := by
    have : 0 ≤ s.lamPlus B κ * (10 * s.ω * P.epsMom s κ B n +
        s.M3 B κ * (P.epsB s κ B ε₀ n + √(2 * P.osumGmax s B κ ε₀ r CF n / s.lamMinus ε₀ B))) /
        s.lamMinus ε₀ B ^ 2 := by
      have := ho.1.2.1; have := ho.1.2.2; unfold osumGmax; positivity
    linarith
  have h3_pos : 0 < s.osumF1 B κ ε₀ (P.epsMom s κ B n) (P.epsB s κ B ε₀ n)
      (P.osumGmax s B κ ε₀ r CF n) := inv_pos.2 (by linarith)
  have h3_le : s.osumF1 B κ ε₀ (P.epsMom s κ B n) (P.epsB s κ B ε₀ n)
      (P.osumGmax s B κ ε₀ r CF n) ≤ 1 := inv_le_one_of_one_le₀ h3_ge
  have h4_ge : 1 ≤ 1 + s.lamPlus B κ * s.osumKxi B r ^ 2 * P.ϑ s n ^ 2 /
      s.lamMinus ε₀ B ^ 3 := by
    have : 0 ≤ s.lamPlus B κ * s.osumKxi B r ^ 2 * P.ϑ s n ^ 2 / s.lamMinus ε₀ B ^ 3 := by
      positivity
    linarith
  have h4_pos : 0 < s.osumF2 B κ ε₀ r (P.ϑ s n) := inv_pos.2 (by linarith)
  have h4_le : s.osumF2 B κ ε₀ r (P.ϑ s n) ≤ 1 := inv_le_one_of_one_le₀ h4_ge
  have h5_pos : 0 < 1 - P.osumEpsSh s B κ ε₀ r CF εadd n := by linarith
  have h5_le : 1 - P.osumEpsSh s B κ ε₀ r CF εadd n ≤ 1 := by linarith
  have hctc_pos : 0 < P.osumCtc s B κ ε₀ r CF εadd n := by unfold osumCtc; positivity
  have hctc_le : P.osumCtc s B κ ε₀ r CF εadd n ≤ 1 := by
    unfold osumCtc
    have p12 : (1 - P.osumEpsOm s B κ ε₀ r CF n) *
        s.osumFTh B κ ε₀ (P.epsMom s κ B n) (P.osumEpsTh s n) ≤ 1 :=
      mul_le_one₀ h1_le h2_pos.le h2_le
    have p123 := mul_le_one₀ p12 h3_pos.le h3_le
    have p1234 := mul_le_one₀ p123 h4_pos.le h4_le
    exact mul_le_one₀ p1234 h5_pos.le h5_le
  exact ⟨hsh_pos, by linarith, hpsi_le, hctc_pos, hctc_le, h2_pos.le⟩

set_option maxHeartbeats 1000000 in
-- uniform threshold margin over omitted sets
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
  have hcal' := hcal
  obtain ⟨hε₀, -, hr, -, hD1, hD23⟩ := hcal
  have hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r := hD23.mono fun _ h ↦ h.1
  obtain ⟨n0, hn0⟩ := hC1.exists
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hn0
  have hlp : 0 < s.lamPlus B κ := s.lamPlus_pos (B := B) hD1.1
  obtain ⟨hWt, hW⟩ := osum_W_facts hA1 hB1
  obtain ⟨-, hη_lim, hη_ev⟩ := osum_eta_facts (CF := CF) hA1 hA2 hB1 hE3 hB0 hε₀ hr.1 hD1.1
  obtain ⟨hc_lim, -⟩ := osum_ctc_facts (CF := CF) hA1 hA2 hC1 hcal' hB1 hE3 hslack hB4
  have hxlW := osum_xl_div_W_tendsto hA1 hB1
  have hεGW := osum_epsG_div_sqrtW_tendsto hA1 hB1 hB2 hB0 hε₀ hr.1 hD1.1
  set X : ℕ → ℝ := fun n ↦ (P.θ n).maxLogGroups (g n) + 2 + osumXl n
  have hXW : Tendsto (fun n ↦ X n / P.W s n) atTop (𝓝 0) := by
    have h1 := hmax.tendsto_div_nhds_zero
    have h2 : Tendsto (fun n ↦ 2 / P.W s n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hWt).const_mul 2
    have h3 : Tendsto (fun n ↦ (P.θ n).maxLogGroups (g n) / P.W s n + 2 / P.W s n +
        osumXl n / P.W s n) atTop (𝓝 0) := by simpa using (h1.add h2).add hxlW
    refine h3.congr fun n ↦ ?_
    unfold X; ring
  set Cν := √(s.propC2C B κ ε₀ r)
  set α₁ : ℕ → ℝ := fun n ↦ √(2 * P.osumEta s B κ ε₀ r CF n) + (1 + Cν) * √(X n / P.W s n)
  set α₂ : ℕ → ℝ := fun n ↦
    √(s.lamPlus B κ) * (P.osumEpsG s B κ ε₀ r n / √(P.W s n)) / √2
  have hα₁ : Tendsto α₁ atTop (𝓝 0) := by
    have a1 := (hη_lim.const_mul 2).sqrt
    have a2 := hXW.sqrt.const_mul (1 + Cν)
    simpa [α₁] using a1.add a2
  have hα₂ : Tendsto α₂ atTop (𝓝 0) := by
    simpa [α₂] using (hεGW.const_mul (√(s.lamPlus B κ))).div_const √2
  have hgap : Tendsto (fun n ↦ √(P.osumCtc s B κ ε₀ r CF εadd n) * (√(1 + ε) - α₂ n) -
      (1 + α₁ n)) atTop (𝓝 (√(1 + ε) - 1)) := by
    have h1 := hc_lim.sqrt.mul ((tendsto_const_nhds (x := √(1 + ε))).sub hα₂)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).add hα₁
    simpa using h1.sub h2
  have hpos_gap : 0 < √(1 + ε) - 1 := by
    have h1 : √(1 : ℝ) < √(1 + ε) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
    rw [Real.sqrt_one] at h1
    linarith
  filter_upwards [eventually_geoHyp hA1 hA2 hC1 hD1 hr hε₀ hD2, hW, hη_ev, hgroup,
    hgap.eventually (Ioi_mem_nhds hpos_gap), eventually_ge_atTop 16] with
    n geo hw hη hg hcoef hn16
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hlog1 : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hx0 : 0 < osumXl n := Real.log_pos hlog1
  have hWp : 0 < P.W s n := hη.2.2.2.2.1
  have hη0 : 0 ≤ P.osumEta s B κ ε₀ r CF n := hη.2.2.2.2.2.1
  have hεG0 : 0 ≤ P.osumEpsG s B κ ε₀ r n := by
    unfold osumEpsG Scales.decompC2
    have := dirC1_nonneg (s := s) (B := B) hD1.1 hε₀
    have := s.decompK0_nonneg B κ r
    have := s.decompK1_nonneg (κ := κ) hB0 hr.1.le hε₀
    have : (0 : ℝ) ≤ P.s0 n := Nat.cast_nonneg _
    positivity
  have hα₂0 : 0 ≤ α₂ n := by unfold α₂; positivity
  have hX0 : 0 ≤ X n := by
    unfold X; have := (P.θ n).maxLogGroups_nonneg (g n); linarith
  have hposO : ∀ O ∈ Scales.osumOs (P.θ n), 0 < s.DeltaO (P.θ n) O ∧ 0 < s.nu (P.θ n) O := by
    intro O hO
    obtain ⟨hOS, hOne⟩ := Scales.mem_osumOs.1 hO
    have hℓ0 := (Truth.log_card_omitGroup_bounds (g := g n) hOne hOS).1
    have hT : P.W s n + Real.log ((P.θ n).omitGroup (g n) O).card / O.card ≤
        thr (P.W s n) (Real.log ((P.θ n).omitGroup (g n) O).card / O.card) (s.nu (P.θ n) O) :=
      le_thr_of_nonneg hWp hℓ0 (Real.sqrt_nonneg _)
    have hΔ : 0 < s.DeltaO (P.θ n) O := by
      have h1 := hg O hOne hOS
      have h2 : P.W s n ≤ thr (P.W s n) (Real.log ((P.θ n).omitGroup (g n) O).card / O.card)
          (s.nu (P.θ n) O) := by linarith
      have : (1 + ε) * P.W s n ≤ s.DeltaO (P.θ n) O :=
        (mul_le_mul_of_nonneg_left h2 (by linarith)).trans h1
      nlinarith
    exact ⟨hΔ, Scales.osum_nu_pos geo hOne hOS hΔ⟩
  refine ⟨hposO, fun O hO ↦ ?_⟩
  obtain ⟨hOS, hOne⟩ := Scales.mem_osumOs.1 hO
  obtain ⟨hΔ, hν⟩ := hposO O hO
  set ℓ₀ := Real.log ((P.θ n).omitGroup (g n) O).card / O.card
  set xO := (Real.log ((P.θ n).numGroups (g n) O.card) + 2 * Real.log (O.card + 1) +
      osumXl n) / O.card
  set T₀ := thr (P.W s n) ℓ₀ (s.nu (P.θ n) O)
  have hk1 : (1 : ℝ) ≤ O.card := by exact_mod_cast hOne.card_pos
  have hk0 : (0 : ℝ) < O.card := by linarith
  have hℓ0 : 0 ≤ ℓ₀ := (Truth.log_card_omitGroup_bounds (g := g n) hOne hOS).1
  have hP1 : (1 : ℝ) ≤ (P.θ n).numGroups (g n) O.card := by
    have : 0 < (P.θ n).numGroups (g n) O.card := by
      unfold Truth.numGroups
      exact Finset.card_pos.2 ⟨g n O, Finset.mem_image.2 ⟨O,
        Finset.mem_powersetCard.2 ⟨hOS, rfl⟩, rfl⟩⟩
    exact_mod_cast this
  have hlogP0 : 0 ≤ Real.log ((P.θ n).numGroups (g n) O.card) := Real.log_nonneg hP1
  have hlogP_le : Real.log ((P.θ n).numGroups (g n) O.card) ≤ (P.θ n).maxLogGroups (g n) := by
    unfold Truth.maxLogGroups
    have hmem : O.card ∈ Finset.range ((P.θ n).supp.card + 1) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card hOS))
    exact Finset.le_sup' (f := fun k ↦ Real.log ((P.θ n).numGroups (g n) k)) hmem
  have hlogk0 : 0 ≤ Real.log ((O.card : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlogk_le : Real.log ((O.card : ℝ) + 1) ≤ O.card := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (O.card : ℝ) + 1)]
  have hxO0 : 0 ≤ xO := by unfold xO; positivity
  have hxO_le : xO ≤ X n := by
    unfold xO X
    rw [div_le_iff₀ hk0]
    have a1 : Real.log ((P.θ n).numGroups (g n) O.card) ≤ (P.θ n).maxLogGroups (g n) * O.card :=
      hlogP_le.trans (le_mul_of_one_le_right ((P.θ n).maxLogGroups_nonneg (g n)) hk1)
    have a2 : osumXl n ≤ osumXl n * O.card := le_mul_of_one_le_right hx0.le hk1
    linarith
  have hell : Scales.osumEll (P.θ n) (g n) (osumXl n) O = ℓ₀ + xO := by
    unfold Scales.osumEll ℓ₀ xO; ring
  have hW_T₀ : P.W s n ≤ T₀ := by linarith [le_thr hWp hℓ0 hν]
  have hsW_T₀ : √(P.W s n) ≤ √T₀ := Real.sqrt_le_sqrt hW_T₀
  have hν_le : s.nu (P.θ n) O ≤ Cν := osum_nu_le_sqrt_propC2C geo hOne
  -- upper bound on LHS via `sqrt_thr_add_le`
  have hthr_le : √(thr ((1 + 2 * P.osumEta s B κ ε₀ r CF n) * P.W s n)
      (Scales.osumEll (P.θ n) (g n) (osumXl n) O) (s.nu (P.θ n) O)) ≤
      (1 + α₁ n) * √T₀ := by
    rw [show (1 + 2 * P.osumEta s B κ ε₀ r CF n) * P.W s n =
        P.W s n + 2 * P.osumEta s B κ ε₀ r CF n * P.W s n by ring, hell]
    have hadd := sqrt_thr_add_le hWp hℓ0 hν
      (w' := 2 * P.osumEta s B κ ε₀ r CF n * P.W s n) (by positivity) hxO0
    have h1 : √(2 * P.osumEta s B κ ε₀ r CF n * P.W s n) ≤
        √(2 * P.osumEta s B κ ε₀ r CF n) * √T₀ := by
      rw [Real.sqrt_mul (by positivity)]
      exact mul_le_mul_of_nonneg_left hsW_T₀ (Real.sqrt_nonneg _)
    have h2 : (1 + s.nu (P.θ n) O) * √xO ≤ (1 + Cν) * √(X n / P.W s n) * √T₀ := by
      have hxsq : √xO ≤ √(X n / P.W s n) * √T₀ := by
        calc √xO ≤ √(X n) := Real.sqrt_le_sqrt hxO_le
          _ = √(X n / P.W s n * P.W s n) := by rw [div_mul_cancel₀ _ hWp.ne']
          _ = √(X n / P.W s n) * √(P.W s n) := Real.sqrt_mul (div_nonneg hX0 hWp.le) _
          _ ≤ √(X n / P.W s n) * √T₀ := mul_le_mul_of_nonneg_left hsW_T₀ (Real.sqrt_nonneg _)
      calc (1 + s.nu (P.θ n) O) * √xO ≤ (1 + Cν) * √xO :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ ≤ (1 + Cν) * (√(X n / P.W s n) * √T₀) :=
            mul_le_mul_of_nonneg_left hxsq (by positivity)
        _ = (1 + Cν) * √(X n / P.W s n) * √T₀ := by ring
    unfold α₁
    linarith
  have hLHS : √(2 * thr ((1 + 2 * P.osumEta s B κ ε₀ r CF n) * P.W s n)
      (Scales.osumEll (P.θ n) (g n) (osumXl n) O) (s.nu (P.θ n) O)) ≤
      (1 + α₁ n) * √(2 * T₀) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have := mul_le_mul_of_nonneg_left hthr_le (Real.sqrt_nonneg (2 : ℝ))
    linarith
  -- lower bound on RHS via `GroupedAt`
  have hΔ_ge : √(1 + ε) * √(2 * T₀) ≤ √(2 * s.DeltaO (P.θ n) O) := by
    rw [← Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 1 + ε)]
    refine Real.sqrt_le_sqrt ?_
    have h1 := hg O hOne hOS
    have e : (1 + ε) * (2 * T₀) = 2 * ((1 + ε) * T₀) := by ring
    linarith
  have hεG_le : √(s.lamPlus B κ) * P.osumEpsG s B κ ε₀ r n ≤ α₂ n * √(2 * T₀) := by
    have e : √(s.lamPlus B κ) * P.osumEpsG s B κ ε₀ r n = α₂ n * √(2 * P.W s n) := by
      unfold α₂
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : (0 : ℝ) < √2 := by positivity
      have hsW : 0 < √(P.W s n) := Real.sqrt_pos.2 hWp
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hα₂0
  have hRHS : √(P.osumCtc s B κ ε₀ r CF εadd n) * (√(1 + ε) - α₂ n) * √(2 * T₀) ≤
      √(P.osumCtc s B κ ε₀ r CF εadd n) *
        (√(2 * s.DeltaO (P.θ n) O) - √(s.lamPlus B κ) * P.osumEpsG s B κ ε₀ r n) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    linarith
  have hmid : (1 + α₁ n) * √(2 * T₀) ≤
      √(P.osumCtc s B κ ε₀ r CF εadd n) * (√(1 + ε) - α₂ n) * √(2 * T₀) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  exact hLHS.trans (hmid.trans hRHS)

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
