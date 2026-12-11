import BayesEIVR.AppR.BenchAux5

/-!
# Appendix R: Proposition `appR:prop:bench`(b), uniformity, and particular cases

Paper: `/repos/bayes_reg/main.tex`, Appendix R ("The regression benchmark"),
Proposition `appR:prop:bench`(b) and its proof (lines 6320–6329 and 6630–6649).

Definitions:
- `R4At`: pointwise R4 signal-to-penalty ratio floor `a ≤ n b_{min}² / (W + log(e p))`.

Main results:
- `prop_bench_b_uniform`: uniform convergence
  `Π(S₀ ∣ Y, X₀, 𝒞) - {∑_{k=0}^{s̄ - |S₀|} μ^k / k!}⁻¹ → 0` in probability under R1–R4.
- `prop_bench_b_select_uniform`: uniform selection consistency `Π(S₀ ∣ Y, X₀, 𝒞) → 1` when
  `W - log(p - |S₀|) - ½ log log(p - |S₀|) → ∞`.
- `prop_bench_b_converse`: converse under `s̄ ≥ |S₀| + 1` — selection consistency implies
  `W - log(p - |S₀|) - ½ log log(p - |S₀|) → ∞`.
- `prop_bench_b_boundary_uniform`: boundary limit `exp(-(8 / τ_x²)^{1/2} e^{-w})` when
  `W - log(p - |S₀|) - ½ log log(p - |S₀|) → w` and `s̄ - |S₀| → ∞`.

Departures from the paper:
- Instead of passing to subsequences for Proposition `appR:prop:bench`(b), the proof fixes
  `ε, δ > 0` and splits each sufficiently large `n` directly into the three deterministic cases
  `s̄ = |S₀|`, `s̄ ≥ |S₀| + 1 ∧ μ ≥ 4/ε`, and `s̄ ≥ |S₀| + 1 ∧ μ < 4/ε`. This yields the
  exact same uniform convergence in probability directly.
-/

open MeasureTheory Matrix Filter Topology Set
open scoped Real BigOperators

namespace BayesEIVR.Regression

/-! ### Exponential partial sums and R4 setup -/

section Setup

/-- Pointwise R4 lower bound at one `n` with ratio floor `a` (`appR:sec:setting`, R4):
`a ≤ n * min_{j ∈ S₀} β_{0j}² / (W + log(e p))`. -/
def R4At (s : Scales) {n p : ℕ} (πn a : ℝ) (θ : Truth n p) : Prop :=
  a ≤ (n : ℝ) * θ.betaMin ^ 2 / (regW s n πn + Real.log (Real.exp 1 * p))

lemma tendsto_exp_partial_sum (z : ℝ) :
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, z ^ k / (k.factorial : ℝ))
      atTop (𝓝 (Real.exp z)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp z).tendsto_sum_nat
  rwa [← Real.exp_eq_exp_ℝ] at h

lemma exists_exp_tail_lt {z η : ℝ} (hz : 0 ≤ z) (hη : 0 < η) :
    ∃ k0 : ℕ, 1 ≤ k0 ∧
      ∀ m : ℕ, ∑ k ∈ Finset.Ico (k0 + 1) (m + 1), z ^ k / (k.factorial : ℝ) < η := by
  have ht := tendsto_exp_partial_sum z
  have hev := ht.eventually (Ioi_mem_nhds (show Real.exp z - η < Real.exp z by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨max N 1, le_max_right N 1, fun m ↦ ?_⟩
  set k0 := max N 1
  have h1 : Real.exp z - η < ∑ k ∈ Finset.range (k0 + 1), z ^ k / (k.factorial : ℝ) :=
    hN (k0 + 1) (by omega)
  by_cases hm : m < k0 + 1
  · have hemp : Finset.Ico (k0 + 1) (m + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; exact hη
  · have hle : k0 + 1 ≤ m + 1 := by omega
    have hsplit : ∑ k ∈ Finset.range (m + 1), z ^ k / (k.factorial : ℝ) =
        (∑ k ∈ Finset.range (k0 + 1), z ^ k / (k.factorial : ℝ)) +
        ∑ k ∈ Finset.Ico (k0 + 1) (m + 1), z ^ k / (k.factorial : ℝ) := by
      have hun : Finset.range (k0 + 1) ∪ Finset.Ico (k0 + 1) (m + 1) = Finset.range (m + 1) := by
        ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (k0 + 1)) (Finset.Ico (k0 + 1) (m + 1)) := by
        rw [Finset.disjoint_left]
        intro k h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [← hun, Finset.sum_union hdisj]
    have hexp := Real.sum_le_exp_of_nonneg hz (m + 1)
    linarith

lemma sum_range_split_min (k0 d : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (d + 1), f k =
      (∑ k ∈ Finset.range (min k0 d + 1), f k) + ∑ k ∈ Finset.Ico (k0 + 1) (d + 1), f k := by
  by_cases h : d ≤ k0
  · have hmin : min k0 d = d := min_eq_right h
    have hemp : Finset.Ico (k0 + 1) (d + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hmin, hemp, Finset.sum_empty, add_zero]
  · have hmin : min k0 d = k0 := min_eq_left (by omega)
    rw [hmin]
    have hun : Finset.range (k0 + 1) ∪ Finset.Ico (k0 + 1) (d + 1) = Finset.range (d + 1) := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (k0 + 1)) (Finset.Ico (k0 + 1) (d + 1)) := by
      rw [Finset.disjoint_left]
      intro k h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [← hun, Finset.sum_union hdisj]

/-- Deterministic consequences of R2 and R3 needed for `𝓔_{s̄}` and `eq_R`. -/
lemma r2_r3_eventually_caps (s : Scales) (B : ℝ) {CR : ℝ} (hCR : 1 ≤ CR)
    {p s0 sbar : ℕ → ℕ} (hR2 : R2Seq p s0) (hR3 : R3Seq CR p s0 sbar) :
    ∀ᶠ n in atTop,
      s0 n ≤ sbar n ∧ s0 n + sbar n ≤ n ∧
      (sbar n : ℝ) * Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ^ 3 ≤ CR * n ∧
      epsOne (n - s0 n) (p n - s0 n) < 1 ∧
      (∀ k, 1 ≤ k → k ≤ sbar n →
        deltaK (n - s0 n) (p n - s0 n) k ≤ 1 / 2 ∧
        etaSq s (s0 n) (p n - s0 n) k ≤ s.τx ^ 2 * s.σ ^ 2 * n / 8 ∧
        Real.log (Real.exp 1 * (p n - s0 n : ℕ)) *
          (|kappaPlus s B CR n (s0 n) (p n - s0 n) k - 1| +
            deltaPlus s CR n (s0 n) (p n - s0 n) k) ≤ r3KappaBound s B CR) := by
  have hL_top : Tendsto (fun n ↦ Real.log (Real.exp 1 * (p n - s0 n : ℕ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp (tendsto_P_atTop hR2)).const_mul_atTop (Real.exp_pos 1))
  -- `(s0 n + 2 * sbar n * L) / n → 0`
  have hsbarL : ∀ᶠ n in atTop,
      36 * ((s0 n : ℝ) + 2 * (sbar n : ℝ) * Real.log (Real.exp 1 * (p n - s0 n : ℕ))) ≤
        (n : ℝ) / 8 ∧
      (s0 n : ℝ) + (sbar n : ℝ) ≤ n := by
    have hs0_sm : ∀ᶠ n in atTop, (s0 n : ℝ) / n ≤ 1 / 576 :=
      hR2.2.1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 576))
    have hL2_big : ∀ᶠ n in atTop, 1152 * CR ≤ Real.log (Real.exp 1 * (p n - s0 n : ℕ)) ^ 2 := by
      have h1 : ∀ᶠ n in atTop, Real.sqrt (1152 * CR) + 1 ≤
          Real.log (Real.exp 1 * (p n - s0 n : ℕ)) :=
        hL_top.eventually (eventually_ge_atTop _)
      filter_upwards [h1] with n hn
      have h0 : 0 ≤ Real.sqrt (1152 * CR) := Real.sqrt_nonneg _
      have hsq : Real.sqrt (1152 * CR) ^ 2 = 1152 * CR := Real.sq_sqrt (by linarith)
      nlinarith
    filter_upwards [R2Seq_eventually_basic hR2, hR3, hs0_sm, hL2_big] with n
      ⟨hn1, _, hs0p, hP3, _, _⟩ ⟨_, hR3n⟩ hs0n hL2
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    set L := Real.log (Real.exp 1 * (p n - s0 n : ℕ))
    have hL1 : 1 ≤ L := one_le_log_exp_mul hP3
    have hPcast : ((p n - s0 n : ℕ) : ℝ) = (p n : ℝ) - s0 n := Nat.cast_sub hs0p
    rw [← hPcast] at hR3n
    have hs0_le : (s0 n : ℝ) ≤ n / 576 := by
      have := (div_le_iff₀ hn').mp hs0n; linarith
    have hsbarL_le : (sbar n : ℝ) * L ≤ n / 1152 := by
      have h1 : 1152 * CR * ((sbar n : ℝ) * L) ≤ CR * n := by
        calc 1152 * CR * ((sbar n : ℝ) * L)
            ≤ L ^ 2 * ((sbar n : ℝ) * L) :=
              mul_le_mul_of_nonneg_right hL2 (by positivity)
          _ = (sbar n : ℝ) * L ^ 3 := by ring
          _ ≤ CR * n := hR3n
      have h2 : CR * (1152 * ((sbar n : ℝ) * L)) ≤ CR * n := by linarith
      have h3 : 1152 * ((sbar n : ℝ) * L) ≤ n := le_of_mul_le_mul_left h2 (by linarith)
      linarith
    have hsbar_le : (sbar n : ℝ) ≤ n / 1152 := by
      have : (sbar n : ℝ) ≤ (sbar n : ℝ) * L := by nlinarith [Nat.cast_nonneg (α := ℝ) (sbar n)]
      linarith
    exact ⟨by linarith, by linarith⟩
  have heps := (eq_fixedk s B hCR hR2 1).2.1.eventually (Iio_mem_nhds one_pos)
  filter_upwards [R2Seq_eventually_basic hR2, hR3, r3_uniform_bounds s B hCR hR2 hR3,
    hsbarL, heps] with n ⟨_, _, hs0p, hP3, _, _⟩ ⟨hs0bar, hR3n⟩ hR3u ⟨heta_s, hsum_s⟩ heps1
  have hPcast : ((p n - s0 n : ℕ) : ℝ) = (p n : ℝ) - s0 n := Nat.cast_sub hs0p
  rw [← hPcast] at hR3n
  have hsum_nat : s0 n + sbar n ≤ n := by exact_mod_cast hsum_s
  refine ⟨hs0bar, hsum_nat, hR3n, heps1, fun k hk1 hks ↦ ?_⟩
  obtain ⟨hdel, hkap⟩ := hR3u k hk1 hks
  refine ⟨hdel, ?_, hkap⟩
  unfold etaSq
  set L := Real.log (Real.exp 1 * (p n - s0 n : ℕ))
  have hL1 : 1 ≤ L := one_le_log_exp_mul hP3
  have hk_le : (k : ℝ) ≤ sbar n := by exact_mod_cast hks
  have hsbar1 : (1 : ℝ) ≤ sbar n := by exact_mod_cast (le_trans hk1 hks)
  have hinner : (s0 n : ℝ) + ((k : ℝ) + 1) * L ≤ (s0 n : ℝ) + 2 * (sbar n : ℝ) * L := by
    nlinarith
  have hts : 0 ≤ s.τx ^ 2 * s.σ ^ 2 := by positivity
  calc 36 * s.τx ^ 2 * s.σ ^ 2 * ((s0 n : ℝ) + ((k : ℝ) + 1) * L)
      = (s.τx ^ 2 * s.σ ^ 2) * (36 * ((s0 n : ℝ) + ((k : ℝ) + 1) * L)) := by ring
    _ ≤ (s.τx ^ 2 * s.σ ^ 2) * (36 * ((s0 n : ℝ) + 2 * (sbar n : ℝ) * L)) :=
        mul_le_mul_of_nonneg_left (by linarith) hts
    _ ≤ (s.τx ^ 2 * s.σ ^ 2) * ((n : ℝ) / 8) := mul_le_mul_of_nonneg_left heta_s hts
    _ = s.τx ^ 2 * s.σ ^ 2 * n / 8 := by ring

/-- Pointwise consequences of `R4At` when `Λ ≥ 0`, `n ≥ 1`, `1 ≤ s₀`, `3 ≤ p - s₀`. -/
lemma r4_consequences (s : Scales) {CR : ℝ} (hCR : 0 < CR) {n p : ℕ} (hn : 1 ≤ n)
    {θ : Truth n p} (hs0 : 1 ≤ θ.supp.card) (hP3 : 3 ≤ p - θ.supp.card)
    {πn a : ℝ} (hΛ : 0 ≤ s.Λ πn) (_ha : 0 ≤ a) (hR4 : R4At s πn a θ) :
    let s0 := θ.supp.card
    let P := p - s0
    let den := regW s n πn + Real.log (Real.exp 1 * p)
    0 ≤ regW s n πn ∧
    1 ≤ Real.log (Real.exp 1 * p) ∧
    1 ≤ den ∧
    (regC3 s CR / (16 * s.σ ^ 2) * a - 1) * den - Real.log (regC2 s CR) ≤
      omegaSig s CR n s0 πn θ.betaMin ∧
    (16 * s.σ ^ 2 * CR ≤ a →
      s.σ * Real.sqrt (2 * CR * (Real.log s0 + Real.log (Real.exp 1 * P)) / n) ≤
        θ.betaMin / 2) := by
  intro s0 P den
  have hσ := s.σ_pos
  have hC3 := regC3_pos s hCR
  have hs0p : s0 ≤ p := by simpa [s0] using Finset.card_le_univ θ.supp
  have hp1 : 1 ≤ p := by omega
  have hW_nn : 0 ≤ regW s n πn := by
    unfold regW
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    linarith
  have hlogep_ge1 : 1 ≤ Real.log (Real.exp 1 * p) := by
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * p) :=
          Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_pos 1])
  have hden_ge1 : 1 ≤ den := by linarith
  have hden_pos : 0 < den := by linarith
  have hnb : a * den ≤ (n : ℝ) * θ.betaMin ^ 2 := (le_div_iff₀ hden_pos).mp hR4
  have hlogs0_le : Real.log (s0 : ℝ) ≤ Real.log (Real.exp 1 * p) := by
    refine Real.log_le_log (Nat.cast_pos.mpr hs0) ?_
    have : (s0 : ℝ) ≤ p := by exact_mod_cast hs0p
    have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith
  have hOm : (regC3 s CR / (16 * s.σ ^ 2) * a - 1) * den - Real.log (regC2 s CR) ≤
      omegaSig s CR n s0 πn θ.betaMin := by
    unfold omegaSig
    have h1 : regC3 s CR / (16 * s.σ ^ 2) * (a * den) ≤
        regC3 s CR * n * θ.betaMin ^ 2 / (16 * s.σ ^ 2) := by
      calc regC3 s CR / (16 * s.σ ^ 2) * (a * den)
          ≤ regC3 s CR / (16 * s.σ ^ 2) * ((n : ℝ) * θ.betaMin ^ 2) :=
            mul_le_mul_of_nonneg_left hnb (by positivity)
        _ = regC3 s CR * n * θ.betaMin ^ 2 / (16 * s.σ ^ 2) := by ring
    linarith
  refine ⟨hW_nn, hlogep_ge1, hden_ge1, hOm, fun ha_big ↦ ?_⟩
  have hbm0 : 0 ≤ θ.betaMin := Real.iInf_nonneg fun _ ↦ abs_nonneg _
  have hP_le : (P : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p s0
  have hlogP_le : Real.log (Real.exp 1 * P) ≤ Real.log (Real.exp 1 * p) := by
    refine Real.log_le_log (by positivity) ?_
    nlinarith [Real.exp_pos 1]
  have hlogs_sum : Real.log (s0 : ℝ) + Real.log (Real.exp 1 * P) ≤ 2 * den := by linarith
  have hlog_nn : 0 ≤ Real.log (s0 : ℝ) + Real.log (Real.exp 1 * P) := by
    have h1 : 0 ≤ Real.log (s0 : ℝ) := Real.log_nonneg (by exact_mod_cast hs0)
    have h2 : 0 ≤ Real.log (Real.exp 1 * P) := le_trans zero_le_one (one_le_log_exp_mul hP3)
    linarith
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq_le : (s.σ * Real.sqrt (2 * CR * (Real.log s0 + Real.log (Real.exp 1 * P)) / n)) ^ 2 ≤
      (θ.betaMin / 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : 16 * s.σ ^ 2 * CR * den ≤ (n : ℝ) * θ.betaMin ^ 2 :=
      (mul_le_mul_of_nonneg_right ha_big hden_pos.le).trans hnb
    have h2 : s.σ ^ 2 * (2 * CR * (Real.log s0 + Real.log (Real.exp 1 * P))) ≤
        (n : ℝ) * (θ.betaMin / 2) ^ 2 := by
      have : s.σ ^ 2 * (2 * CR * (Real.log s0 + Real.log (Real.exp 1 * P))) ≤
          s.σ ^ 2 * (2 * CR * (2 * den)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogs_sum (by positivity))
          (sq_nonneg s.σ)
      linarith
    have h3 : s.σ ^ 2 * (2 * CR * (Real.log s0 + Real.log (Real.exp 1 * P)) / n) =
        s.σ ^ 2 * (2 * CR * (Real.log s0 + Real.log (Real.exp 1 * P))) / n := by ring
    rw [h3, div_le_iff₀ hn']
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by linarith)] at hsqrt

/-- Pointwise bound on `weightMinus` when `ζ_r² ≤ 2 log P` (`appR:sec:proof`, line 6640):
`w⁻_{k,r} ≤ √(π / 2) μ / √(log P)`. -/
lemma weightMinus_le_of_two_log (s : Scales) {CR : ℝ} (hCR : 0 < CR)
    {n p : ℕ} (hn : 0 < n) {θ : Truth n p} (h2s : 2 * θ.supp.card ≤ n)
    (hP3 : 3 ≤ p - θ.supp.card) (k : ℕ) (πn : ℝ)
    {ω : Noise n p} {r : Fin (p - θ.supp.card)}
    (hsq : zetaVec s hn θ ω r ^ 2 ≤ 2 * Real.log (p - θ.supp.card : ℕ)) :
    let s0 := θ.supp.card
    let P := p - s0
    weightMinus s CR n s0 P k πn (zetaVec s hn θ ω r) ≤
      Real.sqrt (π / 2) * regMu s n p s0 πn / Real.sqrt (Real.log P) := by
  intro s0 P
  set m := n - s0
  have hs0p : s0 ≤ p := by simpa [s0] using Finset.card_le_univ θ.supp
  have hsn : s0 < n := by omega
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hP0 : (0 : ℝ) < P := by positivity
  have hlog : 0 < Real.log P := lt_trans zero_lt_one (one_lt_log_of_three_le hP3)
  have hτx := s.τx_pos
  have hkm : kappaMinus s CR n s0 P k ≤ 1 := kappaMinus_le_one s hCR n s0 P k hP3
  have hdp : 0 ≤ deltaPlus s CR n s0 P k := deltaPlus_nonneg s hCR n s0 P k hP3
  have hm_ge : (n : ℝ) / 2 ≤ m := by
    have : (m : ℝ) = (n : ℝ) - s0 := Nat.cast_sub hsn.le
    have : 2 * (s0 : ℝ) ≤ n := by exact_mod_cast h2s
    linarith
  have h1 : Real.sqrt (2 * π * n / (s.τx ^ 2 * m * (1 + deltaPlus s CR n s0 P k))) ≤
      Real.sqrt (4 * π / s.τx ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    have hden : s.τx ^ 2 * (n / 2) ≤ s.τx ^ 2 * m * (1 + deltaPlus s CR n s0 P k) := by
      have : (m : ℝ) ≤ m * (1 + deltaPlus s CR n s0 P k) := by nlinarith
      nlinarith [sq_pos_of_pos hτx]
    calc 2 * π * n / (s.τx ^ 2 * m * (1 + deltaPlus s CR n s0 P k))
        ≤ 2 * π * n / (s.τx ^ 2 * (n / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 4 * π / s.τx ^ 2 := by field_simp; ring
  have h2 : Real.exp (kappaMinus s CR n s0 P k * zetaVec s hn θ ω r ^ 2 / 2) ≤ P := by
    have hexp : kappaMinus s CR n s0 P k * zetaVec s hn θ ω r ^ 2 / 2 ≤ Real.log P := by
      have h3 : kappaMinus s CR n s0 P k * zetaVec s hn θ ω r ^ 2 ≤ zetaVec s hn θ ω r ^ 2 := by
        nlinarith [sq_nonneg (zetaVec s hn θ ω r)]
      linarith
    calc Real.exp (kappaMinus s CR n s0 P k * zetaVec s hn θ ω r ^ 2 / 2)
        ≤ Real.exp (Real.log P) := Real.exp_le_exp.mpr hexp
      _ = P := Real.exp_log hP0
  have hident : Real.exp (-(regW s n πn)) * Real.sqrt (4 * π / s.τx ^ 2) * P =
      Real.sqrt (π / 2) * regMu s n p s0 πn / Real.sqrt (Real.log P) := by
    unfold regMu
    have hPcast : (P : ℝ) = (p : ℝ) - s0 := Nat.cast_sub hs0p
    rw [← hPcast]
    have hsq : Real.sqrt (π / 2) * Real.sqrt (8 / s.τx ^ 2) = Real.sqrt (4 * π / s.τx ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have hsqL : Real.sqrt (Real.log P) ≠ 0 := (Real.sqrt_pos.mpr hlog).ne'
    calc Real.exp (-(regW s n πn)) * Real.sqrt (4 * π / s.τx ^ 2) * P
        = Real.exp (-(regW s n πn)) * (Real.sqrt (π / 2) * Real.sqrt (8 / s.τx ^ 2)) * P := by
          rw [hsq]
      _ = Real.sqrt (π / 2) *
          (Real.sqrt (8 / s.τx ^ 2) * P * Real.sqrt (Real.log P) * Real.exp (-(regW s n πn))) /
          Real.sqrt (Real.log P) := by field_simp
  unfold weightMinus
  calc Real.exp (-(regW s n πn)) *
        Real.sqrt (2 * π * n / (s.τx ^ 2 * m * (1 + deltaPlus s CR n s0 P k))) *
        Real.exp (kappaMinus s CR n s0 P k * zetaVec s hn θ ω r ^ 2 / 2)
      ≤ Real.exp (-(regW s n πn)) * Real.sqrt (4 * π / s.τx ^ 2) * P :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) h2
          (Real.exp_pos _).le (by positivity)
    _ = Real.sqrt (π / 2) * regMu s n p s0 πn / Real.sqrt (Real.log P) := hident

end Setup

/-! ### Three cases of Proposition `appR:prop:bench`(b) -/

section PartB

/-- Helper: `|a⁻¹ - b⁻¹| ≤ |a - b|` for `1 ≤ a` and `1 ≤ b`. -/
private lemma abs_inv_sub_inv_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |a⁻¹ - b⁻¹| ≤ |a - b| := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp
  rw [h1, abs_div, abs_sub_comm, abs_of_pos (mul_pos ha0 hb0)]
  exact div_le_self (abs_nonneg _) (by nlinarith)

/-- Case 1 of Proposition `appR:prop:bench`(b): `s̄ = |S₀|`. -/
private lemma prop_bench_b_case1 (s : Scales) (B : ℝ) {CR : ℝ} (hCR : 1 ≤ CR)
    {p s0 sbar : ℕ → ℕ} (hR2 : R2Seq p s0) (hR3 : R3Seq CR p s0 sbar)
    {πn a : ℕ → ℝ} (hπ : ∀ᶠ n in atTop, 0 < πn n ∧ πn n < 1)
    (hΛ : ∀ᶠ n in atTop, 0 ≤ s.Λ (πn n)) (ha : Tendsto a atTop atTop)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, sbar n = s0 n → ∀ θ : Truth n (p n),
      θ.supp.card = s0 n → R1At B CR θ → R4At s (πn n) (a n) θ →
      noiseLaw n (p n) {ω |
        ε < |regPosterior s (regY s θ ω) (regX s θ ω) (πn n) (capClass (p n) (sbar n)) θ.supp -
          poissonLim s n (p n) (s0 n) (sbar n) (πn n)|} ≤ ENNReal.ofReal δ := by
  have hCR0 : 0 < CR := by linarith
  have hC3 := regC3_pos s hCR0; have hC0 := regC0_pos s B CR
  have hτx := s.τx_pos; have hσ := s.σ_pos
  have hP_top := tendsto_P_atTop hR2
  have hlogP_top : Tendsto (fun n ↦ Real.log (p n - s0 n : ℕ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hP_top)
  -- Probability bounds `≤ δ / 3` each
  have hprob_reg : ∀ᶠ n in atTop,
      8 / (Real.exp 1 * (p n - s0 n : ℕ)) + Real.exp (-(n : ℝ) / 10) ≤ δ / 3 := by
    have h1 : Tendsto (fun n ↦ 8 / (Real.exp 1 * (p n - s0 n : ℕ))) atTop (𝓝 0) := by
      have ht := (tendsto_natCast_atTop_atTop.comp hP_top).const_mul_atTop (Real.exp_pos 1)
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ht).const_mul 8
    have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) / 10)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
        (by norm_num : -(1 / 10 : ℝ) < 0)).congr fun n ↦ by ring)
    have h12 : Tendsto (fun n ↦ 8 / (Real.exp 1 * (p n - s0 n : ℕ)) +
        Real.exp (-(n : ℝ) / 10)) atTop (𝓝 0) := by simpa only [add_zero] using h1.add h2
    exact h12.eventually (Iic_mem_nhds (by positivity))
  have hprob_u : ∀ᶠ n in atTop, (Real.sqrt π * Real.log (p n - s0 n : ℕ))⁻¹ ≤ δ / 3 := by
    have ht := tendsto_inv_atTop_zero.comp
      (hlogP_top.const_mul_atTop (Real.sqrt_pos.mpr Real.pi_pos))
    exact ht.eventually (Iic_mem_nhds (by positivity))
  have hprob_V : ∀ᶠ n in atTop,
      (stdGauss (Fin (p n - s0 n)) {ζ | (1 : ℝ) <
        |expHalfSqSum (p n - s0 n) ζ / expHalfSqScale (p n - s0 n) - 1|}).toReal ≤ δ / 3 :=
    ((expHalfSqSum_ratio_tendsto one_pos).comp hP_top).eventually (Iic_mem_nhds (by positivity))
  -- Large `a n` threshold so `2 C0 exp(-Ω) (1 + exp(C5/2) wbar) ≤ ε` and `≤ 1/2`
  set Cw : ℝ := 1 + Real.exp (regC5 CR / 2) * (2 * barWConst s B CR * Real.sqrt (8 / s.τx ^ 2))
  have hCw_ge1 : 1 ≤ Cw := by
    have := barWConst_pos s B CR; unfold Cw; linarith [show (0 : ℝ) ≤ Real.exp (regC5 CR / 2) *
      (2 * barWConst s B CR * Real.sqrt (8 / s.τx ^ 2)) by positivity]
  set M_a : ℝ := max (16 * s.σ ^ 2 * CR)
    (16 * s.σ ^ 2 / regC3 s CR *
      (3 + Real.log Cw + |Real.log (regC2 s CR)| + Real.log (max 2 (2 * regC0 s B CR / ε)) + 1))
  have ha_big : ∀ᶠ n in atTop, M_a ≤ a n := ha.eventually (eventually_ge_atTop M_a)
  filter_upwards [R2Seq_eventually_basic hR2, r2_r3_eventually_caps s B hCR hR2 hR3,
    hπ, hΛ, ha_big, hprob_reg, hprob_u, hprob_V] with n
    ⟨hn1, hs0, hs0p, hP3, h2s, hsnlog⟩ ⟨hs0bar, hs0sbar_le, hR3n, heps1, hR3k⟩
    ⟨hπ0, hπ1⟩ hΛn han hpreg hpu hpV
  intro hsbar_eq θ hθcard hR1 hR4
  have hn : 0 < n := by omega
  rw [← hθcard] at hs0 hs0p hP3 h2s hsnlog hs0bar hs0sbar_le hR3n heps1 hR3k
  rw [← hθcard] at hpreg hpu hpV hsbar_eq ⊢
  set P := p n - θ.supp.card
  have hne : (Finset.univ : Finset (Fin P)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  set Eu : Set (Fin P → ℝ) := {ζ | uLevel P < Finset.univ.sup' hne (fun r ↦ ζ r ^ 2)}
  set EV : Set (Fin P → ℝ) := {ζ | (1 : ℝ) < |expHalfSqSum P ζ / expHalfSqScale P - 1|}
  -- Show bad event is contained in `(regEvent ... sbar n)ᶜ ∪ zetaVec ⁻¹' (Eu ∪ EV)`
  have hsub : {ω : Noise n (p n) |
      ε < |regPosterior s (regY s θ ω) (regX s θ ω) (πn n) (capClass (p n) (sbar n)) θ.supp -
        poissonLim s n (p n) θ.supp.card (sbar n) (πn n)|} ⊆
      (regEvent s CR θ (sbar n))ᶜ ∪ zetaVec s hn θ ⁻¹' (Eu ∪ EV) := by
    intro ω hω
    by_cases hE : ω ∈ regEvent s CR θ (sbar n)
    · right
      by_contra hnot
      simp only [mem_preimage, mem_union, not_or, Eu, EV] at hnot
      have hmax : ∀ r : Fin P, zetaVec s hn θ ω r ^ 2 ≤ uLevel P := fun r ↦
        (Finset.le_sup' (fun r ↦ zetaVec s hn θ ω r ^ 2) (Finset.mem_univ r)).trans
          (not_lt.mp hnot.1)
      have hV1 : |expHalfSqSum P (zetaVec s hn θ ω) / expHalfSqScale P - 1| ≤ 1 :=
        not_lt.mp hnot.2
      have hVr_le2 : expHalfSqSum P (zetaVec s hn θ ω) / expHalfSqScale P ≤ 2 := by
        linarith [(abs_le.mp hV1).2]
      have ha_nn : 0 ≤ a n := le_trans (le_trans (by positivity) (le_max_left _ _)) han
      obtain ⟨hW_nn, hlogep1, hden1, hOm_lb, hbmin_imp⟩ :=
        r4_consequences s hCR0 hn1 hs0 hP3 hΛn ha_nn hR4
      have hbmin := hbmin_imp ((le_max_left _ _).trans han)
      -- Bound `wbar` via `W ≥ 0`
      set wbar := barWConst s B CR * regMu s n (p n) θ.supp.card (πn n) *
        (expHalfSqSum P (zetaVec s hn θ ω) / expHalfSqScale P)
      have hsc_pos : 0 < expHalfSqScale P := by
        unfold expHalfSqScale
        have := one_lt_log_of_three_le hP3
        have : (0 : ℝ) < P := by positivity
        positivity
      have hVr_nn : 0 ≤ expHalfSqSum P (zetaVec s hn θ ω) / expHalfSqScale P :=
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) hsc_pos.le
      have hwbar_nn : 0 ≤ wbar :=
        mul_nonneg (mul_nonneg (barWConst_pos s B CR).le (regMu_nonneg s hs0p _)) hVr_nn
      have hmu_le_p2 : regMu s n (p n) θ.supp.card (πn n) ≤
          Real.sqrt (8 / s.τx ^ 2) * (Real.exp 1 * p n) ^ 2 := by
        unfold regMu
        have hPcast : (P : ℝ) = (p n : ℝ) - θ.supp.card := Nat.cast_sub hs0p
        rw [← hPcast]
        have hexp1 : Real.exp (-(regW s n (πn n))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hP_le : (P : ℝ) ≤ Real.exp 1 * p n := by
          have hPp : (P : ℝ) ≤ p n := by exact_mod_cast Nat.sub_le (p n) θ.supp.card
          have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
          exact hPp.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) he1)
        have hsq_le : Real.sqrt (Real.log P) ≤ Real.exp 1 * p n := by
          have h1 : Real.log P ≤ P :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          have h2 : Real.sqrt (Real.log P) ≤ Real.log P := by
            have hlp := one_lt_log_of_three_le hP3
            calc Real.sqrt (Real.log P) ≤ Real.sqrt (Real.log P ^ 2) :=
                  Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_left (by linarith) hlp.le)
              _ = Real.log P := Real.sqrt_sq (by linarith)
          linarith
        have hmul1 : (P : ℝ) * Real.sqrt (Real.log P) ≤ (Real.exp 1 * p n) ^ 2 := by
          rw [sq]
          exact mul_le_mul hP_le hsq_le (Real.sqrt_nonneg _) (by positivity)
        calc Real.sqrt (8 / s.τx ^ 2) * P * Real.sqrt (Real.log P) * Real.exp (-(regW s n (πn n)))
            ≤ Real.sqrt (8 / s.τx ^ 2) * (P * Real.sqrt (Real.log P)) * 1 := by
              rw [mul_assoc (Real.sqrt (8 / s.τx ^ 2))]
              exact mul_le_mul_of_nonneg_left hexp1 (by positivity)
          _ ≤ Real.sqrt (8 / s.τx ^ 2) * (Real.exp 1 * p n) ^ 2 := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hmul1 (Real.sqrt_nonneg _)
      have h1pw : 1 + Real.exp (regC5 CR / 2) * wbar ≤ Cw * (Real.exp 1 * p n) ^ 2 := by
        have hep1 : (1 : ℝ) ≤ (Real.exp 1 * p n) ^ 2 := by
          have hp1 : (1 : ℝ) ≤ p n := by exact_mod_cast (by omega : 1 ≤ p n)
          have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
          have h1 : (1 : ℝ) ≤ Real.exp 1 * p n := by
            calc (1 : ℝ) = 1 * 1 := by ring
              _ ≤ Real.exp 1 * p n := mul_le_mul he1 hp1 zero_le_one (by positivity)
          rw [sq]; exact h1.trans (le_mul_of_one_le_left (by linarith) h1)
        have hw1 : wbar ≤ 2 * barWConst s B CR * Real.sqrt (8 / s.τx ^ 2) *
            (Real.exp 1 * p n) ^ 2 := by
          calc wbar ≤ barWConst s B CR * (Real.sqrt (8 / s.τx ^ 2) * (Real.exp 1 * p n) ^ 2) * 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hmu_le_p2 (barWConst_pos s B CR).le)
                  hVr_le2 hVr_nn (mul_nonneg (barWConst_pos s B CR).le (by positivity))
            _ = _ := by ring
        have hw2 : Real.exp (regC5 CR / 2) * wbar ≤
            Real.exp (regC5 CR / 2) * (2 * barWConst s B CR * Real.sqrt (8 / s.τx ^ 2)) *
              (Real.exp 1 * p n) ^ 2 := by
          calc Real.exp (regC5 CR / 2) * wbar
              ≤ Real.exp (regC5 CR / 2) * (2 * barWConst s B CR * Real.sqrt (8 / s.τx ^ 2) *
                  (Real.exp 1 * p n) ^ 2) := mul_le_mul_of_nonneg_left hw1 (Real.exp_pos _).le
            _ = _ := by ring
        calc 1 + Real.exp (regC5 CR / 2) * wbar
            ≤ (Real.exp 1 * p n) ^ 2 + Real.exp (regC5 CR / 2) *
                (2 * barWConst s B CR * Real.sqrt (8 / s.τx ^ 2)) * (Real.exp 1 * p n) ^ 2 :=
              add_le_add hep1 hw2
          _ = Cw * (Real.exp 1 * p n) ^ 2 := by unfold Cw; ring
      -- Now `exp(-Ω) * (1 + exp(C5/2) wbar) ≤ min (1/2) (ε / (2 C0))`
      set Ω := omegaSig s CR n θ.supp.card (πn n) θ.betaMin
      have hden_eq : regW s n (πn n) + Real.log (Real.exp 1 * p n) ≥ Real.log (Real.exp 1 * p n) :=
        by linarith
      have hratio_small : Real.exp (-Ω) * (1 + Real.exp (regC5 CR / 2) * wbar) ≤
          (max 2 (2 * regC0 s B CR / ε))⁻¹ := by
        have hM2 : 16 * s.σ ^ 2 / regC3 s CR *
            (3 + Real.log Cw + |Real.log (regC2 s CR)| +
              Real.log (max 2 (2 * regC0 s B CR / ε)) + 1) ≤ a n :=
          (le_max_right _ _).trans han
        have hcoef : 3 + Real.log Cw + |Real.log (regC2 s CR)| +
            Real.log (max 2 (2 * regC0 s B CR / ε)) ≤
            regC3 s CR / (16 * s.σ ^ 2) * a n - 1 := by
          have h1 := mul_le_mul_of_nonneg_left hM2 (show 0 ≤ regC3 s CR / (16 * s.σ ^ 2) by
            positivity)
          have h2 : regC3 s CR / (16 * s.σ ^ 2) * (16 * s.σ ^ 2 / regC3 s CR *
              (3 + Real.log Cw + |Real.log (regC2 s CR)| +
                Real.log (max 2 (2 * regC0 s B CR / ε)) + 1)) =
              3 + Real.log Cw + |Real.log (regC2 s CR)| +
                Real.log (max 2 (2 * regC0 s B CR / ε)) + 1 := by field_simp
          linarith
        have hCw_log_nn : 0 ≤ Real.log Cw := Real.log_nonneg hCw_ge1
        have hM_log_nn : 0 ≤ Real.log (max 2 (2 * regC0 s B CR / ε)) :=
          Real.log_nonneg (le_trans (by norm_num) (le_max_left _ _))
        have hOm_big : Real.log Cw + 2 * Real.log (Real.exp 1 * p n) +
            Real.log (max 2 (2 * regC0 s B CR / ε)) ≤ Ω := by
          have h3 : (3 + Real.log Cw + |Real.log (regC2 s CR)| +
              Real.log (max 2 (2 * regC0 s B CR / ε))) *
              (regW s n (πn n) + Real.log (Real.exp 1 * p n)) ≤
              (regC3 s CR / (16 * s.σ ^ 2) * a n - 1) *
                (regW s n (πn n) + Real.log (Real.exp 1 * p n)) :=
            mul_le_mul_of_nonneg_right hcoef (by linarith)
          have h4 : Real.log (regC2 s CR) ≤ |Real.log (regC2 s CR)| := le_abs_self _
          have h5 : 2 * Real.log (Real.exp 1 * p n) +
              (Real.log Cw + |Real.log (regC2 s CR)| +
                Real.log (max 2 (2 * regC0 s B CR / ε))) ≤
              (3 + Real.log Cw + |Real.log (regC2 s CR)| +
                Real.log (max 2 (2 * regC0 s B CR / ε))) *
              (regW s n (πn n) + Real.log (Real.exp 1 * p n)) := by
            set L := Real.log Cw + |Real.log (regC2 s CR)| +
              Real.log (max 2 (2 * regC0 s B CR / ε))
            have hL0 : 0 ≤ L := by linarith [abs_nonneg (Real.log (regC2 s CR))]
            calc 2 * Real.log (Real.exp 1 * p n) + L
                ≤ 3 * (regW s n (πn n) + Real.log (Real.exp 1 * p n)) +
                  L * (regW s n (πn n) + Real.log (Real.exp 1 * p n)) :=
                  add_le_add (by linarith) (le_mul_of_one_le_right hL0 hden1)
              _ = (3 + Real.log Cw + |Real.log (regC2 s CR)| +
                    Real.log (max 2 (2 * regC0 s B CR / ε))) *
                  (regW s n (πn n) + Real.log (Real.exp 1 * p n)) := by unfold L; ring
          linarith
        have hexp_p : Cw * (Real.exp 1 * p n) ^ 2 =
            Real.exp (Real.log Cw + 2 * Real.log (Real.exp 1 * p n)) := by
          have hep_pos : 0 < Real.exp 1 * (p n : ℝ) :=
            mul_pos (Real.exp_pos 1) (Nat.cast_pos.mpr (by omega))
          rw [Real.exp_add, Real.exp_log (by linarith), show 2 * Real.log (Real.exp 1 * p n) =
            ((2 : ℕ) : ℝ) * Real.log (Real.exp 1 * p n) by norm_num, Real.exp_nat_mul,
            Real.exp_log hep_pos]
        calc Real.exp (-Ω) * (1 + Real.exp (regC5 CR / 2) * wbar)
            ≤ Real.exp (-Ω) * (Cw * (Real.exp 1 * p n) ^ 2) :=
              mul_le_mul_of_nonneg_left h1pw (Real.exp_pos _).le
          _ = Real.exp (-Ω + (Real.log Cw + 2 * Real.log (Real.exp 1 * p n))) := by
              rw [hexp_p, ← Real.exp_add]
          _ ≤ Real.exp (-Real.log (max 2 (2 * regC0 s B CR / ε))) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = (max 2 (2 * regC0 s B CR / ε))⁻¹ := by
              rw [Real.exp_neg, Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_left _ _))]
      have hsmall_half : Real.exp (-Ω) * (1 + Real.exp (regC5 CR / 2) * wbar) ≤ 1 / 2 :=
        hratio_small.trans (by
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
          exact inv_anti₀ (by norm_num) (le_max_left _ _))
      have hsmall_eps : 2 * regC0 s B CR *
          (Real.exp (-Ω) * (1 + Real.exp (regC5 CR / 2) * wbar)) ≤ ε := by
        have h1 : (max 2 (2 * regC0 s B CR / ε))⁻¹ ≤ (2 * regC0 s B CR / ε)⁻¹ :=
          inv_anti₀ (by positivity) (le_max_right _ _)
        calc 2 * regC0 s B CR * (Real.exp (-Ω) * (1 + Real.exp (regC5 CR / 2) * wbar))
            ≤ 2 * regC0 s B CR * (2 * regC0 s B CR / ε)⁻¹ :=
              mul_le_mul_of_nonneg_left (hratio_small.trans h1) (by positivity)
          _ = ε := by field_simp
      -- Apply `eq_R` and `Romit_le_of_eq_s0`
      have hR_le : ∀ k ≤ θ.supp.card,
          Radd s (regY s θ ω) (regX s θ ω) (πn n) θ.supp k ≤ wbar ^ k / (k.factorial : ℝ) :=
        fun k hk ↦ Radd_le_barW_pow s hCR hR1 hn h2s hP3 hsnlog hπ0 hπ1 heps1
          (fun j hj1 hjs ↦ ⟨(hR3k j hj1 hjs).1, (hR3k j hj1 hjs).2.2⟩) hE hmax (by omega)
      have hRo_eq := eq_R s hCR hR1 hn hs0 h2s hP3 hs0bar hR3n
        (fun j hj1 hjs ↦ (hR3k j hj1 hjs).1) (fun j hj1 hjs ↦ (hR3k j hj1 hjs).2.1)
        hbmin hπ0 hπ1 hE
      rw [hsbar_eq] at hRo_eq
      have hRo_le : Romit s (regY s θ ω) (regX s θ ω) (πn n) θ.supp θ.supp.card ≤ ε :=
        (hRo_eq.trans (Romit_le_of_eq_s0 hC0.le hwbar_nn hsmall_half hR_le)).trans hsmall_eps
      -- Now `Π⁻¹ = 1 + Romit`, `poissonLim = 1`, so `|Π - 1| ≤ Romit ≤ ε`
      have hdec := eq_decomp s (regY s θ ω) (regX s θ ω) hπ0 hπ1 hs0bar
      rw [hsbar_eq, Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton,
        Radd_zero s _ _ hπ0 hπ1] at hdec
      have hRo_nn := Romit_nonneg s (regY s θ ω) (regX s θ ω) hπ0 hπ1 θ.supp θ.supp.card
      have hPinv_ge1 : 1 ≤ (regPosterior s (regY s θ ω) (regX s θ ω) (πn n)
          (capClass (p n) θ.supp.card) θ.supp)⁻¹ := by linarith
      have habs : |regPosterior s (regY s θ ω) (regX s θ ω) (πn n)
          (capClass (p n) (sbar n)) θ.supp -
          poissonLim s n (p n) θ.supp.card (sbar n) (πn n)| ≤ ε := by
        rw [hsbar_eq, poissonLim_eq_one_of_eq]
        have h1 := abs_inv_sub_inv_le hPinv_ge1 le_rfl
        rw [inv_inv, inv_one, hdec, add_sub_cancel_left, abs_of_nonneg hRo_nn] at h1
        exact h1.trans hRo_le
      exact not_lt.mpr habs hω
    · exact Or.inl hE
  calc noiseLaw n (p n) _
      ≤ noiseLaw n (p n) ((regEvent s CR θ (sbar n))ᶜ ∪ zetaVec s hn θ ⁻¹' (Eu ∪ EV)) :=
        measure_mono hsub
    _ ≤ noiseLaw n (p n) (regEvent s CR θ (sbar n))ᶜ +
        noiseLaw n (p n) (zetaVec s hn θ ⁻¹' (Eu ∪ EV)) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (8 / (Real.exp 1 * P) + Real.exp (-(n : ℝ) / 10)) +
        ((noiseLaw n (p n)).map (zetaVec s hn θ)) (Eu ∪ EV) :=
        add_le_add (regEvent_compl_le s hCR0 hR1 hs0 (by omega) hP3 (sbar n))
          (Measure.le_map_apply (measurable_zetaVec s hn θ).aemeasurable _)
    _ = ENNReal.ofReal (8 / (Real.exp 1 * P) + Real.exp (-(n : ℝ) / 10)) +
        stdGauss (Fin P) (Eu ∪ EV) := by rw [zetaVec_law]
    _ ≤ ENNReal.ofReal (8 / (Real.exp 1 * P) + Real.exp (-(n : ℝ) / 10)) +
        (stdGauss (Fin P) Eu + stdGauss (Fin P) EV) := add_le_add le_rfl (measure_union_le Eu EV)
    _ = ENNReal.ofReal (8 / (Real.exp 1 * P) + Real.exp (-(n : ℝ) / 10)) +
        (ENNReal.ofReal (stdGauss (Fin P) Eu).toReal +
          ENNReal.ofReal (stdGauss (Fin P) EV).toReal) := by
        rw [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (δ / 3) + (ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3)) := by
        gcongr
        exact (max_sq_gt_u_le hP3).trans hpu
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Case 2 of Proposition `appR:prop:bench`(b): `s̄ ≥ |S₀| + 1` and `4 / ε ≤ μ`. -/
private lemma prop_bench_b_case2 (s : Scales) (B : ℝ) {CR : ℝ} (hCR : 1 ≤ CR)
    {p s0 sbar : ℕ → ℕ} (hR2 : R2Seq p s0)
    {πn : ℕ → ℝ} (hπ : ∀ᶠ n in atTop, 0 < πn n ∧ πn n < 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, s0 n + 1 ≤ sbar n → 4 / ε ≤ regMu s n (p n) (s0 n) (πn n) →
      ∀ θ : Truth n (p n), θ.supp.card = s0 n → R1At B CR θ →
      noiseLaw n (p n) {ω |
        ε < |regPosterior s (regY s θ ω) (regX s θ ω) (πn n) (capClass (p n) (sbar n)) θ.supp -
          poissonLim s n (p n) (s0 n) (sbar n) (πn n)|} ≤ ENNReal.ofReal δ := by
  have ha := prop_bench_a_uniform s B hCR hR2 hπ (by norm_num : (0 : ℝ) < 1 / 2) hδ
  filter_upwards [R2Seq_eventually_basic hR2, ha, hπ] with n
    ⟨_, _, hs0p, _, _, _⟩ han ⟨hπ0, hπ1⟩ hsbar1 hmu_big θ hθcard hR1
  have hsub : {ω : Noise n (p n) |
      ε < |regPosterior s (regY s θ ω) (regX s θ ω) (πn n) (capClass (p n) (sbar n)) θ.supp -
        poissonLim s n (p n) (s0 n) (sbar n) (πn n)|} ⊆
      {ω | 1 / 2 < |(regMu s n (p n) (s0 n) (πn n))⁻¹ *
        (∑ j ∈ θ.suppᶜ,
          regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ (θ.supp ∪ {j}) /
            regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ θ.supp) - 1|} := by
    intro ω hω
    by_contra hle
    simp only [mem_ofPred_eq, not_lt] at hle
    have hmu0 : 0 < regMu s n (p n) (s0 n) (πn n) := lt_of_lt_of_le (by positivity) hmu_big
    have hsum_ge : regMu s n (p n) (s0 n) (πn n) / 2 ≤
        ∑ j ∈ θ.suppᶜ,
          regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ (θ.supp ∪ {j}) /
            regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ θ.supp := by
      have h1 : 1 / 2 ≤ (regMu s n (p n) (s0 n) (πn n))⁻¹ *
          ∑ j ∈ θ.suppᶜ,
            regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ (θ.supp ∪ {j}) /
              regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ θ.supp := by
        linarith [(abs_le.mp hle).1]
      have h2 := mul_le_mul_of_nonneg_left h1 hmu0.le
      rw [← mul_assoc, mul_inv_cancel₀ hmu0.ne', one_mul] at h2
      linarith
    have h0C : θ.supp ∈ capClass (p n) (sbar n) := by simp [capClass, hθcard]; omega
    have haddC : ∀ j ∈ θ.suppᶜ, θ.supp ∪ {j} ∈ capClass (p n) (sbar n) := fun j hj ↦ by
      simp only [capClass, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard : (θ.supp ∪ {j}).card = θ.supp.card + 1 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr
          (Finset.mem_compl.mp hj)), Finset.card_singleton]
      omega
    have hpost_nn := regPosterior_nonneg s (regY s θ ω) (regX s θ ω) hπ0 hπ1
      (capClass (p n) (sbar n)) θ.supp
    have hpost_le : regPosterior s (regY s θ ω) (regX s θ ω) (πn n)
        (capClass (p n) (sbar n)) θ.supp ≤ ε / 2 := by
      have hhalf : 2 / ε ≤ regMu s n (p n) (s0 n) (πn n) / 2 := by
        have : 2 / ε = (4 / ε) / 2 := by ring
        linarith
      calc regPosterior s (regY s θ ω) (regX s θ ω) (πn n) (capClass (p n) (sbar n)) θ.supp
          ≤ (1 + ∑ j ∈ θ.suppᶜ,
              regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ (θ.supp ∪ {j}) /
                regPosterior s (regY s θ ω) (regX s θ ω) (πn n) Finset.univ θ.supp)⁻¹ :=
            regPosterior_le_inv_one_add_sum s (regY s θ ω) (regX s θ ω) hπ0 hπ1 h0C haddC
        _ ≤ (regMu s n (p n) (s0 n) (πn n) / 2)⁻¹ :=
            inv_anti₀ (by positivity) (by linarith)
        _ ≤ (2 / ε)⁻¹ := inv_anti₀ (by positivity) hhalf
        _ = ε / 2 := by field_simp
    have hF_nn : 0 ≤ poissonLim s n (p n) (s0 n) (sbar n) (πn n) := by
      unfold poissonLim
      exact inv_nonneg.mpr (le_trans zero_le_one (one_le_poissonLim_inv s hs0p _ _))
    have hF_le : poissonLim s n (p n) (s0 n) (sbar n) (πn n) ≤ ε / 2 := by
      calc poissonLim s n (p n) (s0 n) (sbar n) (πn n)
          ≤ (1 + regMu s n (p n) (s0 n) (πn n))⁻¹ :=
            poissonLim_le_inv_one_add s hs0p hsbar1 (πn n)
        _ ≤ (4 / ε)⁻¹ := inv_anti₀ (by positivity) (by linarith)
        _ = ε / 4 := by field_simp
        _ ≤ ε / 2 := by linarith
    have habs : |regPosterior s (regY s θ ω) (regX s θ ω) (πn n)
        (capClass (p n) (sbar n)) θ.supp - poissonLim s n (p n) (s0 n) (sbar n) (πn n)| ≤ ε :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact not_lt.mpr habs hω
  exact (measure_mono hsub).trans (han θ hθcard hR1)

/-- Case 3 of Proposition `appR:prop:bench`(b): `s̄ ≥ |S₀| + 1` and `μ < 4 / ε`. -/
private lemma prop_bench_b_case3 (s : Scales) (B : ℝ) {CR : ℝ} (hCR : 1 ≤ CR)
    {p s0 sbar : ℕ → ℕ} (hR2 : R2Seq p s0) (hR3 : R3Seq CR p s0 sbar)
    {πn a : ℕ → ℝ} (hπ : ∀ᶠ n in atTop, 0 < πn n ∧ πn n < 1)
    (hΛ : ∀ᶠ n in atTop, 0 ≤ s.Λ (πn n)) (ha : Tendsto a atTop atTop)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, s0 n + 1 ≤ sbar n → regMu s n (p n) (s0 n) (πn n) < 4 / ε →
      ∀ θ : Truth n (p n), θ.supp.card = s0 n → R1At B CR θ → R4At s (πn n) (a n) θ →
      noiseLaw n (p n) {ω |
        ε < |regPosterior s (regY s θ ω) (regX s θ ω) (πn n) (capClass (p n) (sbar n)) θ.supp -
          poissonLim s n (p n) (s0 n) (sbar n) (πn n)|} ≤ ENNReal.ofReal δ := by
  have hCR0 : 0 < CR := by linarith
  have hC3 := regC3_pos s hCR0; have hC0 := regC0_pos s B CR; have hσ := s.σ_pos
  set M0 : ℝ := 4 / ε
  have hM0 : 0 < M0 := by positivity
  set z0 : ℝ := max M0 (2 * barWConst s B CR * M0) + 1
  have hz0_ge1 : 1 ≤ z0 := by
    have : 0 ≤ max M0 (2 * barWConst s B CR * M0) := le_trans hM0.le (le_max_left _ _)
    linarith
  have hz0_gt_M0 : M0 < z0 := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hz0_gt_w : 2 * barWConst s B CR * M0 < z0 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  -- Choose fixed `k0 ≥ 1` with `∑_{k > k0} z0^k / k! < ε / 8`
  obtain ⟨k0, hk0_pos, hk0_tail⟩ :=
    exists_exp_tail_lt (by linarith : 0 ≤ z0) (by positivity : 0 < ε / 8)
  have hk0_r : (0 : ℝ) < k0 := Nat.cast_pos.mpr hk0_pos
  -- Choose `η1 ∈ (0, 1/2]` so that `((1 + η1)^k0 - 1) exp(M0) ≤ ε / (16 k0)` and
  -- `(1 - (1 - η1)^k0) exp(M0) ≤ ε / (16 k0)`
  have hη1_exists : ∃ η1 : ℝ, 0 < η1 ∧ η1 ≤ 1 / 2 ∧
      ((1 + η1) ^ k0 - 1) * Real.exp M0 ≤ ε / (16 * k0) ∧
      (1 - (1 - η1) ^ k0) * Real.exp M0 ≤ ε / (16 * k0) := by
    have hc1 : ContinuousAt (fun t : ℝ ↦ ((1 + t) ^ k0 - 1) * Real.exp M0) 0 := by fun_prop
    have hc2 : ContinuousAt (fun t : ℝ ↦ (1 - (1 - t) ^ k0) * Real.exp M0) 0 := by fun_prop
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, ((1 + t) ^ k0 - 1) * Real.exp M0 < ε / (16 * k0) :=
      hc1.tendsto.eventually (Iio_mem_nhds (by
        simp only [add_zero, one_pow, sub_self, zero_mul]; positivity))
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, (1 - (1 - t) ^ k0) * Real.exp M0 < ε / (16 * k0) :=
      hc2.tendsto.eventually (Iio_mem_nhds (by
        simp only [sub_zero, one_pow, sub_self, zero_mul]; positivity))
    obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
    refine ⟨min (r / 2) (1 / 2), lt_min (by positivity) (by norm_num), min_le_right _ _, ?_, ?_⟩
    · have hd : dist (min (r / 2) (1 / 2)) 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by positivity) (by norm_num))]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      exact (hr hd).1.le
    · have hd : dist (min (r / 2) (1 / 2)) 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by positivity) (by norm_num))]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      exact (hr hd).2.le
  obtain ⟨η1, hη1_pos, hη1_half, hη1_up, hη1_lo⟩ := hη1_exists
  -- Intersect `weights_sum_uniform` over `k ∈ Icc 1 k0`
  have hW_all : ∀ᶠ n in atTop, ∀ k ∈ Finset.Icc 1 k0, ∀ (hn : 0 < n) (θ : Truth n (p n)),
      θ.supp.card = s0 n →
      noiseLaw n (p n) {ω |
        η1 < |(regMu s n (p n) (s0 n) (πn n))⁻¹ *
          (∑ j ∈ θ.suppᶜ, weightMinus s CR n (s0 n) (p n - s0 n) k (πn n)
            (zetaScore s hn θ ω j)) - 1| ∨
        η1 < |(regMu s n (p n) (s0 n) (πn n))⁻¹ *
          (∑ j ∈ θ.suppᶜ, weightPlus s B CR n (s0 n) (p n - s0 n) k (πn n)
            (zetaScore s hn θ ω j)) - 1|} ≤ ENNReal.ofReal (δ / (5 * k0)) :=
    (Finset.eventually_all (Finset.Icc 1 k0)).mpr fun k _ ↦
      weights_sum_uniform s B hCR hR2 πn k hη1_pos (by positivity)
  -- Probability bounds `≤ δ / 5` each and `log P` large for the `∑ (w⁻)²` correction
  have hP_top := tendsto_P_atTop hR2
  have hlogP_top : Tendsto (fun n ↦ Real.log (p n - s0 n : ℕ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hP_top)
  have hprob_reg : ∀ᶠ n in atTop,
      8 / (Real.exp 1 * (p n - s0 n : ℕ)) + Real.exp (-(n : ℝ) / 10) ≤ δ / 5 := by
    have h1 : Tendsto (fun n ↦ 8 / (Real.exp 1 * (p n - s0 n : ℕ))) atTop (𝓝 0) := by
      have ht := (tendsto_natCast_atTop_atTop.comp hP_top).const_mul_atTop (Real.exp_pos 1)
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ht).const_mul 8
    have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) / 10)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
        (by norm_num : -(1 / 10 : ℝ) < 0)).congr fun n ↦ by ring)
    have h12 : Tendsto (fun n ↦ 8 / (Real.exp 1 * (p n - s0 n : ℕ)) +
        Real.exp (-(n : ℝ) / 10)) atTop (𝓝 0) := by simpa only [add_zero] using h1.add h2
    exact h12.eventually (Iic_mem_nhds (by positivity))
  have hprob_u : ∀ᶠ n in atTop, (Real.sqrt π * Real.log (p n - s0 n : ℕ))⁻¹ ≤ δ / 5 :=
    (tendsto_inv_atTop_zero.comp
      (hlogP_top.const_mul_atTop (Real.sqrt_pos.mpr Real.pi_pos))).eventually
      (Iic_mem_nhds (by positivity))
  have hprob_2log : ∀ᶠ n in atTop, (Real.sqrt (π * Real.log (p n - s0 n : ℕ)))⁻¹ ≤ δ / 5 := by
    have h1 : Tendsto (fun n ↦ Real.sqrt (π * Real.log (p n - s0 n : ℕ))) atTop atTop :=
      (tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          ((hlogP_top.const_mul_atTop Real.pi_pos).eventually (eventually_ge_atTop ((max b 0) ^ 2)))
        refine ⟨N, fun n hn ↦ ?_⟩
        have hle := hN n hn
        calc b ≤ max b 0 := le_max_left _ _
          _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
          _ ≤ Real.sqrt (π * Real.log (p n - s0 n : ℕ)) := Real.sqrt_le_sqrt hle)
    exact (tendsto_inv_atTop_zero.comp h1).eventually (Iic_mem_nhds (by positivity))
  have hprob_V : ∀ᶠ n in atTop,
      (stdGauss (Fin (p n - s0 n)) {ζ | (1 : ℝ) <
        |expHalfSqSum (p n - s0 n) ζ / expHalfSqScale (p n - s0 n) - 1|}).toReal ≤ δ / 5 :=
    ((expHalfSqSum_ratio_tendsto one_pos).comp hP_top).eventually (Iic_mem_nhds (by positivity))
  set Csq : ℝ := (k0 : ℝ) ^ 2 * (2 * Real.sqrt (π / 2) * M0 ^ 2) * (max (2 * M0) 1) ^ k0
  have hlogP_sq : ∀ᶠ n in atTop, Csq / Real.sqrt (Real.log (p n - s0 n : ℕ)) ≤ ε / (16 * k0) := by
    have hsqrt_top : Tendsto (fun n ↦ Real.sqrt (Real.log (p n - s0 n : ℕ))) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          (hlogP_top.eventually (eventually_ge_atTop ((max b 0) ^ 2)))
        exact ⟨N, fun n hn ↦ by
          calc b ≤ max b 0 := le_max_left _ _
            _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
            _ ≤ Real.sqrt (Real.log (p n - s0 n : ℕ)) := Real.sqrt_le_sqrt (hN n hn)⟩
    have ht : Tendsto (fun n ↦ Csq / Real.sqrt (Real.log (p n - s0 n : ℕ))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul Csq
    exact ht.eventually (Iic_mem_nhds (by positivity))
  -- Large `a n` threshold so `2 C0 exp(-Ω) exp(exp(C5/2) z0) ≤ ε / 8` and `log 2 ≤ Ω`
  set OmTarget : ℝ := max (Real.log 2)
    (Real.log (16 * regC0 s B CR * Real.exp (Real.exp (regC5 CR / 2) * z0) / ε))
  set M_a : ℝ := max (16 * s.σ ^ 2 * CR)
    (16 * s.σ ^ 2 / regC3 s CR * (1 + |Real.log (regC2 s CR)| + max OmTarget 0 + 1))
  have ha_big : ∀ᶠ n in atTop, M_a ≤ a n := ha.eventually (eventually_ge_atTop M_a)
  filter_upwards [R2Seq_eventually_basic hR2, r2_r3_eventually_caps s B hCR hR2 hR3,
    hπ, hΛ, ha_big, hW_all, hprob_reg, hprob_u, hprob_2log, hprob_V, hlogP_sq] with n
    ⟨hn1, hs0, hs0p, hP3, h2s, hsnlog⟩ ⟨hs0bar, hs0sbar_le, hR3n, heps1, hR3k⟩
    ⟨hπ0, hπ1⟩ hΛn han hWn hpreg hpu hp2l hpV hsqP
  intro _hsbar1 hmu_lt θ hθcard hR1 hR4
  have hn : 0 < n := by omega
  have hWθ : ∀ k ∈ Finset.Icc 1 k0,
      noiseLaw n (p n) {ω |
        η1 < |(regMu s n (p n) θ.supp.card (πn n))⁻¹ *
          (∑ j ∈ θ.suppᶜ, weightMinus s CR n θ.supp.card (p n - θ.supp.card) k (πn n)
            (zetaScore s hn θ ω j)) - 1| ∨
        η1 < |(regMu s n (p n) θ.supp.card (πn n))⁻¹ *
          (∑ j ∈ θ.suppᶜ, weightPlus s B CR n θ.supp.card (p n - θ.supp.card) k (πn n)
            (zetaScore s hn θ ω j)) - 1|} ≤ ENNReal.ofReal (δ / (5 * k0)) := fun k hk ↦ by
    have h := hWn k hk hn θ hθcard
    simpa only [hθcard] using h
  rw [← hθcard] at hs0 hs0p hP3 h2s hsnlog hs0bar hs0sbar_le hR3n heps1 hR3k
  rw [← hθcard] at hpreg hpu hp2l hpV hsqP hmu_lt ⊢
  set P := p n - θ.supp.card
  set μ := regMu s n (p n) θ.supp.card (πn n)
  have hμ_nn : 0 ≤ μ := regMu_nonneg s hs0p _
  have hne : (Finset.univ : Finset (Fin P)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  set Eu : Set (Fin P → ℝ) := {ζ | uLevel P < Finset.univ.sup' hne (fun r ↦ ζ r ^ 2)}
  set E2l : Set (Fin P → ℝ) := {ζ | 2 * Real.log P < Finset.univ.sup' hne (fun r ↦ ζ r ^ 2)}
  set EV : Set (Fin P → ℝ) := {ζ | (1 : ℝ) < |expHalfSqSum P ζ / expHalfSqScale P - 1|}
  set EWk : ℕ → Set (Noise n (p n)) := fun k ↦ {ω |
    η1 < |μ⁻¹ * (∑ j ∈ θ.suppᶜ, weightMinus s CR n θ.supp.card P k (πn n)
      (zetaScore s hn θ ω j)) - 1| ∨
    η1 < |μ⁻¹ * (∑ j ∈ θ.suppᶜ, weightPlus s B CR n θ.supp.card P k (πn n)
      (zetaScore s hn θ ω j)) - 1|}
  set EWall : Set (Noise n (p n)) := ⋃ k ∈ Finset.Icc 1 k0, EWk k
  have hsub : {ω : Noise n (p n) |
      ε < |regPosterior s (regY s θ ω) (regX s θ ω) (πn n) (capClass (p n) (sbar n)) θ.supp -
        poissonLim s n (p n) θ.supp.card (sbar n) (πn n)|} ⊆
      (regEvent s CR θ (sbar n))ᶜ ∪ zetaVec s hn θ ⁻¹' (Eu ∪ E2l ∪ EV) ∪ EWall := by
    intro ω hω
    by_cases hE : ω ∈ regEvent s CR θ (sbar n)
    · by_cases hZ : zetaVec s hn θ ω ∈ Eu ∪ E2l ∪ EV
      · exact Or.inl (Or.inr hZ)
      · right
        by_contra hWnot
        simp only [EWall, mem_iUnion, not_exists] at hWnot
        simp only [mem_union, not_or, Eu, E2l, EV] at hZ
        have hmax_u : ∀ r : Fin P, zetaVec s hn θ ω r ^ 2 ≤ uLevel P := fun r ↦
          (Finset.le_sup' (fun r ↦ zetaVec s hn θ ω r ^ 2) (Finset.mem_univ r)).trans
            (not_lt.mp hZ.1.1)
        have hmax_2l : ∀ r : Fin P, zetaVec s hn θ ω r ^ 2 ≤ 2 * Real.log P := fun r ↦
          (Finset.le_sup' (fun r ↦ zetaVec s hn θ ω r ^ 2) (Finset.mem_univ r)).trans
            (not_lt.mp hZ.1.2)
        have hV1 : |expHalfSqSum P (zetaVec s hn θ ω) / expHalfSqScale P - 1| ≤ 1 :=
          not_lt.mp hZ.2
        have hVr_le2 : expHalfSqSum P (zetaVec s hn θ ω) / expHalfSqScale P ≤ 2 := by
          linarith [(abs_le.mp hV1).2]
        have hsc_pos : 0 < expHalfSqScale P := by
          unfold expHalfSqScale
          have := one_lt_log_of_three_le hP3
          have : (0 : ℝ) < P := by positivity
          positivity
        have hVr_nn : 0 ≤ expHalfSqSum P (zetaVec s hn θ ω) / expHalfSqScale P :=
          div_nonneg (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) hsc_pos.le
        set wbar := barWConst s B CR * μ * (expHalfSqSum P (zetaVec s hn θ ω) / expHalfSqScale P)
        have hwbar_nn : 0 ≤ wbar := mul_nonneg (mul_nonneg (barWConst_pos s B CR).le hμ_nn) hVr_nn
        have hwbar_le : wbar ≤ z0 := by
          have h1 : wbar ≤ 2 * barWConst s B CR * M0 := by
            calc wbar ≤ barWConst s B CR * M0 * 2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hmu_lt.le (barWConst_pos s B CR).le)
                    hVr_le2 hVr_nn (mul_nonneg (barWConst_pos s B CR).le hM0.le)
              _ = 2 * barWConst s B CR * M0 := by ring
          linarith
        -- Step A: `R_k ≤ wbar^k / k! ≤ z0^k / k!` for all `k ≤ sbar n`
        have hR_le : ∀ k ≤ sbar n,
            Radd s (regY s θ ω) (regX s θ ω) (πn n) θ.supp k ≤ wbar ^ k / (k.factorial : ℝ) :=
          fun k hk ↦ Radd_le_barW_pow s hCR hR1 hn h2s hP3 hsnlog hπ0 hπ1 heps1
            (fun j hj1 hjs ↦ ⟨(hR3k j hj1 hjs).1, (hR3k j hj1 hjs).2.2⟩) hE hmax_u hk
        -- Step B: Bound `Romit ≤ ε / 8`
        have ha_nn : 0 ≤ a n := le_trans (le_trans (by positivity) (le_max_left _ _)) han
        obtain ⟨_, _, hden1, hOm_lb, hbmin_imp⟩ :=
          r4_consequences s hCR0 hn1 hs0 hP3 hΛn ha_nn hR4
        have hbmin := hbmin_imp ((le_max_left _ _).trans han)
        set Ω := omegaSig s CR n θ.supp.card (πn n) θ.betaMin
        have hOm_ge : OmTarget ≤ Ω := by
          have hM2 : 16 * s.σ ^ 2 / regC3 s CR *
              (1 + |Real.log (regC2 s CR)| + max OmTarget 0 + 1) ≤ a n :=
            (le_max_right _ _).trans han
          have hcoef : |Real.log (regC2 s CR)| + max OmTarget 0 ≤
              regC3 s CR / (16 * s.σ ^ 2) * a n - 1 := by
            have h1 := mul_le_mul_of_nonneg_left hM2 (show 0 ≤ regC3 s CR / (16 * s.σ ^ 2) by
              positivity)
            have h2 : regC3 s CR / (16 * s.σ ^ 2) * (16 * s.σ ^ 2 / regC3 s CR *
                (1 + |Real.log (regC2 s CR)| + max OmTarget 0 + 1)) =
                1 + |Real.log (regC2 s CR)| + max OmTarget 0 + 1 := by field_simp
            linarith
          have hnn : 0 ≤ regC3 s CR / (16 * s.σ ^ 2) * a n - 1 := by
            linarith [abs_nonneg (Real.log (regC2 s CR)), le_max_right OmTarget 0]
          have h3 : (|Real.log (regC2 s CR)| + max OmTarget 0) * 1 ≤
              (regC3 s CR / (16 * s.σ ^ 2) * a n - 1) *
                (regW s n (πn n) + Real.log (Real.exp 1 * p n)) :=
            mul_le_mul hcoef hden1 zero_le_one hnn
          have h4 : Real.log (regC2 s CR) ≤ |Real.log (regC2 s CR)| := le_abs_self _
          linarith [le_max_left OmTarget 0]
        have hRo_le : Romit s (regY s θ ω) (regX s θ ω) (πn n) θ.supp (sbar n) ≤ ε / 8 := by
          have hRo1 := eq_R s hCR hR1 hn hs0 h2s hP3 hs0bar hR3n
            (fun j hj1 hjs ↦ (hR3k j hj1 hjs).1) (fun j hj1 hjs ↦ (hR3k j hj1 hjs).2.1)
            hbmin hπ0 hπ1 hE
          have hRo2 := hRo1.trans (Romit_le_of_bdd_wbar hC0.le hwbar_nn
            ((le_max_left _ _).trans hOm_ge) hR_le)
          have hOm2 : Real.log (16 * regC0 s B CR *
              Real.exp (Real.exp (regC5 CR / 2) * z0) / ε) ≤ Ω :=
            (le_max_right _ _).trans hOm_ge
          calc Romit s (regY s θ ω) (regX s θ ω) (πn n) θ.supp (sbar n)
              ≤ 2 * regC0 s B CR * Real.exp (-Ω) * Real.exp (Real.exp (regC5 CR / 2) * wbar) := hRo2
            _ ≤ 2 * regC0 s B CR *
                Real.exp (-Real.log (16 * regC0 s B CR *
                  Real.exp (Real.exp (regC5 CR / 2) * z0) / ε)) *
                Real.exp (Real.exp (regC5 CR / 2) * z0) := by
                gcongr
            _ = ε / 8 := by
                rw [Real.exp_neg, Real.exp_log (by positivity)]
                field_simp; ring
        -- Step C: For each `1 ≤ k ≤ min k0 (sbar n - θ.supp.card)`, `|R_k - μ^k / k!| ≤ ε / (8 k0)`
        set d := sbar n - θ.supp.card
        have hterm_diff : ∀ k ∈ Finset.Icc 1 (min k0 d),
            |Radd s (regY s θ ω) (regX s θ ω) (πn n) θ.supp k - μ ^ k / (k.factorial : ℝ)| ≤
              ε / (8 * k0) := by
          intro k hk
          simp only [Finset.mem_Icc] at hk
          have hk_k0 : k ≤ k0 := hk.2.trans (min_le_left _ _)
          have hk_sbar : k ≤ sbar n := by omega
          have hWk := hWnot k (Finset.mem_Icc.mpr ⟨hk.1, hk_k0⟩)
          simp only [EWk, mem_ofPred_eq, not_or, not_lt] at hWk
          set wm : Fin P → ℝ := fun r ↦
            weightMinus s CR n θ.supp.card P k (πn n) (zetaVec s hn θ ω r)
          set wp : Fin P → ℝ := fun r ↦
            weightPlus s B CR n θ.supp.card P k (πn n) (zetaVec s hn θ ω r)
          have hreidx_m : ∑ r : Fin P, wm r =
              ∑ j ∈ θ.suppᶜ, weightMinus s CR n θ.supp.card P k (πn n) (zetaScore s hn θ ω j) := by
            rw [← Finset.sum_coe_sort (θ.suppᶜ)]
            exact (complEquiv θ).symm.sum_comp (fun j : ↥(θ.suppᶜ) ↦
              weightMinus s CR n θ.supp.card P k (πn n) (zetaScore s hn θ ω j.1))
          have hreidx_p : ∑ r : Fin P, wp r =
              ∑ j ∈ θ.suppᶜ, weightPlus s B CR n θ.supp.card P k (πn n) (zetaScore s hn θ ω j) := by
            rw [← Finset.sum_coe_sort (θ.suppᶜ)]
            exact (complEquiv θ).symm.sum_comp (fun j : ↥(θ.suppᶜ) ↦
              weightPlus s B CR n θ.supp.card P k (πn n) (zetaScore s hn θ ω j.1))
          have hμ_pos : 0 < μ := by
            unfold μ
            rw [regMu_eq_exp_neg_shift s hs0p hP3 (πn n)]
            have := s.τx_pos; positivity
          have hSm_lo : (1 - η1) * μ ≤ ∑ r : Fin P, wm r := by
            rw [hreidx_m]
            have h1 : 1 - η1 ≤ μ⁻¹ * ∑ j ∈ θ.suppᶜ,
                weightMinus s CR n θ.supp.card P k (πn n) (zetaScore s hn θ ω j) := by
              linarith [(abs_le.mp hWk.1).1]
            have h2 := mul_le_mul_of_nonneg_left h1 hμ_pos.le
            rw [← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul] at h2
            linarith
          have hSm_hi : ∑ r : Fin P, wm r ≤ (1 + η1) * μ := by
            rw [hreidx_m]
            have h1 : μ⁻¹ * ∑ j ∈ θ.suppᶜ,
                weightMinus s CR n θ.supp.card P k (πn n) (zetaScore s hn θ ω j) ≤ 1 + η1 := by
              linarith [(abs_le.mp hWk.1).2]
            have h2 := mul_le_mul_of_nonneg_left h1 hμ_pos.le
            rw [← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul] at h2
            linarith
          have hSp_hi : ∑ r : Fin P, wp r ≤ (1 + η1) * μ := by
            rw [hreidx_p]
            have h1 : μ⁻¹ * ∑ j ∈ θ.suppᶜ,
                weightPlus s B CR n θ.supp.card P k (πn n) (zetaScore s hn θ ω j) ≤ 1 + η1 := by
              linarith [(abs_le.mp hWk.2).2]
            have h2 := mul_le_mul_of_nonneg_left h1 hμ_pos.le
            rw [← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul] at h2
            linarith
          have hdel1 : deltaK (n - θ.supp.card) P k < 1 := by linarith [(hR3k k hk.1 hk_sbar).1]
          obtain ⟨hRlo, hRhi⟩ := Radd_bounds_on_regEvent s hCR hR1 hn h2s hP3 hsnlog hπ0 hπ1
            hk.1 hk_sbar heps1 hdel1 hE
          have hμk_le_exp : μ ^ k / (k.factorial : ℝ) ≤ Real.exp M0 := by
            calc μ ^ k / (k.factorial : ℝ) ≤ M0 ^ k / (k.factorial : ℝ) :=
                  div_le_div_of_nonneg_right
                    (pow_le_pow_left₀ hμ_nn hmu_lt.le k) (Nat.cast_nonneg _)
              _ ≤ ∑ i ∈ Finset.range (k + 1), M0 ^ i / (i.factorial : ℝ) :=
                  Finset.single_le_sum (f := fun i ↦ M0 ^ i / (i.factorial : ℝ))
                    (fun i _ ↦ div_nonneg (pow_nonneg hM0.le i) (Nat.cast_nonneg _))
                    (Finset.mem_range.mpr (Nat.lt_succ_self k))
              _ ≤ Real.exp M0 := Real.sum_le_exp_of_nonneg hM0.le _
          -- Upper bound: `R_k - μ^k / k! ≤ ε / (8 k0)`
          have hup : Radd s (regY s θ ω) (regX s θ ω) (πn n) θ.supp k - μ ^ k / (k.factorial : ℝ) ≤
              ε / (8 * k0) := by
            have h1 : Radd s (regY s θ ω) (regX s θ ω) (πn n) θ.supp k ≤
                (1 + η1) ^ k * (μ ^ k / (k.factorial : ℝ)) := by
              calc Radd s (regY s θ ω) (regX s θ ω) (πn n) θ.supp k
                  ≤ elemSym wp k := hRhi
                _ ≤ (∑ r : Fin P, wp r) ^ k / (k.factorial : ℝ) :=
                    elemSym_le_pow_div_factorial (fun r ↦ weightPlus_nonneg _ _ _ _ _ _ _ _ _) k
                _ ≤ ((1 + η1) * μ) ^ k / (k.factorial : ℝ) :=
                    div_le_div_of_nonneg_right
                      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦
                        weightPlus_nonneg _ _ _ _ _ _ _ _ _) hSp_hi k) (Nat.cast_nonneg _)
                _ = (1 + η1) ^ k * (μ ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring
            have hpow_le : (1 + η1) ^ k ≤ (1 + η1) ^ k0 :=
              pow_le_pow_right₀ (by linarith) hk_k0
            have h2 : ((1 + η1) ^ k - 1) * (μ ^ k / (k.factorial : ℝ)) ≤
                ((1 + η1) ^ k0 - 1) * Real.exp M0 :=
              mul_le_mul (by linarith) hμk_le_exp
                (div_nonneg (pow_nonneg hμ_nn k) (Nat.cast_nonneg _))
                (by linarith [one_le_pow₀ (show 1 ≤ 1 + η1 by linarith) (n := k0)])
            linarith [show ε / (16 * (k0 : ℝ)) ≤ ε / (8 * k0) by
              have : 0 < ε / (16 * (k0 : ℝ)) := by positivity
              have : ε / (8 * (k0 : ℝ)) = 2 * (ε / (16 * k0)) := by ring
              linarith]
          -- Lower bound: `μ^k / k! - R_k ≤ ε / (8 k0)`
          have hlo : μ ^ k / (k.factorial : ℝ) -
              Radd s (regY s θ ω) (regX s θ ω) (πn n) θ.supp k ≤ ε / (8 * k0) := by
            have helem := pow_sub_le_elemSym (w := wm)
              (fun r ↦ weightMinus_nonneg _ _ _ _ _ _ _ _) k
            have hSm_nn : 0 ≤ ∑ r : Fin P, wm r :=
              Finset.sum_nonneg fun _ _ ↦ weightMinus_nonneg _ _ _ _ _ _ _ _
            have hSm_k : (1 - η1) ^ k * μ ^ k ≤ (∑ r : Fin P, wm r) ^ k := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (mul_nonneg (by linarith) hμ_nn) hSm_lo k
            have hpow_ge : (1 - η1) ^ k0 ≤ (1 - η1) ^ k :=
              pow_le_pow_of_le_one (by linarith) (by linarith) hk_k0
            have hmain_err : (1 - (1 - η1) ^ k) * (μ ^ k / (k.factorial : ℝ)) ≤ ε / (16 * k0) := by
              have hpow1 : (1 - η1) ^ k0 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
              have h1 : (1 - (1 - η1) ^ k) * (μ ^ k / (k.factorial : ℝ)) ≤
                  (1 - (1 - η1) ^ k0) * Real.exp M0 :=
                mul_le_mul (by linarith) hμk_le_exp
                  (div_nonneg (pow_nonneg hμ_nn k) (Nat.cast_nonneg _)) (by linarith)
              exact h1.trans hη1_lo
            -- Bound the second-order correction `C(k,2) (∑ wm²) (∑ wm)^{k-2} / k!`
            have hSm_2M0 : ∑ r : Fin P, wm r ≤ 2 * M0 :=
              hSm_hi.trans (mul_le_mul (by linarith) hmu_lt.le hμ_nn (by norm_num))
            have hwm_sq : ∑ r : Fin P, wm r ^ 2 ≤
                2 * Real.sqrt (π / 2) * M0 ^ 2 / Real.sqrt (Real.log P) := by
              have hpt : ∀ r : Fin P, wm r ^ 2 ≤
                  (Real.sqrt (π / 2) * M0 / Real.sqrt (Real.log P)) * wm r := fun r ↦ by
                have hle1 := weightMinus_le_of_two_log s hCR0 hn h2s hP3 k (πn n) (hmax_2l r)
                have hle2 : Real.sqrt (π / 2) * μ / Real.sqrt (Real.log P) ≤
                    Real.sqrt (π / 2) * M0 / Real.sqrt (Real.log P) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hmu_lt.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
                rw [sq]
                exact mul_le_mul_of_nonneg_right (hle1.trans hle2)
                  (weightMinus_nonneg _ _ _ _ _ _ _ _)
              calc ∑ r : Fin P, wm r ^ 2
                  ≤ ∑ r : Fin P, (Real.sqrt (π / 2) * M0 / Real.sqrt (Real.log P)) * wm r :=
                    Finset.sum_le_sum fun r _ ↦ hpt r
                _ = (Real.sqrt (π / 2) * M0 / Real.sqrt (Real.log P)) * ∑ r : Fin P, wm r := by
                    rw [← Finset.mul_sum]
                _ ≤ (Real.sqrt (π / 2) * M0 / Real.sqrt (Real.log P)) * (2 * M0) :=
                    mul_le_mul_of_nonneg_left hSm_2M0 (by positivity)
                _ = 2 * Real.sqrt (π / 2) * M0 ^ 2 / Real.sqrt (Real.log P) := by ring
            have hcorr : (Nat.choose k 2 : ℝ) * (∑ r : Fin P, wm r ^ 2) *
                (∑ r : Fin P, wm r) ^ (k - 2) / (k.factorial : ℝ) ≤ ε / (16 * k0) := by
              have hfac1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
              have hch : (Nat.choose k 2 : ℝ) ≤ (k0 : ℝ) ^ 2 := by
                have h1 : Nat.choose k 2 ≤ k ^ 2 := Nat.choose_le_pow k 2
                have h2 : (Nat.choose k 2 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast h1
                have h3 : (k : ℝ) ≤ k0 := by exact_mod_cast hk_k0
                exact h2.trans (pow_le_pow_left₀ (Nat.cast_nonneg k) h3 2)
              have hpow_Sm : (∑ r : Fin P, wm r) ^ (k - 2) ≤ (max (2 * M0) 1) ^ k0 := by
                have h1 : ∑ r : Fin P, wm r ≤ max (2 * M0) 1 :=
                  hSm_2M0.trans (le_max_left _ _)
                calc (∑ r : Fin P, wm r) ^ (k - 2)
                    ≤ (max (2 * M0) 1) ^ (k - 2) := pow_le_pow_left₀ hSm_nn h1 _
                  _ ≤ (max (2 * M0) 1) ^ k0 :=
                      pow_le_pow_right₀ (le_max_right _ _) (by omega)
              calc (Nat.choose k 2 : ℝ) * (∑ r : Fin P, wm r ^ 2) *
                    (∑ r : Fin P, wm r) ^ (k - 2) / (k.factorial : ℝ)
                  ≤ (Nat.choose k 2 : ℝ) * (∑ r : Fin P, wm r ^ 2) *
                      (∑ r : Fin P, wm r) ^ (k - 2) :=
                    div_le_self (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (pow_nonneg hSm_nn _)) hfac1
                _ ≤ (k0 : ℝ) ^ 2 * (2 * Real.sqrt (π / 2) * M0 ^ 2 / Real.sqrt (Real.log P)) *
                      (max (2 * M0) 1) ^ k0 := by
                    refine mul_le_mul (mul_le_mul hch hwm_sq
                      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
                      hpow_Sm (pow_nonneg hSm_nn _) (by positivity)
                _ = Csq / Real.sqrt (Real.log P) := by unfold Csq; ring
                _ ≤ ε / (16 * k0) := hsqP
            have hRlo' : (1 - η1) ^ k * (μ ^ k / (k.factorial : ℝ)) -
                (Nat.choose k 2 : ℝ) * (∑ r : Fin P, wm r ^ 2) *
                  (∑ r : Fin P, wm r) ^ (k - 2) / (k.factorial : ℝ) ≤
                Radd s (regY s θ ω) (regX s θ ω) (πn n) θ.supp k := by
              have h1 := helem.trans hRlo
              have h2 : ((1 - η1) ^ k * μ ^ k) / (k.factorial : ℝ) ≤
                  (∑ r : Fin P, wm r) ^ k / (k.factorial : ℝ) :=
                div_le_div_of_nonneg_right hSm_k (Nat.cast_nonneg _)
              rw [sub_div] at h1
              linarith [show ((1 - η1) ^ k * μ ^ k) / (k.factorial : ℝ) =
                (1 - η1) ^ k * (μ ^ k / (k.factorial : ℝ)) by ring]
            have hhalf : ε / (16 * (k0 : ℝ)) + ε / (16 * k0) = ε / (8 * k0) := by ring
            linarith [show μ ^ k / (k.factorial : ℝ) -
                (1 - η1) ^ k * (μ ^ k / (k.factorial : ℝ)) =
              (1 - (1 - η1) ^ k) * (μ ^ k / (k.factorial : ℝ)) by ring]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        -- Step D: Combine head (`k ≤ min k0 d`), tails (`k > k0`), and `Romit`
        have hhead : |∑ k ∈ Finset.range (min k0 d + 1),
            Radd s (regY s θ ω) (regX s θ ω) (πn n) θ.supp k -
            ∑ k ∈ Finset.range (min k0 d + 1), μ ^ k / (k.factorial : ℝ)| ≤ ε / 8 := by
          rw [← Finset.sum_sub_distrib, Finset.sum_range_succ', Radd_zero s _ _ hπ0 hπ1]
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_self, add_zero]
          calc |∑ k ∈ Finset.range (min k0 d),
                (Radd s (regY s θ ω) (regX s θ ω) (πn n) θ.supp (k + 1) -
                  μ ^ (k + 1) / ((k + 1).factorial : ℝ))|
              ≤ ∑ k ∈ Finset.range (min k0 d),
                  |Radd s (regY s θ ω) (regX s θ ω) (πn n) θ.supp (k + 1) -
                    μ ^ (k + 1) / ((k + 1).factorial : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.range (min k0 d), (ε / (8 * k0)) :=
                Finset.sum_le_sum fun k hk ↦ hterm_diff (k + 1)
                  (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, by rw [Finset.mem_range] at hk; omega⟩)
            _ = ((min k0 d : ℕ) : ℝ) * (ε / (8 * k0)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ (k0 : ℝ) * (ε / (8 * k0)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left k0 d) (by positivity)
            _ = ε / 8 := by field_simp
        have htail_R : ∑ k ∈ Finset.Ico (k0 + 1) (d + 1),
            Radd s (regY s θ ω) (regX s θ ω) (πn n) θ.supp k ≤ ε / 8 := by
          calc ∑ k ∈ Finset.Ico (k0 + 1) (d + 1),
                Radd s (regY s θ ω) (regX s θ ω) (πn n) θ.supp k
              ≤ ∑ k ∈ Finset.Ico (k0 + 1) (d + 1), z0 ^ k / (k.factorial : ℝ) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hkd : k ≤ d := by rw [Finset.mem_Ico] at hk; omega
                exact (hR_le k (by omega)).trans
                  (div_le_div_of_nonneg_right (pow_le_pow_left₀ hwbar_nn hwbar_le k)
                    (Nat.cast_nonneg _))
            _ ≤ ε / 8 := (hk0_tail d).le
        have htail_μ : ∑ k ∈ Finset.Ico (k0 + 1) (d + 1), μ ^ k / (k.factorial : ℝ) ≤ ε / 8 := by
          calc ∑ k ∈ Finset.Ico (k0 + 1) (d + 1), μ ^ k / (k.factorial : ℝ)
              ≤ ∑ k ∈ Finset.Ico (k0 + 1) (d + 1), z0 ^ k / (k.factorial : ℝ) :=
                Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right
                  (pow_le_pow_left₀ hμ_nn (hmu_lt.trans hz0_gt_M0).le k) (Nat.cast_nonneg _)
            _ ≤ ε / 8 := (hk0_tail d).le
        have htail_R_nn : 0 ≤ ∑ k ∈ Finset.Ico (k0 + 1) (d + 1),
            Radd s (regY s θ ω) (regX s θ ω) (πn n) θ.supp k :=
          Finset.sum_nonneg fun k _ ↦ Radd_nonneg s _ _ hπ0 hπ1 _ k
        have htail_μ_nn : 0 ≤ ∑ k ∈ Finset.Ico (k0 + 1) (d + 1), μ ^ k / (k.factorial : ℝ) :=
          Finset.sum_nonneg fun k _ ↦ div_nonneg (pow_nonneg hμ_nn k) (Nat.cast_nonneg _)
        have hRo_nn := Romit_nonneg s (regY s θ ω) (regX s θ ω) hπ0 hπ1 θ.supp (sbar n)
        -- Combine into `|Π⁻¹ - F⁻¹| ≤ ε / 2 ≤ ε`
        have hdec := eq_decomp s (regY s θ ω) (regX s θ ω) hπ0 hπ1 hs0bar
        have hPinv_ge1 : 1 ≤ (regPosterior s (regY s θ ω) (regX s θ ω) (πn n)
            (capClass (p n) (sbar n)) θ.supp)⁻¹ := by
          rw [hdec, Finset.sum_range_succ', Radd_zero s _ _ hπ0 hπ1]
          have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (sbar n - θ.supp.card),
              Radd s (regY s θ ω) (regX s θ ω) (πn n) θ.supp (k + 1) :=
            Finset.sum_nonneg fun k _ ↦ Radd_nonneg s _ _ hπ0 hπ1 _ _
          linarith
        have hFinv_ge1 : 1 ≤ (poissonLim s n (p n) θ.supp.card (sbar n) (πn n))⁻¹ := by
          unfold poissonLim; rw [inv_inv]; exact one_le_poissonLim_inv s hs0p _ _
        have hinv_diff : |(regPosterior s (regY s θ ω) (regX s θ ω) (πn n)
            (capClass (p n) (sbar n)) θ.supp)⁻¹ -
            (poissonLim s n (p n) θ.supp.card (sbar n) (πn n))⁻¹| ≤ ε := by
          rw [hdec]; unfold poissonLim; rw [inv_inv]
          change |(∑ k ∈ Finset.range (d + 1), Radd s (regY s θ ω) (regX s θ ω) (πn n) θ.supp k) +
              Romit s (regY s θ ω) (regX s θ ω) (πn n) θ.supp (sbar n) -
              ∑ k ∈ Finset.range (d + 1), μ ^ k / (k.factorial : ℝ)| ≤ ε
          rw [sum_range_split_min k0 d (Radd s (regY s θ ω) (regX s θ ω) (πn n) θ.supp),
            sum_range_split_min k0 d (fun k ↦ μ ^ k / (k.factorial : ℝ))]
          have hle1 := (abs_le.mp hhead).1
          have hle2 := (abs_le.mp hhead).2
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have habs : |regPosterior s (regY s θ ω) (regX s θ ω) (πn n)
            (capClass (p n) (sbar n)) θ.supp -
            poissonLim s n (p n) θ.supp.card (sbar n) (πn n)| ≤ ε := by
          have h1 := abs_inv_sub_inv_le hPinv_ge1 hFinv_ge1
          rw [inv_inv, inv_inv] at h1
          exact h1.trans hinv_diff
        exact not_lt.mpr habs hω
    · exact Or.inl (Or.inl hE)
  -- Measure bound `≤ δ / 5 + (δ / 5 + δ / 5 + δ / 5) + δ / 5 = δ`
  have hEWall_le : noiseLaw n (p n) EWall ≤ ENNReal.ofReal (δ / 5) := by
    calc noiseLaw n (p n) EWall
        ≤ ∑ k ∈ Finset.Icc 1 k0, noiseLaw n (p n) (EWk k) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 k0, ENNReal.ofReal (δ / (5 * k0)) := Finset.sum_le_sum hWθ
      _ = (k0 : ℕ) • ENNReal.ofReal (δ / (5 * k0)) := by simp [Finset.sum_const]
      _ = ENNReal.ofReal ((k0 : ℝ) * (δ / (5 * k0))) := by
          rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg k0)]
      _ = ENNReal.ofReal (δ / 5) := by congr 1; field_simp
  calc noiseLaw n (p n) _
      ≤ noiseLaw n (p n) ((regEvent s CR θ (sbar n))ᶜ ∪
          zetaVec s hn θ ⁻¹' (Eu ∪ E2l ∪ EV) ∪ EWall) := measure_mono hsub
    _ ≤ noiseLaw n (p n) ((regEvent s CR θ (sbar n))ᶜ ∪ zetaVec s hn θ ⁻¹' (Eu ∪ E2l ∪ EV)) +
        noiseLaw n (p n) EWall := measure_union_le _ _
    _ ≤ (noiseLaw n (p n) (regEvent s CR θ (sbar n))ᶜ +
          noiseLaw n (p n) (zetaVec s hn θ ⁻¹' (Eu ∪ E2l ∪ EV))) +
        noiseLaw n (p n) EWall := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ (ENNReal.ofReal (8 / (Real.exp 1 * P) + Real.exp (-(n : ℝ) / 10)) +
          ((noiseLaw n (p n)).map (zetaVec s hn θ)) (Eu ∪ E2l ∪ EV)) +
        ENNReal.ofReal (δ / 5) :=
        add_le_add (add_le_add (regEvent_compl_le s hCR0 hR1 hs0 (by omega) hP3 (sbar n))
          (Measure.le_map_apply (measurable_zetaVec s hn θ).aemeasurable _)) hEWall_le
    _ = (ENNReal.ofReal (8 / (Real.exp 1 * P) + Real.exp (-(n : ℝ) / 10)) +
          stdGauss (Fin P) (Eu ∪ E2l ∪ EV)) + ENNReal.ofReal (δ / 5) := by rw [zetaVec_law]
    _ ≤ (ENNReal.ofReal (8 / (Real.exp 1 * P) + Real.exp (-(n : ℝ) / 10)) +
          ((stdGauss (Fin P) Eu + stdGauss (Fin P) E2l) + stdGauss (Fin P) EV)) +
          ENNReal.ofReal (δ / 5) :=
        add_le_add (add_le_add le_rfl ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))) le_rfl
    _ = (ENNReal.ofReal (8 / (Real.exp 1 * P) + Real.exp (-(n : ℝ) / 10)) +
          ((ENNReal.ofReal (stdGauss (Fin P) Eu).toReal +
              ENNReal.ofReal (stdGauss (Fin P) E2l).toReal) +
            ENNReal.ofReal (stdGauss (Fin P) EV).toReal)) + ENNReal.ofReal (δ / 5) := by
        rw [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _),
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ (ENNReal.ofReal (δ / 5) + ((ENNReal.ofReal (δ / 5) + ENNReal.ofReal (δ / 5)) +
          ENNReal.ofReal (δ / 5))) + ENNReal.ofReal (δ / 5) := by
        gcongr
        · exact (max_sq_gt_u_le hP3).trans hpu
        · exact (max_sq_gt_two_log_le hP3).trans hp2l
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Proposition `appR:prop:bench`(b), uniform version: assume R1 (with fixed `B, C_R ≥ 1`),
R2, R3, and R4 (with `Λ ≥ 0` and a common diverging lower bound `a_n → ∞` on
`n min_{j ∈ S₀} β_{0j}² / (W + log(e p))`, and `0 < π_n < 1`). Then
`Π(S₀ ∣ Y, X₀, 𝒞) - {∑_{k=0}^{s̄ - |S₀|} μ^k / k!}⁻¹ → 0` in probability, uniformly.

Status: proved. -/
theorem prop_bench_b_uniform (s : Scales) (B : ℝ) {CR : ℝ} (hCR : 1 ≤ CR)
    {p s0 sbar : ℕ → ℕ} (hR2 : R2Seq p s0) (hR3 : R3Seq CR p s0 sbar)
    {πn a : ℕ → ℝ} (hπ : ∀ᶠ n in atTop, 0 < πn n ∧ πn n < 1)
    (hΛ : ∀ᶠ n in atTop, 0 ≤ s.Λ (πn n)) (ha : Tendsto a atTop atTop)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ θ : Truth n (p n),
      θ.supp.card = s0 n → R1At B CR θ → R4At s (πn n) (a n) θ →
      noiseLaw n (p n) {ω |
        ε < |regPosterior s (regY s θ ω) (regX s θ ω) (πn n) (capClass (p n) (sbar n)) θ.supp -
          poissonLim s n (p n) (s0 n) (sbar n) (πn n)|} ≤ ENNReal.ofReal δ := by
  have hc1 := prop_bench_b_case1 s B hCR hR2 hR3 hπ hΛ ha hε hδ
  have hc2 := prop_bench_b_case2 s B hCR hR2 (sbar := sbar) hπ hε hδ
  have hc3 := prop_bench_b_case3 s B hCR hR2 hR3 hπ hΛ ha hε hδ
  filter_upwards [hR3, hc1, hc2, hc3] with n ⟨hs0bar, _⟩ h1 h2 h3 θ hcard hR1 hR4
  by_cases heq : sbar n = s0 n
  · exact h1 heq θ hcard hR1 hR4
  · have hge : s0 n + 1 ≤ sbar n := by omega
    by_cases hmu : 4 / ε ≤ regMu s n (p n) (s0 n) (πn n)
    · exact h2 hge hmu θ hcard hR1
    · exact h3 hge (not_le.mp hmu) θ hcard hR1 hR4

/-- Proposition `appR:prop:bench`(b), first particular case (uniform): under R1–R4,
if `W - log(p - |S₀|) - ½ log log(p - |S₀|) → ∞`, then `Π(S₀ ∣ Y, X₀, 𝒞) → 1` uniformly
in probability.

Status: proved. -/
theorem prop_bench_b_select_uniform (s : Scales) (B : ℝ) {CR : ℝ} (hCR : 1 ≤ CR)
    {p s0 sbar : ℕ → ℕ} (hR2 : R2Seq p s0) (hR3 : R3Seq CR p s0 sbar)
    {πn a : ℕ → ℝ} (hπ : ∀ᶠ n in atTop, 0 < πn n ∧ πn n < 1)
    (hΛ : ∀ᶠ n in atTop, 0 ≤ s.Λ (πn n)) (ha : Tendsto a atTop atTop)
    (hdiv : Tendsto (fun n ↦ regW s n (πn n) - Real.log ((p n : ℝ) - s0 n) -
      Real.log (Real.log ((p n : ℝ) - s0 n)) / 2) atTop atTop)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ θ : Truth n (p n),
      θ.supp.card = s0 n → R1At B CR θ → R4At s (πn n) (a n) θ →
      noiseLaw n (p n) {ω |
        ε < |regPosterior s (regY s θ ω) (regX s θ ω) (πn n) (capClass (p n) (sbar n)) θ.supp -
          1|} ≤ ENNReal.ofReal δ := by
  have hmu0 : Tendsto (fun n ↦ regMu s n (p n) (s0 n) (πn n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ Real.sqrt (8 / s.τx ^ 2) *
        Real.exp (-(regW s n (πn n) - Real.log ((p n : ℝ) - s0 n) -
          Real.log (Real.log ((p n : ℝ) - s0 n)) / 2))) atTop (𝓝 0) := by
      have ht := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)).const_mul
        (Real.sqrt (8 / s.τx ^ 2))
      rwa [mul_zero] at ht
    refine h1.congr' ?_
    filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, hs0p, hP3, _, _⟩
    exact (regMu_eq_exp_neg_shift s hs0p hP3 (πn n)).symm
  have hF1 : Tendsto (fun n ↦ poissonLim s n (p n) (s0 n) (sbar n) (πn n)) atTop (𝓝 1) := by
    have hlo : Tendsto (fun n ↦ (Real.exp (regMu s n (p n) (s0 n) (πn n)))⁻¹) atTop (𝓝 1) := by
      have h1 := ((Real.continuous_exp.tendsto 0).comp hmu0).inv₀ (by norm_num : Real.exp 0 ≠ 0)
      simpa only [Function.comp_apply, Real.exp_zero, inv_one] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, hs0p, _, _, _⟩
      unfold poissonLim
      exact inv_anti₀ (lt_of_lt_of_le zero_lt_one (one_le_poissonLim_inv s hs0p _ _))
        (Real.sum_le_exp_of_nonneg (regMu_nonneg s hs0p _) _)
    · filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, hs0p, _, _, _⟩
      unfold poissonLim
      exact inv_le_one_of_one_le₀ (one_le_poissonLim_inv s hs0p _ _)
  have hFclose : ∀ᶠ n in atTop, |poissonLim s n (p n) (s0 n) (sbar n) (πn n) - 1| ≤ ε / 2 :=
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp hF1 (ε / 2) (half_pos hε))).mono fun n hn ↦ by
      rw [Real.dist_eq] at hn; exact hn.le
  have hb := prop_bench_b_uniform s B hCR hR2 hR3 hπ hΛ ha (half_pos hε) hδ
  filter_upwards [hb, hFclose] with n hbn hFn θ hcard hR1 hR4
  have hsub : {ω : Noise n (p n) |
      ε < |regPosterior s (regY s θ ω) (regX s θ ω) (πn n) (capClass (p n) (sbar n)) θ.supp -
        1|} ⊆
      {ω | ε / 2 < |regPosterior s (regY s θ ω) (regX s θ ω) (πn n)
        (capClass (p n) (sbar n)) θ.supp - poissonLim s n (p n) (s0 n) (sbar n) (πn n)|} := by
    intro ω hω
    by_contra hle
    simp only [mem_ofPred_eq, not_lt] at hle
    have htri := abs_add_le
      (regPosterior s (regY s θ ω) (regX s θ ω) (πn n) (capClass (p n) (sbar n)) θ.supp -
        poissonLim s n (p n) (s0 n) (sbar n) (πn n))
      (poissonLim s n (p n) (s0 n) (sbar n) (πn n) - 1)
    rw [sub_add_sub_cancel] at htri
    simp only [mem_ofPred_eq] at hω
    linarith
  exact (measure_mono hsub).trans (hbn θ hcard hR1 hR4)

/-- Proposition `appR:prop:bench`(b), converse under `s̄ ≥ |S₀| + 1`: if R1–R4 hold along a
sequence `θ_n` and `Π(S₀ ∣ Y, X₀, 𝒞) → 1` in probability, then
`W - log(p - |S₀|) - ½ log log(p - |S₀|) → ∞`.

Status: proved. -/
theorem prop_bench_b_converse (s : Scales) (B : ℝ) {CR : ℝ} (hCR : 1 ≤ CR)
    {p s0 sbar : ℕ → ℕ} (hR2 : R2Seq p s0) (hR3 : R3Seq CR p s0 sbar)
    (hsbar1 : ∀ᶠ n in atTop, s0 n + 1 ≤ sbar n)
    {πn a : ℕ → ℝ} (hπ : ∀ᶠ n in atTop, 0 < πn n ∧ πn n < 1)
    (hΛ : ∀ᶠ n in atTop, 0 ≤ s.Λ (πn n)) (ha : Tendsto a atTop atTop)
    (θ : ∀ n, Truth n (p n))
    (hcard : ∀ᶠ n in atTop, (θ n).supp.card = s0 n)
    (hR1 : ∀ᶠ n in atTop, R1At B CR (θ n))
    (hR4 : ∀ᶠ n in atTop, R4At s (πn n) (a n) (θ n))
    (hsel : ∀ ε > 0, Tendsto (fun n ↦ (noiseLaw n (p n) {ω |
      ε < |regPosterior s (regY s (θ n) ω) (regX s (θ n) ω) (πn n)
        (capClass (p n) (sbar n)) (θ n).supp - 1|}).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ regW s n (πn n) - Real.log ((p n : ℝ) - s0 n) -
      Real.log (Real.log ((p n : ℝ) - s0 n)) / 2) atTop atTop := by
  -- First show `regMu → 0`
  have hmu0 : Tendsto (fun n ↦ regMu s n (p n) (s0 n) (πn n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    set ε := (1 - (1 + η)⁻¹) / 3
    have hε : 0 < ε := by
      have h1 : (1 + η)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      unfold ε; linarith
    have hb := prop_bench_b_uniform s B hCR hR2 hR3 hπ hΛ ha hε (by norm_num : (0 : ℝ) < 1 / 4)
    have hs := (hsel ε hε).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    have hev : ∀ᶠ n in atTop, dist (regMu s n (p n) (s0 n) (πn n)) 0 < η := by
      filter_upwards [R2Seq_eventually_basic hR2, hsbar1, hcard, hR1, hR4, hb, hs] with n
        ⟨_, _, hs0p, _, _, _⟩ hs1 hcn hR1n hR4n hbn hsn
      set A1 : Set (Noise n (p n)) := {ω |
        ε < |regPosterior s (regY s (θ n) ω) (regX s (θ n) ω) (πn n)
          (capClass (p n) (sbar n)) (θ n).supp - poissonLim s n (p n) (s0 n) (sbar n) (πn n)|}
      set A2 : Set (Noise n (p n)) := {ω |
        ε < |regPosterior s (regY s (θ n) ω) (regX s (θ n) ω) (πn n)
          (capClass (p n) (sbar n)) (θ n).supp - 1|}
      have hA1 : noiseLaw n (p n) A1 ≤ ENNReal.ofReal (1 / 4) := hbn (θ n) hcn hR1n hR4n
      have hA2 : noiseLaw n (p n) A2 ≤ ENNReal.ofReal (1 / 4) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (noiseLaw n (p n)) A2)]
        exact ENNReal.ofReal_le_ofReal hsn
      have hun_lt : noiseLaw n (p n) (A1 ∪ A2) < 1 := by
        calc noiseLaw n (p n) (A1 ∪ A2)
            ≤ noiseLaw n (p n) A1 + noiseLaw n (p n) A2 := measure_union_le A1 A2
          _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := add_le_add hA1 hA2
          _ = ENNReal.ofReal (1 / 2) := by
              rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
          _ < ENNReal.ofReal 1 := ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr (by norm_num)
          _ = 1 := ENNReal.ofReal_one
      have hne : (A1 ∪ A2)ᶜ.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
        rw [hemp, measure_univ] at hun_lt
        exact lt_irrefl _ hun_lt
      obtain ⟨ω, hω⟩ := hne
      simp only [mem_compl_iff, mem_union, not_or, A1, A2, mem_ofPred_eq, not_lt] at hω
      have hF_close : |poissonLim s n (p n) (s0 n) (sbar n) (πn n) - 1| ≤ 2 * ε := by
        have htri := abs_add_le
          (poissonLim s n (p n) (s0 n) (sbar n) (πn n) -
            regPosterior s (regY s (θ n) ω) (regX s (θ n) ω) (πn n)
              (capClass (p n) (sbar n)) (θ n).supp)
          (regPosterior s (regY s (θ n) ω) (regX s (θ n) ω) (πn n)
            (capClass (p n) (sbar n)) (θ n).supp - 1)
        rw [sub_add_sub_cancel, abs_sub_comm (poissonLim s n (p n) (s0 n) (sbar n) (πn n))
          (regPosterior s (regY s (θ n) ω) (regX s (θ n) ω) (πn n)
            (capClass (p n) (sbar n)) (θ n).supp)] at htri
        linarith [hω.1, hω.2]
      have hF_gt : (1 + η)⁻¹ < poissonLim s n (p n) (s0 n) (sbar n) (πn n) := by
        have h1 : 1 - 2 * ε ≤ poissonLim s n (p n) (s0 n) (sbar n) (πn n) := by
          linarith [(abs_le.mp hF_close).1]
        have hinv1 : (1 + η)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        have h2 : (1 + η)⁻¹ < 1 - 2 * ε := by unfold ε; linarith
        linarith
      have hF_le := poissonLim_le_inv_one_add s (n := n) hs0p hs1 (πn n)
      have hinv_lt : (1 + η)⁻¹ < (1 + regMu s n (p n) (s0 n) (πn n))⁻¹ :=
        lt_of_lt_of_le hF_gt hF_le
      have hmu_nn := regMu_nonneg s (n := n) hs0p (πn n)
      have hmu_lt : regMu s n (p n) (s0 n) (πn n) < η := by
        by_contra hge
        have h1 : 1 + η ≤ 1 + regMu s n (p n) (s0 n) (πn n) := by linarith
        exact not_le.mpr hinv_lt (inv_anti₀ (by linarith) h1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hmu_nn]
      exact hmu_lt
    exact eventually_atTop.mp hev
  -- Convert `regMu → 0` into `W - log P - ½ log log P → ∞`
  rw [tendsto_atTop_atTop]
  intro M
  have hpos : 0 < Real.sqrt (8 / s.τx ^ 2) * Real.exp (-M) := by
    have := s.τx_pos; positivity
  have hev := (hmu0.eventually (Iio_mem_nhds hpos)).and (R2Seq_eventually_basic hR2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hmu_lt, _, _, hs0p, hP3, _, _⟩ := hN n hn
  rw [regMu_eq_exp_neg_shift s hs0p hP3 (πn n)] at hmu_lt
  have hsq : 0 < Real.sqrt (8 / s.τx ^ 2) := Real.sqrt_pos.mpr (by have := s.τx_pos; positivity)
  have hexp_lt : Real.exp (-(regW s n (πn n) - Real.log ((p n : ℝ) - s0 n) -
      Real.log (Real.log ((p n : ℝ) - s0 n)) / 2)) < Real.exp (-M) :=
    lt_of_mul_lt_mul_left hmu_lt hsq.le
  linarith [Real.exp_lt_exp.mp hexp_lt]

/-- Proposition `appR:prop:bench`(b), boundary regime (uniform): under R1–R4, if
`W - log(p - |S₀|) - ½ log log(p - |S₀|) → w` and `s̄ - |S₀| → ∞`, then
`Π(S₀ ∣ Y, X₀, 𝒞) → exp(-(8 / τ_x²)^{1/2} e^{-w})` uniformly in probability.

Status: proved. -/
theorem prop_bench_b_boundary_uniform (s : Scales) (B : ℝ) {CR : ℝ} (hCR : 1 ≤ CR)
    {p s0 sbar : ℕ → ℕ} (hR2 : R2Seq p s0) (hR3 : R3Seq CR p s0 sbar)
    {πn a : ℕ → ℝ} (hπ : ∀ᶠ n in atTop, 0 < πn n ∧ πn n < 1)
    (hΛ : ∀ᶠ n in atTop, 0 ≤ s.Λ (πn n)) (ha : Tendsto a atTop atTop)
    {w : ℝ}
    (hw : Tendsto (fun n ↦ regW s n (πn n) - Real.log ((p n : ℝ) - s0 n) -
      Real.log (Real.log ((p n : ℝ) - s0 n)) / 2) atTop (𝓝 w))
    (hgap : Tendsto (fun n ↦ sbar n - s0 n) atTop atTop)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ θ : Truth n (p n),
      θ.supp.card = s0 n → R1At B CR θ → R4At s (πn n) (a n) θ →
      noiseLaw n (p n) {ω |
        ε < |regPosterior s (regY s θ ω) (regX s θ ω) (πn n) (capClass (p n) (sbar n)) θ.supp -
          Real.exp (-(Real.sqrt (8 / s.τx ^ 2) * Real.exp (-w)))|} ≤ ENNReal.ofReal δ := by
  set μinf : ℝ := Real.sqrt (8 / s.τx ^ 2) * Real.exp (-w)
  have hμinf_nn : 0 ≤ μinf := by positivity
  -- `regMu → μinf`
  have hmu_lim : Tendsto (fun n ↦ regMu s n (p n) (s0 n) (πn n)) atTop (𝓝 μinf) := by
    have h1 : Tendsto (fun n ↦ Real.sqrt (8 / s.τx ^ 2) *
        Real.exp (-(regW s n (πn n) - Real.log ((p n : ℝ) - s0 n) -
          Real.log (Real.log ((p n : ℝ) - s0 n)) / 2))) atTop (𝓝 μinf) :=
      ((Real.continuous_exp.tendsto (-w)).comp hw.neg).const_mul (Real.sqrt (8 / s.τx ^ 2))
    refine h1.congr' ?_
    filter_upwards [R2Seq_eventually_basic hR2] with n ⟨_, _, hs0p, hP3, _, _⟩
    exact (regMu_eq_exp_neg_shift s hs0p hP3 (πn n)).symm
  -- `∑_{k=0}^{sbar n - s0 n} μ_n^k / k! → exp(μinf)`
  have hsum_lim : Tendsto (fun n ↦ ∑ k ∈ Finset.range (sbar n - s0 n + 1),
      regMu s n (p n) (s0 n) (πn n) ^ k / (k.factorial : ℝ)) atTop (𝓝 (Real.exp μinf)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    set M := μinf + 1
    have hM : 0 ≤ M := by linarith
    obtain ⟨k0, _, hk0_tail⟩ := exists_exp_tail_lt hM (by positivity : 0 < η / 3)
    have hfin_lim : Tendsto (fun n ↦ ∑ k ∈ Finset.range (k0 + 1),
        regMu s n (p n) (s0 n) (πn n) ^ k / (k.factorial : ℝ)) atTop
        (𝓝 (∑ k ∈ Finset.range (k0 + 1), μinf ^ k / (k.factorial : ℝ))) := by
      have hsum : ∀ m : ℕ, Tendsto (fun n ↦ ∑ k ∈ Finset.range m,
          regMu s n (p n) (s0 n) (πn n) ^ k / (k.factorial : ℝ)) atTop
          (𝓝 (∑ k ∈ Finset.range m, μinf ^ k / (k.factorial : ℝ))) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add ((hmu_lim.pow m).div_const _)
      exact hsum (k0 + 1)
    have htail_inf : Real.exp μinf - ∑ k ∈ Finset.range (k0 + 1), μinf ^ k / (k.factorial : ℝ) ≤
        η / 3 := by
      have ht := tendsto_exp_partial_sum μinf
      have hsub_lim : Tendsto (fun m ↦ ∑ k ∈ Finset.range (m + 1), μinf ^ k / (k.factorial : ℝ) -
          ∑ k ∈ Finset.range (k0 + 1), μinf ^ k / (k.factorial : ℝ)) atTop
          (𝓝 (Real.exp μinf - ∑ k ∈ Finset.range (k0 + 1), μinf ^ k / (k.factorial : ℝ))) :=
        (ht.comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds
      refine le_of_tendsto hsub_lim ?_
      filter_upwards [eventually_ge_atTop k0] with m hm
      rw [sum_range_split_min k0 m (fun k ↦ μinf ^ k / (k.factorial : ℝ)), min_eq_left hm,
        add_sub_cancel_left]
      calc ∑ k ∈ Finset.Ico (k0 + 1) (m + 1), μinf ^ k / (k.factorial : ℝ)
          ≤ ∑ k ∈ Finset.Ico (k0 + 1) (m + 1), M ^ k / (k.factorial : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right
              (pow_le_pow_left₀ hμinf_nn (by linarith) k) (Nat.cast_nonneg _)
        _ ≤ η / 3 := (hk0_tail m).le
    have hfin_ev : ∀ᶠ n in atTop,
        |∑ k ∈ Finset.range (k0 + 1), regMu s n (p n) (s0 n) (πn n) ^ k / (k.factorial : ℝ) -
          ∑ k ∈ Finset.range (k0 + 1), μinf ^ k / (k.factorial : ℝ)| < η / 3 :=
      (eventually_atTop.mpr (Metric.tendsto_atTop.mp hfin_lim (η / 3) (by positivity))).mono
        fun n hn ↦ by rwa [Real.dist_eq] at hn
    have hmu_leM : ∀ᶠ n in atTop, regMu s n (p n) (s0 n) (πn n) ≤ M :=
      hmu_lim.eventually (Iic_mem_nhds (by linarith))
    have hgap_ge : ∀ᶠ n in atTop, k0 ≤ sbar n - s0 n :=
      hgap.eventually (eventually_ge_atTop k0)
    have hev : ∀ᶠ n in atTop, dist (∑ k ∈ Finset.range (sbar n - s0 n + 1),
        regMu s n (p n) (s0 n) (πn n) ^ k / (k.factorial : ℝ)) (Real.exp μinf) < η := by
      filter_upwards [R2Seq_eventually_basic hR2, hfin_ev, hmu_leM, hgap_ge] with n
        ⟨_, _, hs0p, _, _, _⟩ hfin hleM hge
      rw [Real.dist_eq, sum_range_split_min k0 (sbar n - s0 n), min_eq_left hge]
      have hμn_nn := regMu_nonneg s (n := n) hs0p (πn n)
      have htail_n_nn : 0 ≤ ∑ k ∈ Finset.Ico (k0 + 1) (sbar n - s0 n + 1),
          regMu s n (p n) (s0 n) (πn n) ^ k / (k.factorial : ℝ) :=
        Finset.sum_nonneg fun k _ ↦ div_nonneg (pow_nonneg hμn_nn k) (Nat.cast_nonneg _)
      have htail_n : ∑ k ∈ Finset.Ico (k0 + 1) (sbar n - s0 n + 1),
          regMu s n (p n) (s0 n) (πn n) ^ k / (k.factorial : ℝ) < η / 3 := by
        calc ∑ k ∈ Finset.Ico (k0 + 1) (sbar n - s0 n + 1),
              regMu s n (p n) (s0 n) (πn n) ^ k / (k.factorial : ℝ)
            ≤ ∑ k ∈ Finset.Ico (k0 + 1) (sbar n - s0 n + 1), M ^ k / (k.factorial : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right
                (pow_le_pow_left₀ hμn_nn hleM k) (Nat.cast_nonneg _)
          _ < η / 3 := hk0_tail (sbar n - s0 n)
      have htail_inf_nn : 0 ≤ Real.exp μinf -
          ∑ k ∈ Finset.range (k0 + 1), μinf ^ k / (k.factorial : ℝ) := by
        linarith [Real.sum_le_exp_of_nonneg hμinf_nn (k0 + 1)]
      have h1 := (abs_lt.mp hfin).1
      have h2 := (abs_lt.mp hfin).2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    exact eventually_atTop.mp hev
  have hF_lim : Tendsto (fun n ↦ poissonLim s n (p n) (s0 n) (sbar n) (πn n))
      atTop (𝓝 (Real.exp (-μinf))) := by
    have h := hsum_lim.inv₀ (Real.exp_pos μinf).ne'
    rwa [← Real.exp_neg] at h
  have hFclose : ∀ᶠ n in atTop,
      |poissonLim s n (p n) (s0 n) (sbar n) (πn n) - Real.exp (-μinf)| ≤ ε / 2 :=
    (eventually_atTop.mpr (Metric.tendsto_atTop.mp hF_lim (ε / 2) (half_pos hε))).mono
      fun n hn ↦ by rw [Real.dist_eq] at hn; exact hn.le
  have hb := prop_bench_b_uniform s B hCR hR2 hR3 hπ hΛ ha (half_pos hε) hδ
  filter_upwards [hb, hFclose] with n hbn hFn θ hcard hR1 hR4
  have hsub : {ω : Noise n (p n) |
      ε < |regPosterior s (regY s θ ω) (regX s θ ω) (πn n) (capClass (p n) (sbar n)) θ.supp -
        Real.exp (-μinf)|} ⊆
      {ω | ε / 2 < |regPosterior s (regY s θ ω) (regX s θ ω) (πn n)
        (capClass (p n) (sbar n)) θ.supp - poissonLim s n (p n) (s0 n) (sbar n) (πn n)|} := by
    intro ω hω
    by_contra hle
    simp only [mem_ofPred_eq, not_lt] at hle
    have htri := abs_add_le
      (regPosterior s (regY s θ ω) (regX s θ ω) (πn n) (capClass (p n) (sbar n)) θ.supp -
        poissonLim s n (p n) (s0 n) (sbar n) (πn n))
      (poissonLim s n (p n) (s0 n) (sbar n) (πn n) - Real.exp (-μinf))
    rw [sub_add_sub_cancel] at htri
    simp only [mem_ofPred_eq] at hω
    linarith
  exact (measure_mono hsub).trans (hbn θ hcard hR1 hR4)

end PartB

end BayesEIVR.Regression
