import BayesEIVR.AppD.Addsum
import BayesEIVR.AppE.Sum

/-!
# Assembly helpers for the main theorem and the prior schedule

Paper: Appendix E, Section `appE:sec:setting` (exact bound on `1 - Π(S₀ | Y, Z, 𝒞)`);
Appendix F (`app:capped`), proof of Theorem `thm:capped` and Corollary `appF:cor:grouped`
(main.tex 5683-5725); Appendix D, proof of Corollary `cor:schedule` (main.tex 4908-4952).

This file provides:
* `Scales.one_sub_posterior_le_sum_odds`: the exact bound
  `1 - Π(S₀ | Y, Z, 𝒞) ≤ ∑_{S ∈ 𝒞 \ {S₀}} Π(S | Y, Z) / Π(S₀ | Y, Z)` for `n ≥ 1` and `S₀ ∈ 𝒞`;
* `appF_tendsto_prob_one`: convergence in probability `Π(S₀ | Y, Z, 𝒞) →_P 1` (outer measure of
  `{Π(S₀ | Y, Z, 𝒞) < 1 - δ}` tends to `0` for every `δ > 0`) from an event bound;
* `Scales.cappedC`: the explicit failure-probability constant `259 + e^{c₅/2}`;
* `Scales.scheduleGamma`, `Scales.schedulePi`, `Scales.schedulePi_spec`, `Scales.schedule_W_facts`,
  `Problem.schedule_B1`, and `Problem.schedule_readings` for Corollary `cor:schedule`.

Departures from the paper:
* Convergence in probability is formulated via outer measure under `noiseLaw`, matching the rest
  of the library (no measurability of the posterior event is needed).
* The failure-probability constant of Theorem `thm:capped` and Corollary `appF:cor:grouped` is the
  explicit closed form `cappedC = 259 + e^{c₅/2}` (`183` from `omission_sum` plus `76 + e^{c₅/2}`
  from `addsum`).
-/

open MeasureTheory Filter Topology Asymptotics

namespace BayesEIVR

namespace Scales

variable (s : Scales)

/-- The exact bound of Appendix `appE:sec:setting`: for `n ≥ 1` and `S₀ ∈ 𝒞`,
`1 - Π(S₀ | Y, Z, 𝒞) ≤ ∑_{S ∈ 𝒞 \ {S₀}} Π(S | Y, Z) / Π(S₀ | Y, Z)`.

Status: proved. -/
theorem one_sub_posterior_le_sum_odds {n p : ℕ} (hn : 0 < n) (D : Data n p) (πn : ℝ)
    (𝒞 : Finset (Finset (Fin p))) {S0 : Finset (Fin p)} (hS0 : S0 ∈ 𝒞) :
    1 - s.posterior D πn 𝒞 S0 ≤
      ∑ S ∈ 𝒞.erase S0,
        s.posterior D πn Finset.univ S / s.posterior D πn Finset.univ S0 := by
  have hw : ∀ T : Finset (Fin p), 0 < s.weight D πn T := fun T ↦ s.weight_pos D hn πn T
  have hZu : 0 < ∑ T ∈ (Finset.univ : Finset (Finset (Fin p))), s.weight D πn T :=
    Finset.sum_pos (fun T _ ↦ hw T) ⟨S0, Finset.mem_univ S0⟩
  have hZc : 0 < ∑ T ∈ 𝒞, s.weight D πn T := Finset.sum_pos (fun T _ ↦ hw T) ⟨S0, hS0⟩
  have hrat : ∀ S : Finset (Fin p),
      s.posterior D πn Finset.univ S / s.posterior D πn Finset.univ S0 =
        s.weight D πn S / s.weight D πn S0 := by
    intro S
    simp only [posterior, Finset.mem_univ, ite_true]
    exact div_div_div_cancel_right₀ hZu.ne' _ _
  simp_rw [hrat, ← Finset.sum_div]
  have hsplit : s.weight D πn S0 + ∑ S ∈ 𝒞.erase S0, s.weight D πn S =
      ∑ T ∈ 𝒞, s.weight D πn T := Finset.add_sum_erase 𝒞 (s.weight D πn) hS0
  have hR0 : 0 ≤ ∑ S ∈ 𝒞.erase S0, s.weight D πn S :=
    Finset.sum_nonneg fun S _ ↦ (hw S).le
  have hpost : s.posterior D πn 𝒞 S0 = s.weight D πn S0 / ∑ T ∈ 𝒞, s.weight D πn T := by
    simp [posterior, hS0]
  rw [hpost]
  have heq : 1 - s.weight D πn S0 / ∑ T ∈ 𝒞, s.weight D πn T =
      (∑ S ∈ 𝒞.erase S0, s.weight D πn S) / ∑ T ∈ 𝒞, s.weight D πn T := by
    rw [one_sub_div hZc.ne', ← hsplit, add_sub_cancel_left]
  rw [heq]
  exact div_le_div_of_nonneg_left hR0 (hw S0) (by linarith)

/-- The explicit constant `C = 259 + e^{c₅/2}` in the failure-probability bound of Theorem
`thm:capped` and Corollary `appF:cor:grouped`, where `c₅ = addC5`. It depends only on the scales
and on `B, κ, ε₀, r, C_F`. -/
noncomputable def cappedC (B κ ε₀ r CF : ℝ) : ℝ :=
  259 + Real.exp (s.addC5 B κ ε₀ r CF / 2)

end Scales

/-- Convergence in probability `Π(S₀ | Y, Z, 𝒞) →_P 1` (stated via outer measure under `noiseLaw`)
from a high-probability event on which `1 - Π(S₀ | Y, Z, 𝒞) ≤ d_n → 0`. -/
lemma appF_tendsto_prob_one (P : Problem) (s : Scales) (E : ∀ n, Set (Noise n (P.p n)))
    (f d : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (hprob : ∀ᶠ n in atTop, noiseLaw n (P.p n) (E n)ᶜ ≤ ENNReal.ofReal (f n))
    (hbound : ∀ᶠ n in atTop, ∀ ω ∈ E n,
      1 - s.posterior (s.data (P.θ n) ω) (P.πn n)
        (capClass (P.p n) (P.sbar n)) (P.θ n).supp ≤ d n) :
    ∀ δ > 0, Tendsto (fun n ↦ noiseLaw n (P.p n)
      {ω | s.posterior (s.data (P.θ n) ω) (P.πn n)
        (capClass (P.p n) (P.sbar n)) (P.θ n).supp < 1 - δ}) atTop (𝓝 0) := by
  intro δ hδ
  have hof : Tendsto (fun n ↦ ENNReal.ofReal (f n)) atTop (𝓝 0) := by
    simpa [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hof
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hprob, hbound, hd.eventually (Iic_mem_nhds hδ)] with n hpn hbn hdn
  refine (measure_mono ?_).trans hpn
  intro ω hω hωE
  have h1 := hbn ω hωE
  simp only [Set.mem_ofPred_eq] at hω
  linarith

/-! ### Helpers for Corollary `cor:schedule` -/

namespace Scales

variable (s : Scales)

/-- The log-odds `Γ = max{-log(√(2π) σ τ_β), log p + ½ log log(e p) - ½ log n + ζ}` of the
prior schedule in Corollary `cor:schedule`. -/
noncomputable def scheduleGamma (n p : ℕ) (ζ : ℝ) : ℝ :=
  max (-Real.log (Real.sqrt (2 * Real.pi) * s.σ * s.τβ))
    (Real.log p + Real.log (Real.log (Real.exp 1 * p)) / 2 - Real.log n / 2 + ζ)

/-- The prior inclusion probability `π_n = (1 + e^Γ)⁻¹` attaining `log((1 - π_n)/π_n) = Γ`
for the prior schedule of Corollary `cor:schedule`. -/
noncomputable def schedulePi (n p : ℕ) (ζ : ℝ) : ℝ :=
  1 / (1 + Real.exp (s.scheduleGamma n p ζ))

/-- `schedulePi` lies in `(0, 1)` and has log-odds `scheduleGamma`. -/
lemma schedulePi_spec (n p : ℕ) (ζ : ℝ) :
    0 < s.schedulePi n p ζ ∧ s.schedulePi n p ζ < 1 ∧
      Real.log ((1 - s.schedulePi n p ζ) / s.schedulePi n p ζ) = s.scheduleGamma n p ζ := by
  set g := s.scheduleGamma n p ζ
  have he : 0 < Real.exp g := Real.exp_pos g
  have hd : 0 < 1 + Real.exp g := by linarith
  refine ⟨by unfold schedulePi; positivity, ?_, ?_⟩
  · unfold schedulePi
    rw [div_lt_one hd]
    linarith
  · have hratio : (1 - s.schedulePi n p ζ) / s.schedulePi n p ζ = Real.exp g := by
      unfold schedulePi
      field_simp [hd.ne']
      ring
    rw [hratio, Real.log_exp]

/-- Pointwise computation of `Λ` and `W = Λ + ½ log n` for the prior schedule of Corollary
`cor:schedule`. -/
lemma schedule_W_facts {n p : ℕ} {πn ζ : ℝ}
    (hπ : Real.log ((1 - πn) / πn) = s.scheduleGamma n p ζ) :
    0 ≤ s.Λ πn ∧
      s.Λ πn + Real.log n / 2 =
        max (Real.log n / 2)
          (Real.log p + Real.log (Real.log (Real.exp 1 * p)) / 2 + ζ +
            Real.log (Real.sqrt (2 * Real.pi) * s.σ * s.τβ)) ∧
      Real.log p + Real.log (Real.log (Real.exp 1 * p)) / 2 + ζ +
          Real.log (Real.sqrt (2 * Real.pi) * s.σ * s.τβ) ≤ s.Λ πn + Real.log n / 2 ∧
      (-Real.log (Real.sqrt (2 * Real.pi) * s.σ * s.τβ) ≤
          Real.log p + Real.log (Real.log (Real.exp 1 * p)) / 2 - Real.log n / 2 + ζ →
        s.Λ πn + Real.log n / 2 =
          Real.log p + Real.log (Real.log (Real.exp 1 * p)) / 2 + ζ +
            Real.log (Real.sqrt (2 * Real.pi) * s.σ * s.τβ)) := by
  set c := Real.log (Real.sqrt (2 * Real.pi) * s.σ * s.τβ)
  set b := Real.log p + Real.log (Real.log (Real.exp 1 * p)) / 2 - Real.log n / 2 + ζ
  have hΛ : s.Λ πn = max 0 (b + c) := by
    unfold Λ
    rw [hπ, scheduleGamma]
    change max (-c) b + c = max 0 (b + c)
    rw [← max_add_add_right, neg_add_cancel]
  have hW : s.Λ πn + Real.log n / 2 =
      max (Real.log n / 2) (b + c + Real.log n / 2) := by
    rw [hΛ, ← max_add_add_right, zero_add]
  have hbc : b + c + Real.log n / 2 =
      Real.log p + Real.log (Real.log (Real.exp 1 * p)) / 2 + ζ + c := by
    simp only [b]; ring
  rw [hbc] at hW
  refine ⟨by rw [hΛ]; exact le_max_left _ _, hW, by rw [hW]; exact le_max_right _ _, fun hbr ↦ ?_⟩
  rw [hW, max_eq_right]
  change Real.log n / 2 ≤ Real.log p + Real.log (Real.log (Real.exp 1 * p)) / 2 + ζ + c
  linarith [show -c ≤ b from hbr]

end Scales

namespace Problem

variable (P : Problem) (s : Scales)

/-- Under A1, A2 and the prior schedule of Corollary `cor:schedule` with `ζ ≤ log(e p)`,
condition B1 holds (Appendix D, proof of `cor:schedule`, main.tex 4927-4928). -/
lemma schedule_B1 {ζ : ℕ → ℝ} (hA1 : P.A1) (hA2 : P.A2)
    (hπ : ∀ᶠ n in atTop, Real.log ((1 - P.πn n) / P.πn n) = s.scheduleGamma n (P.p n) (ζ n))
    (hζ : ∀ᶠ n in atTop, ζ n ≤ Real.log (Real.exp 1 * P.p n)) :
    P.B1 s := by
  have hΛ0 : ∀ᶠ n in atTop, 0 ≤ s.Λ (P.πn n) :=
    hπ.mono fun n hn ↦ (s.schedule_W_facts hn).1
  refine ⟨hΛ0, ?_⟩
  set c := Real.log (Real.sqrt (2 * Real.pi) * s.σ * s.τβ)
  have hA2_scaled : Tendsto (fun n ↦ (4 + |c|) *
      (((P.s0 n : ℝ) + P.sbar n) *
        (Real.log (Real.exp 1 * P.p n / (P.s0 n + P.sbar n)) +
          Real.log (Real.exp 1 * n)) / n)) atTop (𝓝 0) := by
    simpa using hA2.const_mul (4 + |c|)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA2_scaled ?_ ?_
  · filter_upwards [hΛ0, hA1.1] with n hΛ hA
    have hs1 : (1 : ℝ) ≤ P.s0 n := by exact_mod_cast hA.1
    have hlog : 0 ≤ Real.log (P.s0 n) := Real.log_nonneg hs1
    positivity
  · filter_upwards [hπ, hζ, hA1.1, eventually_ge_atTop 1] with n hπn hζn hA hn1
    obtain ⟨hs1, hss, hsp, hsn⟩ := hA
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hs1' : (1 : ℝ) ≤ P.s0 n := by exact_mod_cast hs1
    have hp1 : (1 : ℝ) ≤ P.p n := by
      have : 1 ≤ P.p n := by omega
      exact_mod_cast this
    have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlogep1 : 1 ≤ Real.log (Real.exp 1 * P.p n) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      linarith [Real.log_nonneg hp1]
    have hlogp_le : Real.log (P.p n) ≤ Real.log (Real.exp 1 * P.p n) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hloglog_le : Real.log (Real.log (Real.exp 1 * P.p n)) / 2 ≤
        Real.log (Real.exp 1 * P.p n) := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Real.log (Real.exp 1 * P.p n))
      linarith
    have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hn'
    have hΛ_le : s.Λ (P.πn n) ≤ 3 * Real.log (Real.exp 1 * P.p n) + |c| := by
      have h1 : s.Λ (P.πn n) = max 0 (Real.log (P.p n) +
          Real.log (Real.log (Real.exp 1 * P.p n)) / 2 - Real.log n / 2 + ζ n + c) := by
        unfold Scales.Λ
        rw [hπn, Scales.scheduleGamma]
        change max (-c) _ + c = _
        rw [← max_add_add_right, neg_add_cancel]
      rw [h1]
      refine max_le (by positivity) ?_
      have hc : c ≤ |c| := le_abs_self c
      linarith
    -- relate `|S₀|(3 log(ep) + |c| + log|S₀|)` to the A2 numerator
    set m : ℝ := (P.s0 n : ℝ) + P.sbar n
    have hm1 : 1 ≤ m := by
      have : (0 : ℝ) ≤ P.sbar n := Nat.cast_nonneg _
      linarith
    have hmn : m ≤ n := by
      change (P.s0 n : ℝ) + P.sbar n ≤ n
      exact_mod_cast hsn
    have hs0m : (P.s0 n : ℝ) ≤ m := by
      have : (0 : ℝ) ≤ P.sbar n := Nat.cast_nonneg _
      linarith
    have hA_nonneg : 0 ≤ Real.log (Real.exp 1 * P.p n / m) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ (by linarith), one_mul]
      have hmp : m ≤ 2 * P.p n := by
        have : P.s0 n + P.sbar n ≤ 2 * P.p n := by omega
        change (P.s0 n : ℝ) + P.sbar n ≤ 2 * P.p n
        exact_mod_cast this
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith
    have hlog_en : 1 ≤ Real.log (Real.exp 1 * n) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      linarith
    have hsplit_p : Real.log (Real.exp 1 * P.p n) ≤
        Real.log (Real.exp 1 * P.p n / m) + Real.log (Real.exp 1 * n) := by
      have heq : Real.log (Real.exp 1 * P.p n) =
          Real.log (Real.exp 1 * P.p n / m) + Real.log m := by
        rw [Real.log_div (by positivity) (by positivity)]; ring
      have hm_le : Real.log m ≤ Real.log (Real.exp 1 * n) :=
        Real.log_le_log (by linarith) (by nlinarith)
      linarith
    have hlog_s0 : Real.log (P.s0 n) ≤ Real.log (Real.exp 1 * n) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hsum_le : s.Λ (P.πn n) + Real.log (P.s0 n) ≤
        (4 + |c|) * (Real.log (Real.exp 1 * P.p n / m) + Real.log (Real.exp 1 * n)) := by
      have h1 : |c| ≤ |c| * (Real.log (Real.exp 1 * P.p n / m) + Real.log (Real.exp 1 * n)) := by
        have hsum1 : 1 ≤ Real.log (Real.exp 1 * P.p n / m) + Real.log (Real.exp 1 * n) := by
          linarith
        nlinarith [abs_nonneg c]
      nlinarith
    have hnum_le : (P.s0 n : ℝ) * (s.Λ (P.πn n) + Real.log (P.s0 n)) ≤
        (4 + |c|) * (m * (Real.log (Real.exp 1 * P.p n / m) + Real.log (Real.exp 1 * n))) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ P.s0 n)
      have h2 : (P.s0 n : ℝ) * ((4 + |c|) *
          (Real.log (Real.exp 1 * P.p n / m) + Real.log (Real.exp 1 * n))) ≤
          m * ((4 + |c|) *
            (Real.log (Real.exp 1 * P.p n / m) + Real.log (Real.exp 1 * n))) :=
        mul_le_mul_of_nonneg_right hs0m (by positivity)
      linarith
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnum_le (by positivity)

/-- The readings stated after Corollary `cor:schedule` (proved in Appendix D, main.tex 4937-4951):
(i) when the second branch is active and `|S₀| ≤ p/2` eventually, B3 is equivalent to the
condition of Corollary `cor:schedule`;
(ii) in both branches, under A1 and `ζ → ∞`, `W - log(p - |S₀|) - ½ log log(p - |S₀|) → ∞` (and
hence `W - log(p - |S₀|) → ∞`), so both parts of Corollary `cor:regimes` apply;
(iii) when `ζ = o(log p)` and the second branch is active eventually, `W / log p → 1`, and for all
large `n`, `thr(W, log |S₀|, 1) = (√W + √(log |S₀|))²` and
`thr(W, log |S₀|, 1) / (√(log p) + √(log |S₀|))² → 1`.

Status: proved. -/
theorem schedule_readings {κ B ε₀ r CF : ℝ} {εadd ζ : ℕ → ℝ} (hA1 : P.A1)
    (hπ : ∀ᶠ n in atTop, Real.log ((1 - P.πn n) / P.πn n) = s.scheduleGamma n (P.p n) (ζ n))
    (hζ_top : Tendsto ζ atTop atTop) :
    -- (i) equivalence with B3 in the second branch when `|S₀| ≤ p/2`
    ((∀ᶠ n in atTop,
        -Real.log (Real.sqrt (2 * Real.pi) * s.σ * s.τβ) ≤
          Real.log (P.p n) + Real.log (Real.log (Real.exp 1 * P.p n)) / 2 -
            Real.log n / 2 + ζ n ∧
        2 * P.s0 n ≤ P.p n) →
      (P.B3 s κ B ε₀ r CF εadd (s.addC0 B κ ε₀ r) ↔
        Tendsto (fun n ↦ ζ n + Real.log (Real.log (Real.exp 1 * P.p n)) / 2 -
          (P.gainExp s κ B ε₀ r CF εadd n - 1) * Real.log (((P.p n : ℝ) - P.s0 n) * Real.log n) -
          s.addC0 B κ ε₀ r / εadd n * ((P.s0 n : ℝ) + Real.log n) *
            (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n)) atTop atTop)) ∧
    -- (ii) `W` clears both thresholds of Corollary `cor:regimes`
    Tendsto (fun n ↦ P.W s n - Real.log ((P.p n : ℝ) - P.s0 n) -
        Real.log (Real.log ((P.p n : ℝ) - P.s0 n)) / 2) atTop atTop ∧
    Tendsto (fun n ↦ P.W s n - Real.log ((P.p n : ℝ) - P.s0 n)) atTop atTop ∧
    -- (iii) when `ζ = o(log p)` and the second branch is active
    ((ζ =o[atTop] fun n ↦ Real.log (P.p n)) →
      (∀ᶠ n in atTop,
        -Real.log (Real.sqrt (2 * Real.pi) * s.σ * s.τβ) ≤
          Real.log (P.p n) + Real.log (Real.log (Real.exp 1 * P.p n)) / 2 -
            Real.log n / 2 + ζ n) →
      Tendsto (fun n ↦ P.W s n / Real.log (P.p n)) atTop (𝓝 1) ∧
      (∀ᶠ n in atTop,
        thr (P.W s n) (Real.log (P.s0 n)) 1 = (√(P.W s n) + √(Real.log (P.s0 n))) ^ 2) ∧
      Tendsto (fun n ↦ thr (P.W s n) (Real.log (P.s0 n)) 1 /
        (√(Real.log (P.p n)) + √(Real.log (P.s0 n))) ^ 2) atTop (𝓝 1)) := by
  set c := Real.log (Real.sqrt (2 * Real.pi) * s.σ * s.τβ)
  have hps_top : Tendsto (fun n ↦ (P.p n : ℝ) - P.s0 n) atTop atTop := hA1.2
  have hp_top : Tendsto (fun n ↦ (P.p n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) (P.s0 n)]) hps_top
  have hlogp_top : Tendsto (fun n ↦ Real.log (P.p n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hp_top
  have hpart2 : Tendsto (fun n ↦ P.W s n - Real.log ((P.p n : ℝ) - P.s0 n) -
      Real.log (Real.log ((P.p n : ℝ) - P.s0 n)) / 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hζ_top.atTop_add (tendsto_const_nhds (x := c)))
    filter_upwards [hπ, hps_top.eventually_ge_atTop (Real.exp 1)] with n hπn hps
    have hW := (s.schedule_W_facts hπn).2.2.1
    have hps0 : 0 < (P.p n : ℝ) - P.s0 n := lt_of_lt_of_le (Real.exp_pos 1) hps
    have hp_ge : (P.p n : ℝ) - P.s0 n ≤ P.p n := by
      linarith [Nat.cast_nonneg (α := ℝ) (P.s0 n)]
    have h1 : Real.log ((P.p n : ℝ) - P.s0 n) ≤ Real.log (P.p n) :=
      Real.log_le_log hps0 hp_ge
    have h2 : 1 ≤ Real.log ((P.p n : ℝ) - P.s0 n) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hps
    have h3 : Real.log ((P.p n : ℝ) - P.s0 n) ≤ Real.log (Real.exp 1 * P.p n) := by
      refine Real.log_le_log hps0 ?_
      have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    have h4 : Real.log (Real.log ((P.p n : ℝ) - P.s0 n)) ≤
        Real.log (Real.log (Real.exp 1 * P.p n)) :=
      Real.log_le_log (by linarith) h3
    change ζ n + c ≤ P.W s n - Real.log ((P.p n : ℝ) - P.s0 n) -
      Real.log (Real.log ((P.p n : ℝ) - P.s0 n)) / 2
    unfold Problem.W
    linarith
  refine ⟨?_, hpart2, ?_, ?_⟩
  · -- (i)
    intro hbr
    set g : ℕ → ℝ := fun n ↦ ζ n + Real.log (Real.log (Real.exp 1 * P.p n)) / 2 -
      (P.gainExp s κ B ε₀ r CF εadd n - 1) * Real.log (((P.p n : ℝ) - P.s0 n) * Real.log n) -
      s.addC0 B κ ε₀ r / εadd n * ((P.s0 n : ℝ) + Real.log n) *
        (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n)
    have hdiff : ∀ᶠ n in atTop,
        g n + c ≤ P.Omega s κ B ε₀ r CF εadd (s.addC0 B κ ε₀ r) n ∧
        P.Omega s κ B ε₀ r CF εadd (s.addC0 B κ ε₀ r) n ≤ g n + c + Real.log 2 := by
      filter_upwards [hπ, hbr, hA1.1] with n hπn ⟨hb, hhalf⟩ hA
      have hWeq := (s.schedule_W_facts hπn).2.2.2 hb
      have hps0 : (0 : ℝ) < (P.p n : ℝ) - P.s0 n := by
        have : P.s0 n < P.p n := by omega
        have : (P.s0 n : ℝ) < P.p n := by exact_mod_cast this
        linarith
      have hp0 : (0 : ℝ) < P.p n := by
        have : 0 < P.p n := by omega
        exact_mod_cast this
      have hle1 : (P.p n : ℝ) - P.s0 n ≤ P.p n := by
        linarith [Nat.cast_nonneg (α := ℝ) (P.s0 n)]
      have hle2 : (P.p n : ℝ) ≤ 2 * ((P.p n : ℝ) - P.s0 n) := by
        have : (2 : ℝ) * P.s0 n ≤ P.p n := by exact_mod_cast hhalf
        linarith
      have hlog_ge : 0 ≤ Real.log (P.p n) - Real.log ((P.p n : ℝ) - P.s0 n) := by
        linarith [Real.log_le_log hps0 hle1]
      have hlog_le : Real.log (P.p n) - Real.log ((P.p n : ℝ) - P.s0 n) ≤ Real.log 2 := by
        rw [← Real.log_div hp0.ne' hps0.ne']
        exact Real.log_le_log (div_pos hp0 hps0) ((div_le_iff₀ hps0).2 hle2)
      have hΩ : P.Omega s κ B ε₀ r CF εadd (s.addC0 B κ ε₀ r) n =
          g n + c + (Real.log (P.p n) - Real.log ((P.p n : ℝ) - P.s0 n)) := by
        unfold Omega Problem.W g
        rw [hWeq]
        ring
      rw [hΩ]
      exact ⟨by linarith, by linarith⟩
    constructor
    · intro hB3
      have h1 : Tendsto (fun n ↦ P.Omega s κ B ε₀ r CF εadd (s.addC0 B κ ε₀ r) n -
          (c + Real.log 2)) atTop atTop :=
        hB3.atTop_add tendsto_const_nhds
      exact tendsto_atTop_mono' atTop (hdiff.mono fun n hn ↦ by linarith [hn.2]) h1
    · intro hg
      have h1 : Tendsto (fun n ↦ g n + c) atTop atTop := hg.atTop_add tendsto_const_nhds
      exact tendsto_atTop_mono' atTop (hdiff.mono fun n hn ↦ hn.1) h1
  · -- (ii) second claim
    refine tendsto_atTop_mono' atTop ?_ hpart2
    filter_upwards [hps_top.eventually_ge_atTop (Real.exp 1)] with n hps
    have h2 : 1 ≤ Real.log ((P.p n : ℝ) - P.s0 n) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hps
    have h3 : 0 ≤ Real.log (Real.log ((P.p n : ℝ) - P.s0 n)) := Real.log_nonneg h2
    linarith
  · -- (iii)
    intro hζo hbr
    have hloglog : Tendsto (fun n ↦ Real.log (Real.log (Real.exp 1 * P.p n)) /
        Real.log (P.p n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 : Tendsto (fun n ↦ Real.log (Real.exp 1 * P.p n)) atTop atTop :=
        Real.tendsto_log_atTop.comp (hp_top.const_mul_atTop (Real.exp_pos 1))
      have h3 : Tendsto (fun n ↦ Real.log (Real.log (Real.exp 1 * P.p n)) /
          Real.log (Real.exp 1 * P.p n)) atTop (𝓝 0) := h1.comp h2
      have h4 : Tendsto (fun n ↦ Real.log (Real.exp 1 * P.p n) / Real.log (P.p n)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n ↦ 1 / Real.log (P.p n) + 1) atTop (𝓝 (0 + 1)) :=
          (tendsto_const_nhds.div_atTop hlogp_top).add tendsto_const_nhds
        rw [zero_add] at hinv
        refine hinv.congr' ?_
        filter_upwards [hp_top.eventually_ge_atTop (Real.exp 1)] with n hp
        have hp0 : (0 : ℝ) < P.p n := lt_of_lt_of_le (Real.exp_pos 1) hp
        have hlp0 : 0 < Real.log (P.p n) := by
          have : 1 ≤ Real.log (P.p n) := by
            rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hp
          linarith
        rw [Real.log_mul (Real.exp_pos 1).ne' hp0.ne', Real.log_exp, add_div, div_self hlp0.ne']
      simpa using (h3.mul h4).congr' (by
        filter_upwards [hp_top.eventually_ge_atTop (Real.exp 1)] with n hp
        have hp0 : (0 : ℝ) < P.p n := lt_of_lt_of_le (Real.exp_pos 1) hp
        have hlep : 0 < Real.log (Real.exp 1 * P.p n) := by
          rw [Real.log_mul (Real.exp_pos 1).ne' hp0.ne', Real.log_exp]
          linarith [Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ P.p n)]
        field_simp [hlep.ne'])
    have hζdiv : Tendsto (fun n ↦ ζ n / Real.log (P.p n)) atTop (𝓝 0) :=
      hζo.tendsto_div_nhds_zero
    have hcdiv : Tendsto (fun n ↦ c / Real.log (P.p n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogp_top
    have hWratio : Tendsto (fun n ↦ P.W s n / Real.log (P.p n)) atTop (𝓝 1) := by
      have hsum : Tendsto (fun n ↦ 1 + Real.log (Real.log (Real.exp 1 * P.p n)) /
          Real.log (P.p n) / 2 + ζ n / Real.log (P.p n) + c / Real.log (P.p n)) atTop (𝓝 1) := by
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add (hloglog.div_const 2)).add hζdiv).add
          hcdiv
      refine hsum.congr' ?_
      filter_upwards [hπ, hbr, hp_top.eventually_ge_atTop (Real.exp 1)] with n hπn hb hp
      have hWeq := (s.schedule_W_facts hπn).2.2.2 hb
      have hlp0 : 0 < Real.log (P.p n) := by
        have : 1 ≤ Real.log (P.p n) := by
          rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hp
        linarith
      unfold Problem.W
      rw [hWeq]
      field_simp [hlp0.ne']
      simp only [c]
    have hWge : ∀ᶠ n in atTop, Real.log (P.p n) ≤ P.W s n ∧ Real.log (P.s0 n) ≤ P.W s n := by
      filter_upwards [hπ, hA1.1, hp_top.eventually_ge_atTop 1,
        hζ_top.eventually_ge_atTop (-c)] with n hπn hA hp1 hζc
      have hWle := (s.schedule_W_facts hπn).2.2.1
      have hlep1 : 1 ≤ Real.log (Real.exp 1 * P.p n) := by
        rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
        linarith [Real.log_nonneg hp1]
      have hll0 : 0 ≤ Real.log (Real.log (Real.exp 1 * P.p n)) := Real.log_nonneg hlep1
      have h1 : Real.log (P.p n) ≤ P.W s n := by unfold Problem.W; linarith
      have hs1 : (1 : ℝ) ≤ P.s0 n := by exact_mod_cast hA.1
      have hsp : (P.s0 n : ℝ) ≤ P.p n := by
        have : P.s0 n ≤ P.p n := by omega
        exact_mod_cast this
      exact ⟨h1, (Real.log_le_log (by positivity) hsp).trans h1⟩
    have hthr : ∀ᶠ n in atTop,
        thr (P.W s n) (Real.log (P.s0 n)) 1 = (√(P.W s n) + √(Real.log (P.s0 n))) ^ 2 := by
      filter_upwards [hWge] with n h
      unfold thr
      rw [ite_eq_left (by linarith [h.2]), one_mul]
    refine ⟨hWratio, hthr, ?_⟩
    have hsqW : Tendsto (fun n ↦ √(P.W s n / Real.log (P.p n))) atTop (𝓝 1) := by
      simpa [Real.sqrt_one] using hWratio.sqrt
    have hlower : Tendsto (fun n ↦ (min 1 √(P.W s n / Real.log (P.p n))) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).min hsqW).pow 2
    have hupper : Tendsto (fun n ↦ (max 1 √(P.W s n / Real.log (P.p n))) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).max hsqW).pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
    · filter_upwards [hthr, hA1.1, hp_top.eventually_ge_atTop (Real.exp 1), hWge]
        with n ht hA hp hWg
      rw [ht]
      have hlp : 0 < Real.log (P.p n) := by
        have : 1 ≤ Real.log (P.p n) := by
          rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hp
        linarith
      have hW0 : 0 ≤ P.W s n := by linarith [hWg.1]
      have hs0 : 0 ≤ Real.log (P.s0 n) := Real.log_nonneg (by exact_mod_cast hA.1)
      set a := √(Real.log (P.p n))
      set b := √(Real.log (P.s0 n))
      set r := √(P.W s n / Real.log (P.p n))
      have ha : 0 < a := Real.sqrt_pos.mpr hlp
      have hb : 0 ≤ b := Real.sqrt_nonneg _
      have hr : 0 ≤ r := Real.sqrt_nonneg _
      have hWsq : √(P.W s n) = r * a := by
        rw [show r * a = √(P.W s n / Real.log (P.p n) * Real.log (P.p n)) from
          (Real.sqrt_mul (div_nonneg hW0 hlp.le) _).symm, div_mul_cancel₀ _ hlp.ne']
      rw [hWsq, le_div_iff₀ (by positivity), ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h1 : min 1 r * a ≤ r * a := mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le
      have h2 : min 1 r * b ≤ 1 * b := mul_le_mul_of_nonneg_right (min_le_left _ _) hb
      linarith
    · filter_upwards [hthr, hA1.1, hp_top.eventually_ge_atTop (Real.exp 1), hWge]
        with n ht hA hp hWg
      rw [ht]
      have hlp : 0 < Real.log (P.p n) := by
        have : 1 ≤ Real.log (P.p n) := by
          rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hp
        linarith
      have hW0 : 0 ≤ P.W s n := by linarith [hWg.1]
      have hs0 : 0 ≤ Real.log (P.s0 n) := Real.log_nonneg (by exact_mod_cast hA.1)
      set a := √(Real.log (P.p n))
      set b := √(Real.log (P.s0 n))
      set r := √(P.W s n / Real.log (P.p n))
      have ha : 0 < a := Real.sqrt_pos.mpr hlp
      have hb : 0 ≤ b := Real.sqrt_nonneg _
      have hr : 0 ≤ r := Real.sqrt_nonneg _
      have hWsq : √(P.W s n) = r * a := by
        rw [show r * a = √(P.W s n / Real.log (P.p n) * Real.log (P.p n)) from
          (Real.sqrt_mul (div_nonneg hW0 hlp.le) _).symm, div_mul_cancel₀ _ hlp.ne']
      rw [hWsq, div_le_iff₀ (by positivity), ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h1 : r * a ≤ max 1 r * a := mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le
      have h2 : 1 * b ≤ max 1 r * b := mul_le_mul_of_nonneg_right (le_max_left _ _) hb
      linarith

end Problem

end BayesEIVR
