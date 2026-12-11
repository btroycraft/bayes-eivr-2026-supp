import BayesEIVR.Conditions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Appendix I: Setting and rate conditions for the Gaussian design

Paper: Section 4, Conditions `G1`--`G3`; Appendix I, Subsection `appI:sec:setting` (Setting) and
Lemma `appI:lem:rates` (Rate conditions).

In the Gaussian design, the number of covariates `p`, the deterministic coefficient vector `β₀`,
the model-size cap `s̄` and the prior inclusion probability `π_n` are fixed sequences
(`GaussProblem`), while the latent design `X₀` is random. For any realization sequence `X`,
`G.toProblem X` builds a deterministic `Problem` whose true support `S₀`, size `|S₀|`,
concentration rate `ρ` and penalty `W = Λ + ½ log n` do not depend on `X`.

## Main results

* `GaussProblem.Setting`, `GaussProblem.C1`, `GaussProblem.G1`, `GaussProblem.G2`,
  `GaussProblem.G3`: the standing setting `1 ≤ |S₀| ≤ s̄ < p`, `|S₀| ≤ p/2`, the signal
  bound `‖β₀‖ ≤ B`, and the rate conditions `G1`--`G3`.
* `gaussian_rates_a`, `gaussian_rates_b`, `gaussian_rates`: Lemma `appI:lem:rates` (parts (a), (b)
  and combined statement).

## Departures

* `|S₀| ≤ p/2` is written in `ℕ` as `2 * |S₀| ≤ p`, which is equivalent in `ℝ`.
* Lemma `appI:lem:rates` does not use `C1` (`‖β₀‖ ≤ B`), so `C1` is omitted from its
  hypotheses.
-/

open Filter Topology Asymptotics

namespace BayesEIVR.AppI

/-- Deterministic parameters of a Gaussian-design sequence (Appendix I, Subsection
`appI:sec:setting`): covariate count `p`, true coefficient `β₀`, cap `s̄` and prior inclusion
probability `π_n`. -/
structure GaussProblem where
  /-- Number of covariates `p`. -/
  p : ℕ → ℕ
  /-- Deterministic true coefficient vector `β₀ ∈ ℝ^p`. -/
  β0 : ∀ n, Fin (p n) → ℝ
  /-- Model-size cap `s̄` of A0. -/
  sbar : ℕ → ℕ
  /-- Prior inclusion probability `π_n`. -/
  πn : ℕ → ℝ

namespace GaussProblem

variable (G : GaussProblem)

/-- The true support `S₀ = {j : β₀ⱼ ≠ 0}`. -/
noncomputable def S0 (n : ℕ) : Finset (Fin (G.p n)) :=
  Finset.univ.filter (G.β0 n · ≠ 0)

/-- The true support size `|S₀|`. -/
noncomputable def s0 (n : ℕ) : ℕ := (G.S0 n).card

/-- The truth `Truth n (p n)` for a realized design matrix `X`. -/
def truth (n : ℕ) (X : Matrix (Fin n) (Fin (G.p n)) ℝ) : Truth n (G.p n) :=
  ⟨X, G.β0 n⟩

/-- The deterministic `Problem` obtained from a realized sequence of design matrices `X`. -/
def toProblem (X : ∀ n, Matrix (Fin n) (Fin (G.p n)) ℝ) : Problem where
  p := G.p
  θ n := G.truth n (X n)
  sbar := G.sbar
  πn := G.πn

@[simp] lemma truth_supp (n : ℕ) (X : Matrix (Fin n) (Fin (G.p n)) ℝ) :
    (G.truth n X).supp = G.S0 n := rfl

@[simp] lemma toProblem_s0 (X : ∀ n, Matrix (Fin n) (Fin (G.p n)) ℝ) (n : ℕ) :
    (G.toProblem X).s0 n = G.s0 n := rfl

/-- The deterministic concentration rate `ρ = {|S₀| + log n + s̄ log(e(p - |S₀|))}/n`. -/
noncomputable def ρ (n : ℕ) : ℝ :=
  ((G.s0 n : ℝ) + Real.log n + G.sbar n * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n))) / n

@[simp] lemma toProblem_ρ (X : ∀ n, Matrix (Fin n) (Fin (G.p n)) ℝ) (n : ℕ) :
    (G.toProblem X).ρ n = G.ρ n := rfl

/-- The total per-variable penalty `W = Λ + ½ log n`. -/
noncomputable def W (s : Scales) (n : ℕ) : ℝ :=
  s.Λ (G.πn n) + Real.log n / 2

@[simp] lemma toProblem_W (s : Scales) (X : ∀ n, Matrix (Fin n) (Fin (G.p n)) ℝ) (n : ℕ) :
    (G.toProblem X).W s n = G.W s n := rfl

/-- Standing size assumptions of Appendix I (`appI:sec:setting`): for all large `n`,
`1 ≤ |S₀| ≤ s̄ < p` and `|S₀| ≤ p/2` (written `2 * |S₀| ≤ p`). -/
def Setting : Prop :=
  ∀ᶠ n in atTop,
    1 ≤ G.s0 n ∧ G.s0 n ≤ G.sbar n ∧ G.sbar n < G.p n ∧ 2 * G.s0 n ≤ G.p n

/-- Condition `C1`: `‖β₀‖ ≤ B` for all large `n`. -/
def C1 (B : ℝ) : Prop :=
  ∀ᶠ n in atTop, √(sqNorm (G.β0 n)) ≤ B

lemma C1_iff_toProblem (B : ℝ) (X : ∀ n, Matrix (Fin n) (Fin (G.p n)) ℝ) :
    G.C1 B ↔ (G.toProblem X).C1 B := Iff.rfl

lemma B_nonneg_of_C1 {B : ℝ} (hC1 : G.C1 B) : 0 ≤ B := by
  obtain ⟨n, hn⟩ := hC1.exists
  exact (Real.sqrt_nonneg _).trans hn

/-- Condition `G1` (Section 4): `log log(e^e n) ≤ C_R log(e p)` eventually and `p → ∞`. -/
def G1 (CR : ℝ) : Prop :=
  (∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (Real.exp (Real.exp 1) * n)) ≤
        CR * Real.log (Real.exp 1 * G.p n)) ∧
    Tendsto (fun n ↦ (G.p n : ℝ)) atTop atTop

/-- Condition `G2` (Section 4):
`{|S₀| + log n + s̄ log(e p)}{|S₀| + log n + log(e p)} log(e p) ≤ C_R n` eventually. -/
def G2 (CR : ℝ) : Prop :=
  ∀ᶠ n in atTop,
    ((G.s0 n : ℝ) + Real.log n + G.sbar n * Real.log (Real.exp 1 * G.p n)) *
      ((G.s0 n : ℝ) + Real.log n + Real.log (Real.exp 1 * G.p n)) *
      Real.log (Real.exp 1 * G.p n) ≤ CR * n

/-- Condition `G3` (Section 4):
`(|S₀| + s̄) log²(e p) log(e n) = o(n)` and `s̄⁴ log(e p) = o(n³)`. -/
def G3 : Prop :=
  (fun n ↦ ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) ^ 2 *
      Real.log (Real.exp 1 * n)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
    (fun n ↦ (G.sbar n : ℝ) ^ 4 * Real.log (Real.exp 1 * G.p n))
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3)

end GaussProblem

section RateHelpers

/-- For `1 ≤ n`, `1 ≤ log log(e^e n)`. -/
lemma one_le_log_log_exp_exp_mul {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ Real.log (Real.log (Real.exp (Real.exp 1) * n)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) * n) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    linarith [Real.log_nonneg hn1]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.log (Real.exp (Real.exp 1) * n)) :=
        Real.log_le_log (Real.exp_pos 1) h1

/-- For `1 ≤ n`, `log log(e^e n) ≤ n`. -/
lemma log_log_exp_exp_mul_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Real.log (Real.exp (Real.exp 1) * n)) ≤ n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlogn : Real.log n ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hinner : Real.log (Real.exp (Real.exp 1) * n) = Real.exp 1 + Real.log n := by
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  rw [hinner]
  have hpos : 0 < Real.exp 1 + Real.log n := by linarith [Real.log_nonneg hn1]
  have hsub := Real.log_le_sub_one_of_pos (div_pos hpos hepos)
  rw [Real.log_div hpos.ne' hepos.ne', Real.log_exp] at hsub
  have hdiv : (Real.exp 1 + Real.log n) / Real.exp 1 = 1 + Real.log n / Real.exp 1 := by
    field_simp
  rw [hdiv] at hsub
  have hfrac : Real.log n / Real.exp 1 ≤ (n : ℝ) - 1 := by
    calc Real.log n / Real.exp 1 ≤ ((n : ℝ) - 1) / Real.exp 1 :=
          div_le_div_of_nonneg_right hlogn hepos.le
      _ ≤ (n : ℝ) - 1 := div_le_self (by linarith) he
  linarith

/-- If `s0 < p` and `2 * s0 ≤ p`, then
`1 ≤ log(e(p - s0)) ≤ log(e p) ≤ 2 log(e(p - s0))`. -/
lemma log_ep_bounds {p s0 : ℕ} (hsp : s0 < p) (h2 : 2 * s0 ≤ p) :
    1 ≤ Real.log (Real.exp 1 * ((p : ℝ) - s0)) ∧
      Real.log (Real.exp 1 * ((p : ℝ) - s0)) ≤ Real.log (Real.exp 1 * p) ∧
      Real.log (Real.exp 1 * p) ≤ 2 * Real.log (Real.exp 1 * ((p : ℝ) - s0)) := by
  have he := Real.exp_pos 1
  have hps1 : (1 : ℝ) ≤ (p : ℝ) - s0 := by
    have : (s0 : ℝ) + 1 ≤ p := by exact_mod_cast hsp
    linarith
  have hps0 : (0 : ℝ) < (p : ℝ) - s0 := by linarith
  have hp0 : (0 : ℝ) < p := by
    have : 0 < p := by omega
    exact_mod_cast this
  have hL1 : 1 ≤ Real.log (Real.exp 1 * ((p : ℝ) - s0)) := by
    rw [Real.log_mul he.ne' hps0.ne', Real.log_exp]
    linarith [Real.log_nonneg hps1]
  have hle : Real.log (Real.exp 1 * ((p : ℝ) - s0)) ≤ Real.log (Real.exp 1 * p) :=
    Real.log_le_log (by positivity) (by
      have : (0 : ℝ) ≤ s0 := Nat.cast_nonneg _
      nlinarith)
  have hp2 : (p : ℝ) ≤ 2 * ((p : ℝ) - s0) := by
    have : (2 : ℝ) * s0 ≤ p := by exact_mod_cast h2
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_two_lt_d9]
  have h2le : Real.log (Real.exp 1 * p) ≤ 2 * Real.log (Real.exp 1 * ((p : ℝ) - s0)) := by
    calc Real.log (Real.exp 1 * p)
        ≤ Real.log (2 * (Real.exp 1 * ((p : ℝ) - s0))) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 2 + Real.log (Real.exp 1 * ((p : ℝ) - s0)) :=
          Real.log_mul (by norm_num) (by positivity)
      _ ≤ 2 * Real.log (Real.exp 1 * ((p : ℝ) - s0)) := by linarith
  exact ⟨hL1, hle, h2le⟩

/-- `log n / n → 0`. -/
lemma tendsto_log_div_nat : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h
  exact h.comp tendsto_natCast_atTop_atTop

/-- `G1` implies `0 < C_R`. -/
lemma CR_pos_of_G1 {G : GaussProblem} {CR : ℝ} (hG1 : G.G1 CR) : 0 < CR := by
  have hev : ∀ᶠ n in atTop, 1 ≤ n ∧ (1 : ℝ) ≤ G.p n ∧
      Real.log (Real.log (Real.exp (Real.exp 1) * n)) ≤
        CR * Real.log (Real.exp 1 * G.p n) := by
    filter_upwards [eventually_ge_atTop 1, hG1.2.eventually_ge_atTop 1, hG1.1] with n hn hp h1
    exact ⟨hn, hp, h1⟩
  obtain ⟨n, hn, hp, h1⟩ := hev.exists
  have hL : 1 ≤ Real.log (Real.log (Real.exp (Real.exp 1) * n)) :=
    one_le_log_log_exp_exp_mul hn
  have hLp : 1 ≤ Real.log (Real.exp 1 * G.p n) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
    linarith [Real.log_nonneg hp]
  nlinarith

end RateHelpers

/-! ### Lemma `appI:lem:rates` (Rate conditions) -/

/-- Lemma `appI:lem:rates`(a) (Rate conditions). Under the standing setting and `G1`--`G3`:
1. `A1` and `A2` hold for every design sequence `X`;
2. `(|S₀| + s̄) log(e p) / n → 0` and `(|S₀| + log n) / n → 0`;
3. `(|S₀| + s̄) log²{e(p - |S₀|)} log(e n) / n → 0`, which equals the first half of `B4` at
   the slack `ε_add = 1 / log{e(p - |S₀|)}`.

Status: proved. -/
theorem gaussian_rates_a {G : GaussProblem} {CR : ℝ} (hSet : G.Setting)
    (hG1 : G.G1 CR) (hG3 : G.G3) :
    (∀ X, (G.toProblem X).A1 ∧ (G.toProblem X).A2) ∧
      Tendsto (fun n ↦ ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((G.s0 n : ℝ) + Real.log n) / n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((G.s0 n : ℝ) + G.sbar n) *
          Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ^ 2 *
          Real.log (Real.exp 1 * n) / n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * n) /
          (n * (Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)))⁻¹ ^ 2)) atTop (𝓝 0) := by
  -- From G3.1, `((s0 + sbar) log²(ep) log(en)) / n → 0`.
  have hG3_lim : Tendsto (fun n : ℕ ↦ ((G.s0 n : ℝ) + G.sbar n) *
      Real.log (Real.exp 1 * G.p n) ^ 2 * Real.log (Real.exp 1 * n) / n) atTop (𝓝 0) := by
    have h := hG3.1.tendsto_div_nhds_zero
    exact h
  -- Basic eventual inequalities: `1 ≤ log(e(p - s0)) ≤ log(ep)`, `1 ≤ log(en)`.
  have hbasic : ∀ᶠ n in atTop,
      1 ≤ n ∧ 1 ≤ G.s0 n ∧ G.s0 n ≤ G.sbar n ∧ G.sbar n < G.p n ∧
      2 * G.s0 n ≤ G.p n ∧
      1 ≤ Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ∧
      Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ≤ Real.log (Real.exp 1 * G.p n) ∧
      1 ≤ Real.log (Real.exp 1 * n) := by
    filter_upwards [eventually_ge_atTop 1, hSet] with n hn ⟨h1, h2, h3, h4⟩
    have ⟨hL1, hLp, _⟩ := log_ep_bounds (lt_of_le_of_lt h2 h3) h4
    have hLn : 1 ≤ Real.log (Real.exp 1 * n) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      linarith [Real.log_nonneg hn1]
    exact ⟨hn, h1, h2, h3, h4, hL1, hLp, hLn⟩
  -- `(|S₀| + s̄) log(ep) / n → 0`
  have hlim_ep : Tendsto (fun n ↦ ((G.s0 n : ℝ) + G.sbar n) *
      Real.log (Real.exp 1 * G.p n) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG3_lim ?_ ?_
    · filter_upwards [hbasic] with n ⟨_, _, _, _, _, hL1, hLp, _⟩
      have : 0 ≤ Real.log (Real.exp 1 * G.p n) := by linarith
      positivity
    · filter_upwards [hbasic] with n ⟨hn, _, _, _, _, hL1, hLp, hLn⟩
      have hLp1 : 1 ≤ Real.log (Real.exp 1 * G.p n) := hL1.trans hLp
      have hnum : ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) ≤
          ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) ^ 2 *
            Real.log (Real.exp 1 * n) := by
        have hsq : Real.log (Real.exp 1 * G.p n) ≤ Real.log (Real.exp 1 * G.p n) ^ 2 := by
          nlinarith
        have h1 : ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) ≤
            ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        have h2 : 0 ≤ ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) ^ 2 := by
          positivity
        nlinarith
      exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg n)
  -- `(|S₀| + s̄) {log(ep) + log(en)} / n → 0`
  have hlim_sum : Tendsto (fun n ↦ ((G.s0 n : ℝ) + G.sbar n) *
      (Real.log (Real.exp 1 * G.p n) + Real.log (Real.exp 1 * n)) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hG3_lim.const_mul 2) ?_ ?_
    · filter_upwards [hbasic] with n ⟨_, _, _, _, _, hL1, hLp, hLn⟩
      have : 0 ≤ Real.log (Real.exp 1 * G.p n) := by linarith
      positivity
    · filter_upwards [hbasic] with n ⟨_, _, _, _, _, hL1, hLp, hLn⟩
      have hLp1 : 1 ≤ Real.log (Real.exp 1 * G.p n) := hL1.trans hLp
      have hsum : Real.log (Real.exp 1 * G.p n) + Real.log (Real.exp 1 * n) ≤
          2 * (Real.log (Real.exp 1 * G.p n) ^ 2 * Real.log (Real.exp 1 * n)) := by
        have h1 : Real.log (Real.exp 1 * G.p n) ≤
            Real.log (Real.exp 1 * G.p n) ^ 2 * Real.log (Real.exp 1 * n) := by
          nlinarith
        have h2 : Real.log (Real.exp 1 * n) ≤
            Real.log (Real.exp 1 * G.p n) ^ 2 * Real.log (Real.exp 1 * n) := by
          nlinarith [sq_nonneg (Real.log (Real.exp 1 * G.p n) - 1)]
        linarith
      have hnum : ((G.s0 n : ℝ) + G.sbar n) *
          (Real.log (Real.exp 1 * G.p n) + Real.log (Real.exp 1 * n)) ≤
          2 * (((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) ^ 2 *
            Real.log (Real.exp 1 * n)) := by
        have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ G.s0 n + G.sbar n)
        linarith
      have := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg n)
      simpa [mul_div_assoc] using this
  -- `|S₀| + s̄ ≤ n` eventually
  have hle_n : ∀ᶠ n in atTop, G.s0 n + G.sbar n ≤ n := by
    have hlt := (tendsto_order.1 hlim_ep).2 1 one_pos
    filter_upwards [hbasic, hlt] with n ⟨hn, _, _, _, _, hL1, hLp, _⟩ hlt1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hLp1 : 1 ≤ Real.log (Real.exp 1 * G.p n) := hL1.trans hLp
    rw [div_lt_iff₀ hn'] at hlt1
    have hreal : (G.s0 n : ℝ) + G.sbar n ≤ n := by
      have : (G.s0 n : ℝ) + G.sbar n ≤
          ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) := by
        nlinarith
      linarith
    exact_mod_cast hreal
  -- `p - |S₀| → ∞`
  have hp_sub : Tendsto (fun n ↦ (G.p n : ℝ) - G.s0 n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hG1.2.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [hSet] with n ⟨_, _, _, h2⟩
    have : (2 : ℝ) * G.s0 n ≤ G.p n := by exact_mod_cast h2
    linarith
  -- `(|S₀| + log n) / n → 0`
  have hlim_s0_log : Tendsto (fun n ↦ ((G.s0 n : ℝ) + Real.log n) / n) atTop (𝓝 0) := by
    have hs0 : Tendsto (fun n ↦ (G.s0 n : ℝ) / n) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_ep ?_ ?_
      · exact Eventually.of_forall fun n ↦ by positivity
      · filter_upwards [hbasic] with n ⟨_, _, _, _, _, hL1, hLp, _⟩
        have hLp1 : 1 ≤ Real.log (Real.exp 1 * G.p n) := hL1.trans hLp
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
        have : (0 : ℝ) ≤ G.sbar n := Nat.cast_nonneg _
        nlinarith
    have hadd := hs0.add tendsto_log_div_nat
    simpa [add_div] using hadd
  -- `(|S₀| + s̄) log²(e(p - |S₀|)) log(en) / n → 0`
  have hlim_B4 : Tendsto (fun n ↦ ((G.s0 n : ℝ) + G.sbar n) *
      Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ^ 2 *
      Real.log (Real.exp 1 * n) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG3_lim ?_ ?_
    · filter_upwards [hbasic] with n ⟨_, _, _, _, _, _, _, hLn⟩
      positivity
    · filter_upwards [hbasic] with n ⟨_, _, _, _, _, hL1, hLp, hLn⟩
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have hsq : Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ^ 2 ≤
          Real.log (Real.exp 1 * G.p n) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hLp 2
      have h1 : ((G.s0 n : ℝ) + G.sbar n) *
            Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ^ 2 ≤
          ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
  -- Same in the `B4` form at `ε_add = (log(e(p - |S₀|)))⁻¹`
  have hlim_B4' : Tendsto (fun n ↦ ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * n) /
      (n * (Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)))⁻¹ ^ 2)) atTop (𝓝 0) := by
    refine hlim_B4.congr' ?_
    filter_upwards [hbasic] with n ⟨_, _, _, _, _, hL1, _, _⟩
    have hL0 : Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ≠ 0 := by linarith
    field_simp
  -- A2
  have hA2 : Tendsto (fun n ↦ ((G.s0 n : ℝ) + G.sbar n) *
      (Real.log (Real.exp 1 * G.p n / (G.s0 n + G.sbar n)) +
        Real.log (Real.exp 1 * n)) / n)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sum ?_ ?_
    · filter_upwards [hbasic] with n ⟨_, h1, h2, h3, _, _, _, hLn⟩
      have hm1 : (1 : ℝ) ≤ G.s0 n + G.sbar n := by
        have : (1 : ℝ) ≤ G.s0 n := by exact_mod_cast h1
        have : (0 : ℝ) ≤ G.sbar n := Nat.cast_nonneg _
        linarith
      have hmp : (G.s0 n : ℝ) + G.sbar n ≤ Real.exp 1 * G.p n := by
        have h1' : (G.s0 n : ℝ) ≤ G.sbar n := by exact_mod_cast h2
        have h2' : (G.sbar n : ℝ) ≤ G.p n := by exact_mod_cast h3.le
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        nlinarith
      have hlog0 : 0 ≤ Real.log (Real.exp 1 * G.p n / (G.s0 n + G.sbar n)) :=
        Real.log_nonneg ((one_le_div (by positivity)).mpr hmp)
      positivity
    · filter_upwards [hbasic] with n ⟨_, h1, h2, h3, _, _, _, _⟩
      have hm1 : (1 : ℝ) ≤ G.s0 n + G.sbar n := by
        have : (1 : ℝ) ≤ G.s0 n := by exact_mod_cast h1
        have : (0 : ℝ) ≤ G.sbar n := Nat.cast_nonneg _
        linarith
      have hp0 : (0 : ℝ) < G.p n := by
        have : 0 < G.p n := by omega
        exact_mod_cast this
      have hlog : Real.log (Real.exp 1 * G.p n / (G.s0 n + G.sbar n)) ≤
          Real.log (Real.exp 1 * G.p n) :=
        Real.log_le_log (by positivity) (div_le_self (by positivity) hm1)
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      exact mul_le_mul_of_nonneg_left (add_le_add hlog le_rfl) (by positivity)
  refine ⟨fun X ↦ ⟨⟨?_, hp_sub⟩, hA2⟩, hlim_ep, hlim_s0_log, hlim_B4, hlim_B4'⟩
  filter_upwards [hSet, hle_n] with n ⟨h1, h2, h3, _⟩ h4
  exact ⟨h1, h2, h3, h4⟩

/-- Lemma `appI:lem:rates`(b) (Rate conditions). Under the standing setting and `G1`--`G3`:
1. For all large `n`:
   - `log log(e^e n) ≤ 2 C_R log{e(p - |S₀|)}`,
   - `ρ log²{e(p - |S₀|)} ≤ C_R`,
   - `ρ (|S₀| + log n) log{e(p - |S₀|)} ≤ C_R`,
   - `(|S₀| + log n)² log{e(p - |S₀|)} ≤ C_R n`,
   - `(|S₀| + log n) log²{e(p - |S₀|)} ≤ C_R n`,
   - `(|S₀| + s̄) log³{e(p - |S₀|)} ≤ 2 C_R n`.
2. `(|S₀| + log n)² / n → 0`, and if `Λ ≥ 0` eventually, then `B2` holds for every design
   sequence `X`.

Status: proved. -/
theorem gaussian_rates_b {G : GaussProblem} {CR : ℝ} (hSet : G.Setting)
    (hG1 : G.G1 CR) (hG2 : G.G2 CR) :
    (∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (Real.exp (Real.exp 1) * n)) ≤
        2 * CR * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ∧
      G.ρ n * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ^ 2 ≤ CR ∧
      G.ρ n * ((G.s0 n : ℝ) + Real.log n) * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ≤
        CR ∧
      ((G.s0 n : ℝ) + Real.log n) ^ 2 * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ≤
        CR * n ∧
      ((G.s0 n : ℝ) + Real.log n) * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ^ 2 ≤
        CR * n ∧
      ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ^ 3 ≤
        2 * CR * n) ∧
    Tendsto (fun n ↦ ((G.s0 n : ℝ) + Real.log n) ^ 2 / n) atTop (𝓝 0) ∧
    (∀ (s : Scales), (∀ᶠ n in atTop, 0 ≤ s.Λ (G.πn n)) →
      ∀ X, (G.toProblem X).B2 s) := by
  have hCR : 0 < CR := CR_pos_of_G1 hG1
  have hev : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (Real.exp (Real.exp 1) * n)) ≤
        2 * CR * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ∧
      G.ρ n * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ^ 2 ≤ CR ∧
      G.ρ n * ((G.s0 n : ℝ) + Real.log n) * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ≤
        CR ∧
      ((G.s0 n : ℝ) + Real.log n) ^ 2 * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ≤
        CR * n ∧
      ((G.s0 n : ℝ) + Real.log n) * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ^ 2 ≤
        CR * n ∧
      ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ^ 3 ≤
        2 * CR * n := by
    filter_upwards [eventually_ge_atTop 1, hSet, hG1.1, hG2] with n hn ⟨h1, h2, h3, h4⟩ hg1 hg2
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
    have ⟨hL1, hLp, h2L⟩ := log_ep_bounds (lt_of_le_of_lt h2 h3) h4
    set L := Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n))
    set Lp := Real.log (Real.exp 1 * G.p n)
    set S := (G.s0 n : ℝ) + Real.log n
    have hS0 : 0 ≤ S := by positivity
    have hL0 : 0 ≤ L := by linarith
    have hLp0 : 0 ≤ Lp := by linarith
    -- 1. `log log(e^e n) ≤ 2 C_R L`
    have i1 : Real.log (Real.log (Real.exp (Real.exp 1) * n)) ≤ 2 * CR * L := by
      calc Real.log (Real.log (Real.exp (Real.exp 1) * n))
          ≤ CR * Lp := hg1
        _ ≤ CR * (2 * L) := mul_le_mul_of_nonneg_left h2L hCR.le
        _ = 2 * CR * L := by ring
    -- `n ρ = S + s̄ L ≤ S + s̄ Lp`
    have hnρ : (n : ℝ) * G.ρ n = S + G.sbar n * L := by
      simp only [GaussProblem.ρ, S, L]; field_simp
    have hρ0 : 0 ≤ (n : ℝ) * G.ρ n := by rw [hnρ]; positivity
    have hnρ_le : (n : ℝ) * G.ρ n ≤ S + G.sbar n * Lp := by
      rw [hnρ]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hLp (Nat.cast_nonneg _))
    -- 2. `ρ L² ≤ C_R`
    have i2_mul : (n : ℝ) * G.ρ n * L ^ 2 ≤ CR * n := by
      calc (n : ℝ) * G.ρ n * L ^ 2
          = ((n : ℝ) * G.ρ n) * L * L := by ring
        _ ≤ (S + G.sbar n * Lp) * (S + Lp) * Lp := by
            have h1' : ((n : ℝ) * G.ρ n) * L ≤ (S + G.sbar n * Lp) * (S + Lp) :=
              mul_le_mul hnρ_le (by linarith) hL0 (by positivity)
            exact mul_le_mul h1' hLp hL0 (by positivity)
        _ ≤ CR * n := hg2
    have i2 : G.ρ n * L ^ 2 ≤ CR := by
      have : G.ρ n * L ^ 2 * n ≤ CR * n := by linarith
      exact le_of_mul_le_mul_right this hn'
    -- 3. `ρ S L ≤ C_R`
    have i3_mul : (n : ℝ) * G.ρ n * S * L ≤ CR * n := by
      calc (n : ℝ) * G.ρ n * S * L
          ≤ (S + G.sbar n * Lp) * (S + Lp) * Lp := by
            have h1' : ((n : ℝ) * G.ρ n) * S ≤ (S + G.sbar n * Lp) * (S + Lp) :=
              mul_le_mul hnρ_le (by linarith) hS0 (by positivity)
            exact mul_le_mul h1' hLp hL0 (by positivity)
        _ ≤ CR * n := hg2
    have i3 : G.ρ n * S * L ≤ CR := by
      have : G.ρ n * S * L * n ≤ CR * n := by linarith
      exact le_of_mul_le_mul_right this hn'
    -- 4. `S² L ≤ C_R n` (since `S ≤ n ρ`)
    have hS_le : S ≤ (n : ℝ) * G.ρ n := by
      rw [hnρ]
      have : 0 ≤ (G.sbar n : ℝ) * L := by positivity
      linarith
    have i4 : S ^ 2 * L ≤ CR * n := by
      calc S ^ 2 * L = S * (S * L) := by ring
        _ ≤ ((n : ℝ) * G.ρ n) * (S * L) := mul_le_mul_of_nonneg_right hS_le (by positivity)
        _ = (n : ℝ) * G.ρ n * S * L := by ring
        _ ≤ CR * n := i3_mul
    -- 5. `S L² ≤ C_R n` (since `S ≤ n ρ`)
    have i5 : S * L ^ 2 ≤ CR * n := by
      calc S * L ^ 2 ≤ ((n : ℝ) * G.ρ n) * L ^ 2 :=
            mul_le_mul_of_nonneg_right hS_le (sq_nonneg L)
        _ ≤ CR * n := i2_mul
    -- 6. `(|S₀| + s̄) L³ ≤ 2 C_R n` (since `|S₀| ≤ s̄` and `s̄ L ≤ n ρ`)
    have hsb_le : (G.sbar n : ℝ) * L ≤ (n : ℝ) * G.ρ n := by rw [hnρ]; linarith
    have hs0_sb : (G.s0 n : ℝ) + G.sbar n ≤ 2 * G.sbar n := by
      have : (G.s0 n : ℝ) ≤ G.sbar n := by exact_mod_cast h2
      linarith
    have i6 : ((G.s0 n : ℝ) + G.sbar n) * L ^ 3 ≤ 2 * CR * n := by
      calc ((G.s0 n : ℝ) + G.sbar n) * L ^ 3
          ≤ (2 * G.sbar n) * L ^ 3 := mul_le_mul_of_nonneg_right hs0_sb (by positivity)
        _ = 2 * ((G.sbar n * L) * L ^ 2) := by ring
        _ ≤ 2 * (((n : ℝ) * G.ρ n) * L ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsb_le (sq_nonneg L))
              (by norm_num)
        _ ≤ 2 * (CR * n) := mul_le_mul_of_nonneg_left i2_mul (by norm_num)
        _ = 2 * CR * n := by ring
    exact ⟨i1, i2, i3, i4, i5, i6⟩
  -- `(|S₀| + log n)² / n → 0`
  have hp_sub : Tendsto (fun n ↦ (G.p n : ℝ) - G.s0 n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hG1.2.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [hSet] with n ⟨_, _, _, h2⟩
    have : (2 : ℝ) * G.s0 n ≤ G.p n := by exact_mod_cast h2
    linarith
  have hL_atTop : Tendsto (fun n ↦ Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)))
      atTop atTop :=
    Real.tendsto_log_atTop.comp (hp_sub.const_mul_atTop (Real.exp_pos 1))
  have hCR_div : Tendsto (fun n ↦ CR / Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL_atTop
  have hsq_lim : Tendsto (fun n ↦ ((G.s0 n : ℝ) + Real.log n) ^ 2 / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCR_div ?_ ?_
    · exact Eventually.of_forall fun n ↦ by positivity
    · filter_upwards [eventually_ge_atTop 1, hSet, hev] with n hn ⟨_, h2, h3, h4⟩ h
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have ⟨hL1, _, _⟩ := log_ep_bounds (lt_of_le_of_lt h2 h3) h4
      have hL0 : 0 < Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) := by linarith
      rw [div_le_div_iff₀ hn' hL0]
      exact h.2.2.2.1
  refine ⟨hev, hsq_lim, fun s hΛ X ↦ ?_⟩
  -- B2: `(|S₀| + log n)² / n = o(W)` when `Λ ≥ 0` eventually
  have hW_atTop : Tendsto (G.W s) atTop atTop := by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log n / 2) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ hlog
    filter_upwards [hΛ] with n h
    simp only [GaussProblem.W]; linarith
  have hdiv : Tendsto (fun n ↦ (((G.s0 n : ℝ) + Real.log n) ^ 2 / n) / G.W s n)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n ↦ (G.W s n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hW_atTop
    have hmul := hsq_lim.mul hinv
    simpa [div_eq_mul_inv] using hmul
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [hW_atTop.eventually_gt_atTop 0] with n hn h0
    simp only [GaussProblem.toProblem_W] at h0
    linarith
  · simpa [GaussProblem.toProblem_s0, GaussProblem.toProblem_W] using hdiv

/-- Lemma `appI:lem:rates` (Rate conditions), combined statement of parts (a) and (b).

Status: proved. -/
theorem gaussian_rates {G : GaussProblem} {CR : ℝ} (hSet : G.Setting)
    (hG1 : G.G1 CR) (hG2 : G.G2 CR) (hG3 : G.G3) :
    ((∀ X, (G.toProblem X).A1 ∧ (G.toProblem X).A2) ∧
      Tendsto (fun n ↦ ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((G.s0 n : ℝ) + Real.log n) / n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((G.s0 n : ℝ) + G.sbar n) *
          Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ^ 2 *
          Real.log (Real.exp 1 * n) / n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * n) /
          (n * (Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)))⁻¹ ^ 2)) atTop (𝓝 0)) ∧
    ((∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (Real.exp (Real.exp 1) * n)) ≤
        2 * CR * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ∧
      G.ρ n * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ^ 2 ≤ CR ∧
      G.ρ n * ((G.s0 n : ℝ) + Real.log n) * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ≤
        CR ∧
      ((G.s0 n : ℝ) + Real.log n) ^ 2 * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ≤
        CR * n ∧
      ((G.s0 n : ℝ) + Real.log n) * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ^ 2 ≤
        CR * n ∧
      ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ^ 3 ≤
        2 * CR * n) ∧
    Tendsto (fun n ↦ ((G.s0 n : ℝ) + Real.log n) ^ 2 / n) atTop (𝓝 0) ∧
    (∀ (s : Scales), (∀ᶠ n in atTop, 0 ≤ s.Λ (G.πn n)) →
      ∀ X, (G.toProblem X).B2 s)) :=
  ⟨gaussian_rates_a hSet hG1 hG3, gaussian_rates_b hSet hG1 hG2⟩

end BayesEIVR.AppI
