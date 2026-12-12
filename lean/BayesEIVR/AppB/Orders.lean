import BayesEIVR.Conditions

/-!
# Orders of the rates and tolerances

Paper: Appendix B, display `appB:eq:tolerances` and Lemma `appB:lem:orders` (Orders of the rates
and tolerances), display `appE:eq:Wsharp`.

For a sequence of problems `P` and fixed `κ, B, ε₀`, the tolerances at `x = log n` are
`ε_mom = max_{U ∈ 𝒰} e_{|U \ S₀|}(log n)` (`Problem.epsMom`, a `Finset.sup'` over `𝒰`, which
contains `S₀`) and `ε_b = 2ω^{1/2} e_0(log n)/λ₋` (`Problem.epsB`), with
`λ₋ = ε₀ α τ_x²/{4(1 + ωB²)}` (`Scales.lamMinus`). The tolerance `e_k(x)` is `Scales.tol` and the
rate `ρ` is `Problem.ρ`.

"`≲`" (at most a constant times) is stated with the explicit constant `Scales.ordC`, and "for all
large `n`" is `∀ᶠ n in atTop`. All three parts follow the paper's proof; the only inequality used
from A1 at each large `n` is `1 ≤ |S₀| ≤ s̄ < p` with `|S₀| + s̄ ≤ n`, and `p - |S₀| → ∞` is not
needed.
-/

open Filter Topology

namespace BayesEIVR

/-! ### A real-variable inequality behind part (a) -/

/-- With `m = |S₀| + s̄`, `L = log(e(p - |S₀|))` and the A2 quantity
`Q = m{log(ep/m) + log(en)}`: if `1 ≤ |S₀| ≤ s̄`, `s̄ + 1 ≤ p` and `m ≤ n`, then `1 ≤ L`,
`|S₀| + log n + s̄ L ≤ 3Q`, `m log(en) ≤ Q`, `|S₀| log n ≤ Q` and `0 ≤ log n`.

Status: proved. -/
lemma orders_real {s0 sb p n : ℝ} (h1 : 1 ≤ s0) (h2 : s0 ≤ sb) (h3 : sb + 1 ≤ p)
    (h4 : s0 + sb ≤ n) :
    1 ≤ Real.log (Real.exp 1 * (p - s0)) ∧
      s0 + Real.log n + sb * Real.log (Real.exp 1 * (p - s0)) ≤
        3 * ((s0 + sb) * (Real.log (Real.exp 1 * p / (s0 + sb)) + Real.log (Real.exp 1 * n))) ∧
      (s0 + sb) * Real.log (Real.exp 1 * n) ≤
        (s0 + sb) * (Real.log (Real.exp 1 * p / (s0 + sb)) + Real.log (Real.exp 1 * n)) ∧
      s0 * Real.log n ≤
        (s0 + sb) * (Real.log (Real.exp 1 * p / (s0 + sb)) + Real.log (Real.exp 1 * n)) ∧
      0 ≤ Real.log n := by
  have he := Real.exp_pos 1
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  set m := s0 + sb with hm
  have hm1 : 1 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have hp0 : 0 < p := by linarith
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hen : Real.log (Real.exp 1 * n) = 1 + Real.log n := by
    rw [Real.log_mul he.ne' hn0.ne', Real.log_exp]
  have hL : Real.log (Real.exp 1 * (p - s0)) = 1 + Real.log (p - s0) := by
    rw [Real.log_mul he.ne' (by linarith), Real.log_exp]
  have h6 : Real.log (Real.exp 1 * p) = Real.log (Real.exp 1 * p / m) + Real.log m := by
    rw [Real.log_div (by positivity) hm0.ne']; ring
  set L := Real.log (Real.exp 1 * (p - s0))
  have hL1 : 1 ≤ L := by rw [hL]; linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ p - s0)]
  set A := Real.log (Real.exp 1 * p / m)
  have hA : 0 ≤ A := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hm0, one_mul]
    nlinarith
  have hLp : L ≤ A + Real.log (Real.exp 1 * n) := by
    have h5 : L ≤ Real.log (Real.exp 1 * p) :=
      Real.log_le_log (by nlinarith) (by nlinarith)
    have h7 : Real.log m ≤ Real.log n := Real.log_le_log hm0 h4
    linarith
  set Bn := Real.log (Real.exp 1 * n)
  have hB1 : 1 ≤ Bn := by rw [hen]; linarith
  refine ⟨hL1, ?_, ?_, ?_, hlogn⟩
  · have i1 : s0 ≤ m * (A + Bn) := by nlinarith
    have i2 : Real.log n ≤ m * (A + Bn) := by nlinarith
    have i3 : sb * L ≤ m * (A + Bn) := by
      have : sb * L ≤ m * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
    linarith
  · nlinarith
  · have : s0 * Real.log n ≤ m * Bn := by
      apply mul_le_mul (by linarith) (by linarith) hlogn hm0.le
    nlinarith

/-! ### The tolerances -/

namespace Truth

variable {n p : ℕ}

/-- `S₀ ∈ 𝒰`. -/
lemma supp_mem_calU (θ : Truth n p) (sbar : ℕ) : θ.supp ∈ θ.calU sbar := by
  simp [mem_calU]

end Truth

namespace Scales

variable (s : Scales)

/-- `λ₋ = ε₀ α τ_x²/{4(1 + ωB²)}`, half the lower bound on `λ_D` in D2 (`appB:eq:tolerances`). -/
noncomputable def lamMinus (ε₀ B : ℝ) : ℝ := ε₀ * s.α * s.τx ^ 2 / (4 * (1 + s.ω * B ^ 2))

lemma lamMinus_pos {ε₀ : ℝ} (hε : 0 < ε₀) (B : ℝ) : 0 < s.lamMinus ε₀ B := by
  have := s.α_pos; have := s.τx_pos; have := s.ω_pos
  unfold lamMinus; positivity

/-- The tolerance bound `e_k(x) ≤ 48 M r^{1/2}` when `0 ≤ u/n ≤ 4r ≤ 1`,
`M = 1 + (τ_x² + κ)^{1/2}(B + τ_z^{-1})`. -/
lemma tol_le {n p : ℕ} (θ : Truth n p) {κ B x r : ℝ} {k : ℕ} (hB : 0 ≤ B)
    (hu0 : 0 ≤ θ.uval x k / n) (hu : θ.uval x k / n ≤ 4 * r) (hr : 4 * r ≤ 1) :
    s.tol θ κ B x k ≤ 48 * (1 + √(s.τx ^ 2 + κ) * (B + s.τz⁻¹)) * √r := by
  have hz := s.τz_pos
  set M := 1 + √(s.τx ^ 2 + κ) * (B + s.τz⁻¹)
  have hM : 0 ≤ M := by positivity
  set t := θ.uval x k / n
  have ht1 : t ≤ 1 := by linarith
  have hts : t ≤ √t := by
    have h := Real.sqrt_le_sqrt ht1
    rw [Real.sqrt_one] at h
    calc t = √t * √t := (Real.mul_self_sqrt hu0).symm
      _ ≤ √t * 1 := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
      _ = √t := mul_one _
  have h4r : √t ≤ 2 * √r := by
    calc √t ≤ √(4 * r) := Real.sqrt_le_sqrt hu
      _ = 2 * √r := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  have : s.tol θ κ B x k = 12 * M * (√t + t) := rfl
  rw [this]
  nlinarith

lemma tol_nonneg {n p : ℕ} (θ : Truth n p) {κ B x : ℝ} {k : ℕ} (hB : 0 ≤ B)
    (hu0 : 0 ≤ θ.uval x k / n) : 0 ≤ s.tol θ κ B x k := by
  have hz := s.τz_pos
  unfold tol; positivity

/-- The explicit constant of Lemma `appB:lem:orders`(b):
`48(1 + 2ω^{1/2}/λ₋){1 + (τ_x² + κ)^{1/2}(B + τ_z⁻¹)}`. -/
noncomputable def ordC (κ B ε₀ : ℝ) : ℝ :=
  (1 + 2 * √s.ω / s.lamMinus ε₀ B) * (48 * (1 + √(s.τx ^ 2 + κ) * (B + s.τz⁻¹)))

end Scales

namespace Problem

variable (P : Problem) (s : Scales)

/-- `ε_mom = max_{U ∈ 𝒰} e_{|U \ S₀|}(log n)` of `appB:eq:tolerances`. -/
noncomputable def epsMom (κ B : ℝ) (n : ℕ) : ℝ :=
  ((P.θ n).calU (P.sbar n)).sup' ⟨_, (P.θ n).supp_mem_calU (P.sbar n)⟩
    fun U ↦ s.tol (P.θ n) κ B (Real.log n) (U \ (P.θ n).supp).card

/-- `ε_b = 2ω^{1/2} e_0(log n)/λ₋` of `appB:eq:tolerances`. -/
noncomputable def epsB (κ B ε₀ : ℝ) (n : ℕ) : ℝ :=
  2 * √s.ω * s.tol (P.θ n) κ B (Real.log n) 0 / s.lamMinus ε₀ B

variable {P}

/-- The A1 inequalities at large `n`, through `orders_real`, in the variables of the problem. -/
lemma eventually_orders (hA1 : P.A1) : ∀ᶠ n in atTop,
    1 ≤ Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ∧
      (P.s0 n : ℝ) + Real.log n + P.sbar n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤
        3 * (((P.s0 n : ℝ) + P.sbar n) * (Real.log (Real.exp 1 * P.p n / (P.s0 n + P.sbar n))
          + Real.log (Real.exp 1 * n))) ∧
      ((P.s0 n : ℝ) + P.sbar n) * Real.log (Real.exp 1 * n) ≤
        ((P.s0 n : ℝ) + P.sbar n) * (Real.log (Real.exp 1 * P.p n / (P.s0 n + P.sbar n))
          + Real.log (Real.exp 1 * n)) ∧
      (P.s0 n : ℝ) * Real.log n ≤
        ((P.s0 n : ℝ) + P.sbar n) * (Real.log (Real.exp 1 * P.p n / (P.s0 n + P.sbar n))
          + Real.log (Real.exp 1 * n)) ∧
      0 ≤ Real.log n ∧ 1 ≤ P.s0 n ∧ P.s0 n ≤ P.sbar n ∧ 1 ≤ n := by
  filter_upwards [hA1.1] with n hn0
  obtain ⟨h1, h2, h3, h4⟩ := hn0
  have r1 : (1 : ℝ) ≤ P.s0 n := by exact_mod_cast h1
  have r2 : (P.s0 n : ℝ) ≤ P.sbar n := by exact_mod_cast h2
  have r3 : (P.sbar n : ℝ) + 1 ≤ P.p n := by exact_mod_cast h3
  have r4 : (P.s0 n : ℝ) + P.sbar n ≤ n := by exact_mod_cast h4
  obtain ⟨a, b, c, d, e⟩ := orders_real r1 r2 r3 r4
  exact ⟨a, b, c, d, e, h1, h2, by omega⟩

/-- `n ρ = |S₀| + log n + s̄ log(e(p - |S₀|))` for `n ≥ 1`. -/
lemma mul_ρ {n : ℕ} (hn : 1 ≤ n) : n * P.ρ n =
    P.s0 n + Real.log n + P.sbar n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [ρ, Truth.rho, s0]
  field_simp

/-- Lemma `appB:lem:orders`(a). Under A1 and A2: `ρ → 0`, `(|S₀| + s̄) log(en)/n → 0`, and for all
large `n` each of `|S₀| + log n`, `s̄ log(e(p - |S₀|))` and `log(e(p - |S₀|))` is at most `nρ`.

Status: proved. -/
theorem orders_a (hA1 : P.A1) (hA2 : P.A2) :
    Tendsto P.ρ atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((P.s0 n : ℝ) + P.sbar n) * Real.log (Real.exp 1 * n) / n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (P.s0 n : ℝ) + Real.log n ≤ n * P.ρ n ∧
        P.sbar n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ n * P.ρ n ∧
        Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ n * P.ρ n := by
  have hev := eventually_orders hA1
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hA2.const_mul 3) ?_ ?_
    · filter_upwards [hev] with n hn0
      obtain ⟨hL, -, -, -, hlog, hs, hsb, hn⟩ := hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h := mul_ρ hn (P := P)
      have : 0 ≤ (n : ℝ) * P.ρ n := by
        rw [h]; have : (0 : ℝ) ≤ P.sbar n := Nat.cast_nonneg _
        positivity
      rw [show P.ρ n = (n * P.ρ n) / n by field_simp]
      exact div_nonneg this hn'.le
    · filter_upwards [hev] with n hn0
      obtain ⟨-, h3, -, -, -, -, -, hn⟩ := hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [← mul_div_assoc, le_div_iff₀ hn', mul_comm, mul_ρ hn]
      exact h3
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA2 ?_ ?_
    · filter_upwards [hev] with n hn0
      obtain ⟨-, -, -, -, hlog, -, -, hn⟩ := hn0
      have : 0 ≤ Real.log (Real.exp 1 * n) := by
        rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]; linarith
      positivity
    · filter_upwards [hev] with n hn0
      obtain ⟨-, -, h, -, -, -, -, -⟩ := hn0
      exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
  · filter_upwards [hev] with n hn0
    obtain ⟨hL, -, -, -, hlog, hs, hsb, hn⟩ := hn0
    rw [mul_ρ hn]
    have hsb1 : (1 : ℝ) ≤ P.sbar n := by exact_mod_cast hs.trans hsb
    have hs0 : (0 : ℝ) ≤ P.s0 n := Nat.cast_nonneg _
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- The level `u` of `appB:eq:d` at `x = log n`: `0 ≤ u/n ≤ 4ρ` for `k ≤ s̄`. -/
lemma uval_div_le {n : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)))
    (hlog : 0 ≤ Real.log n) {k : ℕ} (hk : k ≤ P.sbar n) :
    0 ≤ (P.θ n).uval (Real.log n) k / n ∧ (P.θ n).uval (Real.log n) k / n ≤ 4 * P.ρ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ P.sbar n := by exact_mod_cast hk
  have e := mul_ρ hn (P := P)
  simp only [s0] at e hL
  have hkL : (k : ℝ) * Real.log (Real.exp 1 * ((P.p n : ℝ) - (P.θ n).supp.card)) ≤
      P.sbar n * Real.log (Real.exp 1 * ((P.p n : ℝ) - (P.θ n).supp.card)) :=
    mul_le_mul_of_nonneg_right hk' (by linarith)
  have hkL0 : 0 ≤ (k : ℝ) * Real.log (Real.exp 1 * ((P.p n : ℝ) - (P.θ n).supp.card)) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hc : (0 : ℝ) ≤ (P.θ n).supp.card := Nat.cast_nonneg _
  unfold Truth.uval
  constructor
  · apply div_nonneg _ hn'.le; linarith
  · rw [div_le_iff₀ hn']; linarith

/-- Lemma `appB:lem:orders`(b). Under A1 and A2, for `ε₀ > 0` and `B ≥ 0` (and any `κ`), with the
explicit constant `C = ordC κ B ε₀` (depending only on the scales and `κ, B, ε₀`), for all large
`n`: `e_0(log n) + ε_b ≤ C {(|S₀| + log n)/n}^{1/2}`, `{(|S₀| + log n)/n}^{1/2} ≤ ρ^{1/2}` and
`ε_mom ≤ C ρ^{1/2}`; moreover `ε_mom → 0` and `ε_b → 0`. The paper assumes `κ ≥ 0` through D1; it
is not used here.

Status: proved. -/
theorem orders_b (hA1 : P.A1) (hA2 : P.A2) {ε₀ κ B : ℝ} (hε : 0 < ε₀) (hB : 0 ≤ B) :
    (∀ᶠ n in atTop,
        s.tol (P.θ n) κ B (Real.log n) 0 + P.epsB s κ B ε₀ n ≤
          s.ordC κ B ε₀ * √((P.s0 n + Real.log n) / n) ∧
        √((P.s0 n + Real.log n) / n) ≤ √(P.ρ n) ∧
        P.epsMom s κ B n ≤ s.ordC κ B ε₀ * √(P.ρ n)) ∧
      Tendsto (P.epsMom s κ B) atTop (𝓝 0) ∧ Tendsto (P.epsB s κ B ε₀) atTop (𝓝 0) := by
  obtain ⟨hρ, -, hle⟩ := orders_a hA1 hA2
  have hev := eventually_orders hA1
  have hev2 : ∀ᶠ n in atTop, P.ρ n ≤ 1 / 4 :=
    hρ.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hz := s.τz_pos
  have hlam := s.lamMinus_pos hε B
  set M0 := 48 * (1 + √(s.τx ^ 2 + κ) * (B + s.τz⁻¹)) with hM0_def
  have hM0 : 0 ≤ M0 := by positivity
  set c := 2 * √s.ω / s.lamMinus ε₀ B with hc_def
  have hc : 0 ≤ c := by positivity
  have hCeq : s.ordC κ B ε₀ = (1 + c) * M0 := rfl
  have hC : 0 ≤ s.ordC κ B ε₀ := by rw [hCeq]; positivity
  have hCM : M0 ≤ s.ordC κ B ε₀ := by rw [hCeq]; nlinarith
  have main : ∀ᶠ n in atTop,
      (0 ≤ s.tol (P.θ n) κ B (Real.log n) 0 ∧ 0 ≤ P.epsMom s κ B n ∧
        0 ≤ P.epsB s κ B ε₀ n) ∧
      (s.tol (P.θ n) κ B (Real.log n) 0 + P.epsB s κ B ε₀ n ≤
          s.ordC κ B ε₀ * √((P.s0 n + Real.log n) / n) ∧
        √((P.s0 n + Real.log n) / n) ≤ √(P.ρ n) ∧
        P.epsMom s κ B n ≤ s.ordC κ B ε₀ * √(P.ρ n)) := by
    filter_upwards [hev, hle, hev2] with n h1 h2 h3
    obtain ⟨hL, -, -, -, hlog, -, -, hn⟩ := h1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hr : (P.s0 n + Real.log n) / n ≤ P.ρ n := by
      rw [div_le_iff₀ hn', mul_comm]; exact h2.1
    have hu : ∀ k ≤ P.sbar n, 0 ≤ (P.θ n).uval (Real.log n) k / n ∧
        (P.θ n).uval (Real.log n) k / n ≤ 4 * P.ρ n := fun k hk ↦ uval_div_le hn hL hlog hk
    have hu0 : (P.θ n).uval (Real.log n) 0 / n = 4 * ((P.s0 n + Real.log n) / n) := by
      simp only [Truth.uval, s0, Nat.cast_zero, zero_mul, add_zero]; ring
    have he0 : s.tol (P.θ n) κ B (Real.log n) 0 ≤ M0 * √((P.s0 n + Real.log n) / n) :=
      s.tol_le (P.θ n) hB (hu 0 (Nat.zero_le _)).1 hu0.le (by linarith)
    have he0' := s.tol_nonneg (P.θ n) (κ := κ) hB (hu 0 (Nat.zero_le _)).1
    have hb : P.epsB s κ B ε₀ n = c * s.tol (P.θ n) κ B (Real.log n) 0 := by
      simp only [epsB, c]; ring
    have hU : ∀ U ∈ (P.θ n).calU (P.sbar n),
        s.tol (P.θ n) κ B (Real.log n) (U \ (P.θ n).supp).card ≤ s.ordC κ B ε₀ * √(P.ρ n) := by
      intro U hU
      have hk := (Truth.mem_calU.1 hU).2
      have := s.tol_le (P.θ n) (κ := κ) hB (hu _ hk).1 (hu _ hk).2 (by linarith)
      exact this.trans (mul_le_mul_of_nonneg_right hCM (Real.sqrt_nonneg _))
    have hmom0 : s.tol (P.θ n) κ B (Real.log n) 0 ≤ P.epsMom s κ B n := by
      have := Finset.le_sup' (fun U ↦ s.tol (P.θ n) κ B (Real.log n) (U \ (P.θ n).supp).card)
        ((P.θ n).supp_mem_calU (P.sbar n))
      simp only [Finset.sdiff_self, Finset.card_empty] at this
      exact this
    refine ⟨⟨he0', he0'.trans hmom0, ?_⟩, ?_, Real.sqrt_le_sqrt hr, Finset.sup'_le _ _ hU⟩
    · rw [hb]; positivity
    · rw [hb, hCeq]
      calc s.tol (P.θ n) κ B (Real.log n) 0 + c * s.tol (P.θ n) κ B (Real.log n) 0
          = (1 + c) * s.tol (P.θ n) κ B (Real.log n) 0 := by ring
        _ ≤ (1 + c) * (M0 * √((P.s0 n + Real.log n) / n)) := by gcongr
        _ = (1 + c) * M0 * √((P.s0 n + Real.log n) / n) := by ring
  have hsq : Tendsto (fun n ↦ s.ordC κ B ε₀ * √(P.ρ n)) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hρ).const_mul (s.ordC κ B ε₀)
  refine ⟨main.mono fun n h ↦ h.2, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq ?_ ?_
    · exact main.mono fun n h ↦ h.1.2.1
    · exact main.mono fun n h ↦ h.2.2.2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq ?_ ?_
    · exact main.mono fun n h ↦ h.1.2.2
    · refine main.mono fun n h ↦ ?_
      have h1 := h.2.1
      have h2 := mul_le_mul_of_nonneg_left h.2.2.1 hC
      linarith [h.1.1]

/-- Lemma `appB:lem:orders`(c), display `appE:eq:Wsharp`: at a fixed `n`, if `Λ ≥ 0` and
`1 ≤ |S₀| ≤ n`, then `½ log n ≤ W ≤ W + log|S₀| ≤ 3W`, `W = Λ + ½ log n`.

Status: proved. -/
theorem orders_c_W {n : ℕ} (hΛ : 0 ≤ s.Λ (P.πn n)) (hs : 1 ≤ P.s0 n) (hsn : P.s0 n ≤ n) :
    Real.log n / 2 ≤ P.W s n ∧ P.W s n ≤ P.W s n + Real.log (P.s0 n) ∧
      P.W s n + Real.log (P.s0 n) ≤ 3 * P.W s n := by
  have hs' : (1 : ℝ) ≤ P.s0 n := by exact_mod_cast hs
  have hsn' : (P.s0 n : ℝ) ≤ n := by exact_mod_cast hsn
  have h0 : 0 ≤ Real.log (P.s0 n) := Real.log_nonneg hs'
  have h1 : Real.log (P.s0 n) ≤ Real.log n := Real.log_le_log (by linarith) hsn'
  unfold W
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Lemma `appB:lem:orders`(c), second claim: under A1, A2 and B1, `|S₀|(W + log|S₀|)/n → 0`.

Status: proved. -/
theorem orders_c_lim (hA1 : P.A1) (hA2 : P.A2) (hB1 : P.B1 s) :
    Tendsto (fun n ↦ (P.s0 n : ℝ) * (P.W s n + Real.log (P.s0 n)) / n) atTop (𝓝 0) := by
  have hev := eventually_orders hA1
  have h2 : Tendsto (fun n ↦ (P.s0 n : ℝ) * Real.log n / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA2 ?_ ?_
    · filter_upwards [hev] with n h
      obtain ⟨-, -, -, -, hlog, -, -, -⟩ := h
      positivity
    · filter_upwards [hev] with n h
      obtain ⟨-, -, -, h, -, -, -, -⟩ := h
      exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
  have := hB1.2.add (h2.div_const 2)
  rw [zero_div, add_zero] at this
  refine this.congr fun n ↦ ?_
  simp only [W]
  ring

end Problem

end BayesEIVR
