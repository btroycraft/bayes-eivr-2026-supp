import BayesEIVR.AppE.SumAux12
import BayesEIVR.AppD.Phi

/-!
# The omission part of the capped sum: the orders of the per-omission and comparison costs

Paper: Appendix E, proof of Proposition `appE:prop:sum` (main.tex 5435-5462): under E3 the
omission fraction `ε^{om}` tends to zero and `e^{om} + Υ^{om} = o(W + log|S₀|)`.

Definitions for a problem sequence (`Problem.osumV`, …): `V = W + log|S₀|`, `γ_max = 2c₁ρ`
(`c₁` of `appB:lem:gain-orders`), the envelopes `a₁, a₂` at `ϑ₀, ϑ, e₀(log n), ε_mom, γ_max`,
`X = s̄²a₁²/n + s̄⁴a₂²/n³`, and `ε^{om} = min{½, (X/V)^{1/2} + (s̄/n)^{1/2} + V^{-1/2}}`
(`osumEpsOm`).

Departure. The paper's two terms `s̄a₁/(nV)^{1/2}` and `s̄²a₂/(n³V)^{1/2}` of `ε^{om}` are merged
into `(X/V)^{1/2}`; the bound `e^{om} ≤ 2max{c₄², c₅²}(2X + (XV)^{1/2})/λ₋` gives the same order.
-/

open MeasureTheory Matrix Filter Topology Set Asymptotics

namespace BayesEIVR

namespace Problem

variable (P : Problem) (s : Scales)

/-- `V = W + log|S₀|`. -/
noncomputable def osumV (n : ℕ) : ℝ := P.W s n + Real.log (P.s0 n)

/-- `γ_max = 2c₁ρ`, `c₁ = gainC1` of `appB:lem:gain-orders`. -/
noncomputable def osumGmax (B κ ε₀ r CF : ℝ) (n : ℕ) : ℝ := 2 * s.gainC1 B κ ε₀ r CF * P.ρ n

/-- The envelope `a₁` at the problem sequence. -/
noncomputable def osumA1n (B κ ε₀ r CF : ℝ) (n : ℕ) : ℝ :=
  s.osumA1 B ε₀ r (P.ϑ₀ s n) (P.ϑ s n) (s.tol (P.θ n) κ B (Real.log n) 0) (P.epsMom s κ B n)
    (P.osumGmax s B κ ε₀ r CF n)

/-- The envelope `a₂` at the problem sequence. -/
noncomputable def osumA2n (B κ : ℝ) (n : ℕ) : ℝ :=
  s.osumA2 (P.ϑ₀ s n) (P.ϑ s n) (s.tol (P.θ n) κ B (Real.log n) 0) (P.epsMom s κ B n)

/-- `X = s̄²a₁²/n + s̄⁴a₂²/n³`. -/
noncomputable def osumX (B κ ε₀ r CF : ℝ) (n : ℕ) : ℝ :=
  (P.sbar n : ℝ) ^ 2 * P.osumA1n s B κ ε₀ r CF n ^ 2 / n +
    (P.sbar n : ℝ) ^ 4 * P.osumA2n s B κ n ^ 2 / (n : ℝ) ^ 3

/-- `ε^{om} = min{½, (X/V)^{1/2} + (s̄/n)^{1/2} + V^{-1/2}}`. -/
noncomputable def osumEpsOm (B κ ε₀ r CF : ℝ) (n : ℕ) : ℝ :=
  min (1 / 2) (√(P.osumX s B κ ε₀ r CF n / P.osumV s n) + √((P.sbar n : ℝ) / n) +
    (√(P.osumV s n))⁻¹)

variable {P s}

/-- Under A1 and B1: `W → ∞`, `V ≥ W ≥ ½ log n`, `V ≤ 3W` for all large `n`. -/
lemma osum_W_facts (hA1 : P.A1) (hB1 : P.B1 s) :
    Tendsto (P.W s) atTop atTop ∧
      ∀ᶠ n : ℕ in atTop, Real.log n / 2 ≤ P.W s n ∧ P.W s n ≤ P.osumV s n ∧
        P.osumV s n ≤ 3 * P.W s n := by
  have hev : ∀ᶠ n : ℕ in atTop, Real.log n / 2 ≤ P.W s n ∧ P.W s n ≤ P.osumV s n ∧
      P.osumV s n ≤ 3 * P.W s n := by
    filter_upwards [hA1.1, hB1.1] with n hA hΛ
    obtain ⟨h1, -, -, h4⟩ := hA
    exact orders_c_W s hΛ h1 (by omega)
  refine ⟨?_, hev⟩
  refine tendsto_atTop_mono' atTop ?_ ((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [hev] with n h
  exact h.1

/-- Bounds on the envelopes: `a₁ ≲ ϑ₀ + ((|S₀| + log n)/n)^{1/2} + ϑ² + ρ` and
`a₂ ≲ ϑ₀ + ϑ + ρ^{1/2}`, for all large `n`. -/
lemma osum_a12_le (hA1 : P.A1) (hA2 : P.A2) {B κ ε₀ r CF : ℝ} (hB : 0 ≤ B) (hε : 0 < ε₀)
    (hr : 0 < r) (hκ : 0 ≤ κ) :
    ∃ Ka Kb : ℝ, 0 ≤ Ka ∧ 0 ≤ Kb ∧ ∀ᶠ n in atTop,
      0 ≤ P.osumA1n s B κ ε₀ r CF n ∧
      P.osumA1n s B κ ε₀ r CF n ≤ Ka * (P.ϑ₀ s n + √((P.s0 n + Real.log n) / n) +
        P.ϑ s n ^ 2 + P.ρ n) ∧
      0 ≤ P.osumA2n s B κ n ∧
      P.osumA2n s B κ n ≤ Kb * (P.ϑ₀ s n + P.ϑ s n + √(P.ρ n)) := by
  set lm := s.lamMinus ε₀ B
  have hlm : 0 < lm := s.lamMinus_pos hε B
  set C := s.ordC κ B ε₀
  have hω := s.ω_pos
  have hα := s.α_pos
  have hcg : 0 ≤ s.gainC1 B κ ε₀ r CF := s.gainC1_nonneg hε
  have hC : 0 ≤ C := by
    unfold C Scales.ordC; have := s.lamMinus_pos hε B; have := s.τz_pos; positivity
  set Bh := B + r + r / 2
  have hBh : 0 ≤ Bh := by unfold Bh; linarith
  set m := max (s.α ^ 2) (s.ω * C)
  have hm : 0 ≤ m := (sq_nonneg _).trans (le_max_left _ _)
  set K1 := s.osumK1 B ε₀ r
  have hK1 : 0 ≤ K1 := by
    unfold K1 Scales.osumK1 Scales.osumIota; have := s.σ_pos; have := s.τβ_pos; positivity
  set g := √(4 * s.gainC1 B κ ε₀ r CF / lm)
  refine ⟨max (m * Bh / lm) (3 / 2 * m * K1 * g + 2 * m ^ 2 * Bh / lm ^ 2), s.α ^ 2 + m + s.ω * C,
    le_max_of_le_left (div_nonneg (mul_nonneg hm hBh) hlm.le),
    add_nonneg (add_nonneg (sq_nonneg _) hm) (mul_nonneg hω.le hC), ?_⟩
  filter_upwards [orders_b_explicit (s := s) hA1 hA2 (κ := κ) hε hB,
    P.eventually_ρ_nonneg' hA1] with n ho hρ
  obtain ⟨⟨he0, hεM, -⟩, h1, hq, hM⟩ := ho
  have heb0 : 0 ≤ P.epsB s κ B ε₀ n := by
    unfold epsB; positivity
  have he0C : s.tol (P.θ n) κ B (Real.log n) 0 ≤ C * √((P.s0 n + Real.log n) / n) := by
    linarith
  have hϑ0 : 0 ≤ P.ϑ₀ s n := P.ϑ₀_nonneg s n
  have hϑ : 0 ≤ P.ϑ s n := P.ϑ_nonneg s n
  set q := √((P.s0 n + Real.log n) / n)
  set ρ := P.ρ n
  set ϑ := P.ϑ s n
  set ϑ₀ := P.ϑ₀ s n
  have hsρ : 0 ≤ √ρ := Real.sqrt_nonneg _
  have hsρ2 : √ρ ^ 2 = ρ := Real.sq_sqrt hρ
  -- `ϑ' ≤ m(ϑ + ρ^{1/2})`
  have hthp : s.osumThp ϑ (P.epsMom s κ B n) ≤ m * (ϑ + √ρ) := by
    unfold Scales.osumThp
    have k1 : s.α ^ 2 * ϑ ≤ m * ϑ := mul_le_mul_of_nonneg_right (le_max_left _ _) hϑ
    have k2 : s.ω * P.epsMom s κ B n ≤ m * √ρ := by
      calc s.ω * P.epsMom s κ B n ≤ s.ω * (C * √ρ) := mul_le_mul_of_nonneg_left hM hω.le
        _ = s.ω * C * √ρ := by ring
        _ ≤ m * √ρ := mul_le_mul_of_nonneg_right (le_max_right _ _) hsρ
    linarith
  have hthp0 : 0 ≤ s.osumThp ϑ (P.epsMom s κ B n) := by unfold Scales.osumThp; positivity
  have hgm : √(2 * P.osumGmax s B κ ε₀ r CF n / lm) = g * √ρ := by
    unfold osumGmax; rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold osumA1n Scales.osumA1; positivity
  · unfold osumA1n Scales.osumA1
    rw [hgm]
    set t := s.osumThp ϑ (P.epsMom s κ B n)
    have k1 : (s.α ^ 2 * ϑ₀ + s.ω * s.tol (P.θ n) κ B (Real.log n) 0) * Bh / lm ≤
        m * Bh / lm * (ϑ₀ + q) := by
      have : s.α ^ 2 * ϑ₀ + s.ω * s.tol (P.θ n) κ B (Real.log n) 0 ≤ m * (ϑ₀ + q) := by
        have a1 : s.α ^ 2 * ϑ₀ ≤ m * ϑ₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) hϑ0
        have a2 : s.ω * s.tol (P.θ n) κ B (Real.log n) 0 ≤ m * q := by
          calc _ ≤ s.ω * (C * q) := mul_le_mul_of_nonneg_left he0C hω.le
            _ = s.ω * C * q := by ring
            _ ≤ m * q := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
        linarith
      calc _ = (s.α ^ 2 * ϑ₀ + s.ω * s.tol (P.θ n) κ B (Real.log n) 0) * (Bh / lm) := by ring
        _ ≤ m * (ϑ₀ + q) * (Bh / lm) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    have k2 : t * K1 * (g * √ρ) ≤ 3 / 2 * m * K1 * g * (ϑ ^ 2 + ρ) := by
      have a1 : t * √ρ ≤ m * (ϑ + √ρ) * √ρ := mul_le_mul_of_nonneg_right hthp hsρ
      have a2 : m * (ϑ + √ρ) * √ρ ≤ 3 / 2 * m * (ϑ ^ 2 + ρ) := by
        have : (ϑ + √ρ) * √ρ ≤ 3 / 2 * (ϑ ^ 2 + ρ) := by nlinarith [sq_nonneg (ϑ - √ρ)]
        nlinarith
      have hg0 : 0 ≤ K1 * g := mul_nonneg hK1 (Real.sqrt_nonneg _)
      calc t * K1 * (g * √ρ) = (t * √ρ) * (K1 * g) := by ring
        _ ≤ 3 / 2 * m * (ϑ ^ 2 + ρ) * (K1 * g) :=
            mul_le_mul_of_nonneg_right (a1.trans a2) hg0
        _ = _ := by ring
    have k3 : t ^ 2 * Bh / lm ^ 2 ≤ 2 * m ^ 2 * Bh / lm ^ 2 * (ϑ ^ 2 + ρ) := by
      have a1 : t ^ 2 ≤ (m * (ϑ + √ρ)) ^ 2 := pow_le_pow_left₀ hthp0 hthp 2
      have a2 : (m * (ϑ + √ρ)) ^ 2 ≤ 2 * m ^ 2 * (ϑ ^ 2 + ρ) := by
        rw [mul_pow]
        have h1 := mul_nonneg (sq_nonneg m) (sq_nonneg (ϑ - √ρ))
        have e : m ^ 2 * √ρ ^ 2 = m ^ 2 * ρ := by rw [hsρ2]
        have e2 : m ^ 2 * (ϑ - √ρ) ^ 2 = 2 * m ^ 2 * ϑ ^ 2 + 2 * (m ^ 2 * √ρ ^ 2) -
          m ^ 2 * (ϑ + √ρ) ^ 2 := by ring
        linarith
      have hd : 0 ≤ Bh / lm ^ 2 := by positivity
      calc t ^ 2 * Bh / lm ^ 2 = t ^ 2 * (Bh / lm ^ 2) := by ring
        _ ≤ 2 * m ^ 2 * (ϑ ^ 2 + ρ) * (Bh / lm ^ 2) := mul_le_mul_of_nonneg_right (a1.trans a2) hd
        _ = _ := by ring
    have hK : m * Bh / lm ≤ max (m * Bh / lm) (3 / 2 * m * K1 * g + 2 * m ^ 2 * Bh / lm ^ 2) :=
      le_max_left _ _
    have hK' : 3 / 2 * m * K1 * g + 2 * m ^ 2 * Bh / lm ^ 2 ≤
        max (m * Bh / lm) (3 / 2 * m * K1 * g + 2 * m ^ 2 * Bh / lm ^ 2) := le_max_right _ _
    have hp1 : 0 ≤ ϑ₀ + q := by positivity
    have hp2 : 0 ≤ ϑ ^ 2 + ρ := by positivity
    have := mul_le_mul_of_nonneg_right hK hp1
    have := mul_le_mul_of_nonneg_right hK' hp2
    nlinarith
  · unfold osumA2n Scales.osumA2; positivity
  · unfold osumA2n Scales.osumA2
    have : s.ω * s.tol (P.θ n) κ B (Real.log n) 0 ≤ s.ω * C * √ρ := by
      calc _ ≤ s.ω * (C * q) := mul_le_mul_of_nonneg_left he0C hω.le
        _ ≤ s.ω * (C * √ρ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hC) hω.le
        _ = _ := by ring
    have k1 : s.α ^ 2 * ϑ₀ ≤ (s.α ^ 2 + m + s.ω * C) * ϑ₀ :=
      mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hω.le hC]) hϑ0
    have k2 : m * ϑ ≤ (s.α ^ 2 + m + s.ω * C) * ϑ :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg s.α, mul_nonneg hω.le hC]) hϑ
    have k3 : (m + s.ω * C) * √ρ ≤ (s.α ^ 2 + m + s.ω * C) * √ρ :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg s.α]) hsρ
    have k4 : s.osumThp ϑ (P.epsMom s κ B n) ≤ m * (ϑ + √ρ) := hthp
    have e : (s.α ^ 2 + m + s.ω * C) * (ϑ₀ + ϑ + √ρ) = (s.α ^ 2 + m + s.ω * C) * ϑ₀ +
      (s.α ^ 2 + m + s.ω * C) * ϑ + (s.α ^ 2 + m + s.ω * C) * √ρ := by ring
    have e2 : m * (ϑ + √ρ) + s.ω * C * √ρ = m * ϑ + (m + s.ω * C) * √ρ := by ring
    linarith

end Problem

end BayesEIVR
