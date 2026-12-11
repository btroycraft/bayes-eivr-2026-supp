import BayesEIVR.AppE.SumAux13

/-!
# The omission part of the capped sum: `X/V → 0` and the omission fraction

Paper: Appendix E, proof of Proposition `appE:prop:sum` (main.tex 5435-5462): under E3,
`s̄²a₁²/n = o(V)` and `s̄⁴a₂²/n³ = o(V)`, hence `ε^{om} → 0`, `e^{om} = o(V)` and `Υ^{om} = o(V)`.
-/

open MeasureTheory Matrix Filter Topology Set Asymptotics

namespace BayesEIVR

/-- The elementary bound behind `X/V → 0`. -/
lemma osum_X_bound {sb n V ϑ₀ ϑ ρ s0 L a1 a2 Ka Kb : ℝ} (hn : 1 ≤ n) (hV : 0 < V)
    (hL : L ≤ 2 * V) (hsb : 0 ≤ sb) (hsbn : sb ≤ n) (hs0 : 0 ≤ s0) (hL0 : 0 ≤ L)
    (hϑ₀ : 0 ≤ ϑ₀) (hϑ : 0 ≤ ϑ) (hρ : 0 ≤ ρ) (ha1 : 0 ≤ a1)
    (ha1' : a1 ≤ Ka * (ϑ₀ + √((s0 + L) / n) + ϑ ^ 2 + ρ)) (ha2 : 0 ≤ a2)
    (ha2' : a2 ≤ Kb * (ϑ₀ + ϑ + √ρ)) (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb) :
    (sb ^ 2 * a1 ^ 2 / n + sb ^ 4 * a2 ^ 2 / n ^ 3) / V ≤
      (4 * Ka ^ 2 + 3 * Kb ^ 2) * (sb ^ 2 * ϑ₀ ^ 2 / (n * V) + sb ^ 2 * s0 / (n ^ 2 * V) +
        2 * (sb / n) ^ 2 + sb ^ 2 * (ϑ ^ 4 + ρ ^ 2) / (n * V) +
        sb ^ 4 * (ϑ ^ 2 + ρ) / (n ^ 3 * V)) := by
  have hn0 : 0 < n := by linarith
  set q := √((s0 + L) / n)
  have hq2 : q ^ 2 = (s0 + L) / n := Real.sq_sqrt (by positivity)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hsρ2 : √ρ ^ 2 = ρ := Real.sq_sqrt hρ
  have hsρ : 0 ≤ √ρ := Real.sqrt_nonneg _
  -- squares
  have h1 : a1 ^ 2 ≤ 4 * Ka ^ 2 * (ϑ₀ ^ 2 + q ^ 2 + ϑ ^ 4 + ρ ^ 2) := by
    have k1 : a1 ^ 2 ≤ (Ka * (ϑ₀ + q + ϑ ^ 2 + ρ)) ^ 2 := pow_le_pow_left₀ ha1 ha1' 2
    have k2 : (ϑ₀ + q + ϑ ^ 2 + ρ) ^ 2 ≤ 4 * (ϑ₀ ^ 2 + q ^ 2 + ϑ ^ 4 + ρ ^ 2) := by
      have e : 4 * (ϑ₀ ^ 2 + q ^ 2 + ϑ ^ 4 + ρ ^ 2) - (ϑ₀ + q + ϑ ^ 2 + ρ) ^ 2 =
          (ϑ₀ - q) ^ 2 + (ϑ₀ - ϑ ^ 2) ^ 2 + (ϑ₀ - ρ) ^ 2 + (q - ϑ ^ 2) ^ 2 + (q - ρ) ^ 2 +
            (ϑ ^ 2 - ρ) ^ 2 := by ring
      have := sq_nonneg (ϑ₀ - q); have := sq_nonneg (ϑ₀ - ϑ ^ 2); have := sq_nonneg (ϑ₀ - ρ)
      have := sq_nonneg (q - ϑ ^ 2); have := sq_nonneg (q - ρ); have := sq_nonneg (ϑ ^ 2 - ρ)
      linarith
    rw [mul_pow] at k1
    have := mul_le_mul_of_nonneg_left k2 (sq_nonneg Ka)
    linarith
  have h2 : a2 ^ 2 ≤ 3 * Kb ^ 2 * (ϑ₀ ^ 2 + ϑ ^ 2 + ρ) := by
    have k1 : a2 ^ 2 ≤ (Kb * (ϑ₀ + ϑ + √ρ)) ^ 2 := pow_le_pow_left₀ ha2 ha2' 2
    have k2 : (ϑ₀ + ϑ + √ρ) ^ 2 ≤ 3 * (ϑ₀ ^ 2 + ϑ ^ 2 + ρ) := by
      have e : 3 * (ϑ₀ ^ 2 + ϑ ^ 2 + √ρ ^ 2) - (ϑ₀ + ϑ + √ρ) ^ 2 =
          (ϑ₀ - ϑ) ^ 2 + (ϑ₀ - √ρ) ^ 2 + (ϑ - √ρ) ^ 2 := by ring
      have := sq_nonneg (ϑ₀ - ϑ); have := sq_nonneg (ϑ₀ - √ρ); have := sq_nonneg (ϑ - √ρ)
      rw [hsρ2] at e
      linarith
    rw [mul_pow] at k1
    have := mul_le_mul_of_nonneg_left k2 (sq_nonneg Kb)
    linarith
  -- the two terms
  have hsbn2 : sb ^ 4 / n ^ 3 ≤ sb ^ 2 / n := by
    rw [div_le_div_iff₀ (by positivity) hn0]
    have h := pow_le_pow_left₀ hsb hsbn 2
    have := mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg sb) hn0.le)
    have e1 : sb ^ 4 * n = sb ^ 2 * n * sb ^ 2 := by ring
    have e2 : sb ^ 2 * n ^ 3 = sb ^ 2 * n * n ^ 2 := by ring
    linarith
  have e1 : sb ^ 2 * a1 ^ 2 / n / V ≤ 4 * Ka ^ 2 * (sb ^ 2 * ϑ₀ ^ 2 / (n * V) +
      sb ^ 2 * s0 / (n ^ 2 * V) + 2 * (sb / n) ^ 2 + sb ^ 2 * (ϑ ^ 4 + ρ ^ 2) / (n * V)) := by
    have k : sb ^ 2 * a1 ^ 2 ≤ sb ^ 2 * (4 * Ka ^ 2 * (ϑ₀ ^ 2 + q ^ 2 + ϑ ^ 4 + ρ ^ 2)) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg sb)
    have kL : sb ^ 2 * L / (n ^ 2 * V) ≤ 2 * (sb / n) ^ 2 := by
      rw [div_le_iff₀ (by positivity), div_pow]
      have : sb ^ 2 * L ≤ sb ^ 2 * (2 * V) := mul_le_mul_of_nonneg_left hL (sq_nonneg sb)
      have e : 2 * (sb ^ 2 / n ^ 2) * (n ^ 2 * V) = sb ^ 2 * (2 * V) := by field_simp
      linarith
    have e : sb ^ 2 * (4 * Ka ^ 2 * (ϑ₀ ^ 2 + q ^ 2 + ϑ ^ 4 + ρ ^ 2)) / n / V =
        4 * Ka ^ 2 * (sb ^ 2 * ϑ₀ ^ 2 / (n * V) + sb ^ 2 * s0 / (n ^ 2 * V) +
          sb ^ 2 * L / (n ^ 2 * V) + sb ^ 2 * (ϑ ^ 4 + ρ ^ 2) / (n * V)) := by
      rw [hq2]; field_simp; ring
    calc sb ^ 2 * a1 ^ 2 / n / V ≤ sb ^ 2 * (4 * Ka ^ 2 * (ϑ₀ ^ 2 + q ^ 2 + ϑ ^ 4 + ρ ^ 2)) /
          n / V := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right k hn0.le) hV.le
      _ = _ := e
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left kL (by positivity : 0 ≤ 4 * Ka ^ 2)
          linarith
  have e2 : sb ^ 4 * a2 ^ 2 / n ^ 3 / V ≤ 3 * Kb ^ 2 * (sb ^ 2 * ϑ₀ ^ 2 / (n * V) +
      sb ^ 4 * (ϑ ^ 2 + ρ) / (n ^ 3 * V)) := by
    have k : sb ^ 4 * a2 ^ 2 ≤ sb ^ 4 * (3 * Kb ^ 2 * (ϑ₀ ^ 2 + ϑ ^ 2 + ρ)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have k2 : sb ^ 4 * ϑ₀ ^ 2 / (n ^ 3 * V) ≤ sb ^ 2 * ϑ₀ ^ 2 / (n * V) := by
      have e : sb ^ 4 * ϑ₀ ^ 2 / (n ^ 3 * V) = sb ^ 4 / n ^ 3 * (ϑ₀ ^ 2 / V) := by
        field_simp
      have e' : sb ^ 2 * ϑ₀ ^ 2 / (n * V) = sb ^ 2 / n * (ϑ₀ ^ 2 / V) := by field_simp
      rw [e, e']
      exact mul_le_mul_of_nonneg_right hsbn2 (by positivity)
    have e : sb ^ 4 * (3 * Kb ^ 2 * (ϑ₀ ^ 2 + ϑ ^ 2 + ρ)) / n ^ 3 / V =
        3 * Kb ^ 2 * (sb ^ 4 * ϑ₀ ^ 2 / (n ^ 3 * V) + sb ^ 4 * (ϑ ^ 2 + ρ) / (n ^ 3 * V)) := by
      field_simp; ring
    calc sb ^ 4 * a2 ^ 2 / n ^ 3 / V ≤ sb ^ 4 * (3 * Kb ^ 2 * (ϑ₀ ^ 2 + ϑ ^ 2 + ρ)) /
          n ^ 3 / V :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right k (by positivity)) hV.le
      _ = _ := e
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ 3 * Kb ^ 2)
          linarith
  rw [add_div]
  have t1 : 0 ≤ sb ^ 2 * ϑ₀ ^ 2 / (n * V) := by positivity
  have t2 : 0 ≤ sb ^ 2 * s0 / (n ^ 2 * V) := by positivity
  have t3 : 0 ≤ 2 * (sb / n) ^ 2 := by positivity
  have t4 : 0 ≤ sb ^ 2 * (ϑ ^ 4 + ρ ^ 2) / (n * V) := by positivity
  have t5 : 0 ≤ sb ^ 4 * (ϑ ^ 2 + ρ) / (n ^ 3 * V) := by positivity
  have := mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * Kb ^ 2) (add_nonneg t2 (add_nonneg t3 t4))
  have := mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Ka ^ 2) t5
  linarith

end BayesEIVR
