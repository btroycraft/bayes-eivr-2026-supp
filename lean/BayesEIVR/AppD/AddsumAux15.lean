import BayesEIVR.AppD.AddsumAux14

/-!
# The addition sum: the margin

Paper: Appendix D (`app:supermodels`), proof of Theorem `appD:thm:addsum`, item
`appD:it:fm-margin`: the first-moment margin `a`, less the once-paid cost `Υ^{nest}`, is at least
`Ω - c₅` (`Problem.addMargin`), with the explicit constants `C₀ = addC0` and `c₅ = addC5`.

Constants: with `c₁ = superC1`, `c₂ = superC2`, `c₄ = superC4` (Theorem `appD:thm:super`),
`C_L = leakC` (Lemma `appD:lem:leak`), `C_b = ordC` (`ε_b ≤ C_b{(|S₀| + log n)/n}^{1/2}`) and
`C_φ = phiC2` (Corollary `appD:cor:phibound`):
`C₀ = 2c₂C_L + 2c₁ + 5α⁴C_b² max{1, 8τ_z²(τ_x² + κ)}/λ₋`, `c₅ = 3 + 5C_φ + c₁ + c₄`.
-/

open MeasureTheory Matrix Filter

namespace BayesEIVR

namespace Scales

variable (s : Scales)

/-- The constant `C₀` of the addition margin (`B3`), fixed in the proof of Theorem
`appD:thm:addsum`: `2c₂C_L + 2c₁ + 5α⁴C_b² max{1, 8τ_z²(τ_x² + κ)}/λ₋`. -/
noncomputable def addC0 (B κ ε₀ r : ℝ) : ℝ :=
  2 * s.superC2 B κ ε₀ r * s.leakC B κ ε₀ r + 2 * s.superC1 B κ ε₀ r +
    5 * s.α ^ 4 * s.ordC κ B ε₀ ^ 2 * max 1 (8 * s.τz ^ 2 * (s.τx ^ 2 + κ)) / s.lamMinus ε₀ B

/-- The constant `c₅` of Theorem `appD:thm:addsum`: `3 + 5C_φ + c₁ + c₄`. -/
noncomputable def addC5 (B κ ε₀ r CF : ℝ) : ℝ :=
  3 + 5 * s.phiC2 κ B ε₀ r CF + s.superC1 B κ ε₀ r + s.superC4 B ε₀ r

end Scales

/-- `½ log(2π) ≤ 1`. -/
lemma addLog2pi : Real.log (2 * Real.pi) / 2 ≤ 1 := by
  have h1 := Real.pi_lt_d2
  have h2 := Real.exp_one_gt_d9
  have h3 : 2 * Real.pi ≤ Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have := Real.log_le_log (by positivity) h3
  rw [Real.log_exp] at this
  linarith

namespace Problem

variable {P : Problem} {s : Scales} {κ B ε₀ r r₃ CF δ : ℝ} {n : ℕ}

/-- The comparison cost of `B3` divided by `C₀`:
`(|S₀| + log n){ϑ² + (|S₀| + log(np))/n}/ε_add`. -/
noncomputable def addComp (P : Problem) (s : Scales) (εadd : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((P.s0 n : ℝ) + Real.log n) * (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n) /
    εadd n

/-- The elementary facts on `|S₀|`, `n`, `p` used to bound the costs. -/
structure AddSizes (P : Problem) (s : Scales) (n : ℕ) : Prop where
  hn : 1 ≤ n
  hs0 : (P.s0 n : ℝ) ≤ n
  hlog : 0 ≤ Real.log n
  hnp : 2 ≤ (n : ℝ) * P.p n
  hN : 1 ≤ (P.p n : ℝ) - P.s0 n
  hNp : (P.p n : ℝ) - P.s0 n ≤ P.p n

lemma AddSizes.lognp (h : AddSizes P s n) : 0 ≤ Real.log (n * P.p n) :=
  Real.log_nonneg (by linarith [h.hnp])

lemma AddSizes.comp_nonneg (h : AddSizes P s n) {εadd : ℕ → ℝ} (hε : 0 < εadd n) :
    0 ≤ addComp P s εadd n := by
  unfold addComp
  have := h.lognp; have := h.hlog
  have : (0 : ℝ) < n := by exact_mod_cast h.hn
  have := theta_nonneg P s n
  positivity

/-- `s₀³/n² ≤ (s₀ + log n){ϑ² + (s₀ + log(np))/n}`. -/
lemma AddSizes.cube_le (h : AddSizes P s n) :
    (P.s0 n : ℝ) ^ 3 / n ^ 2 ≤
      ((P.s0 n : ℝ) + Real.log n) * (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hs := h.hs0
  have hs0 : (0 : ℝ) ≤ P.s0 n := Nat.cast_nonneg _
  have hl := h.hlog
  have hlp := h.lognp
  have hϑ := sq_nonneg (P.ϑ s n)
  have h1 : (P.s0 n : ℝ) ^ 3 / n ^ 2 ≤ (P.s0 n : ℝ) * ((P.s0 n : ℝ) / n) := by
    rw [div_le_iff₀ (by positivity)]
    have : (P.s0 n : ℝ) ^ 2 * (P.s0 n) ≤ (P.s0 n : ℝ) ^ 2 * n :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    have e : (P.s0 n : ℝ) * ((P.s0 n : ℝ) / n) * n ^ 2 = (P.s0 n : ℝ) ^ 2 * n := by
      field_simp
    nlinarith
  refine h1.trans ?_
  apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
  have : (P.s0 n : ℝ) / n ≤ ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n :=
    div_le_div_of_nonneg_right (by linarith) hn.le
  linarith

/-- The cost `ℓ_p`: `ℓ_p ≤ c₄ + 2c₂C_L(s₀ + log n){ϑ² + (s₀ + log(np))/n}/ε`, given
`L̄² ≤ C_L{ϑ² + (s₀ + log(np))/n}`. -/
lemma addLp_le (h : AddSizes P s n) {εadd : ℕ → ℝ} (hε : 0 < εadd n)
    (hL : s.Lbar (P.θ n) (P.sbar n) B κ ε₀ r ^ 2 ≤
      s.leakC B κ ε₀ r * (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n))
    (hc2 : 0 ≤ s.superC2 B κ ε₀ r) :
    P.addLp s κ B ε₀ r εadd n ≤ s.superC4 B ε₀ r +
      2 * s.superC2 B κ ε₀ r * s.leakC B κ ε₀ r * addComp P s εadd n := by
  unfold addLp addComp
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hs0 : (0 : ℝ) ≤ P.s0 n := Nat.cast_nonneg _
  have h1 : (P.s0 n : ℝ) ^ 2 / n ≤ (P.s0 n : ℝ) + Real.log n := by
    rw [div_le_iff₀ hn]
    have := mul_le_mul_of_nonneg_left h.hs0 hs0
    have := h.hlog
    nlinarith
  have hLb := sq_nonneg (s.Lbar (P.θ n) (P.sbar n) B κ ε₀ r)
  have h2 : (P.s0 n : ℝ) ^ 2 / n * s.Lbar (P.θ n) (P.sbar n) B κ ε₀ r ^ 2 ≤
      ((P.s0 n : ℝ) + Real.log n) * (s.leakC B κ ε₀ r *
        (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n)) :=
    mul_le_mul h1 hL hLb (by have := h.hlog; positivity)
  have h3 := mul_le_mul_of_nonneg_left h2
    (by positivity : (0 : ℝ) ≤ 2 * s.superC2 B κ ε₀ r / εadd n)
  have e : 2 * s.superC2 B κ ε₀ r / εadd n * ((P.s0 n : ℝ) ^ 2 / n) *
      s.Lbar (P.θ n) (P.sbar n) B κ ε₀ r ^ 2 = 2 * s.superC2 B κ ε₀ r / εadd n *
        ((P.s0 n : ℝ) ^ 2 / n * s.Lbar (P.θ n) (P.sbar n) B κ ε₀ r ^ 2) := by ring
  have e2 : 2 * s.superC2 B κ ε₀ r / εadd n * (((P.s0 n : ℝ) + Real.log n) *
      (s.leakC B κ ε₀ r * (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n))) =
      2 * s.superC2 B κ ε₀ r * s.leakC B κ ε₀ r * (((P.s0 n : ℝ) + Real.log n) *
        (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n) / εadd n) := by
    field_simp
  linarith

set_option maxHeartbeats 1000000 in
-- nonlinear bookkeeping
/-- The cost of the realized gain:
`(1 + ε)e^{gain} ≤ 5α⁴C_b² max{1, 8τ_z²(τ_x² + κ)}/λ₋ · (s₀ + log n){ϑ² + (s₀ + log(np))/n}/ε`,
given `ε_b ≤ C_b{(s₀ + log n)/n}^{1/2}`. -/
lemma addEgain_le (hP : P.PhiHyp s κ B ε₀ r r₃ CF δ n) (h : AddSizes P s n) {εadd : ℕ → ℝ}
    (hε : 0 < εadd n) (hε1 : εadd n ≤ 1 / 2) (hfin : P.phiFinite s κ B ε₀ r CF n)
    (hεb : P.epsB s κ B ε₀ n ≤ s.ordC κ B ε₀ * √(((P.s0 n : ℝ) + Real.log n) / n)) :
    (1 + εadd n) * P.addEgain s κ B ε₀ r CF εadd n ≤
      5 * s.α ^ 4 * s.ordC κ B ε₀ ^ 2 * max 1 (8 * s.τz ^ 2 * (s.τx ^ 2 + κ)) /
        s.lamMinus ε₀ B * addComp P s εadd n := by
  set ε := εadd n
  have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hlm := hP.lam_pos
  have hlG : s.lamMinus ε₀ B ≤ P.lamG s κ B ε₀ r CF n := hfin.2
  obtain ⟨hv1, -, -⟩ := hP.vZero_bounds
  have hem0 := hP.epsMinus_nonneg
  have hem1 : P.epsMinus s κ B ε₀ CF n ≤ 1 / 2 := hfin.1
  have hα := s.α_pos
  have hκ := hP.hκ
  have hτ := s.τz_pos
  have hb0 : 0 ≤ P.epsB s κ B ε₀ n := hP.hb0
  set M := max 1 (8 * s.τz ^ 2 * (s.τx ^ 2 + κ))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 8 * s.τz ^ 2 * (s.τx ^ 2 + κ) ≤ M := le_max_right _ _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.hn
  have ht0 : 0 ≤ Real.log (2 * n * ((P.p n : ℝ) - P.s0 n)) :=
    Real.log_nonneg (by nlinarith [h.hN])
  have ht : Real.log (2 * n * ((P.p n : ℝ) - P.s0 n)) ≤ 2 * Real.log (n * P.p n) := by
    rw [← Real.log_rpow (by nlinarith [h.hnp]) 2]
    apply Real.log_le_log (by nlinarith [h.hN])
    rw [show ((n : ℝ) * P.p n) ^ (2 : ℝ) = ((n : ℝ) * P.p n) * ((n : ℝ) * P.p n) by
      rw [Real.rpow_two, sq]]
    nlinarith [h.hNp, h.hnp]
  have hc2 : P.addCc n ^ 2 ≤ 8 * ((P.s0 n : ℝ) + Real.log (n * P.p n)) := by
    have hs0 : (0 : ℝ) ≤ P.s0 n := Nat.cast_nonneg _
    unfold addCc
    set a := √(P.s0 n : ℝ)
    set b := √(2 * Real.log (2 * n * ((P.p n : ℝ) - P.s0 n)))
    have h1 : a ^ 2 = P.s0 n := Real.sq_sqrt hs0
    have h2 : b ^ 2 = 2 * Real.log (2 * n * ((P.p n : ℝ) - P.s0 n)) :=
      Real.sq_sqrt (by linarith)
    have h3 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have := h.lognp
    nlinarith
  set c := P.addCc n
  set K := n * P.ϑ s n ^ 2 + s.τz ^ 2 * (s.τx ^ 2 + κ) * c ^ 2
  have hK : K ≤ n * P.ϑ s n ^ 2 + s.τz ^ 2 * (s.τx ^ 2 + κ) *
      (8 * ((P.s0 n : ℝ) + Real.log (n * P.p n))) := by
    have : 0 ≤ s.τz ^ 2 * (s.τx ^ 2 + κ) := by positivity
    simp only [K]; nlinarith
  have hK0 : 0 ≤ K := by simp only [K]; positivity
  have hb2 : P.epsB s κ B ε₀ n ^ 2 ≤ s.ordC κ B ε₀ ^ 2 * (((P.s0 n : ℝ) + Real.log n) / n) := by
    have h1 := pow_le_pow_left₀ hb0 hεb 2
    rwa [mul_pow, Real.sq_sqrt (by have := h.hlog; positivity)] at h1
  -- the factor
  have hq : s.α ^ 2 / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n) ≤ s.α ^ 2 / s.lamMinus ε₀ B :=
    div_le_div_of_nonneg_left (sq_nonneg _) hlm (by nlinarith)
  have hq0 : 0 ≤ s.α ^ 2 / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n) := by
    have : 0 < P.lamG s κ B ε₀ r CF n := lt_of_lt_of_le hlm hlG
    positivity
  have hεε : (1 + ε) * (1 + ε⁻¹) ≤ 9 / 4 / ε := by
    rw [le_div_iff₀ hε]
    have : (1 + ε) * (1 + ε⁻¹) * ε = (1 + ε) ^ 2 := by field_simp; ring
    rw [this]; nlinarith
  have hd : 1 / (2 * (1 - P.epsMinus s κ B ε₀ CF n)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hEK : P.epsB s κ B ε₀ n ^ 2 * K ≤ s.ordC κ B ε₀ ^ 2 * M *
      (((P.s0 n : ℝ) + Real.log n) *
        (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n)) := by
    have hlp := h.lognp
    have hl := h.hlog
    have hs0 : (0 : ℝ) ≤ P.s0 n := Nat.cast_nonneg _
    have hϑ := sq_nonneg (P.ϑ s n)
    calc P.epsB s κ B ε₀ n ^ 2 * K
        ≤ s.ordC κ B ε₀ ^ 2 * (((P.s0 n : ℝ) + Real.log n) / n) *
          (n * P.ϑ s n ^ 2 + s.τz ^ 2 * (s.τx ^ 2 + κ) *
            (8 * ((P.s0 n : ℝ) + Real.log (n * P.p n)))) :=
          mul_le_mul hb2 hK hK0 (by positivity)
      _ = s.ordC κ B ε₀ ^ 2 * (((P.s0 n : ℝ) + Real.log n) * (P.ϑ s n ^ 2 +
          8 * s.τz ^ 2 * (s.τx ^ 2 + κ) * (((P.s0 n : ℝ) + Real.log (n * P.p n)) / n))) := by
          field_simp
      _ ≤ s.ordC κ B ε₀ ^ 2 * (((P.s0 n : ℝ) + Real.log n) * (M * P.ϑ s n ^ 2 +
          M * (((P.s0 n : ℝ) + Real.log (n * P.p n)) / n))) := by
          gcongr
          · nlinarith
      _ = _ := by ring
  unfold addEgain
  unfold addComp
  set Q := s.α ^ 2 / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n)
  set E := P.epsB s κ B ε₀ n
  set X := ((P.s0 n : ℝ) + Real.log n) * (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n)
  have hX0 : 0 ≤ X := by
    have := h.lognp; have := h.hlog; have := sq_nonneg (P.ϑ s n); positivity
  have e1 : (1 + ε) * ((1 + ε⁻¹) * Q * (2 * s.α ^ 2 * E ^ 2 * K) /
      (2 * (1 - P.epsMinus s κ B ε₀ CF n))) = ((1 + ε) * (1 + ε⁻¹)) * Q *
        (2 * s.α ^ 2) * (E ^ 2 * K) * (1 / (2 * (1 - P.epsMinus s κ B ε₀ CF n))) := by ring
  rw [e1]
  have hpos1 : 0 ≤ (1 + ε) * (1 + ε⁻¹) := by positivity
  have hEK0 : 0 ≤ E ^ 2 * K := mul_nonneg (sq_nonneg _) hK0
  have hD0 : 0 ≤ 1 / (2 * (1 - P.epsMinus s κ B ε₀ CF n)) := by
    have : 0 < 2 * (1 - P.epsMinus s κ B ε₀ CF n) := by linarith
    positivity
  have hA2 : (0 : ℝ) ≤ 2 * s.α ^ 2 := by positivity
  have k1 := mul_le_mul hεε hq hq0 (by positivity)
  have k2 := mul_le_mul_of_nonneg_right k1 hA2
  have k3 := mul_le_mul k2 hEK hEK0 (by positivity)
  have k4 := mul_le_mul k3 hd hD0 (by positivity)
  refine k4.trans ?_
  have e2 : 9 / 4 / ε * (s.α ^ 2 / s.lamMinus ε₀ B) * (2 * s.α ^ 2) *
      (s.ordC κ B ε₀ ^ 2 * M * X) * 1 =
      9 / 2 * s.α ^ 4 * s.ordC κ B ε₀ ^ 2 * M / s.lamMinus ε₀ B * (X / ε) := by
    field_simp; ring
  rw [e2]
  have hX' : 0 ≤ s.α ^ 4 * s.ordC κ B ε₀ ^ 2 * M / s.lamMinus ε₀ B * (X / ε) := by positivity
  have e3 : 9 / 2 * s.α ^ 4 * s.ordC κ B ε₀ ^ 2 * M / s.lamMinus ε₀ B * (X / ε) =
      9 / 2 * (s.α ^ 4 * s.ordC κ B ε₀ ^ 2 * M / s.lamMinus ε₀ B * (X / ε)) := by ring
  have e4 : 5 * s.α ^ 4 * s.ordC κ B ε₀ ^ 2 * M / s.lamMinus ε₀ B * (X / ε) =
      5 * (s.α ^ 4 * s.ordC κ B ε₀ ^ 2 * M / s.lamMinus ε₀ B * (X / ε)) := by ring
  linarith

/-- The first-moment margin (item `appD:it:fm-margin` of the proof of Theorem
`appD:thm:addsum`): with `Υ^{nest} = c₁{1 + 2|S₀|³/(ε_add n²)}`,
`a - Υ^{nest} ≥ W - log(p - |S₀|) - (φ - 1)log{(p - |S₀|) log n}
  - C₀(|S₀| + log n){ϑ² + (|S₀| + log(np))/n}/ε_add - c₅`.

Status: proved. -/
theorem addMargin (hP : P.PhiHyp s κ B ε₀ r r₃ CF δ n) (h : AddSizes P s n) {εadd : ℕ → ℝ}
    (hε : 0 < εadd n) (hε1 : εadd n ≤ 1 / 2) (hfin : P.phiFinite s κ B ε₀ r CF n)
    (hφ : P.gainExp s κ B ε₀ r CF εadd n ≤ s.phiC2 κ B ε₀ r CF)
    (hΞ : P.Xi n ≤ Real.log (((P.p n : ℝ) - P.s0 n) * Real.log n) + 5)
    (hεb : P.epsB s κ B ε₀ n ≤ s.ordC κ B ε₀ * √(((P.s0 n : ℝ) + Real.log n) / n))
    (hL : s.Lbar (P.θ n) (P.sbar n) B κ ε₀ r ^ 2 ≤
      s.leakC B κ ε₀ r * (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n))
    (hc1 : 0 ≤ s.superC1 B κ ε₀ r) (hc2 : 0 ≤ s.superC2 B κ ε₀ r) :
    P.W s n - Real.log ((P.p n : ℝ) - P.s0 n)
      - (P.gainExp s κ B ε₀ r CF εadd n - 1) *
        Real.log (((P.p n : ℝ) - P.s0 n) * Real.log n)
      - s.addC0 B κ ε₀ r * addComp P s εadd n - s.addC5 B κ ε₀ r CF ≤
    P.addMarg s κ B ε₀ r CF εadd n -
      s.superC1 B κ ε₀ r * (1 + 2 * (P.s0 n : ℝ) ^ 3 / (εadd n * n ^ 2)) := by
  set u := P.addU s κ B ε₀ r CF εadd n
  obtain ⟨hu0, -, hu2, hspec⟩ := addU_spec hP hε hfin
  obtain ⟨-, hψ, -, -, hφ1⟩ := hP.phi_basic hε hfin
  have hψu := hψ u hu0 (addU_spec hP hε hfin).2.1
  set φ := P.gainExp s κ B ε₀ r CF εadd n
  set Ξ := P.Xi n
  have hm : (0 : ℝ) < (P.p n : ℝ) - P.s0 n := by linarith [h.hN]
  have hΞeq : Ξ = 1 + Real.log ((P.p n : ℝ) - P.s0 n) + gainLevel n + 2 := by
    simp only [Ξ, Xi, gainLevel]
    rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
  have hΞ0 : 0 < Ξ := by
    have h1 : 0 ≤ gainLevel n := by
      unfold gainLevel
      exact Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ), h.hlog])
    have h2 : 0 ≤ Real.log ((P.p n : ℝ) - P.s0 n) := Real.log_nonneg h.hN
    linarith
  set L := P.ellG s κ B ε₀ CF εadd n / (2 * u)
  have hLΞ : L * (Ξ + P.psiG s κ B ε₀ r CF n u) ≤ Ξ * φ + 1 := by
    have h1 : L * (Ξ + P.psiG s κ B ε₀ r CF n u) =
        Ξ * (L * (1 + P.psiG s κ B ε₀ r CF n u / Ξ)) := by
      field_simp
    rw [h1]
    have := mul_le_mul_of_nonneg_left hspec hΞ0.le
    have e : Ξ * (φ + 1 / Ξ) = Ξ * φ + 1 := by field_simp
    linarith
  -- the costs
  have hLp := addLp_le (κ := κ) (B := B) (ε₀ := ε₀) (r := r) h hε hL hc2
  have hEg := addEgain_le hP h hε hε1 hfin hεb
  have hcube := h.cube_le
  have hcomp0 := h.comp_nonneg hε
  have hΥ : s.superC1 B κ ε₀ r * (1 + 2 * (P.s0 n : ℝ) ^ 3 / (εadd n * n ^ 2)) ≤
      s.superC1 B κ ε₀ r + 2 * s.superC1 B κ ε₀ r * addComp P s εadd n := by
    have hn : (0 : ℝ) < n := by exact_mod_cast h.hn
    have e : 2 * (P.s0 n : ℝ) ^ 3 / (εadd n * n ^ 2) = 2 * ((P.s0 n : ℝ) ^ 3 / n ^ 2) / εadd n := by
      field_simp
    have h1 : 2 * ((P.s0 n : ℝ) ^ 3 / n ^ 2) / εadd n ≤ 2 * addComp P s εadd n := by
      unfold addComp
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcube hε.le) (by norm_num)
    rw [e]
    nlinarith
  have h2π := addLog2pi
  -- the excess
  have hexc : (φ - 1) * Ξ ≤ (φ - 1) * Real.log (((P.p n : ℝ) - P.s0 n) * Real.log n) +
      5 * s.phiC2 κ B ε₀ r CF := by
    have := mul_le_mul_of_nonneg_left hΞ (by linarith : (0 : ℝ) ≤ φ - 1)
    nlinarith
  -- assembling
  unfold addMarg addWc
  have hmarg : P.ellG s κ B ε₀ CF εadd n / (2 * P.addU s κ B ε₀ r CF εadd n) *
      (P.Xi n + P.psiG s κ B ε₀ r CF n (P.addU s κ B ε₀ r CF εadd n)) ≤ Ξ * φ + 1 := hLΞ
  unfold Scales.addC0 Scales.addC5
  have hΞφ : Ξ * φ = (φ - 1) * Ξ + Ξ := by ring
  rw [hΞeq] at hΞφ
  nlinarith

end Problem

end BayesEIVR
