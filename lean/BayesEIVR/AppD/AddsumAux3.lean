import BayesEIVR.AppD.AddsumAux2

/-!
# The addition sum: the curvature of the supermodel criterion at the padded fit

Paper: Appendix D (`app:supermodels`), proof of Theorem `appD:thm:addsum`, item
`appD:it:base-quad`.

The paper bounds the Schur complement `v(b̂){(∇²J_U(b̂_{S₀}, 0_A)⁻¹)_{AA}}⁻¹ ⪰ D̂_A`,
`D̂_A = α²G_{AA} + d̂I`. Here the equivalent quadratic-form statement is proved directly
(`addBlock`): for every `l = (a, d)` on `U = S₀ ∪ A`,
`lᵀ∇²J_U(b̂_{S₀}, 0_A)l ≥ (α²dᵀG_{AA}d + d̂‖d‖²)/v(b̂_{S₀})`; the cross block is absorbed by the
curvature `λ₋` of the `S₀S₀` block, which is the content of the Schur complement bound. No matrix
inverse is used.
-/

open MeasureTheory Matrix Filter

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ}

set_option maxHeartbeats 1000000 in
-- the block expansion of the quadratic form
/-- The curvature of `J_U` at the padded fit `(b̂_{S₀}, 0_A)` (item `appD:it:base-quad` of the
proof of Theorem `appD:thm:addsum`, in quadratic-form form). Let `x₀ = pad b̂`,
`H₀ = ∇²J_U(x₀)`, `l = (a, d)` with `a = l_{S₀}`, `d = l_A`. Assume `H₀ ⪰ λI`, the cross bound
`|(a, 0)ᵀH_U(0, d)| ≤ c_H‖a‖‖d‖`, the block bound `(0, d)ᵀH_U(0, d) ≥ α²dᵀG_A d + (αω - ωe)‖d‖²`,
`‖b̂‖ ≤ B̄`, `‖∇J_U(x₀)‖ ≤ G₀` and `(c_H + 2ωB̄G₀)² ≤ λe_ϑ`. Then
`lᵀH₀l ≥ (α²dᵀG_A d + {αω + ω(1 - r_{S₀}(b̂)/v(b̂)) - ωe - e_ϑ}‖d‖²)/v(b̂)`.

Status: proved. -/
theorem addBlock (D : Data n p) (hn : 0 < n) {S0 U : Finset (Fin p)} (hSU : S0 ⊆ U)
    (bh : S0 → ℝ) (GA : Matrix (Blk S0 U) (Blk S0 U) ℝ) {lm cH e eθ Bb G0 : ℝ} (hlm : 0 < lm)
    (hcH : 0 ≤ cH) (hBb : 0 ≤ Bb) (hG0 : 0 ≤ G0)
    (hSS : ∀ z : U → ℝ, lm * sqNorm z ≤ z ⬝ᵥ (s.hess D U (pad U bh) *ᵥ z))
    (hcross : ∀ (a : S0 → ℝ) (d : Blk S0 U → ℝ),
      |pad U a ⬝ᵥ (s.H D U *ᵥ padD S0 d)| ≤ cH * √(sqNorm a) * √(sqNorm d))
    (hAA : ∀ d : Blk S0 U → ℝ, s.α ^ 2 * (d ⬝ᵥ (GA *ᵥ d)) + (s.α * s.ω - s.ω * e) * sqNorm d ≤
      padD S0 d ⬝ᵥ (s.H D U *ᵥ padD S0 d))
    (hb : √(sqNorm bh) ≤ Bb) (hg : √(sqNorm (s.grad D U (pad U bh))) ≤ G0)
    (hθ : (cH + 2 * s.ω * Bb * G0) ^ 2 ≤ lm * eθ) (l : U → ℝ) :
    (s.α ^ 2 * (rD S0 l ⬝ᵥ (GA *ᵥ rD S0 l)) +
        (s.α * s.ω + s.ω * (1 - s.r D S0 bh / s.v bh) - s.ω * e - eθ) * sqNorm (rD S0 l)) /
      s.v bh ≤ l ⬝ᵥ (s.hess D U (pad U bh) *ᵥ l) := by
  set a := rS hSU l
  set d := rD S0 l
  set x0 := pad U bh
  set M := s.hess D U x0
  set v := s.v bh
  have hv1 : 1 ≤ v := s.one_le_v bh
  have hv0 : 0 < v := by linarith
  have hvx : s.v x0 = v := s.v_pad hSU bh
  have hl : l = pad U a + padD S0 d := by
    funext j
    by_cases hj : (j : Fin p) ∈ S0
    · simp [a, d, pad, padD, join, rS, hj]
    · simp [a, d, pad, padD, join, rD, hj]
  -- expansion of the quadratic form
  have hexp : l ⬝ᵥ (M *ᵥ l) = pad U a ⬝ᵥ (M *ᵥ pad U a) + 2 * (pad U a ⬝ᵥ (M *ᵥ padD S0 d))
      + padD S0 d ⬝ᵥ (M *ᵥ padD S0 d) := by
    rw [hl]
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [s.hess_symm_dot D U x0 (padD S0 d) (pad U a)]
    ring
  -- orthogonality facts
  have h0 : x0 ⬝ᵥ padD S0 d = 0 := pad_dot_padD hSU bh d
  have h0' : padD S0 d ⬝ᵥ x0 = 0 := by rw [dotProduct_comm]; exact h0
  have hpp : pad U a ⬝ᵥ padD S0 d = 0 := pad_dot_padD hSU a d
  have hax : pad U a ⬝ᵥ x0 = a ⬝ᵥ bh := pad_dot_pad hSU a bh
  -- the vector `w = H x₀ - g`
  have hw : (s.H D U *ᵥ x0 - s.g D U) ⬝ᵥ padD S0 d =
      v * (rD S0 (s.grad D U x0) ⬝ᵥ d) := by
    have e1 : s.H D U *ᵥ x0 - s.g D U = s.v x0 • s.grad D U x0 - s.κ D U x0 • x0 := by
      simp only [grad, smul_smul, mul_inv_cancel₀ (s.v_pos x0).ne', one_smul]
      abel
    rw [e1, sub_dotProduct, smul_dotProduct, smul_dotProduct, h0, smul_eq_mul, smul_eq_mul,
      mul_zero, sub_zero, dot_padD hSU, hvx]
  -- the cross term
  have hcr : pad U a ⬝ᵥ (M *ᵥ padD S0 d) = v⁻¹ * (pad U a ⬝ᵥ (s.H D U *ᵥ padD S0 d))
      - 2 * s.ω / v * (a ⬝ᵥ bh) * (rD S0 (s.grad D U x0) ⬝ᵥ d) := by
    rw [s.addHess_dot D U x0, hpp, hax, hw, h0, hvx]
    field_simp
    ring
  -- the `AA` term
  have hdd : padD S0 d ⬝ᵥ padD S0 d = sqNorm d := by
    rw [← sqNorm_eq_dot, sqNorm_padD hSU]
  have haa : padD S0 d ⬝ᵥ (M *ᵥ padD S0 d) = v⁻¹ * (padD S0 d ⬝ᵥ (s.H D U *ᵥ padD S0 d)
      + s.κ D S0 bh * sqNorm d) := by
    rw [s.addHess_dot D U x0, h0, h0', hdd, hvx, s.κ_pad D hSU]
    ring
  -- bounds
  have hκ : s.ω * (1 - s.r D S0 bh / v) ≤ s.κ D S0 bh := by
    unfold κ
    have := s.σ_pos; have := s.τβ_pos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : 0 ≤ s.v bh / (n * s.σ ^ 2 * s.τβ ^ 2) := by positivity
    linarith
  have hSSa := hSS (pad U a)
  rw [sqNorm_pad hSU] at hSSa
  set A' := √(sqNorm a)
  set Dd := √(sqNorm d)
  have hA'0 : 0 ≤ A' := Real.sqrt_nonneg _
  have hDd0 : 0 ≤ Dd := Real.sqrt_nonneg _
  have hA'2 : sqNorm a = A' ^ 2 := (Real.sq_sqrt (sqNorm_nonneg _)).symm
  have hDd2 : sqNorm d = Dd ^ 2 := (Real.sq_sqrt (sqNorm_nonneg _)).symm
  have hab : |a ⬝ᵥ bh| ≤ A' * Bb :=
    (abs_dot_le a bh).trans (mul_le_mul_of_nonneg_left hb hA'0)
  have hgd : |rD S0 (s.grad D U x0) ⬝ᵥ d| ≤ G0 * Dd := by
    refine (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right ?_ hDd0)
    exact (Real.sqrt_le_sqrt (sqNorm_rD_le hSU _)).trans hg
  have hX := hcross a d
  set X := pad U a ⬝ᵥ (s.H D U *ᵥ padD S0 d)
  set Y := padD S0 d ⬝ᵥ (s.H D U *ᵥ padD S0 d)
  set c := cH + 2 * s.ω * Bb * G0
  have hω := s.ω_pos
  -- `|cross| ≤ c‖a‖‖d‖/v`
  have hcross' : |pad U a ⬝ᵥ (M *ᵥ padD S0 d)| ≤ c * A' * Dd / v := by
    rw [hcr]
    have t1 : |v⁻¹ * X| ≤ v⁻¹ * (cH * A' * Dd) := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hv0)]
      exact mul_le_mul_of_nonneg_left hX (inv_pos.2 hv0).le
    have t2 : |2 * s.ω / v * (a ⬝ᵥ bh) * (rD S0 (s.grad D U x0) ⬝ᵥ d)| ≤
        2 * s.ω / v * (A' * Bb) * (G0 * Dd) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * s.ω / v)]
      gcongr
    calc |v⁻¹ * X - 2 * s.ω / v * (a ⬝ᵥ bh) * (rD S0 (s.grad D U x0) ⬝ᵥ d)|
        ≤ |v⁻¹ * X| + |2 * s.ω / v * (a ⬝ᵥ bh) * (rD S0 (s.grad D U x0) ⬝ᵥ d)| :=
          abs_sub _ _
      _ ≤ v⁻¹ * (cH * A' * Dd) + 2 * s.ω / v * (A' * Bb) * (G0 * Dd) := add_le_add t1 t2
      _ = c * A' * Dd / v := by simp only [c]; field_simp
  -- combine
  have hc0 : 0 ≤ c := by simp only [c]; positivity
  have key1 : 0 ≤ lm * A' ^ 2 - 2 * c * A' * Dd + eθ * Dd ^ 2 := by
    have h1 := sq_nonneg (lm * A' - c * Dd)
    have h2 := mul_nonneg (sub_nonneg.2 hθ) (sq_nonneg Dd)
    have h3 : 0 ≤ lm * (lm * A' ^ 2 - 2 * c * A' * Dd + eθ * Dd ^ 2) := by nlinarith
    exact (mul_nonneg_iff_of_pos_left hlm).1 h3
  set P := pad U a ⬝ᵥ (M *ᵥ pad U a)
  set C := pad U a ⬝ᵥ (M *ᵥ padD S0 d)
  have hAAd := hAA d
  rw [hexp, haa]
  have hcabs := (abs_le.1 hcross').1
  have hY : s.α ^ 2 * (d ⬝ᵥ (GA *ᵥ d)) + (s.α * s.ω - s.ω * e) * Dd ^ 2
      + s.ω * (1 - s.r D S0 bh / v) * Dd ^ 2 ≤ Y + s.κ D S0 bh * Dd ^ 2 := by
    rw [hDd2] at hAAd
    have := mul_le_mul_of_nonneg_right hκ (sq_nonneg Dd)
    linarith
  rw [hDd2, div_le_iff₀ hv0]
  have hinv : v⁻¹ * (Y + s.κ D S0 bh * Dd ^ 2) * v = Y + s.κ D S0 bh * Dd ^ 2 := by
    field_simp
  have hsplit : (P + 2 * C + v⁻¹ * (Y + s.κ D S0 bh * Dd ^ 2)) * v =
      P * v + 2 * (C * v) + (Y + s.κ D S0 bh * Dd ^ 2) := by
    rw [add_mul, hinv]; ring
  have k4a : lm * A' ^ 2 * v ≤ P * v := by
    rw [hA'2] at hSSa
    exact mul_le_mul_of_nonneg_right hSSa hv0.le
  have k4b : lm * A' ^ 2 ≤ lm * A' ^ 2 * v := by
    exact le_mul_of_one_le_right (mul_nonneg hlm.le (sq_nonneg A')) hv1
  have k5 : -(c * A' * Dd) ≤ C * v := by
    have := mul_le_mul_of_nonneg_right hcabs hv0.le
    rwa [neg_mul, div_mul_cancel₀ _ hv0.ne'] at this
  rw [hsplit]
  linarith [k4a, k4b, k5, hY, key1]

end Scales

end BayesEIVR
