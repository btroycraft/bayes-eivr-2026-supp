import BayesEIVR.AppA.NestedAux4

/-!
# Tools for the relative nested bound, V: the mean score

Paper: Appendix A, proof of Theorem `appA:thm:nested`, the paragraphs from "It remains to bound
`z`" to the bound `appA:eq:W`.

The score of the added coordinates is `s(b') = -∇_D J_S(b', 0)`; tested against a vector `y` of
the added block it is `-∇J_S(b', 0) · (0, y)`. `core_score` bounds
`|E_{ν_c}[s(b')ᵀy] - ŝᵀy|` by `scoreErr · ‖y‖`, where `scoreErr` collects the terms of
`appA:eq:W`: the realized score bias `‖L̃_D‖` and `‖ŝ‖` times `E‖h‖²`, the operator norm of
`E[hhᵀ]`, `E‖h‖³` and the boundary term.
-/

open MeasureTheory Set Matrix

namespace BayesEIVR

attribute [local fun_prop] Continuous.dotProduct Continuous.matrix_mulVec

/-- A bound on `E[(aᵀh)(cᵀh)]` from a bound on the operator norm of `E[hhᵀ]`. -/
lemma abs_lcMean_mul_le {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} {V : (ι → ℝ) → ℝ}
    (hK : IsCompact K) (hK0 : 0 < volume K) (hV : Continuous V) {b : ι → ℝ} {cop : ℝ}
    (hcop0 : 0 ≤ cop)
    (hcop : ∀ u : ι → ℝ, lcMean K V (fun x ↦ (u ⬝ᵥ (x - b)) ^ 2) ≤ cop * sqNorm u)
    (a c : ι → ℝ) :
    |lcMean K V (fun x ↦ (a ⬝ᵥ (x - b)) * (c ⬝ᵥ (x - b)))|
      ≤ cop * (√(sqNorm a) * √(sqNorm c)) := by
  have h1 := lcMean_mul_sq_le hK hK0 hV (X := fun x ↦ a ⬝ᵥ (x - b))
    (Y := fun x ↦ c ⬝ᵥ (x - b)) (by fun_prop) (by fun_prop)
  have h0 : 0 ≤ lcMean K V (fun x ↦ (c ⬝ᵥ (x - b)) ^ 2) :=
    lcMean_nonneg hK hK0 hV (by fun_prop) fun x _ ↦ sq_nonneg _
  have h2 : lcMean K V (fun x ↦ (a ⬝ᵥ (x - b)) * (c ⬝ᵥ (x - b))) ^ 2
      ≤ (cop * (√(sqNorm a) * √(sqNorm c))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (sqNorm_nonneg _), Real.sq_sqrt (sqNorm_nonneg _)]
    calc _ ≤ _ := h1
      _ ≤ (cop * sqNorm a) * (cop * sqNorm c) :=
          mul_le_mul (hcop a) (hcop c) h0 (mul_nonneg hcop0 (sqNorm_nonneg _))
      _ = _ := by ring
  exact abs_le_of_sq_le_sq h2 (by positivity)

namespace Scales

variable {s : Scales} {n p : ℕ} {D : Data n p} {S' S : Finset (Fin p)}
  {c : S' → ℝ} {r lm lp M3 M4 Bbar Cy Θ : ℝ} {bh : S' → ℝ}

/-- `C₄ = 2ω²B̄(2B̄ + 1) + ω`. -/
noncomputable def nestC4 (s : Scales) (Bbar : ℝ) : ℝ :=
  2 * s.ω ^ 2 * Bbar * (2 * Bbar + 1) + s.ω

/-- The vector `P y` (the `S'D` block of `∇²J_S(b̂_{S'}, 0_D)` applied to `y`). -/
noncomputable def Pvec (s : Scales) (D : Data n p) (h : S' ⊆ S) (bh : S' → ℝ)
    (y : Blk S' S → ℝ) : S' → ℝ :=
  rS h (s.hess D S (pad S bh) *ᵥ padD S' y)

/-- The vector `H_{S'D} y`. -/
noncomputable def cvec (s : Scales) (D : Data n p) (h : S' ⊆ S) (y : Blk S' S → ℝ) : S' → ℝ :=
  rS h (s.H D S *ᵥ padD S' y)

/-- The right side of `appA:eq:W`, in terms of bounds `m₂ ≥ E‖h‖²`, `m₃ ≥ E‖h‖³`,
`c_op ≥ ‖E[hhᵀ]‖_op`, `T_∂/n`, `g₀ ≥ ‖ŝ‖` and `L = ‖L̃_D‖`. -/
noncomputable def scoreErr (s : Scales) (lm lp M4 Bbar Cy m2 m3 cop Tbn g0 L : ℝ) : ℝ :=
  2 * s.ω * (cop * (((1 + s.ω * Bbar ^ 2) * lp + 2 * s.ω * Bbar * g0) * Bbar))
    + nestC4 s Bbar * (1 + s.ω * (Bbar + 1) ^ 2) * (g0 * m2 + lp * m3)
    + Tbn * (lp / lm)
    + 1 / 6 * (nestC3 s lp Bbar Cy * m2) * (L + 2 * s.ω * (Bbar ^ 2 / lm) * g0)
    + 1 / 3 * (cop * (Bbar * (nestC3 s lp Bbar Cy * (lp / lm))))
    + M4 / 6 * m3 * (lp / lm)

namespace NestedHyp

variable (H : s.NestedHyp D S' S c r lm lp M3 M4 Bbar Cy Θ bh)
include H

omit H in
lemma bh_mem (bh : S' → ℝ) (hr : 0 < r) : √(sqNorm (bh - bh)) ≤ r / 2 := by
  simp [sqNorm]; linarith

lemma hess0 (h : S' ⊆ S) (hr : 0 < r) (z : S → ℝ) :
    lm * sqNorm z ≤ z ⬝ᵥ (s.hess D S (pad S bh) *ᵥ z) ∧
      z ⬝ᵥ (s.hess D S (pad S bh) *ᵥ z) ≤ lp * sqNorm z :=
  H.n2_hess _ (H.mem_ball' h (bh_mem bh hr)) z

lemma abs_cross_le (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp) (u : S' → ℝ)
    (y : Blk S' S → ℝ) :
    |pad S u ⬝ᵥ (s.hess D S (pad S bh) *ᵥ padD S' y)| ≤ lp * (√(sqNorm u) * √(sqNorm y)) := by
  have := abs_bilin_le (s.hess_transpose D S (pad S bh))
    (fun z ↦ (mul_nonneg hlm.le (sqNorm_nonneg z)).trans (H.hess0 h hr z).1) hlp.le
    (fun z ↦ (H.hess0 h hr z).2) (pad S u) (padD S' y)
  rwa [sqNorm_pad h, sqNorm_padD h] at this

lemma norm_Pvec_le (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp)
    (y : Blk S' S → ℝ) : √(sqNorm (Pvec s D h bh y)) ≤ lp * √(sqNorm y) := by
  refine sqrt_sqNorm_le_of_dot (by positivity) fun w ↦ ?_
  have := H.abs_cross_le h hr hlm hlp w y
  rw [pad_dot' h] at this
  rw [dotProduct_comm]
  change |w ⬝ᵥ Pvec s D h bh y| ≤ _ at this
  linarith

lemma norm_cvec_le (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp) {g0 : ℝ}
    (hg00 : 0 ≤ g0) (y : Blk S' S → ℝ)
    (hg0 : |s.grad D S (pad S bh) ⬝ᵥ padD S' y| ≤ g0 * √(sqNorm y)) :
    √(sqNorm (cvec s D h y))
      ≤ ((1 + s.ω * Bbar ^ 2) * lp + 2 * s.ω * Bbar * g0) * √(sqNorm y) := by
  have hω := s.ω_pos
  have hB0 := H.Bbar_nonneg
  have hv1 := s.one_le_v bh
  have hvb : s.v bh ≤ 1 + s.ω * Bbar ^ 2 := by
    rw [Scales.v]; nlinarith [H.sqNorm_bh_le]
  refine sqrt_sqNorm_le_of_dot (by positivity) fun w ↦ ?_
  have e : cvec s D h y ⬝ᵥ w = (s.H D S *ᵥ pad S w) ⬝ᵥ padD S' y := by
    rw [← s.dot_H_comm' D S, pad_dot' h, dotProduct_comm]; rfl
  rw [e, s.Hpad_dot_padD D h bh w y]
  have h1 := H.abs_cross_le h hr hlm hlp w y
  have h2 : |bh ⬝ᵥ w| ≤ Bbar * √(sqNorm w) :=
    (abs_dot_le bh w).trans (mul_le_mul_of_nonneg_right H.n1_norm (Real.sqrt_nonneg _))
  set a := pad S w ⬝ᵥ (s.hess D S (pad S bh) *ᵥ padD S' y)
  set g := s.grad D S (pad S bh) ⬝ᵥ padD S' y
  set nw := √(sqNorm w)
  set ny := √(sqNorm y)
  have hnw : 0 ≤ nw := Real.sqrt_nonneg _
  have hny : 0 ≤ ny := Real.sqrt_nonneg _
  have t1 : |s.v bh * a| ≤ (1 + s.ω * Bbar ^ 2) * (lp * (nw * ny)) := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < s.v bh)]
    exact mul_le_mul hvb h1 (abs_nonneg _) (by positivity)
  have t2 : |2 * s.ω * (bh ⬝ᵥ w) * g| ≤ 2 * s.ω * ((Bbar * nw) * (g0 * ny)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * s.ω), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h2 hg0 (abs_nonneg _) (by positivity)) (by positivity)
  have e3 : ((1 + s.ω * Bbar ^ 2) * lp + 2 * s.ω * Bbar * g0) * ny * nw
      = (1 + s.ω * Bbar ^ 2) * (lp * (nw * ny)) + 2 * s.ω * ((Bbar * nw) * (g0 * ny)) := by
    ring
  rw [e3]
  exact (abs_add_le _ _).trans (by linarith)

/-- The second-order remainder of the score on the core. -/
lemma abs_R2_le (hn : 0 < n) (h : S' ⊆ S) (hlm : 0 < lm) {r₁ : ℝ} (hr₁0 : 0 ≤ r₁)
    (hr₁ : r₁ ≤ r / 2) (hr₁1 : r₁ ≤ 1) {g0 : ℝ} {x : S' → ℝ} (hx : x ∈ eball bh r₁)
    (y : Blk S' S → ℝ) (hg0 : |s.grad D S (pad S bh) ⬝ᵥ padD S' y| ≤ g0 * √(sqNorm y)) :
    |(-(s.grad D S (pad S x) ⬝ᵥ padD S' y) + s.grad D S (pad S bh) ⬝ᵥ padD S' y
        + (x - bh) ⬝ᵥ Pvec s D h bh y)
      - 2 * s.ω / s.v bh ^ 2 * ((cvec s D h y ⬝ᵥ (x - bh)) * (bh ⬝ᵥ (x - bh)))|
      ≤ nestC4 s Bbar * (1 + s.ω * (Bbar + 1) ^ 2) * √(sqNorm y)
        * (g0 * sqNorm (x - bh) + lp * √(sqNorm (x - bh)) ^ 3) := by
  have hω := s.ω_pos
  have hB0 := H.Bbar_nonneg
  set ρ := √(sqNorm (x - bh)) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = sqNorm (x - bh) := Real.sq_sqrt (sqNorm_nonneg _)
  have hxr : ρ ≤ r₁ := (sqNorm_le_sq_iff hr₁0).mp hx
  have hx1 : sqNorm (x - bh) ≤ 1 := by
    rw [← hρ2]; nlinarith
  have key := s.score_expansion D h bh hB0 H.sqNorm_bh_le x hx1 y
  rw [pad_dot' h] at key
  have e : (s.H D S *ᵥ pad S (x - bh)) ⬝ᵥ padD S' y = cvec s D h y ⬝ᵥ (x - bh) := by
    rw [← s.dot_H_comm' D S, pad_dot' h, dotProduct_comm]; rfl
  rw [e, mul_assoc] at key
  change |(-(s.grad D S (pad S x) ⬝ᵥ padD S' y) + s.grad D S (pad S bh) ⬝ᵥ padD S' y
        + (x - bh) ⬝ᵥ Pvec s D h bh y)
      - 2 * s.ω / s.v bh ^ 2 * ((cvec s D h y ⬝ᵥ (x - bh)) * (bh ⬝ᵥ (x - bh)))| ≤ _ at key
  refine key.trans ?_
  -- `v(x) ≤ 1 + ω(B̄ + 1)²`
  have hvx : s.v x ≤ 1 + s.ω * (Bbar + 1) ^ 2 := by
    have h1 : √(sqNorm x) ≤ Bbar + 1 := by
      have := sqrt_sqNorm_add_le bh (x - bh)
      rw [add_sub_cancel] at this
      linarith [H.n1_norm]
    have h2 : sqNorm x ≤ (Bbar + 1) ^ 2 := (sqNorm_le_sq_iff (by linarith)).mpr h1
    rw [Scales.v]; nlinarith
  -- `|∇_D J_S(x, 0)ᵀy| ≤ (g₀ + λ₊ρ)‖y‖`
  have hgx : |s.grad D S (pad S x) ⬝ᵥ padD S' y| ≤ (g0 + lp * ρ) * √(sqNorm y) := by
    have h1 := s.grad_increment_le D S hn (pad S bh) (pad S (x - bh)) (padD S' y) (M := lp)
      fun t ht ↦ H.d2_S hn hlm (H.mem_ball h ((sqrt_sqNorm_seg_le _ _ ht).trans (by
        rw [sqNorm_pad h]; linarith)))
    rw [← pad_add, add_sub_cancel, sqNorm_pad h, sqNorm_padD h] at h1
    have h2 := abs_sub_abs_le_abs_sub (s.grad D S (pad S x) ⬝ᵥ padD S' y)
      (s.grad D S (pad S bh) ⬝ᵥ padD S' y)
    have e2 : (g0 + lp * ρ) * √(sqNorm y) = g0 * √(sqNorm y) + lp * (ρ * √(sqNorm y)) := by
      ring
    rw [e2]; linarith
  have hC4 : 0 ≤ nestC4 s Bbar := by unfold nestC4; positivity
  have hv0 : 0 ≤ s.v x := (s.v_pos x).le
  have h3 : s.v x * |s.grad D S (pad S x) ⬝ᵥ padD S' y|
      ≤ (1 + s.ω * (Bbar + 1) ^ 2) * ((g0 + lp * ρ) * √(sqNorm y)) :=
    mul_le_mul hvx hgx (abs_nonneg _) (by positivity)
  calc _ ≤ nestC4 s Bbar * sqNorm (x - bh)
        * ((1 + s.ω * (Bbar + 1) ^ 2) * ((g0 + lp * ρ) * √(sqNorm y))) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg hC4 (sqNorm_nonneg _))
    _ = _ := by rw [← hρ2]; ring

/-- The third-order remainder of `∇J_{S'}` on the core, with the cubic term through `Q₃`. -/
lemma abs_R3_le (hn : 0 < n) (hbh : s.IsMinimizer D S' bh) {r₁ : ℝ} (hr₁0 : 0 ≤ r₁)
    (hr₁ : r₁ ≤ r / 2) {x : S' → ℝ} (hx : x ∈ eball bh r₁) (a : S' → ℝ) :
    |s.grad D S' x ⬝ᵥ a - (x - bh) ⬝ᵥ (s.hess D S' bh *ᵥ a)
      - (1 / 6 * (bh ⬝ᵥ a) * ((x - bh) ⬝ᵥ (s.Q3 D S' bh *ᵥ (x - bh)))
        + 1 / 3 * ((bh ⬝ᵥ (x - bh)) * ((s.Q3 D S' bh *ᵥ a) ⬝ᵥ (x - bh))))|
      ≤ M4 / 6 * (√(sqNorm (x - bh)) ^ 3 * √(sqNorm a)) := by
  have hxr : √(sqNorm (x - bh)) ≤ r₁ := (sqNorm_le_sq_iff hr₁0).mp hx
  have hgrad := s.grad_eq_zero_of_isMinimizer D S' hn hbh
  have h1 := s.grad_taylor3_le D S' hn bh (x - bh) a (M := M4) fun t ht ↦
    H.n3 _ ((sqrt_sqNorm_seg_le bh (x - bh) ht).trans (hxr.trans hr₁))
  rw [add_sub_cancel, hgrad, zero_dotProduct, sub_zero, s.d3_at_min D S' hn hbh] at h1
  have e : s.grad D S' x ⬝ᵥ a - (x - bh) ⬝ᵥ (s.hess D S' bh *ᵥ a)
      - (1 / 6 * (bh ⬝ᵥ a) * ((x - bh) ⬝ᵥ (s.Q3 D S' bh *ᵥ (x - bh)))
        + 1 / 3 * ((bh ⬝ᵥ (x - bh)) * ((s.Q3 D S' bh *ᵥ a) ⬝ᵥ (x - bh))))
      = s.grad D S' x ⬝ᵥ a - (x - bh) ⬝ᵥ (s.hess D S' bh *ᵥ a)
        - 1 / 3 * ((x - bh) ⬝ᵥ (s.Q3 D S' bh *ᵥ (x - bh)) * (bh ⬝ᵥ a)
          + 2 * (bh ⬝ᵥ (x - bh)) * ((x - bh) ⬝ᵥ (s.Q3 D S' bh *ᵥ a))) / 2 := by
    rw [dotProduct_comm (s.Q3 D S' bh *ᵥ a)]; ring
  rw [e]; exact h1

/-- `b̂ᵀ{∇²J_{S'}(b̂)}⁻¹Py` through the realized score bias `L̃_D`. -/
lemma abs_bh_inv_Pvec_le (hn : 0 < n) (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm) {g0 : ℝ}
    (y : Blk S' S → ℝ)
    (hg0 : |s.grad D S (pad S bh) ⬝ᵥ padD S' y| ≤ g0 * √(sqNorm y)) :
    |bh ⬝ᵥ ((s.hess D S' bh)⁻¹ *ᵥ Pvec s D h bh y)|
      ≤ (√(sqNorm (s.Ltilde D S' S bh)) + 2 * s.ω * (Bbar ^ 2 / lm) * g0) * √(sqNorm y) := by
  have hω := s.ω_pos
  have hv1 := s.one_le_v bh
  set A := s.hess D S' bh with hA
  have hAT : Aᵀ = A := s.hess_transpose D S' bh
  have hAb := fun u ↦ (H.hess_S' hn h (bh_mem bh hr) u).1
  have hdet := isUnit_det_of_pd hAT hlm hAb
  have e : bh ⬝ᵥ (A⁻¹ *ᵥ Pvec s D h bh y)
      = pad S (A⁻¹ *ᵥ bh) ⬝ᵥ (s.hess D S (pad S bh) *ᵥ padD S' y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, inv_transpose_of_symm hAT, pad_dot' h]; rfl
  rw [e, s.dot_inv_cross D h bh y]
  set q := bh ⬝ᵥ (A⁻¹ *ᵥ bh) with hq
  have hq0 : 0 ≤ q := inv_psd hAT hlm hAb bh
  have hq1 : q ≤ Bbar ^ 2 / lm :=
    (quad_inv_le hlm hAb hdet bh).trans (div_le_div_of_nonneg_right H.sqNorm_bh_le hlm.le)
  set g := s.grad D S (pad S bh) ⬝ᵥ padD S' y
  set ny := √(sqNorm y)
  have hny : 0 ≤ ny := Real.sqrt_nonneg _
  have t1 : |s.Ltilde D S' S bh ⬝ᵥ y / s.v bh| ≤ √(sqNorm (s.Ltilde D S' S bh)) * ny := by
    rw [abs_div, abs_of_pos (by linarith : 0 < s.v bh)]
    exact (div_le_self (abs_nonneg _) hv1).trans (abs_dot_le _ _)
  have t2 : |2 * s.ω / s.v bh * q * g| ≤ 2 * s.ω * (Bbar ^ 2 / lm) * g0 * ny := by
    rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_pos (by positivity)]
    have h1 : 2 * s.ω / s.v bh ≤ 2 * s.ω := div_le_self (by positivity) hv1
    calc 2 * s.ω / s.v bh * q * |g| ≤ 2 * s.ω * (Bbar ^ 2 / lm) * (g0 * ny) :=
          mul_le_mul (mul_le_mul h1 hq1 hq0 (by positivity)) hg0 (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  calc _ ≤ |s.Ltilde D S' S bh ⬝ᵥ y / s.v bh| + |2 * s.ω / s.v bh * q * g| := abs_sub _ _
    _ ≤ _ := by linarith

omit H in
lemma nestC3_nonneg (hlp : 0 ≤ lp) (hCy : 0 ≤ Cy) : 0 ≤ nestC3 s lp Bbar Cy := by
  have hω := s.ω_pos
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  unfold nestC3 kapBar
  positivity

set_option maxHeartbeats 1000000 in
-- the proof is one long chain of estimates and exceeds the default limit
/-- The bound `appA:eq:W` on the mean-score correction, tested against `y`:
`|E_{ν_c}[s(b')ᵀy] - ŝᵀy| ≤ scoreErr · ‖y‖`. -/
lemma core_score (hn : 0 < n) (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp)
    (hM4 : 0 ≤ M4) (hbh : s.IsMinimizer D S' bh) {r₁ : ℝ} (hr₁0 : 0 < r₁) (hr₁ : r₁ ≤ r / 2)
    (hr₁1 : r₁ ≤ 1) {m2 m3 cop Tbn g0 : ℝ} (hcop0 : 0 ≤ cop) (hT : 0 ≤ Tbn) (hg00 : 0 ≤ g0)
    (hm2 : lcMean (eball bh r₁) (s.Vc D S') (fun x ↦ sqNorm (x - bh)) ≤ m2)
    (hcop : ∀ u : S' → ℝ, lcMean (eball bh r₁) (s.Vc D S') (fun x ↦ (u ⬝ᵥ (x - bh)) ^ 2)
      ≤ cop * sqNorm u)
    (hm3 : lcMean (eball bh r₁) (s.Vc D S') (fun x ↦ √(sqNorm (x - bh)) ^ 3) ≤ m3)
    (hTb : ∀ u : S' → ℝ, |lcMean (eball bh r₁) (s.Vc D S') (fun x ↦ s.grad D S' x ⬝ᵥ u)|
      ≤ Tbn * √(sqNorm u))
    (y : Blk S' S → ℝ) (hg0 : |s.grad D S (pad S bh) ⬝ᵥ padD S' y| ≤ g0 * √(sqNorm y)) :
    |lcMean (eball bh r₁) (s.Vc D S') (fun x ↦ -(s.grad D S (pad S x) ⬝ᵥ padD S' y))
        - -(s.grad D S (pad S bh) ⬝ᵥ padD S' y)|
      ≤ scoreErr s lm lp M4 Bbar Cy m2 m3 cop Tbn g0 (√(sqNorm (s.Ltilde D S' S bh)))
        * √(sqNorm y) := by
  have hω := s.ω_pos
  have hB0 := H.Bbar_nonneg
  have hCy := H.Cy_nonneg hn
  set K := eball bh r₁ with hKdef
  set V := s.Vc D S' with hVdef
  have hK : IsCompact K := isCompact_eball bh r₁
  have hK0 : 0 < volume K := volume_eball_pos bh hr₁0
  have hVc : Continuous V := s.continuous_Vc D S' hn
  set ny := √(sqNorm y) with hny
  have hny0 : 0 ≤ ny := Real.sqrt_nonneg _
  set A := s.hess D S' bh with hA
  have hAT : Aᵀ = A := s.hess_transpose D S' bh
  have hAb := fun u ↦ (H.hess_S' hn h (bh_mem bh hr) u).1
  have hdet := isUnit_det_of_pd hAT hlm hAb
  set Pv := Pvec s D h bh y with hPv
  set cy := cvec s D h y with hcy
  set au := A⁻¹ *ᵥ Pv with hau_def
  have hau : A *ᵥ au = Pv := by
    rw [hau_def, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hPvn := H.norm_Pvec_le h hr hlm hlp y
  have hcyn := H.norm_cvec_le h hr hlm hlp hg00 y hg0
  have haun : √(sqNorm au) ≤ lp / lm * ny := by
    have h1 := sqNorm_inv_mulVec_le hlm hAb hdet Pv
    have h2 : sqNorm Pv ≤ (lp * ny) ^ 2 := (sqNorm_le_sq_iff (by positivity)).mpr hPvn
    have h3 : sqNorm au ≤ (lp / lm * ny) ^ 2 := by
      calc sqNorm au ≤ sqNorm Pv / lm ^ 2 := h1
        _ ≤ (lp * ny) ^ 2 / lm ^ 2 := div_le_div_of_nonneg_right h2 (by positivity)
        _ = _ := by field_simp
    exact (sqNorm_le_sq_iff (by positivity)).mp h3
  set C3 := nestC3 s lp Bbar Cy with hC3
  have hC30 : 0 ≤ C3 := nestC3_nonneg hlp.le hCy
  set C4 := nestC4 s Bbar with hC4
  have hC40 : 0 ≤ C4 := by rw [hC4]; unfold nestC4; positivity
  set vb1 := 1 + s.ω * (Bbar + 1) ^ 2 with hvb1
  have hvb10 : 0 ≤ vb1 := by positivity
  set Q := s.Q3 D S' bh with hQ
  set q3 := Q *ᵥ au with hq3
  have hq3n : √(sqNorm q3) ≤ C3 * √(sqNorm au) := by
    refine sqrt_sqNorm_le_of_dot (by positivity) fun w ↦ ?_
    have := H.abs_Q3_le hn h hr hlp hbh w au
    rw [dotProduct_comm]
    calc _ ≤ _ := this
      _ = _ := by ring
  set κ₁ := 2 * s.ω / s.v bh ^ 2 with hκ₁
  have hv1 := s.one_le_v bh
  have hκ₁0 : 0 ≤ κ₁ := by positivity
  have hκ₁1 : κ₁ ≤ 2 * s.ω := div_le_self (by positivity) (by nlinarith)
  set κ₂ := 1 / 6 * (bh ⬝ᵥ au) with hκ₂
  set L := √(sqNorm (s.Ltilde D S' S bh)) with hL
  have hκ₂b : |κ₂| ≤ 1 / 6 * ((L + 2 * s.ω * (Bbar ^ 2 / lm) * g0) * ny) := by
    rw [hκ₂, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    exact mul_le_mul_of_nonneg_left (H.abs_bh_inv_Pvec_le hn h hr hlm y hg0) (by norm_num)
  set g₀ := s.grad D S (pad S bh) ⬝ᵥ padD S' y with hg₀
  have hcpad : Continuous (pad S : (S' → ℝ) → S → ℝ) := (padL S' S).continuous
  set gS : (S' → ℝ) → ℝ := fun x ↦ s.grad D S (pad S x) ⬝ᵥ padD S' y with hgS
  have hcgS : Continuous gS := ((s.continuous_grad D S).comp hcpad).dotProduct continuous_const
  set X₁ : (S' → ℝ) → ℝ := fun x ↦ (cy ⬝ᵥ (x - bh)) * (bh ⬝ᵥ (x - bh)) with hX₁
  set G : (S' → ℝ) → ℝ := fun x ↦ s.grad D S' x ⬝ᵥ au with hG
  set X₂ : (S' → ℝ) → ℝ := fun x ↦ (x - bh) ⬝ᵥ (Q *ᵥ (x - bh)) with hX₂
  set X₃ : (S' → ℝ) → ℝ := fun x ↦ (bh ⬝ᵥ (x - bh)) * (q3 ⬝ᵥ (x - bh)) with hX₃
  set R₂ : (S' → ℝ) → ℝ := fun x ↦ (-gS x + g₀ + (x - bh) ⬝ᵥ Pv) - κ₁ * X₁ x with hR₂
  set R₃ : (S' → ℝ) → ℝ := fun x ↦ G x - (x - bh) ⬝ᵥ (A *ᵥ au) - (κ₂ * X₂ x + 1 / 3 * X₃ x)
    with hR₃
  have hcX₁ : Continuous X₁ := by rw [hX₁]; fun_prop
  have hcG : Continuous G := (s.continuous_grad D S').dotProduct continuous_const
  have hcX₂ : Continuous X₂ := by rw [hX₂]; fun_prop
  have hcX₃ : Continuous X₃ := by rw [hX₃]; fun_prop
  have hcR₂ : Continuous R₂ :=
    ((hcgS.neg.add continuous_const).add (by fun_prop)).sub (hcX₁.const_mul κ₁)
  have hcR₃ : Continuous R₃ :=
    (hcG.sub (by fun_prop)).sub ((hcX₂.const_mul κ₂).add (hcX₃.const_mul (1 / 3)))
  have hcR : Continuous fun x ↦ R₂ x + R₃ x := hcR₂.add hcR₃
  have hcL1 : Continuous fun x ↦ 0 + κ₁ * X₁ x + (-1) * G x :=
    (continuous_const.add (hcX₁.const_mul κ₁)).add (hcG.const_mul (-1))
  have hcL2 : Continuous fun x ↦ 0 + κ₂ * X₂ x + 1 / 3 * X₃ x :=
    (continuous_const.add (hcX₂.const_mul κ₂)).add (hcX₃.const_mul (1 / 3))
  have e1 : (fun x ↦ -(s.grad D S (pad S x) ⬝ᵥ padD S' y))
      = fun x ↦ (-g₀) + ((R₂ x + R₃ x) + ((0 + κ₁ * X₁ x + (-1) * G x)
        + (0 + κ₂ * X₂ x + 1 / 3 * X₃ x))) := by
    funext x
    simp only [hR₂, hR₃, hgS]
    rw [hau]; ring
  have hE : lcMean K V (fun x ↦ -(s.grad D S (pad S x) ⬝ᵥ padD S' y)) - -g₀
      = lcMean K V (fun x ↦ R₂ x + R₃ x) + ((κ₁ * lcMean K V X₁ - lcMean K V G)
        + (κ₂ * lcMean K V X₂ + 1 / 3 * lcMean K V X₃)) := by
    have a0 : lcMean K V (fun _ ↦ -g₀) = -g₀ := lcMean_const hK hK0 hVc (-g₀)
    have a1 : lcMean K V (fun x ↦ (-g₀) + ((R₂ x + R₃ x) + ((0 + κ₁ * X₁ x + (-1) * G x)
          + (0 + κ₂ * X₂ x + 1 / 3 * X₃ x))))
        = lcMean K V (fun _ ↦ -g₀) + lcMean K V (fun x ↦ (R₂ x + R₃ x)
          + ((0 + κ₁ * X₁ x + (-1) * G x) + (0 + κ₂ * X₂ x + 1 / 3 * X₃ x))) :=
      lcMean_add hK hK0 hVc continuous_const (hcR.add (hcL1.add hcL2))
    have a2 : lcMean K V (fun x ↦ (R₂ x + R₃ x)
          + ((0 + κ₁ * X₁ x + (-1) * G x) + (0 + κ₂ * X₂ x + 1 / 3 * X₃ x)))
        = lcMean K V (fun x ↦ R₂ x + R₃ x) + lcMean K V (fun x ↦
          (0 + κ₁ * X₁ x + (-1) * G x) + (0 + κ₂ * X₂ x + 1 / 3 * X₃ x)) :=
      lcMean_add hK hK0 hVc hcR (hcL1.add hcL2)
    have a3 : lcMean K V (fun x ↦
          (0 + κ₁ * X₁ x + (-1) * G x) + (0 + κ₂ * X₂ x + 1 / 3 * X₃ x))
        = lcMean K V (fun x ↦ 0 + κ₁ * X₁ x + (-1) * G x)
          + lcMean K V (fun x ↦ 0 + κ₂ * X₂ x + 1 / 3 * X₃ x) :=
      lcMean_add hK hK0 hVc hcL1 hcL2
    have a4 : lcMean K V (fun x ↦ 0 + κ₁ * X₁ x + (-1) * G x)
        = 0 + κ₁ * lcMean K V X₁ + (-1) * lcMean K V G := lcMean_lin hK hK0 hVc hcX₁ hcG _ _ _
    have a5 : lcMean K V (fun x ↦ 0 + κ₂ * X₂ x + 1 / 3 * X₃ x)
        = 0 + κ₂ * lcMean K V X₂ + 1 / 3 * lcMean K V X₃ :=
      lcMean_lin hK hK0 hVc hcX₂ hcX₃ _ _ _
    rw [e1, a1, a0, a2, a3, a4, a5]
    ring
  rw [hE]
  -- bounds on the pieces
  have hm20 : 0 ≤ lcMean K V (fun x ↦ sqNorm (x - bh)) :=
    lcMean_nonneg hK hK0 hVc (by fun_prop) fun x _ ↦ sqNorm_nonneg _
  have hm30 : 0 ≤ lcMean K V (fun x ↦ √(sqNorm (x - bh)) ^ 3) :=
    lcMean_nonneg hK hK0 hVc (by fun_prop) fun x _ ↦ by positivity
  set aa := C4 * vb1 * ny * g0 with haa
  set bb := C4 * vb1 * ny * lp + M4 / 6 * √(sqNorm au) with hbb
  have haa0 : 0 ≤ aa := by positivity
  have hbb0 : 0 ≤ bb := by positivity
  have hR : |lcMean K V (fun x ↦ R₂ x + R₃ x)| ≤ aa * m2 + bb * m3 := by
    have h1 := lcMean_abs_le hK hVc (f := fun x ↦ R₂ x + R₃ x)
      (g := fun x ↦ 0 + aa * sqNorm (x - bh) + bb * √(sqNorm (x - bh)) ^ 3) hcR
      (by fun_prop) fun x hx ↦ by
        have h2 := H.abs_R2_le hn h hlm hr₁0.le hr₁ hr₁1 hx y hg0
        have h3 := H.abs_R3_le hn hbh hr₁0.le hr₁ hx au
        have h4 := abs_add_le (R₂ x) (R₃ x)
        have e : 0 + aa * sqNorm (x - bh) + bb * √(sqNorm (x - bh)) ^ 3
            = C4 * vb1 * ny * (g0 * sqNorm (x - bh) + lp * √(sqNorm (x - bh)) ^ 3)
              + M4 / 6 * (√(sqNorm (x - bh)) ^ 3 * √(sqNorm au)) := by
          rw [haa, hbb]; ring
        rw [e]
        exact h4.trans (add_le_add h2 h3)
    rw [lcMean_lin hK hK0 hVc (by fun_prop) (by fun_prop)] at h1
    have h5 := mul_le_mul_of_nonneg_left hm2 haa0
    have h6 := mul_le_mul_of_nonneg_left hm3 hbb0
    linarith
  have hX1 : |lcMean K V X₁| ≤ cop * (√(sqNorm cy) * √(sqNorm bh)) :=
    abs_lcMean_mul_le hK hK0 hVc hcop0 hcop cy bh
  have hGb : |lcMean K V G| ≤ Tbn * √(sqNorm au) := hTb au
  have hX2 : |lcMean K V X₂| ≤ C3 * m2 := by
    have h1 := lcMean_abs_le hK hVc (f := X₂)
      (g := fun x ↦ 0 + C3 * sqNorm (x - bh) + 0 * sqNorm (x - bh)) hcX₂ (by fun_prop)
      fun x _ ↦ by
        have := H.abs_Q3_le hn h hr hlp hbh (x - bh) (x - bh)
        rw [Real.mul_self_sqrt (sqNorm_nonneg _)] at this
        simp only [hX₂]; linarith
    rw [lcMean_lin hK hK0 hVc (by fun_prop) (by fun_prop)] at h1
    have := mul_le_mul_of_nonneg_left hm2 hC30
    linarith
  have hX3 : |lcMean K V X₃| ≤ cop * (√(sqNorm bh) * √(sqNorm q3)) :=
    abs_lcMean_mul_le hK hK0 hVc hcop0 hcop bh q3
  have hm2' : 0 ≤ m2 := hm20.trans hm2
  have hm3' : 0 ≤ m3 := hm30.trans hm3
  have hbhn : √(sqNorm bh) ≤ Bbar := H.n1_norm
  set Cl := (1 + s.ω * Bbar ^ 2) * lp + 2 * s.ω * Bbar * g0 with hCl
  have hCl0 : 0 ≤ Cl := by positivity
  -- the six terms
  have T1 : |κ₁ * lcMean K V X₁| ≤ 2 * s.ω * (cop * (Cl * Bbar)) * ny := by
    rw [abs_mul, abs_of_nonneg hκ₁0]
    have h1 : cop * (√(sqNorm cy) * √(sqNorm bh)) ≤ cop * ((Cl * ny) * Bbar) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hcyn hbhn (Real.sqrt_nonneg _) (by positivity))
        hcop0
    calc κ₁ * |lcMean K V X₁| ≤ 2 * s.ω * (cop * ((Cl * ny) * Bbar)) :=
          mul_le_mul hκ₁1 (hX1.trans h1) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have T3 : |lcMean K V G| ≤ Tbn * (lp / lm) * ny := by
    calc _ ≤ Tbn * √(sqNorm au) := hGb
      _ ≤ Tbn * (lp / lm * ny) := mul_le_mul_of_nonneg_left haun hT
      _ = _ := by ring
  have T4 : |κ₂ * lcMean K V X₂|
      ≤ 1 / 6 * (C3 * m2) * (L + 2 * s.ω * (Bbar ^ 2 / lm) * g0) * ny := by
    rw [abs_mul]
    calc |κ₂| * |lcMean K V X₂|
        ≤ (1 / 6 * ((L + 2 * s.ω * (Bbar ^ 2 / lm) * g0) * ny)) * (C3 * m2) :=
          mul_le_mul hκ₂b hX2 (abs_nonneg _) ((abs_nonneg _).trans hκ₂b)
      _ = _ := by ring
  have T5 : |1 / 3 * lcMean K V X₃| ≤ 1 / 3 * (cop * (Bbar * (C3 * (lp / lm)))) * ny := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    have h1 : √(sqNorm q3) ≤ C3 * (lp / lm * ny) :=
      hq3n.trans (mul_le_mul_of_nonneg_left haun hC30)
    have h2 : cop * (√(sqNorm bh) * √(sqNorm q3)) ≤ cop * (Bbar * (C3 * (lp / lm * ny))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hbhn h1 (Real.sqrt_nonneg _) hB0) hcop0
    calc 1 / 3 * |lcMean K V X₃| ≤ 1 / 3 * (cop * (Bbar * (C3 * (lp / lm * ny)))) :=
          mul_le_mul_of_nonneg_left (hX3.trans h2) (by norm_num)
      _ = _ := by ring
  have T26 : aa * m2 + bb * m3
      ≤ C4 * vb1 * (g0 * m2 + lp * m3) * ny + M4 / 6 * m3 * (lp / lm) * ny := by
    have h1 : M4 / 6 * √(sqNorm au) * m3 ≤ M4 / 6 * (lp / lm * ny) * m3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haun (by positivity)) hm3'
    rw [haa, hbb]
    linarith
  have habs : ∀ a b c d e : ℝ, |a + ((b - c) + (d + e))| ≤ |a| + |b| + |c| + |d| + |e| := by
    intro a b c d e
    have h1 := abs_add_le a ((b - c) + (d + e))
    have h2 := abs_add_le (b - c) (d + e)
    have h3 := abs_sub b c
    have h4 := abs_add_le d e
    linarith
  have e : scoreErr s lm lp M4 Bbar Cy m2 m3 cop Tbn g0 L * ny
      = 2 * s.ω * (cop * (Cl * Bbar)) * ny
        + (C4 * vb1 * (g0 * m2 + lp * m3) * ny + M4 / 6 * m3 * (lp / lm) * ny)
        + Tbn * (lp / lm) * ny
        + 1 / 6 * (C3 * m2) * (L + 2 * s.ω * (Bbar ^ 2 / lm) * g0) * ny
        + 1 / 3 * (cop * (Bbar * (C3 * (lp / lm)))) * ny := by
    unfold scoreErr; ring
  rw [e]
  exact (habs _ _ _ _ _).trans (by linarith)

end NestedHyp

end Scales

end BayesEIVR
