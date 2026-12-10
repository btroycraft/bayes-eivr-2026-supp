import BayesEIVR.AppA.OmitAux5

/-!
# Tools for the omission comparison, VI: the score bias along the path

Paper: Appendix A, proof of Theorem `appA:thm:omit`, the step "We turn to the score bias along
the path" with display `appA:eq:om-wt`, and the bound on `𝐇_db y` used for the mean functional.

For a point `x` of the ball `‖x - b̂_U‖ ≤ r/2`, `ζ(x) = 𝐇_db(x){𝐇_bb(x)}⁻¹x_b`, tested against
`u ∈ ℝ^O`, is `zetaDot h x u`. `zeta_lip` is its Lipschitz bound, `zeta_x1` its value at
`x₁ = (b̂_S, 0)` through the omission score bias `L̃_O` (`Ltilde`, `appA:eq:leakom`), `W_bound` the
first bound of `appA:eq:om-wt` (tested against `u`), `abs_g_le` the second, and `cross_bound` the
bound `‖𝐇_db y‖ ≤ (‖H_{OS}‖_op + C₁₅‖d̂_S‖)‖y‖`.

Departure. Distances to `b̂_U` along the path are bounded by `(λ₊/λ₋)‖d̂_S‖` (the paper has
`C₁‖d̂_S‖`, `C₁ = (1 + λ₊/λ₋)^{1/2}`), which changes `C₆` and `C₁₅` by constant factors.
-/

open MeasureTheory Set Matrix

namespace BayesEIVR

namespace Scales

/-- `ζ(x)ᵀu` with `ζ(x) = 𝐇_db(x){𝐇_bb(x)}⁻¹x_b` (the step on the score bias along the path in the
proof of `appA:thm:omit`). -/
noncomputable def zetaDot (s : Scales) {n p : ℕ} (D : Data n p) {S U : Finset (Fin p)}
    (h : S ⊆ U) (x : U → ℝ) (u : Blk S U → ℝ) : ℝ :=
  pad U ((subS h (s.hess D U x))⁻¹ *ᵥ rS h x) ⬝ᵥ (s.hess D U x *ᵥ padD S u)

/-- The Lipschitz constant of `ζ`: `(1 + λ₊/λ₋)M₃B_r/λ₋ + λ₊/λ₋`. -/
noncomputable def omLz (r lm lp M3 Bbar : ℝ) : ℝ :=
  (1 + lp / lm) * M3 * omBr r Bbar / lm + lp / lm

/-- `C₆ = 2ωB_r²λ₊C₁/λ₋ + 2C₁L_ζ` with `C₁ = λ₊/λ₋`. -/
noncomputable def omC6 (s : Scales) (r lm lp M3 Bbar : ℝ) : ℝ :=
  2 * s.ω * (omBr r Bbar ^ 2 / lm) * (lp * (lp / lm)) + 2 * (lp / lm) * omLz r lm lp M3 Bbar

/-- `C₁₅ = (2ωλ₊C₁ + C₇)B_r` with `C₁ = λ₊/λ₋`. -/
noncomputable def omC15 (s : Scales) (r lm lp Bbar : ℝ) : ℝ :=
  (2 * s.ω * (lp * (lp / lm)) + omC7 s) * omBr r Bbar

variable {s : Scales} {n p : ℕ} {D : Data n p} {S U : Finset (Fin p)}
  {c : U → ℝ} {r lm lp M3 Bbar Cy Θ : ℝ} {bhU : U → ℝ}

namespace OmitHyp

variable (H : s.OmitHyp D U c r lm lp M3 Bbar Cy Θ bhU)
include H

lemma hbb_bounds (h : S ⊆ U) {x : U → ℝ} (hx : √(sqNorm (x - bhU)) ≤ r / 2) (a : S → ℝ) :
    lm * sqNorm a ≤ a ⬝ᵥ (subS h (s.hess D U x) *ᵥ a) ∧
      a ⬝ᵥ (subS h (s.hess D U x) *ᵥ a) ≤ lp * sqNorm a :=
  subS_bounds h (H.o2_hess x (H.mem_ball hx)) a

/-- `|wᵀ∇²J_U(x)z| ≤ λ₊‖w‖‖z‖` on the ball. -/
lemma abs_hess_le (hlm : 0 < lm) (hlp : 0 < lp) {x : U → ℝ}
    (hx : √(sqNorm (x - bhU)) ≤ r / 2) (w z : U → ℝ) :
    |w ⬝ᵥ (s.hess D U x *ᵥ z)| ≤ lp * (√(sqNorm w) * √(sqNorm z)) :=
  abs_bilin_le (s.hess_transpose D U x)
    (fun y ↦ (mul_nonneg hlm.le (sqNorm_nonneg y)).trans (H.o2_hess x (H.mem_ball hx) y).1)
    hlp.le (fun y ↦ (H.o2_hess x (H.mem_ball hx) y).2) w z

/-- The increment of the Hessian between two points of the ball. -/
lemma abs_hess_incr_le (hn : 0 < n) (hr : 0 < r) {x x' : U → ℝ}
    (hx : √(sqNorm (x - bhU)) ≤ r / 2) (hx' : √(sqNorm (x' - bhU)) ≤ r / 2) (w z : U → ℝ) :
    |w ⬝ᵥ (s.hess D U x *ᵥ z) - w ⬝ᵥ (s.hess D U x' *ᵥ z)|
      ≤ M3 * (√(sqNorm (x - x')) * (√(sqNorm w) * √(sqNorm z))) := by
  have hxe : x ∈ eball c r := (mem_eball_sqrt hr).mpr (H.mem_ball hx)
  have hxe' : x' ∈ eball c r := (mem_eball_sqrt hr).mpr (H.mem_ball hx')
  have := s.hess_increment_le D U hn x' (x - x') w z (M := M3) fun t ht ↦
    H.o2_d3 _ ((mem_eball_sqrt hr).mp (seg_mem_eball hxe' hxe ht))
  rwa [add_sub_cancel] at this

/-- `ζ` is Lipschitz on the ball `‖x - b̂_U‖ ≤ r/2` with constant
`(1 + λ₊/λ₋)M₃B_r/λ₋ + λ₊/λ₋` (the step on the score bias along the path in the proof of
`appA:thm:omit`). -/
lemma zeta_lip (hn : 0 < n) (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp) (hM3 : 0 ≤ M3)
    (h : S ⊆ U) {x x' : U → ℝ} (hx : √(sqNorm (x - bhU)) ≤ r / 2)
    (hx' : √(sqNorm (x' - bhU)) ≤ r / 2) (u : Blk S U → ℝ) :
    |zetaDot s D h x u - zetaDot s D h x' u|
      ≤ omLz r lm lp M3 Bbar * (√(sqNorm (x - x')) * √(sqNorm u)) := by
  have hB0 := H.omBr_nonneg hr
  set M := subS h (s.hess D U x) with hM
  set M' := subS h (s.hess D U x') with hM'
  have hMT : Mᵀ = M := subS_transpose h (s.hess_transpose D U x)
  have hMT' : M'ᵀ = M' := subS_transpose h (s.hess_transpose D U x')
  have hMlo := fun a ↦ (H.hbb_bounds h hx a).1
  have hMlo' := fun a ↦ (H.hbb_bounds h hx' a).1
  have hdet := isUnit_det_of_pd hMT hlm hMlo
  have hdet' := isUnit_det_of_pd hMT' hlm hMlo'
  set y := M⁻¹ *ᵥ rS h x with hy
  set y' := M'⁻¹ *ᵥ rS h x' with hy'
  set ν := √(sqNorm (x - x')) with hν
  set un := √(sqNorm u) with hun
  have hν0 : 0 ≤ ν := Real.sqrt_nonneg _
  have hun0 : 0 ≤ un := Real.sqrt_nonneg _
  obtain ⟨hxB', -, -, -, -⟩ := H.ball_bounds hn hr hlp hx'
  have hbn' : √(sqNorm (rS h x')) ≤ omBr r Bbar :=
    (Real.sqrt_le_sqrt (sqNorm_rS_le h x')).trans hxB'
  have hyn' : √(sqNorm y') ≤ omBr r Bbar / lm :=
    (sqrt_sqNorm_inv_mulVec_le hMT' hlm hMlo' _).trans (div_le_div_of_nonneg_right hbn' hlm.le)
  have hyn0' : 0 ≤ √(sqNorm y') := Real.sqrt_nonneg _
  -- `(M' - M) y'`
  have hΔ : √(sqNorm ((M' - M) *ᵥ y')) ≤ M3 * (ν * √(sqNorm y')) := by
    refine sqrt_sqNorm_le_of_dot (by positivity) fun w ↦ ?_
    rw [dotProduct_comm, sub_mulVec, dotProduct_sub, hM, hM', dot_subS, dot_subS, abs_sub_comm]
    have := H.abs_hess_incr_le hn hr hx hx' (pad U w) (pad U y')
    rw [sqNorm_pad h, sqNorm_pad h] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hyy : y - y' = M⁻¹ *ᵥ (rS h x - rS h x') + M⁻¹ *ᵥ ((M' - M) *ᵥ y') := by
    rw [sub_mulVec, mulVec_sub, mulVec_sub, hy', mulVec_inv_mulVec hdet', ← hy',
      inv_mulVec_mulVec hdet, hy]
    abel
  have hbb : √(sqNorm (rS h x - rS h x')) ≤ ν := by
    have e : rS h x - rS h x' = rS h (x - x') := rfl
    rw [e]; exact Real.sqrt_le_sqrt (sqNorm_rS_le h _)
  have hyyn : √(sqNorm (y - y')) ≤ ν / lm + M3 * (ν * (omBr r Bbar / lm)) / lm := by
    rw [hyy]
    refine (sqrt_sqNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (sqrt_sqNorm_inv_mulVec_le hMT hlm hMlo _).trans
        (div_le_div_of_nonneg_right hbb hlm.le)
    · refine (sqrt_sqNorm_inv_mulVec_le hMT hlm hMlo _).trans
        (div_le_div_of_nonneg_right (hΔ.trans ?_) hlm.le)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyn' hν0) hM3
  -- split the difference
  have hsplit : zetaDot s D h x u - zetaDot s D h x' u
      = pad U (y - y') ⬝ᵥ (s.hess D U x *ᵥ padD S u)
        + (pad U y' ⬝ᵥ (s.hess D U x *ᵥ padD S u)
          - pad U y' ⬝ᵥ (s.hess D U x' *ᵥ padD S u)) := by
    simp only [zetaDot, pad_sub, sub_dotProduct]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have t1 := H.abs_hess_le hlm hlp hx (pad U (y - y')) (padD S u)
  rw [sqNorm_pad h, sqNorm_padD h] at t1
  have t2 := H.abs_hess_incr_le hn hr hx hx' (pad U y') (padD S u)
  rw [sqNorm_pad h, sqNorm_padD h] at t2
  have t3 : lp * (√(sqNorm (y - y')) * un)
      ≤ lp * ((ν / lm + M3 * (ν * (omBr r Bbar / lm)) / lm) * un) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hyyn hun0) hlp.le
  have t4 : M3 * (ν * (√(sqNorm y') * un)) ≤ M3 * (ν * (omBr r Bbar / lm * un)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hyn' hun0) hν0) hM3
  have e : omLz r lm lp M3 Bbar * (ν * un)
      = lp * ((ν / lm + M3 * (ν * (omBr r Bbar / lm)) / lm) * un)
        + M3 * (ν * (omBr r Bbar / lm * un)) := by
    unfold omLz; field_simp; ring
  rw [e]
  linarith

/-- `ζ(x₁)` at `x₁ = (b̂_S, 0)` through the omission score bias `L̃_O` of `appA:eq:leakom`:
`‖ζ(x₁)‖ ≤ ‖L̃_O‖ + 2ωB_r²λ₊‖x₁ - b̂_U‖/λ₋`. -/
lemma zeta_x1 (hn : 0 < n) (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp) (h : S ⊆ U)
    {bS : S → ℝ} (hx1 : √(sqNorm (pad U bS - bhU)) ≤ r / 2) (u : Blk S U → ℝ) :
    |zetaDot s D h (pad U bS) u|
      ≤ (√(sqNorm (s.Ltilde D S U bS))
          + 2 * s.ω * (omBr r Bbar ^ 2 / lm) * (lp * √(sqNorm (pad U bS - bhU))))
        * √(sqNorm u) := by
  have hω := s.ω_pos
  have hB0 := H.omBr_nonneg hr
  have hsub : subS h (s.hess D U (pad U bS)) = s.hess D S bS := by
    ext i j
    exact s.hess_pad_block D h bS ⟨i, h i.2⟩ ⟨j, h j.2⟩ i.2 j.2
  have hlo : ∀ a : S → ℝ, lm * sqNorm a ≤ a ⬝ᵥ (s.hess D S bS *ᵥ a) := fun a ↦ by
    rw [← hsub]; exact (H.hbb_bounds h hx1 a).1
  obtain ⟨hxB, -, -, -, -⟩ := H.ball_bounds hn hr hlp hx1
  rw [sqNorm_pad h] at hxB
  have hv1 := s.one_le_v bS
  have hv0 : 0 < s.v bS := by linarith
  set un := √(sqNorm u) with hun
  have hun0 : 0 ≤ un := Real.sqrt_nonneg _
  unfold zetaDot
  rw [hsub, rS_pad h, s.dot_inv_cross D h bS u]
  have t1 : |s.Ltilde D S U bS ⬝ᵥ u / s.v bS| ≤ √(sqNorm (s.Ltilde D S U bS)) * un := by
    rw [abs_div, abs_of_pos hv0]
    exact (div_le_self (abs_nonneg _) hv1).trans (abs_dot_le _ _)
  have t2 : |bS ⬝ᵥ ((s.hess D S bS)⁻¹ *ᵥ bS)| ≤ omBr r Bbar ^ 2 / lm := by
    refine (abs_dot_inv_le (s.hess_transpose D S bS) hlm hlo bS bS).trans
      (div_le_div_of_nonneg_right ?_ hlm.le)
    nlinarith [Real.sqrt_nonneg (sqNorm bS)]
  have t3 := H.abs_grad_le hn hr hlm (H.mem_ball hx1) (padD S u)
  rw [sqNorm_padD h] at t3
  have t4 : |2 * s.ω / s.v bS * (bS ⬝ᵥ ((s.hess D S bS)⁻¹ *ᵥ bS))
        * (s.grad D U (pad U bS) ⬝ᵥ padD S u)|
      ≤ 2 * s.ω * (omBr r Bbar ^ 2 / lm) * (lp * √(sqNorm (pad U bS - bhU))) * un := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hv0, abs_of_pos (by positivity : (0 : ℝ) < 2 * s.ω)]
    have h1 : 2 * s.ω / s.v bS ≤ 2 * s.ω := div_le_self (by positivity) hv1
    have h2 : 2 * s.ω / s.v bS * |bS ⬝ᵥ ((s.hess D S bS)⁻¹ *ᵥ bS)|
        ≤ 2 * s.ω * (omBr r Bbar ^ 2 / lm) :=
      mul_le_mul h1 t2 (abs_nonneg _) (by positivity)
    calc _ ≤ 2 * s.ω * (omBr r Bbar ^ 2 / lm) * (lp * (√(sqNorm (pad U bS - bhU)) * un)) :=
          mul_le_mul h2 t3 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine (abs_sub _ _).trans ?_
  linarith

section Slice

variable (hn : 0 < n) (hr : 0 < r) (h : S ⊆ U) {r0 : ℝ} (hr0 : 0 < r0) (hr08 : r0 ≤ r / 8)
  {d : Blk S U → ℝ} {bs : S → ℝ} (P : s.OmitPt D h bhU r0 d bs)
include hn hr hr0 hr08 P

/-- The second bound of `appA:eq:om-wt`: `‖∇_d J_U(x_t)‖ ≤ λ₊‖x_t - b̂_U‖`, tested against `u`. -/
lemma abs_g_le (hlm : 0 < lm) (u : Blk S U → ℝ) :
    |s.grad D U (join bs d) ⬝ᵥ padD S u|
      ≤ lp * (√(sqNorm (join bs d - bhU)) * √(sqNorm u)) := by
  have := H.abs_grad_le hn hr hlm (H.slice_ball hr h hr0 hr08 P (bs_mem h hr0 P)) (padD S u)
  rwa [sqNorm_padD h] at this

/-- The first bound of `appA:eq:om-wt`, tested against `u`:
`|uᵀw_t| ≤ {‖L̃_O‖ + (1 + C₆)δ}‖u‖` with `δ = ‖d̂_S‖`, where `uᵀw_t = dᵀu - b⋆ᵀa`,
`a = 𝐇_bb⁻¹𝐇_bd u`. -/
lemma W_bound (hlm : 0 < lm) (hlp : 0 < lp) (hM3 : 0 ≤ M3) {δ : ℝ}
    (hdδ : √(sqNorm d) ≤ δ) (hxδ : √(sqNorm (join bs d - bhU)) ≤ lp / lm * δ) {bS : S → ℝ}
    (hx1 : √(sqNorm (pad U bS - bhU)) ≤ r / 2)
    (hx1δ : √(sqNorm (pad U bS - bhU)) ≤ lp / lm * δ) (u : Blk S U → ℝ) :
    |d ⬝ᵥ u - bs ⬝ᵥ ((subS h (s.hess D U (join bs d)))⁻¹
        *ᵥ rS h (s.hess D U (join bs d) *ᵥ padD S u))|
      ≤ (√(sqNorm (s.Ltilde D S U bS)) + (1 + omC6 s r lm lp M3 Bbar) * δ) * √(sqNorm u) := by
  have hω := s.ω_pos
  have hB0 := H.omBr_nonneg hr
  have hsn := H.slice_near hr h hr0 hr08 P (bs_mem h hr0 P)
  set Hbb := subS h (s.hess D U (join bs d)) with hHbb
  have hT : Hbbᵀ = Hbb := subS_transpose h (s.hess_transpose D U _)
  have hlo := fun a ↦ (H.hbb_bounds h hsn a).1
  have hiT : (Hbb⁻¹)ᵀ = Hbb⁻¹ := inv_transpose_of_symm hT
  set un := √(sqNorm u) with hun
  have hun0 : 0 ≤ un := Real.sqrt_nonneg _
  have hζ : bs ⬝ᵥ (Hbb⁻¹ *ᵥ rS h (s.hess D U (join bs d) *ᵥ padD S u))
      = zetaDot s D h (join bs d) u := by
    unfold zetaDot
    rw [dot_mulVec_symm hiT, pad_dot' h, rS_join h, dotProduct_comm]
  rw [hζ]
  have hlip := H.zeta_lip hn hr hlm hlp hM3 h hsn hx1 u
  have hz1 := H.zeta_x1 hn hr hlm hlp h hx1 u
  have hdist : √(sqNorm (join bs d - pad U bS)) ≤ 2 * (lp / lm * δ) := by
    have := sqrt_sqNorm_sub_le' (join bs d) bhU (pad U bS)
    rw [sqNorm_sub_comm' bhU] at this
    linarith
  have hLz0 : 0 ≤ omLz r lm lp M3 Bbar := by unfold omLz; positivity
  have t1 : |d ⬝ᵥ u| ≤ δ * un :=
    (abs_dot_le d u).trans (mul_le_mul_of_nonneg_right hdδ hun0)
  have t2 : omLz r lm lp M3 Bbar * (√(sqNorm (join bs d - pad U bS)) * un)
      ≤ omLz r lm lp M3 Bbar * (2 * (lp / lm * δ) * un) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdist hun0) hLz0
  have t3 : (√(sqNorm (s.Ltilde D S U bS))
        + 2 * s.ω * (omBr r Bbar ^ 2 / lm) * (lp * √(sqNorm (pad U bS - bhU)))) * un
      ≤ (√(sqNorm (s.Ltilde D S U bS))
        + 2 * s.ω * (omBr r Bbar ^ 2 / lm) * (lp * (lp / lm * δ))) * un := by
    refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) hun0
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx1δ hlp.le) (by positivity)
  have hzs : |zetaDot s D h (join bs d) u|
      ≤ |zetaDot s D h (pad U bS) u|
        + |zetaDot s D h (join bs d) u - zetaDot s D h (pad U bS) u| := by
    have := abs_add_le (zetaDot s D h (pad U bS) u)
      (zetaDot s D h (join bs d) u - zetaDot s D h (pad U bS) u)
    rwa [add_sub_cancel] at this
  refine (abs_sub _ _).trans ?_
  have e : (√(sqNorm (s.Ltilde D S U bS)) + (1 + omC6 s r lm lp M3 Bbar) * δ) * un
      = δ * un + (√(sqNorm (s.Ltilde D S U bS))
          + 2 * s.ω * (omBr r Bbar ^ 2 / lm) * (lp * (lp / lm * δ))) * un
        + omLz r lm lp M3 Bbar * (2 * (lp / lm * δ) * un) := by
    unfold omC6; ring
  rw [e]
  linarith

/-- The bound on `𝐇_db y` in the mean-functional step of the proof of `appA:thm:omit`:
`|yᵀ𝐇_bd u| ≤ (‖H_{OS}‖_op + C₁₅δ)‖y‖‖u‖`. -/
lemma cross_bound (hlm : 0 < lm) (hlp : 0 < lp) {δ : ℝ}
    (hdδ : √(sqNorm d) ≤ δ) (hxδ : √(sqNorm (join bs d - bhU)) ≤ lp / lm * δ) (y : S → ℝ)
    (u : Blk S U → ℝ) :
    |pad U y ⬝ᵥ (s.hess D U (join bs d) *ᵥ padD S u)|
      ≤ √(sqNorm y) * √(sqNorm u)
        * (opNormRect (blkOS h (s.H D U)) + omC15 s r lm lp Bbar * δ) := by
  have hω := s.ω_pos
  have hB0 := H.omBr_nonneg hr
  have hsn := H.slice_near hr h hr0 hr08 P (bs_mem h hr0 P)
  obtain ⟨hxsB, -, -, -, -⟩ := H.ball_bounds hn hr hlp hsn
  obtain ⟨hι0, hιb, -⟩ := iota_bounds (s := s) hn (join bs d)
  have hv1 := s.one_le_v (join bs d)
  have hv0 : 0 < s.v (join bs d) := by linarith
  have hbsB : √(sqNorm bs) ≤ omBr r Bbar := by
    refine (Real.sqrt_le_sqrt ?_).trans hxsB
    rw [sqNorm_join h]; linarith [sqNorm_nonneg d]
  set yn := √(sqNorm y) with hyn
  set un := √(sqNorm u) with hun
  have hyn0 : 0 ≤ yn := Real.sqrt_nonneg _
  have hun0 : 0 ≤ un := Real.sqrt_nonneg _
  set Hn := opNormRect (blkOS h (s.H D U)) with hHn
  have e := s.hess_bilin_grad D U hn (join bs d) (pad U y) (padD S u)
  rw [pad_dot_padD h, P.stat y, pad_dot' h y (join bs d), rS_join h,
    dot_padD h (join bs d) u, rD_join] at e
  rw [e]
  set g := s.grad D U (join bs d) ⬝ᵥ padD S u with hg
  have hgb : |g| ≤ lp * (lp / lm * δ) * un := by
    have := H.abs_g_le hn hr h hr0 hr08 P hlm u
    refine this.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxδ hun0) hlp.le
  have hH : |pad U y ⬝ᵥ (s.H D U *ᵥ padD S u)| ≤ Hn * un * yn := by
    rw [s.dot_H_comm D U, ← dot_blkOS]
    exact abs_dot_le_opNormRect _ u y
  have hyb : |y ⬝ᵥ bs| ≤ yn * omBr r Bbar :=
    (abs_dot_le y bs).trans (mul_le_mul_of_nonneg_left hbsB hyn0)
  have hdu : |d ⬝ᵥ u| ≤ δ * un :=
    (abs_dot_le d u).trans (mul_le_mul_of_nonneg_right hdδ hun0)
  have hHn0 : 0 ≤ Hn := opNormRect_nonneg _
  have t1 : |(pad U y ⬝ᵥ (s.H D U *ᵥ padD S u) + s.κ D U (join bs d) * 0) / s.v (join bs d)|
      ≤ Hn * un * yn := by
    rw [mul_zero, add_zero, abs_div, abs_of_pos hv0]
    exact (div_le_self (abs_nonneg _) hv1).trans hH
  have t2 : |2 * s.ω / s.v (join bs d) * (y ⬝ᵥ bs * g + 0 * (d ⬝ᵥ u))|
      ≤ 2 * s.ω * (yn * omBr r Bbar * (lp * (lp / lm * δ) * un)) := by
    rw [zero_mul, add_zero, abs_mul, abs_mul, abs_div, abs_of_pos hv0,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * s.ω)]
    have h1 : 2 * s.ω / s.v (join bs d) ≤ 2 * s.ω := div_le_self (by positivity) hv1
    exact mul_le_mul h1 (mul_le_mul hyb hgb (abs_nonneg _) (by positivity))
      (by positivity) (by positivity)
  have t3 : |s.rankOneCoef n (join bs d) * (y ⬝ᵥ bs * (d ⬝ᵥ u))|
      ≤ omC7 s * (yn * omBr r Bbar * (δ * un)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hι0]
    exact mul_le_mul hιb (mul_le_mul hyb hdu (abs_nonneg _) (by positivity))
      (by positivity) (omC7_nonneg s)
  have hsum := abs_add_le
    ((pad U y ⬝ᵥ (s.H D U *ᵥ padD S u) + s.κ D U (join bs d) * 0) / s.v (join bs d)
      - 2 * s.ω / s.v (join bs d) * (y ⬝ᵥ bs * g + 0 * (d ⬝ᵥ u)))
    (s.rankOneCoef n (join bs d) * (y ⬝ᵥ bs * (d ⬝ᵥ u)))
  have hsub := abs_sub
    ((pad U y ⬝ᵥ (s.H D U *ᵥ padD S u) + s.κ D U (join bs d) * 0) / s.v (join bs d))
    (2 * s.ω / s.v (join bs d) * (y ⬝ᵥ bs * g + 0 * (d ⬝ᵥ u)))
  have e2 : yn * un * (Hn + omC15 s r lm lp Bbar * δ)
      = Hn * un * yn + 2 * s.ω * (yn * omBr r Bbar * (lp * (lp / lm * δ) * un))
        + omC7 s * (yn * omBr r Bbar * (δ * un)) := by
    unfold omC15; ring
  rw [e2]
  linarith

end Slice

end OmitHyp

end Scales

end BayesEIVR
