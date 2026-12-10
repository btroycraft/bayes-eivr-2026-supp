import BayesEIVR.AppA.OmitAux2

/-!
# Tools for the omission comparison, III: the hypotheses and the profile path

Paper: Appendix A, Definition `appA:def:O` (Hypotheses for the omission comparison) and the
profile-path step (parts (a)-(d)) of the proof of Theorem `appA:thm:omit`.

`OmitHyp` is Definition `appA:def:O`. For `S ⊆ U` with `O = U \ S`, `b̂_U = ((b̂_U)_S, d̂_S)` and
`K = {b : ‖b - (b̂_U)_S‖ ≤ r₀}`:
* `gap`: `Θ_S ≥ (λ₋/2)(‖b̂_S - (b̂_U)_S‖² + ‖d̂_S‖²)` (part (a));
* `bS_props`: the global minimizer of `J_S` is unique, `∇²J_S(b̂_S) ⪰ λ₋ I` and
  `‖(b̂_S, 0) - b̂_U‖² ≤ (λ₊/λ₋)‖d̂_S‖²` (part (c));
* `exists_profile`: for `d` near `d̂_S` the slice `J_U(·, d)` has a minimizer `b⋆(d)` over `K`,
  which lies in the interior of `K`, is stationary, and satisfies
  `‖(b⋆(d), d) - b̂_U‖² ≤ (λ₊/λ₋)‖d - d̂_S‖²` (part (b)).

Departure. The paper takes `b⋆(d)` to be the global minimizer of `J_U(·, d)` and proves that the
path `t ↦ b⋆(d_t)` is continuously differentiable by the implicit function theorem. Here `b⋆(d)`
is a minimizer over the ball `K` (which is all the proof uses), and the differentiability of the
profile value is replaced by the one-sided comparison `touch_le` (file `OmitAux6`).
-/

open MeasureTheory Set Matrix

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p)

/-- Definition `appA:def:O` (Hypotheses for the omission comparison), for a support `U`, a center
`c ∈ ℝ^U`, a radius `r`, constants `λ₋, λ₊, M₃, B̄, C_y, Θ_min`, and the minimizer `b̂_U`.

* (O1) `b̂_U` is the unique global minimizer of `J_U`, `‖b̂_U - c‖ ≤ r/2` and `‖b̂_U‖ ≤ B̄`.
* (O2) `λ₋ I ⪯ ∇²J_U ⪯ λ₊ I` and `‖D³J_U‖_op ≤ M₃` on the ball of radius `r` about `c`, and
  `J_U - min J_U ≥ Θ_min` outside it.
* (O3) `‖Y‖² ≤ C_y n σ²` and `λ₁(H_U) ≤ λ₊`.

Operator norms are the Euclidean bounds `OpBound`; Loewner bounds and the eigenvalue bound are
bounds on quadratic forms. -/
structure OmitHyp (U : Finset (Fin p)) (c : U → ℝ) (r lm lp M3 Bbar Cy Θ : ℝ)
    (bhU : U → ℝ) : Prop where
  o1_min : s.IsMinimizer D U bhU
  o1_unique : ∀ b : U → ℝ, s.IsMinimizer D U b → b = bhU
  o1_dist : √(sqNorm (bhU - c)) ≤ r / 2
  o1_norm : √(sqNorm bhU) ≤ Bbar
  o2_hess : ∀ b : U → ℝ, √(sqNorm (b - c)) ≤ r → ∀ z : U → ℝ,
    lm * sqNorm z ≤ z ⬝ᵥ (s.hess D U b *ᵥ z) ∧ z ⬝ᵥ (s.hess D U b *ᵥ z) ≤ lp * sqNorm z
  o2_d3 : ∀ b : U → ℝ, √(sqNorm (b - c)) ≤ r → OpBound 3 (s.J D U) b M3
  o2_sep : ∀ b : U → ℝ, r < √(sqNorm (b - c)) → Θ ≤ s.J D U b - s.minJ D U
  o3_Y : sqNorm D.Y ≤ Cy * n * s.σ ^ 2
  o3_H : ∀ z : U → ℝ, z ⬝ᵥ (s.H D U *ᵥ z) ≤ lp * sqNorm z

/-- A point `(b⋆, d)` of the profile path: `d` and `b⋆` are within `r₀/4` of the blocks of
`b̂_U`, and `∇_b J_U(b⋆, d) = 0`. -/
structure OmitPt {S U : Finset (Fin p)} (h : S ⊆ U) (bhU : U → ℝ) (r0 : ℝ)
    (d : Blk S U → ℝ) (bs : S → ℝ) : Prop where
  d_near : √(sqNorm (d - rD S bhU)) ≤ r0 / 4
  b_near : √(sqNorm (bs - rS h bhU)) ≤ r0 / 4
  stat : ∀ e : S → ℝ, s.grad D U (join bs d) ⬝ᵥ pad U e = 0

end Scales

section Blocks

variable {p : ℕ} {S U : Finset (Fin p)}

lemma sqNorm_join_sub_self (h : S ⊆ U) (b : S → ℝ) (d : Blk S U → ℝ) (x : U → ℝ) :
    sqNorm (join b d - x) = sqNorm (b - rS h x) + sqNorm (d - rD S x) := by
  conv_lhs => rw [← join_rS_rD h x]
  exact sqNorm_join_sub h _ _ _ _

lemma sqNorm_pad_sub_self (h : S ⊆ U) (b : S → ℝ) (x : U → ℝ) :
    sqNorm (pad U b - x) = sqNorm (b - rS h x) + sqNorm (rD S x) := by
  rw [← join_zero_right, sqNorm_join_sub_self h, zero_sub, sqNorm_neg']

end Blocks

namespace Scales

variable {s : Scales} {n p : ℕ} {D : Data n p} {S U : Finset (Fin p)}
  {c : U → ℝ} {r lm lp M3 Bbar Cy Θ : ℝ} {bhU : U → ℝ}

namespace OmitHyp

variable (H : s.OmitHyp D U c r lm lp M3 Bbar Cy Θ bhU)
include H

/-- Points within `r/2` of `b̂_U` lie in the ball of (O2). -/
lemma mem_ball {x : U → ℝ} (hx : √(sqNorm (x - bhU)) ≤ r / 2) : √(sqNorm (x - c)) ≤ r := by
  have := sqrt_sqNorm_sub_le' x bhU c
  linarith [H.o1_dist]

lemma bhU_mem (hr : 0 < r) : √(sqNorm (bhU - c)) ≤ r := by linarith [H.o1_dist]

lemma Bbar_nonneg : 0 ≤ Bbar := (Real.sqrt_nonneg _).trans H.o1_norm

lemma Cy_nonneg (hn : 0 < n) : 0 ≤ Cy := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := s.σ_pos
  have h1 : 0 ≤ Cy * (n * s.σ ^ 2) := by
    have := (sqNorm_nonneg D.Y).trans H.o3_Y
    linarith [mul_assoc Cy (n : ℝ) (s.σ ^ 2)]
  exact nonneg_of_mul_nonneg_left h1 (by positivity)

/-- `min J_U ≤ C_y/2`. -/
lemma minJ_le_Cy (hn : 0 < n) : s.minJ D U ≤ Cy / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := s.σ_pos
  have h1 := H.o1_min 0
  rw [(s.isMinimizer_iff D U bhU).mp H.o1_min, s.J_zero D U] at h1
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have := H.o3_Y
  linarith

lemma d2 (hn : 0 < n) (hlm : 0 < lm) {x : U → ℝ} (hx : √(sqNorm (x - c)) ≤ r) :
    OpBound 2 (s.J D U) x lp :=
  s.opBound_two_of_hess D U hn
    (fun z ↦ (mul_nonneg hlm.le (sqNorm_nonneg z)).trans (H.o2_hess x hx z).1)
    (fun z ↦ (H.o2_hess x hx z).2)

/-- Strong convexity on the ball of (O2), between two of its points. -/
lemma taylor_lower (hn : 0 < n) (hr : 0 < r) {x y : U → ℝ} (hx : √(sqNorm (x - c)) ≤ r)
    (hy : √(sqNorm (y - c)) ≤ r) :
    s.J D U x + s.grad D U x ⬝ᵥ (y - x) + lm / 2 * sqNorm (y - x) ≤ s.J D U y := by
  have hx' : x ∈ eball c r := (mem_eball_sqrt hr).mpr hx
  have hy' : y ∈ eball c r := (mem_eball_sqrt hr).mpr hy
  have hlo := s.J_taylor_lower D U hn x (y - x) (lo := lm * sqNorm (y - x))
    fun t ht ↦ (H.o2_hess _ ((mem_eball_sqrt hr).mp (seg_mem_eball hx' hy' ht)) _).1
  rw [add_sub_cancel] at hlo
  linarith

lemma taylor_upper (hn : 0 < n) (hr : 0 < r) {x y : U → ℝ} (hx : √(sqNorm (x - c)) ≤ r)
    (hy : √(sqNorm (y - c)) ≤ r) :
    s.J D U y ≤ s.J D U x + s.grad D U x ⬝ᵥ (y - x) + lp / 2 * sqNorm (y - x) := by
  have hx' : x ∈ eball c r := (mem_eball_sqrt hr).mpr hx
  have hy' : y ∈ eball c r := (mem_eball_sqrt hr).mpr hy
  have hup := s.J_taylor_upper D U hn x (y - x) (hi := lp * sqNorm (y - x))
    fun t ht ↦ (H.o2_hess _ ((mem_eball_sqrt hr).mp (seg_mem_eball hx' hy' ht)) _).2
  rw [add_sub_cancel] at hup
  linarith

lemma grad_bhU (hn : 0 < n) : s.grad D U bhU = 0 :=
  s.grad_eq_zero_of_isMinimizer D U hn H.o1_min

lemma J_bhU : s.J D U bhU = s.minJ D U := (s.isMinimizer_iff D U bhU).mp H.o1_min

/-- `J_U - min J_U ≥ (λ₋/2)‖x - b̂_U‖²` on the ball of (O2). -/
lemma sc_lower (hn : 0 < n) (hr : 0 < r) {x : U → ℝ} (hx : √(sqNorm (x - c)) ≤ r) :
    lm / 2 * sqNorm (x - bhU) ≤ s.J D U x - s.minJ D U := by
  have := H.taylor_lower hn hr (H.bhU_mem hr) hx
  rw [H.grad_bhU hn, zero_dotProduct, H.J_bhU] at this
  linarith

/-- `J_U - min J_U ≤ (λ₊/2)‖x - b̂_U‖²` on the ball of (O2). -/
lemma sc_upper (hn : 0 < n) (hr : 0 < r) {x : U → ℝ} (hx : √(sqNorm (x - c)) ≤ r) :
    s.J D U x - s.minJ D U ≤ lp / 2 * sqNorm (x - bhU) := by
  have := H.taylor_upper hn hr (H.bhU_mem hr) hx
  rw [H.grad_bhU hn, zero_dotProduct, H.J_bhU] at this
  linarith

/-- `‖∇J_U(x)‖ ≤ λ₊‖x - b̂_U‖` on the ball of (O2), tested against a vector. -/
lemma abs_grad_le (hn : 0 < n) (hr : 0 < r) (hlm : 0 < lm) {x : U → ℝ}
    (hx : √(sqNorm (x - c)) ≤ r) (w : U → ℝ) :
    |s.grad D U x ⬝ᵥ w| ≤ lp * (√(sqNorm (x - bhU)) * √(sqNorm w)) := by
  have hx' : x ∈ eball c r := (mem_eball_sqrt hr).mpr hx
  have hb' : bhU ∈ eball c r := (mem_eball_sqrt hr).mpr (H.bhU_mem hr)
  have h1 := s.grad_increment_le D U hn bhU (x - bhU) w (M := lp) fun t ht ↦
    H.d2 hn hlm ((mem_eball_sqrt hr).mp (seg_mem_eball hb' hx' ht))
  rwa [add_sub_cancel, H.grad_bhU hn, zero_dotProduct, sub_zero] at h1

/-- Part (a) of the profile path in the proof of `appA:thm:omit`: every global minimizer `b̂_S`
of `J_S` pads into the ball of (O2), and `Θ_S ≥ (λ₋/2)(‖b̂_S - (b̂_U)_S‖² + ‖d̂_S‖²)`. -/
lemma gap (hn : 0 < n) (hr : 0 < r) (h : S ⊆ U) (hΘ : s.minJ D S - s.minJ D U < Θ)
    {bS : S → ℝ} (hbS : s.IsMinimizer D S bS) :
    √(sqNorm (pad U bS - c)) ≤ r ∧
      lm / 2 * (sqNorm (bS - rS h bhU) + sqNorm (rD S bhU)) ≤ s.minJ D S - s.minJ D U := by
  have hJ : s.J D U (pad U bS) = s.minJ D S := (s.J_pad_min D h hbS).1
  have hin : √(sqNorm (pad U bS - c)) ≤ r := by
    by_contra hcon
    have := H.o2_sep _ (not_le.mp hcon)
    rw [hJ] at this
    linarith
  refine ⟨hin, ?_⟩
  have := H.sc_lower hn hr hin
  rwa [hJ, sqNorm_pad_sub_self h] at this

/-- Part (c) of the profile path in the proof of `appA:thm:omit`: the global minimizer of `J_S` is
unique, `∇²J_S(b̂_S) ⪰ λ₋ I`, and `‖(b̂_S, 0) - b̂_U‖² ≤ (λ₊/λ₋)‖d̂_S‖²`. -/
lemma bS_props (hn : 0 < n) (hr : 0 < r) (hlm : 0 < lm) (h : S ⊆ U)
    (hΘ : s.minJ D S - s.minJ D U < Θ) (hd : √(sqNorm (rD S bhU)) ≤ r / 2) {bS : S → ℝ}
    (hbS : s.IsMinimizer D S bS) :
    (∀ b : S → ℝ, s.IsMinimizer D S b → b = bS) ∧
      (∀ z : S → ℝ, lm * sqNorm z ≤ z ⬝ᵥ (s.hess D S bS *ᵥ z)) ∧
      sqNorm (pad U bS - bhU) ≤ lp / lm * sqNorm (rD S bhU) := by
  obtain ⟨hin, -⟩ := H.gap hn hr h hΘ hbS
  have hJ : s.J D U (pad U bS) = s.minJ D S := (s.J_pad_min D h hbS).1
  refine ⟨fun b hb ↦ ?_, fun z ↦ ?_, ?_⟩
  · obtain ⟨hinb, -⟩ := H.gap hn hr h hΘ hb
    have hJb : s.J D U (pad U b) = s.minJ D S := (s.J_pad_min D h hb).1
    have h1 := H.taylor_lower hn hr hin hinb
    rw [← pad_sub, s.grad_pad_dot_pad D h, s.grad_eq_zero_of_isMinimizer D S hn hbS,
      zero_dotProduct, sqNorm_pad h, hJ, hJb] at h1
    have h2 : sqNorm (b - bS) ≤ 0 := by nlinarith [sqNorm_nonneg (b - bS)]
    have h3 : b - bS = 0 :=
      (sqNorm_eq_zero_iff _).mp (le_antisymm h2 (sqNorm_nonneg _))
    exact sub_eq_zero.mp h3
  · have := (H.o2_hess _ hin (pad U z)).1
    rwa [s.hess_pad_dot_pad D hn h, sqNorm_pad h] at this
  · have h1 := H.sc_lower hn hr hin
    have hpU : √(sqNorm (pad U (rS h bhU) - bhU)) ≤ r / 2 := by
      rw [sqNorm_pad_sub_self h, sub_self]
      simpa [sqNorm] using hd
    have h2 := H.sc_upper hn hr (H.mem_ball hpU)
    rw [sqNorm_pad_sub_self h, sub_self] at h2
    have h3 : sqNorm (0 : S → ℝ) = 0 := by simp [sqNorm]
    rw [h3, zero_add, s.J_pad D h] at h2
    have h4 : s.minJ D S ≤ s.J D S (rS h bhU) := by
      rw [← (s.isMinimizer_iff D S bS).mp hbS]; exact hbS _
    rw [hJ] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hlm]
    linarith

/-- The points `(b, d)` with `‖b - (b̂_U)_S‖ ≤ ρ₁`, `‖d - d̂_S‖ ≤ ρ₂` and `ρ₁² + ρ₂² ≤ (r/2)²` lie
within `r/2` of `b̂_U`. -/
lemma join_near (hr : 0 < r) (h : S ⊆ U) {b : S → ℝ} {d : Blk S U → ℝ} {ρ₁ ρ₂ : ℝ}
    (hb : sqNorm (b - rS h bhU) ≤ ρ₁ ^ 2) (hd : sqNorm (d - rD S bhU) ≤ ρ₂ ^ 2)
    (hρ : ρ₁ ^ 2 + ρ₂ ^ 2 ≤ (r / 2) ^ 2) : √(sqNorm (join b d - bhU)) ≤ r / 2 := by
  have _ := H
  rw [← sqNorm_le_sq_iff (by linarith), sqNorm_join_sub_self h]
  linarith

/-- Part (b) of the profile path in the proof of `appA:thm:omit`: for `d` with
`(λ₊/λ₋)‖d - d̂_S‖² ≤ (r₀/4)²` the slice `J_U(·, d)` has a minimizer `b⋆(d)` over the ball
`K = {‖b - (b̂_U)_S‖ ≤ r₀}`; it lies within `r₀/4` of `(b̂_U)_S`, is stationary, and
`‖(b⋆(d), d) - b̂_U‖² ≤ (λ₊/λ₋)‖d - d̂_S‖²`. -/
lemma exists_profile (hn : 0 < n) (hr : 0 < r) (hlm : 0 < lm) (hlmlp : lm ≤ lp) (h : S ⊆ U)
    {r0 : ℝ} (hr0 : 0 < r0) (hr08 : r0 ≤ r / 8) {d : Blk S U → ℝ}
    (hd : lp / lm * sqNorm (d - rD S bhU) ≤ (r0 / 4) ^ 2) :
    ∃ bs : S → ℝ, s.OmitPt D h bhU r0 d bs ∧
      IsMinOn (s.Js D U d) (eball (rS h bhU) r0) bs ∧
      sqNorm (join bs d - bhU) ≤ lp / lm * sqNorm (d - rD S bhU) := by
  have hlp : 0 < lp := lt_of_lt_of_le hlm hlmlp
  have h1le : 1 ≤ lp / lm := by rw [le_div_iff₀ hlm]; linarith
  have hd2 : sqNorm (d - rD S bhU) ≤ (r0 / 4) ^ 2 := by
    nlinarith [sqNorm_nonneg (d - rD S bhU)]
  set K := eball (rS h bhU) r0 with hK
  have hbU : rS h bhU ∈ K := by
    simp only [hK, mem_eball, sub_self]
    have : sqNorm (0 : S → ℝ) = 0 := by simp [sqNorm]
    rw [this]; positivity
  obtain ⟨bs, hbsK, hmin⟩ := (isCompact_eball (rS h bhU) r0).exists_isMinOn ⟨_, hbU⟩
    (s.continuous_Js D hn d).continuousOn
  -- points of `K × {d}` are in the ball of (O2)
  have hKball : ∀ b ∈ K, √(sqNorm (join b d - c)) ≤ r := fun b hb ↦
    H.mem_ball (H.join_near hr h hb hd2 (by nlinarith))
  have hx := hKball bs hbsK
  have hxU := hKball _ hbU
  have h1 := H.sc_lower hn hr hx
  have h2 := H.sc_upper hn hr hxU
  rw [sqNorm_join_sub_self h, sub_self] at h2
  have h3 : sqNorm (0 : S → ℝ) = 0 := by simp [sqNorm]
  rw [h3, zero_add] at h2
  have h4 : s.J D U (join bs d) ≤ s.J D U (join (rS h bhU) d) := hmin hbU
  have hdist : sqNorm (join bs d - bhU) ≤ lp / lm * sqNorm (d - rD S bhU) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlm]
    linarith
  have hbs2 : sqNorm (bs - rS h bhU) ≤ (r0 / 4) ^ 2 := by
    have := sqNorm_join_sub_self h bs d bhU
    nlinarith [sqNorm_nonneg (d - rD S bhU)]
  have hbsn : √(sqNorm (bs - rS h bhU)) ≤ r0 / 4 := (sqNorm_le_sq_iff (by linarith)).mp hbs2
  refine ⟨bs, ⟨(sqNorm_le_sq_iff (by linarith)).mp hd2, hbsn, fun e ↦ ?_⟩, hmin, hdist⟩
  -- stationarity: `bs` is an interior minimizer
  have hder := s.hasDerivAt_J_line D U hn (join bs d) (pad U e) 0
  rw [zero_smul, add_zero] at hder
  refine IsLocalMin.hasDerivAt_eq_zero ?_ hder
  have hopen : IsOpen {u : ℝ | sqNorm (bs + u • e - rS h bhU) < r0 ^ 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : ℝ) ∈ {u : ℝ | sqNorm (bs + u • e - rS h bhU) < r0 ^ 2} := by
    change sqNorm (bs + (0 : ℝ) • e - rS h bhU) < r0 ^ 2
    rw [zero_smul, add_zero]
    nlinarith
  filter_upwards [hopen.mem_nhds h0] with u hu
  have hmem : bs + u • e ∈ K := le_of_lt hu
  have hle : s.J D U (join bs d) ≤ s.J D U (join (bs + u • e) d) := hmin hmem
  rw [zero_smul, add_zero]
  rwa [join_add_pad, pad_smul] at hle

end OmitHyp

end Scales

end BayesEIVR
