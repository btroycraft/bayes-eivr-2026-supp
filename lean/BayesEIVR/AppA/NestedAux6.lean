import BayesEIVR.AppA.NestedAux5

/-!
# Tools for the relative nested bound, VI: lower bounds on the criterion

Paper: Appendix A, proof of Theorem `appA:thm:nested`, the paragraphs "We split at the core",
"Off the core" and "On the core".

With `γ = min J_{S'} - min J_S`, `x₀ = (b̂_{S'}, 0_D)` and `f(d) = J_S(b', d) - J_{S'}(b')`:
`‖x₀ - b̂_S‖² ≤ 2γ/λ₋` and `‖∇J_S(x₀)‖ ≤ λ₊(2γ/λ₋)^{1/2}`; off the core
`J_S - min J_S ≥ min{Θ_min, λ₋r₁²/8}`; on the core, `f(d) ≥ -s(b')ᵀd + (a₀/2) dᵀQd` for
`‖d‖ ≤ r₂` and `f(d) ≥ min{λ₋r₂²/4, Θ_min/2}` for `‖d‖ > r₂`; and the Gaussian bounds far out.
-/

open MeasureTheory Set Matrix

namespace BayesEIVR

section Seg

variable {ι : Type*} [Fintype ι]

lemma seg_mem_eball {c x y : ι → ℝ} {ρ : ℝ} (hx : x ∈ eball c ρ) (hy : y ∈ eball c ρ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : x + t • (y - x) ∈ eball c ρ := by
  have e : x + t • (y - x) = (1 - t) • x + t • y := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e]
  exact convex_eball c ρ hx hy (by linarith [ht.2]) ht.1 (by ring)

lemma mem_eball_sqrt {c b : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ) :
    b ∈ eball c ρ ↔ √(sqNorm (b - c)) ≤ ρ := sqNorm_le_sq_iff hρ.le

end Seg

namespace Scales

variable {s : Scales} {n p : ℕ} {D : Data n p} {S' S : Finset (Fin p)}
  {c : S' → ℝ} {r lm lp M3 M4 Bbar Cy Θ : ℝ} {bh : S' → ℝ}

lemma rS_sub_pad (h : S' ⊆ S) (b : S → ℝ) (a : S' → ℝ) :
    rS h (b - pad S a) = rS h b - a := by
  funext i
  simp only [rS, Pi.sub_apply]
  rw [pad_mem a ⟨i, h i.2⟩ i.2]

namespace NestedHyp

variable (H : s.NestedHyp D S' S c r lm lp M3 M4 Bbar Cy Θ bh)
include H

omit H in
lemma gamma_nonneg (h : S' ⊆ S) : 0 ≤ s.minJ D S' - s.minJ D S := by
  linarith [s.minJ_le D h]

/-- `‖x₀ - b̂_S‖² ≤ 2γ/λ₋` for a global minimizer `b̂_S` in the ball of (N2). -/
lemma dist_min_le (hn : 0 < n) (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm)
    (hbh : s.IsMinimizer D S' bh) {bS : S → ℝ} (hbS : s.IsMinimizer D S bS)
    (hbSB : √(sqNorm (bS - pad S c)) ≤ r) :
    sqNorm (pad S bh - bS) ≤ 2 * (s.minJ D S' - s.minJ D S) / lm := by
  have hx0 : pad S bh ∈ eball (pad S c) r :=
    (mem_eball_sqrt hr).mpr (H.mem_ball' h (bh_mem bh hr))
  have hbS' : bS ∈ eball (pad S c) r := (mem_eball_sqrt hr).mpr hbSB
  have hlo := s.J_taylor_lower D S hn bS (pad S bh - bS) (lo := lm * sqNorm (pad S bh - bS))
    fun t ht ↦ (H.n2_hess _ ((mem_eball_sqrt hr).mp (seg_mem_eball hbS' hx0 ht)) _).1
  rw [add_sub_cancel, s.grad_eq_zero_of_isMinimizer D S hn hbS, zero_dotProduct, add_zero,
    (s.J_pad_min D h hbh).1, (s.isMinimizer_iff D S bS).mp hbS] at hlo
  rw [le_div_iff₀ hlm]
  linarith

/-- `‖∇J_S(x₀)‖ ≤ λ₊ (2γ/λ₋)^{1/2}`, tested against a vector. -/
lemma grad0_le (hn : 0 < n) (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp)
    (hbh : s.IsMinimizer D S' bh) (w : S → ℝ) :
    |s.grad D S (pad S bh) ⬝ᵥ w|
      ≤ lp * √(2 * (s.minJ D S' - s.minJ D S) / lm) * √(sqNorm w) := by
  obtain ⟨bS, hbS, hbSB⟩ := H.n2_min
  have hx0 : pad S bh ∈ eball (pad S c) r :=
    (mem_eball_sqrt hr).mpr (H.mem_ball' h (bh_mem bh hr))
  have hbS' : bS ∈ eball (pad S c) r := (mem_eball_sqrt hr).mpr hbSB
  have h1 := s.grad_increment_le D S hn bS (pad S bh - bS) w (M := lp) fun t ht ↦
    H.d2_S hn hlm ((mem_eball_sqrt hr).mp (seg_mem_eball hbS' hx0 ht))
  rw [add_sub_cancel, s.grad_eq_zero_of_isMinimizer D S hn hbS, zero_dotProduct, sub_zero]
    at h1
  have h2 : √(sqNorm (pad S bh - bS)) ≤ √(2 * (s.minJ D S' - s.minJ D S) / lm) :=
    Real.sqrt_le_sqrt (H.dist_min_le hn h hr hlm hbh hbS hbSB)
  calc _ ≤ lp * (√(sqNorm (pad S bh - bS)) * √(sqNorm w)) := h1
    _ ≤ lp * (√(2 * (s.minJ D S' - s.minJ D S) / lm) * √(sqNorm w)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)) hlp.le
    _ = _ := by ring

/-- The score on the core: `|∇_D J_S(b', 0)ᵀy| ≤ (λ₊(2γ/λ₋)^{1/2} + λ₊‖b' - b̂_{S'}‖)‖y‖`. -/
lemma abs_grad_pad_le (hn : 0 < n) (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp)
    (hbh : s.IsMinimizer D S' bh) {x : S' → ℝ} (hx : √(sqNorm (x - bh)) ≤ r / 2)
    (y : Blk S' S → ℝ) :
    |s.grad D S (pad S x) ⬝ᵥ padD S' y|
      ≤ (lp * √(2 * (s.minJ D S' - s.minJ D S) / lm) + lp * √(sqNorm (x - bh)))
        * √(sqNorm y) := by
  have h0 := H.grad0_le hn h hr hlm hlp hbh (padD S' y)
  rw [sqNorm_padD h] at h0
  have h1 := s.grad_increment_le D S hn (pad S bh) (pad S (x - bh)) (padD S' y) (M := lp)
    fun t ht ↦ H.d2_S hn hlm (H.mem_ball h ((sqrt_sqNorm_seg_le _ _ ht).trans (by
      rw [sqNorm_pad h]; exact hx)))
  rw [← pad_add, add_sub_cancel, sqNorm_pad h, sqNorm_padD h] at h1
  have h2 := abs_sub_abs_le_abs_sub (s.grad D S (pad S x) ⬝ᵥ padD S' y)
    (s.grad D S (pad S bh) ⬝ᵥ padD S' y)
  have e2 : (lp * √(2 * (s.minJ D S' - s.minJ D S) / lm) + lp * √(sqNorm (x - bh)))
      * √(sqNorm y) = lp * √(2 * (s.minJ D S' - s.minJ D S) / lm) * √(sqNorm y)
        + lp * (√(sqNorm (x - bh)) * √(sqNorm y)) := by ring
  rw [e2]; linarith

/-- `J_{S'} ≤ min J_{S'} + λ₊‖b' - b̂_{S'}‖²/2` near `b̂_{S'}`. -/
lemma J_core_upper (hn : 0 < n) (h : S' ⊆ S) (hbh : s.IsMinimizer D S' bh) {x : S' → ℝ}
    (hx : √(sqNorm (x - bh)) ≤ r / 2) :
    s.J D S' x ≤ s.minJ D S' + lp * sqNorm (x - bh) / 2 := by
  have hup := s.J_taylor_upper D S' hn bh (x - bh) (hi := lp * sqNorm (x - bh)) fun t ht ↦
    (H.hess_S' hn h ((sqrt_sqNorm_seg_le bh (x - bh) ht).trans hx) _).2
  rwa [add_sub_cancel, s.grad_eq_zero_of_isMinimizer D S' hn hbh, zero_dotProduct,
    (s.isMinimizer_iff D S' bh).mp hbh, add_zero] at hup

/-- Off the core, `J_S - min J_S ≥ min{Θ_min, λ₋r₁²/8}`. -/
lemma off_core_lower (hn : 0 < n) (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm)
    (hbh : s.IsMinimizer D S' bh) {r₁ : ℝ} (hr₁0 : 0 < r₁)
    (hγ : 2 * (s.minJ D S' - s.minJ D S) / lm ≤ (r₁ / 4) ^ 2) (b : S → ℝ)
    (hb : r₁ ^ 2 < sqNorm (rS h b - bh)) :
    min Θ (lm * r₁ ^ 2 / 8) ≤ s.J D S b - s.minJ D S := by
  by_cases hbB : √(sqNorm (b - pad S c)) ≤ r
  · refine (min_le_right _ _).trans ?_
    obtain ⟨bS, hbS, hbSB⟩ := H.n2_min
    have hbS' : bS ∈ eball (pad S c) r := (mem_eball_sqrt hr).mpr hbSB
    have hb' : b ∈ eball (pad S c) r := (mem_eball_sqrt hr).mpr hbB
    have hlo := s.J_taylor_lower D S hn bS (b - bS) (lo := lm * sqNorm (b - bS))
      fun t ht ↦ (H.n2_hess _ ((mem_eball_sqrt hr).mp (seg_mem_eball hbS' hb' ht)) _).1
    rw [add_sub_cancel, s.grad_eq_zero_of_isMinimizer D S hn hbS, zero_dotProduct, add_zero,
      (s.isMinimizer_iff D S bS).mp hbS] at hlo
    have h1 : √(sqNorm (pad S bh - bS)) ≤ r₁ / 4 :=
      (sqNorm_le_sq_iff (by linarith)).mp ((H.dist_min_le hn h hr hlm hbh hbS hbSB).trans hγ)
    have h2 : r₁ < √(sqNorm (b - pad S bh)) := by
      have h3 : r₁ < √(sqNorm (rS h b - bh)) := (sq_lt_sqNorm_iff hr₁0.le).mp hb
      have h4 : sqNorm (rS h b - bh) ≤ sqNorm (b - pad S bh) := by
        rw [← rS_sub_pad h]; exact sqNorm_rS_le h _
      exact lt_of_lt_of_le h3 (Real.sqrt_le_sqrt h4)
    have h5 := sqrt_sqNorm_sub_le' b bS (pad S bh)
    rw [sqNorm_sub_comm' bS (pad S bh)] at h5
    have h6 : 3 * r₁ / 4 ≤ √(sqNorm (b - bS)) := by linarith
    have h7 : (3 * r₁ / 4) ^ 2 ≤ sqNorm (b - bS) := by
      have := pow_le_pow_left₀ (by linarith) h6 2
      rwa [Real.sq_sqrt (sqNorm_nonneg _)] at this
    nlinarith
  · exact (min_le_left _ _).trans (H.n2_sep b (not_le.mp hbB))

/-- On the core and for `‖d‖ ≤ r₂`:
`J_S(b', d) - J_{S'}(b') ≥ ∇_D J_S(b', 0)ᵀd + (a₀/2) dᵀQd` with `a₀ = 1 - M₃(r₁ + r₂)/λ₋`. -/
lemma fiber_lower (hn : 0 < n) (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm) (hM3 : 0 ≤ M3)
    {r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₂0 : 0 ≤ r₂) (h12 : r₁ + r₂ ≤ r / 2) {x : S' → ℝ}
    (hx : x ∈ eball bh r₁) {d : Blk S' S → ℝ} (hd : sqNorm d ≤ r₂ ^ 2) :
    s.grad D S (pad S x) ⬝ᵥ padD S' d + (1 - M3 * (r₁ + r₂) / lm) / 2
        * (padD S' d ⬝ᵥ (s.hess D S (pad S bh) *ᵥ padD S' d))
      ≤ s.J D S (join x d) - s.J D S' x := by
  have hxr : √(sqNorm (x - bh)) ≤ r₁ := (sqNorm_le_sq_iff hr₁0).mp hx
  have hdr : √(sqNorm d) ≤ r₂ := (sqNorm_le_sq_iff hr₂0).mp hd
  set q₀ := padD S' d ⬝ᵥ (s.hess D S (pad S bh) *ᵥ padD S' d) with hq₀
  have hq₀l : lm * sqNorm d ≤ q₀ := by
    have := (H.hess0 h hr (padD S' d)).1
    rwa [sqNorm_padD h] at this
  have hlo := s.J_taylor_lower D S hn (pad S x) (padD S' d)
    (lo := (1 - M3 * (r₁ + r₂) / lm) * q₀) fun t ht ↦ by
      set l := pad S (x - bh) + t • padD S' d with hl
      have hln : √(sqNorm l) ≤ r₁ + r₂ := by
        have h1 := sqrt_sqNorm_add_le (pad S (x - bh)) (t • padD S' d)
        rw [sqNorm_pad h, sqrt_sqNorm_smul, sqNorm_padD h, abs_of_nonneg ht.1] at h1
        have h2 : t * √(sqNorm d) ≤ r₂ :=
          (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2).trans hdr
        linarith
      have e : pad S x + t • padD S' d = pad S bh + l := by
        rw [hl, pad_sub]; abel
      rw [e]
      have hinc := s.hess_increment_le D S hn (pad S bh) l (padD S' d) (padD S' d) (M := M3)
        fun u hu ↦ H.n2_d3 _ (H.mem_ball h ((sqrt_sqNorm_seg_le _ _ hu).trans (by linarith)))
      rw [sqNorm_padD h, Real.mul_self_sqrt (sqNorm_nonneg d)] at hinc
      have h3 : M3 * (√(sqNorm l) * sqNorm d) ≤ M3 * (r₁ + r₂) / lm * q₀ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlm]
        have h4 : M3 * (√(sqNorm l) * sqNorm d) ≤ M3 * ((r₁ + r₂) * sqNorm d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hln (sqNorm_nonneg d)) hM3
        have h5 := mul_le_mul_of_nonneg_left hq₀l (mul_nonneg hM3 (by linarith : 0 ≤ r₁ + r₂))
        nlinarith
      have := (abs_le.mp hinc).1
      linarith
  rw [← join_eq, s.J_pad D h] at hlo
  linarith

/-- On the core and for `‖d‖ > r₂`: `J_S(b', d) - J_{S'}(b') ≥ min{λ₋r₂²/4, Θ_min/2}`. -/
lemma fiber_tail_lower (hn : 0 < n) (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp)
    (hbh : s.IsMinimizer D S' bh) {r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₂0 : 0 ≤ r₂)
    (hr₁ : r₁ ≤ r / 2)
    (hg : lp * √(2 * (s.minJ D S' - s.minJ D S) / lm) + lp * r₁ ≤ lm * r₂ / 4)
    (hγΘ : s.minJ D S' - s.minJ D S ≤ Θ / 4) (hrΘ : lp * r₁ ^ 2 ≤ Θ / 2) {x : S' → ℝ}
    (hx : x ∈ eball bh r₁) {d : Blk S' S → ℝ} (hd : r₂ ^ 2 < sqNorm d) :
    min (lm * r₂ ^ 2 / 4) (Θ / 2) ≤ s.J D S (join x d) - s.J D S' x := by
  have hxr : √(sqNorm (x - bh)) ≤ r₁ := (sqNorm_le_sq_iff hr₁0).mp hx
  have hdr : r₂ < √(sqNorm d) := (sq_lt_sqNorm_iff hr₂0).mp hd
  by_cases hB : √(sqNorm (join x d - pad S c)) ≤ r
  · refine (min_le_left _ _).trans ?_
    have hpx : pad S x ∈ eball (pad S c) r :=
      (mem_eball_sqrt hr).mpr (H.mem_ball' h (hxr.trans hr₁))
    have hj : join x d ∈ eball (pad S c) r := (mem_eball_sqrt hr).mpr hB
    have hlo := s.J_taylor_lower D S hn (pad S x) (padD S' d) (lo := lm * sqNorm (padD S' d))
      fun t ht ↦ by
        have := seg_mem_eball hpx hj ht
        rw [join_eq, add_sub_cancel_left] at this
        exact (H.n2_hess _ ((mem_eball_sqrt hr).mp this) _).1
    rw [← join_eq, s.J_pad D h, sqNorm_padD h] at hlo
    have hgx := H.abs_grad_pad_le hn h hr hlm hlp hbh (hxr.trans hr₁) d
    set nd := √(sqNorm d) with hnd
    have hnd2 : nd ^ 2 = sqNorm d := Real.sq_sqrt (sqNorm_nonneg _)
    have h1 : |s.grad D S (pad S x) ⬝ᵥ padD S' d| ≤ lm * r₂ / 4 * nd := by
      refine hgx.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      have := mul_le_mul_of_nonneg_left hxr hlp.le
      linarith
    have h2 := (abs_le.mp h1).1
    have h3 : lm * r₂ / 4 * nd ≤ lm * nd ^ 2 / 4 := by
      have h30 : r₂ * nd ≤ nd * nd := mul_le_mul_of_nonneg_right hdr.le (Real.sqrt_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left h30 hlm.le]
    have h4 : lm * r₂ ^ 2 / 4 ≤ lm * nd ^ 2 / 4 := by
      have : r₂ ^ 2 ≤ nd ^ 2 := pow_le_pow_left₀ hr₂0 hdr.le 2
      nlinarith
    rw [← hnd2] at hlo
    linarith
  · refine (min_le_right _ _).trans ?_
    have h1 := H.n2_sep _ (not_le.mp hB)
    have h2 := H.J_core_upper hn h hbh (hxr.trans hr₁)
    have h3 : sqNorm (x - bh) ≤ r₁ ^ 2 := hx
    have h4 : lp * sqNorm (x - bh) ≤ lp * r₁ ^ 2 := mul_le_mul_of_nonneg_left h3 hlp.le
    linarith

/-- `min J_{S'} ≤ C_y/2`. -/
lemma minJ_le_Cy (hn : 0 < n) (hbh : s.IsMinimizer D S' bh) : s.minJ D S' ≤ Cy / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := s.σ_pos
  have h1 := hbh 0
  rw [(s.isMinimizer_iff D S' bh).mp hbh, s.J_zero D S'] at h1
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have := H.n4
  linarith

/-- The Gaussian bound on the fiber far out: for `‖d‖² > (e^{C_y + Θ/2 + 2} - 1)/ω`,
`e^{-n f(d)} ≤ e^{-n} e^{-‖d‖²/(2σ²τ_β²)}`. -/
lemma fiber_gauss (hn : 0 < n) (h : S' ⊆ S) (hlp : 0 < lp) (hbh : s.IsMinimizer D S' bh)
    {r₁ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ ≤ r / 2) (hrΘ : lp * r₁ ^ 2 ≤ Θ / 2) {x : S' → ℝ}
    (hx : x ∈ eball bh r₁) {d : Blk S' S → ℝ}
    (hd : (Real.exp (Cy + Θ / 2 + 2) - 1) / s.ω < sqNorm d) :
    Real.exp (-(n * (s.J D S (join x d) - s.J D S' x)))
      ≤ Real.exp (-(n : ℝ)) * Real.exp (-(sqNorm d) / (2 * (s.σ ^ 2 * s.τβ ^ 2))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hω := s.ω_pos
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  have hxr : √(sqNorm (x - bh)) ≤ r₁ := (sqNorm_le_sq_iff hr₁0).mp hx
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 := s.log_v_add_slab_le D S hn (join x d)
  have h2 := H.J_core_upper hn h hbh (hxr.trans hr₁)
  have h3 : sqNorm (x - bh) ≤ r₁ ^ 2 := hx
  have h4 : lp * sqNorm (x - bh) ≤ lp * r₁ ^ 2 := mul_le_mul_of_nonneg_left h3 hlp.le
  have h5 := H.minJ_le_Cy hn hbh
  have hsq : sqNorm (join x d) = sqNorm x + sqNorm d := sqNorm_join h x d
  have hv : Real.exp (Cy + Θ / 2 + 2) < s.v (join x d) := by
    rw [Scales.v, hsq]
    rw [div_lt_iff₀ hω] at hd
    nlinarith [sqNorm_nonneg x]
  have hlog : Cy + Θ / 2 + 2 < Real.log (s.v (join x d)) := by
    rw [Real.lt_log_iff_exp_lt (s.v_pos _)]; exact hv
  have h6 : sqNorm d / (2 * (s.σ ^ 2 * s.τβ ^ 2))
      ≤ sqNorm (join x d) / (2 * (s.σ ^ 2 * s.τβ ^ 2)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [hsq]; linarith [sqNorm_nonneg x]
  have h7 : s.J D S' x ≤ Cy / 2 + Θ / 4 := by linarith
  have h8 := mul_le_mul_of_nonneg_left h7 hn'.le
  have h9 := mul_lt_mul_of_pos_left hlog hn'
  have e : -(sqNorm d) / (2 * (s.σ ^ 2 * s.τβ ^ 2))
      = -(sqNorm d / (2 * (s.σ ^ 2 * s.τβ ^ 2))) := by ring
  rw [e]
  nlinarith

/-- The Gaussian bound on `ℝ^S` far out: for `‖b‖² > (e^{C_y + 2} - 1)/ω`,
`e^{-n(J_S(b) - min J_S)} ≤ e^{-n} e^{-‖b‖²/(2σ²τ_β²)}`. -/
lemma off_gauss (hn : 0 < n) (h : S' ⊆ S) (hbh : s.IsMinimizer D S' bh) {b : S → ℝ}
    (hb : (Real.exp (Cy + 2) - 1) / s.ω < sqNorm b) :
    Real.exp (-(n * (s.J D S b - s.minJ D S)))
      ≤ Real.exp (-(n : ℝ)) * Real.exp (-(sqNorm b) / (2 * (s.σ ^ 2 * s.τβ ^ 2))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hω := s.ω_pos
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 := s.log_v_add_slab_le D S hn b
  have h5 := H.minJ_le_Cy hn hbh
  have h6 := s.minJ_le D h
  have hv : Real.exp (Cy + 2) < s.v b := by
    rw [Scales.v]
    rw [div_lt_iff₀ hω] at hb
    linarith
  have hlog : Cy + 2 < Real.log (s.v b) := by
    rw [Real.lt_log_iff_exp_lt (s.v_pos _)]; exact hv
  have h7 : s.minJ D S ≤ Cy / 2 := by linarith
  have h8 := mul_le_mul_of_nonneg_left h7 hn'.le
  have h9 := mul_lt_mul_of_pos_left hlog hn'
  have e : -(sqNorm b) / (2 * (s.σ ^ 2 * s.τβ ^ 2))
      = -(sqNorm b / (2 * (s.σ ^ 2 * s.τβ ^ 2))) := by ring
  rw [e]
  nlinarith

end NestedHyp

end Scales

end BayesEIVR
