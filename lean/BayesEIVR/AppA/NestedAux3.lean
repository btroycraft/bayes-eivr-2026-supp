import BayesEIVR.AppA.NestedAux2

/-!
# Tools for the relative nested bound, III: the hypotheses and the core

Paper: Appendix A, Definition `appA:def:N` (Hypotheses for the nested comparison) and the part
of the proof of Theorem `appA:thm:nested` on the moments of the core.

`NestedHyp` is Definition `appA:def:N`. The core is the ball `𝒦 = {‖b' - b̂_{S'}‖ ≤ r₁}` with the
probability measure `ν_c ∝ e^{-nJ_{S'}} 1_𝒦`; expectations under `ν_c` are the normalized
integrals `lcMean 𝒦 (n J_{S'})`. This file proves that `ν_c` is strongly log-concave, the lower
bound on its normalizer, and the bound on the boundary term of the mean identity `appA:eq:mean`.
-/

open MeasureTheory Set Matrix

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p) {S' S : Finset (Fin p)}

/-- Definition `appA:def:N` (Hypotheses for the nested comparison), for a nested pair `S' ⊆ S`
with added block `D = S \ S'`, a center `c ∈ ℝ^{S'}`, a radius `r`, constants `λ₋, λ₊, M₃, M₄, B̄,
C_y, Θ_min`, and a global minimizer `b̂_{S'}` of `J_{S'}` (the argument `bh`; that it is a global
minimizer is a separate hypothesis of the results).

* (N1) `‖b̂_{S'} - c‖ ≤ r/2` and `‖b̂_{S'}‖ ≤ B̄`.
* (N2) `λ₋ I ⪯ ∇²J_S ⪯ λ₊ I` and `‖D³J_S‖_op ≤ M₃` on the ball of radius `r` about `(c, 0_D)`;
  `J_S` has a global minimizer in this ball; and `J_S - min J_S ≥ Θ_min` outside it.
* (N3) `‖D⁴J_{S'}(b')‖_op ≤ M₄` for `‖b' - b̂_{S'}‖ ≤ r/2`.
* (N4) `‖Y‖² ≤ C_y n σ²`.

Operator norms are the Euclidean bounds `OpBound`; Loewner bounds are bounds on the quadratic
form of the Hessian matrix `hess`. -/
structure NestedHyp (S' S : Finset (Fin p)) (c : S' → ℝ) (r lm lp M3 M4 Bbar Cy Θ : ℝ)
    (bh : S' → ℝ) : Prop where
  n1_dist : √(sqNorm (bh - c)) ≤ r / 2
  n1_norm : √(sqNorm bh) ≤ Bbar
  n2_hess : ∀ b : S → ℝ, √(sqNorm (b - pad S c)) ≤ r → ∀ z : S → ℝ,
    lm * sqNorm z ≤ z ⬝ᵥ (s.hess D S b *ᵥ z) ∧ z ⬝ᵥ (s.hess D S b *ᵥ z) ≤ lp * sqNorm z
  n2_d3 : ∀ b : S → ℝ, √(sqNorm (b - pad S c)) ≤ r → OpBound 3 (s.J D S) b M3
  n2_min : ∃ bS : S → ℝ, s.IsMinimizer D S bS ∧ √(sqNorm (bS - pad S c)) ≤ r
  n2_sep : ∀ b : S → ℝ, r < √(sqNorm (b - pad S c)) → Θ ≤ s.J D S b - s.minJ D S
  n3 : ∀ x : S' → ℝ, √(sqNorm (x - bh)) ≤ r / 2 → OpBound 4 (s.J D S') x M4
  n4 : sqNorm D.Y ≤ Cy * n * s.σ ^ 2

end Scales

/-! ### Segments -/

section Segments

variable {ι : Type*} [Fintype ι]

lemma sqrt_sqNorm_seg_le (x l : ι → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    √(sqNorm (x + t • l - x)) ≤ √(sqNorm l) := by
  rw [add_sub_cancel_left, sqrt_sqNorm_smul, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2

lemma sqrt_sqNorm_sub_le' (a b c : ι → ℝ) :
    √(sqNorm (a - c)) ≤ √(sqNorm (a - b)) + √(sqNorm (b - c)) := by
  have e : a - c = (a - b) + (b - c) := by abel
  rw [e]; exact sqrt_sqNorm_add_le _ _

end Segments

namespace Scales

variable {s : Scales} {n p : ℕ} {D : Data n p} {S' S : Finset (Fin p)}
  {c : S' → ℝ} {r lm lp M3 M4 Bbar Cy Θ : ℝ} {bh : S' → ℝ}

namespace NestedHyp

variable (H : s.NestedHyp D S' S c r lm lp M3 M4 Bbar Cy Θ bh)
include H

/-- Points within `r/2` of `(b̂_{S'}, 0_D)` lie in the ball of (N2). -/
lemma mem_ball (h : S' ⊆ S) {x : S → ℝ} (hx : √(sqNorm (x - pad S bh)) ≤ r / 2) :
    √(sqNorm (x - pad S c)) ≤ r := by
  have h1 := sqrt_sqNorm_sub_le' x (pad S bh) (pad S c)
  rw [← pad_sub, sqNorm_pad h] at h1
  linarith [H.n1_dist]

lemma mem_ball' (h : S' ⊆ S) {x : S' → ℝ} (hx : √(sqNorm (x - bh)) ≤ r / 2) :
    √(sqNorm (pad S x - pad S c)) ≤ r := by
  refine H.mem_ball h ?_
  rwa [← pad_sub, sqNorm_pad h]

lemma hess_S' (hn : 0 < n) (h : S' ⊆ S) {x : S' → ℝ} (hx : √(sqNorm (x - bh)) ≤ r / 2)
    (u : S' → ℝ) :
    lm * sqNorm u ≤ u ⬝ᵥ (s.hess D S' x *ᵥ u) ∧ u ⬝ᵥ (s.hess D S' x *ᵥ u) ≤ lp * sqNorm u := by
  have := H.n2_hess (pad S x) (H.mem_ball' h hx) (pad S u)
  rwa [s.hess_pad_dot_pad D hn h, sqNorm_pad h] at this

lemma d3_S' (hn : 0 < n) (h : S' ⊆ S) {x : S' → ℝ} (hx : √(sqNorm (x - bh)) ≤ r / 2) :
    OpBound 3 (s.J D S') x M3 :=
  s.opBound_J_pad D hn h (H.n2_d3 _ (H.mem_ball' h hx))

lemma d2_S (hn : 0 < n) (hlm : 0 < lm) {x : S → ℝ} (hx : √(sqNorm (x - pad S c)) ≤ r) :
    OpBound 2 (s.J D S) x lp :=
  s.opBound_two_of_hess D S hn
    (fun z ↦ (mul_nonneg hlm.le (sqNorm_nonneg z)).trans (H.n2_hess x hx z).1)
    (fun z ↦ (H.n2_hess x hx z).2)

lemma d2_S' (hn : 0 < n) (h : S' ⊆ S) (hlm : 0 < lm) {x : S' → ℝ}
    (hx : √(sqNorm (x - bh)) ≤ r / 2) : OpBound 2 (s.J D S') x lp :=
  s.opBound_J_pad D hn h (H.d2_S hn hlm (H.mem_ball' h hx))

lemma Bbar_nonneg : 0 ≤ Bbar := (Real.sqrt_nonneg _).trans H.n1_norm

lemma sqNorm_bh_le : sqNorm bh ≤ Bbar ^ 2 := (sqNorm_le_sq_iff H.Bbar_nonneg).mpr H.n1_norm

end NestedHyp

end Scales

/-! ### The core measure -/

namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p) (S' : Finset (Fin p))

/-- The potential `V = n J_{S'}` of the core measure `ν_c ∝ e^{-V} 1_𝒦`. -/
noncomputable def Vc : (S' → ℝ) → ℝ := fun x ↦ (n : ℝ) * s.J D S' x

lemma contDiff_Vc (hn : 0 < n) : ContDiff ℝ (⊤ : WithTop ℕ∞) (s.Vc D S') :=
  contDiff_const.mul (s.contDiff_J D S' hn)

lemma continuous_Vc (hn : 0 < n) : Continuous (s.Vc D S') := (s.contDiff_Vc D S' hn).continuous

lemma iteratedFDeriv_two_Vc (hn : 0 < n) (x : S' → ℝ) (w : Fin 2 → S' → ℝ) :
    iteratedFDeriv ℝ 2 (s.Vc D S') x w = n * (w 0 ⬝ᵥ (s.hess D S' x *ᵥ w 1)) := by
  have e : s.Vc D S' = (n : ℝ) • s.J D S' := rfl
  rw [e, iteratedFDeriv_const_smul_apply ((s.contDiff_J D S' hn).contDiffAt.of_le le_top)]
  simp [s.iteratedFDeriv_two_J_apply D S' hn]

lemma fderiv_J_apply (hn : 0 < n) (x u : S' → ℝ) :
    fderiv ℝ (s.J D S') x u = s.grad D S' x ⬝ᵥ u := by
  rw [← s.iteratedFDeriv_one_J D S' hn x u, iteratedFDeriv_one_apply]

lemma fderiv_exp_neg_Vc (hn : 0 < n) (x u : S' → ℝ) :
    fderiv ℝ (fun x ↦ Real.exp (-(s.Vc D S' x))) x u
      = -(n * (s.grad D S' x ⬝ᵥ u)) * Real.exp (-(s.Vc D S' x)) := by
  have hJ : HasFDerivAt (s.J D S') (fderiv ℝ (s.J D S') x) x :=
    ((s.contDiff_J D S' hn).differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt (fun x ↦ -(s.Vc D S' x)) (-((n : ℝ) • fderiv ℝ (s.J D S') x)) x :=
    (hJ.const_mul (n : ℝ)).neg
  rw [h1.exp.fderiv]
  simp only [smul_apply, neg_apply, smul_eq_mul, s.fderiv_J_apply D S' hn]
  ring

end Scales

namespace Scales

variable {s : Scales} {n p : ℕ} {D : Data n p} {S' S : Finset (Fin p)}
  {c : S' → ℝ} {r lm lp M3 M4 Bbar Cy Θ : ℝ} {bh : S' → ℝ}

namespace NestedHyp

variable (H : s.NestedHyp D S' S c r lm lp M3 M4 Bbar Cy Θ bh)
include H

/-- On the core, `∇²J_{S'} ⪰ (1 - M₃r₁/λ₋) ∇²J_{S'}(b̂_{S'})`. -/
lemma core_hess_lower (hn : 0 < n) (h : S' ⊆ S) (hlm : 0 < lm) (hM3 : 0 ≤ M3) {r₁ : ℝ}
    (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ ≤ r / 2) {x : S' → ℝ} (hx : x ∈ eball bh r₁) (u : S' → ℝ) :
    (1 - M3 * r₁ / lm) * (u ⬝ᵥ (s.hess D S' bh *ᵥ u)) ≤ u ⬝ᵥ (s.hess D S' x *ᵥ u) := by
  have hxr : √(sqNorm (x - bh)) ≤ r₁ := (sqNorm_le_sq_iff hr₁0).mp hx
  have hinc := s.hess_increment_le D S' hn bh (x - bh) u u (M := M3) fun t ht ↦
    H.d3_S' hn h ((sqrt_sqNorm_seg_le bh (x - bh) ht).trans (hxr.trans hr₁))
  rw [add_sub_cancel] at hinc
  have hA := (H.hess_S' hn h (x := bh) (by simpa [sqNorm] using
    (by linarith [Real.sqrt_nonneg (sqNorm (bh - c)), H.n1_dist] : (0 : ℝ) ≤ r / 2)) u).1
  have h1 : M3 * (√(sqNorm (x - bh)) * (√(sqNorm u) * √(sqNorm u))) ≤ M3 * r₁ * sqNorm u := by
    rw [Real.mul_self_sqrt (sqNorm_nonneg u), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hxr (sqNorm_nonneg u)) hM3
  have h2 : M3 * r₁ * sqNorm u ≤ M3 * r₁ / lm * (u ⬝ᵥ (s.hess D S' bh *ᵥ u)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlm]
    have := mul_le_mul_of_nonneg_left hA (mul_nonneg hM3 hr₁0)
    linarith
  have := (abs_le.mp hinc).1
  linarith

/-- The normalizer of the core measure: `∫_𝒦 e^{-nJ_{S'}} ≥ e^{-n min J_{S'}} (2π/(nλ₊))^{|S'|/2}/2`
when `nλ₊r₁² ≥ 4|S'|`. -/
lemma core_Z_lower (hn : 0 < n) (h : S' ⊆ S) (hlp : 0 < lp)
    (hbh : s.IsMinimizer D S' bh) (hS' : 1 ≤ S'.card) {r₁ : ℝ} (hr₁0 : 0 < r₁)
    (hr₁ : r₁ ≤ r / 2) (hχ : 4 * (S'.card : ℝ) ≤ n * lp * r₁ ^ 2) :
    Real.exp (-(n * s.minJ D S')) * Real.sqrt (2 * Real.pi / (n * lp)) ^ S'.card / 2
      ≤ lcInt (eball bh r₁) (s.Vc D S') (fun _ ↦ 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set K := eball bh r₁ with hK
  have hKc : IsCompact K := isCompact_eball _ _
  have hKm := hKc.measurableSet
  set cc : ℝ := 1 / (n * lp) with hcc
  have hcc0 : 0 < cc := by positivity
  set g : (S' → ℝ) → ℝ := fun y ↦ Real.exp (-(sqNorm y) / (2 * cc)) with hg
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hJbh : s.J D S' bh = s.minJ D S' := (s.isMinimizer_iff D S' bh).mp hbh
  have hgrad := s.grad_eq_zero_of_isMinimizer D S' hn hbh
  have hpt : ∀ x ∈ K, Real.exp (-(n * s.minJ D S')) * g (x - bh)
      ≤ (1 : ℝ) * Real.exp (-(s.Vc D S' x)) := by
    intro x hx
    have hxr : √(sqNorm (x - bh)) ≤ r₁ := (sqNorm_le_sq_iff hr₁0.le).mp hx
    have hup := s.J_taylor_upper D S' hn bh (x - bh) (hi := lp * sqNorm (x - bh)) fun t ht ↦
      (H.hess_S' hn h ((sqrt_sqNorm_seg_le bh (x - bh) ht).trans (hxr.trans hr₁)) _).2
    rw [add_sub_cancel, hgrad, zero_dotProduct, hJbh, add_zero] at hup
    rw [one_mul, hg, ← Real.exp_add, Real.exp_le_exp]
    simp only [Vc]
    have e : -(sqNorm (x - bh)) / (2 * cc) = -(n * (lp * sqNorm (x - bh) / 2)) := by
      rw [hcc]; field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hup hn'.le]
  have hint1 : IntegrableOn (fun x ↦ Real.exp (-(n * s.minJ D S')) * g (x - bh)) K :=
    (by fun_prop : Continuous fun x ↦ Real.exp (-(n * s.minJ D S')) * g (x - bh)).continuousOn
      |>.integrableOn_compact hKc
  have hint2 := integrableOn_mul_exp hKc (s.continuous_Vc D S' hn)
    (continuous_const (y := (1 : ℝ)))
  have h1 : ∫ x in K, Real.exp (-(n * s.minJ D S')) * g (x - bh)
      ≤ lcInt K (s.Vc D S') (fun _ ↦ 1) := setIntegral_mono_on hint1 hint2 hKm hpt
  set B₀ : Set (S' → ℝ) := {y | sqNorm y ≤ r₁ ^ 2} with hB₀
  have hB₀m : MeasurableSet B₀ :=
    (isClosed_le (continuous_sqNorm) continuous_const).measurableSet
  have h2 : ∫ x in K, g (x - bh) = ∫ y in B₀, g y := by
    rw [← integral_indicator hKm, ← integral_indicator hB₀m,
      ← integral_sub_right_eq_self (fun y ↦ B₀.indicator g y) bh]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ K
    · have hx' : x - bh ∈ B₀ := hx
      simp only [indicator_of_mem hx, indicator_of_mem hx']
    · have hx' : x - bh ∉ B₀ := hx
      simp only [indicator_of_notMem hx, indicator_of_notMem hx']
  have hgi : Integrable g := integrable_exp_neg_sqNorm_div hcc0
  have h3 := integral_add_compl hB₀m hgi
  have hcompl : B₀ᶜ = {y : S' → ℝ | r₁ ^ 2 < sqNorm y} := by
    ext y; simp [hB₀, not_le]
  rw [hcompl, setIntegral_exp_neg_sqNorm_div hcc0, integral_exp_neg_sqNorm_div hcc0] at h3
  have hchi : chiSqTail (Fintype.card S') (r₁ ^ 2 / cc) < 1 / 2 := by
    have hcard : Fintype.card S' = S'.card := Fintype.card_coe S'
    rw [hcard]
    have e : r₁ ^ 2 / cc = n * lp * r₁ ^ 2 := by rw [hcc]; field_simp
    rw [e]
    exact lt_of_le_of_lt (chiSqTail_antitone _ hχ) (chiSqTail_four_mul_lt_half hS')
  have hsq0 : 0 ≤ Real.sqrt (2 * Real.pi * cc) ^ Fintype.card S' := by positivity
  have h4 : Real.sqrt (2 * Real.pi * cc) ^ Fintype.card S' / 2 ≤ ∫ y in B₀, g y := by
    nlinarith
  have e5 : 2 * Real.pi * cc = 2 * Real.pi / (n * lp) := by rw [hcc]; ring
  rw [e5, Fintype.card_coe] at h4
  calc _ = Real.exp (-(n * s.minJ D S')) * (Real.sqrt (2 * Real.pi / (n * lp)) ^ S'.card / 2) := by
        ring
    _ ≤ Real.exp (-(n * s.minJ D S')) * ∫ y in B₀, g y :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ = ∫ x in K, Real.exp (-(n * s.minJ D S')) * g (x - bh) := by
        rw [integral_const_mul, h2]
    _ ≤ _ := h1

/-- The boundary quantity `T_∂` of `appA:eq:tails`, in the form used here. -/
noncomputable def Tbd (n : ℕ) (k' : ℕ) (lm lp r₁ : ℝ) : ℝ :=
  4 * Real.exp (-(n * lm * r₁ ^ 2 / 8)) * ballVol k' * (k' * r₁ ^ (k' - 1))
    / Real.sqrt (2 * Real.pi / (n * lp)) ^ k'

omit H in
lemma Tbd_nonneg (n k' : ℕ) (lm lp : ℝ) {r₁ : ℝ} (hr₁ : 0 ≤ r₁) : 0 ≤ Tbd n k' lm lp r₁ := by
  unfold Tbd
  have := (ballVol_pos k').le
  positivity

/-- The boundary term of the mean identity `appA:eq:mean`:
`|E_{ν_c}[∇J_{S'} · u]| ≤ (T_∂/n) ‖u‖`. -/
lemma core_boundary (hn : 0 < n) (h : S' ⊆ S) (hlm : 0 < lm) (hlp : 0 < lp)
    (hbh : s.IsMinimizer D S' bh) (hS' : 1 ≤ S'.card) {r₁ : ℝ} (hr₁0 : 0 < r₁)
    (hr₁ : r₁ ≤ r / 3) (hχ : 4 * (S'.card : ℝ) ≤ n * lp * r₁ ^ 2) (u : S' → ℝ) :
    |lcMean (eball bh r₁) (s.Vc D S') (fun x ↦ s.grad D S' x ⬝ᵥ u)|
      ≤ Tbd n S'.card lm lp r₁ / n * √(sqNorm u) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set K := eball bh r₁ with hK
  set k := S'.card with hk
  have hcard : Fintype.card S' = k := Fintype.card_coe S'
  set G : (S' → ℝ) → ℝ := fun x ↦ Real.exp (-(s.Vc D S' x)) with hG
  have hGd : ContDiff ℝ 1 G :=
    (((s.contDiff_Vc D S' hn).of_le le_top).neg).exp
  set Gb : ℝ := Real.exp (-(n * (s.minJ D S' + lm * r₁ ^ 2 / 8))) with hGb
  have hJbh : s.J D S' bh = s.minJ D S' := (s.isMinimizer_iff D S' bh).mp hbh
  have hgrad := s.grad_eq_zero_of_isMinimizer D S' hn hbh
  have hshell : ∀ x, (r₁ / 2) ^ 2 ≤ sqNorm (x - bh) → sqNorm (x - bh) ≤ (3 * r₁ / 2) ^ 2 →
      G x ≤ Gb := by
    intro x h1 h2
    have hxr : √(sqNorm (x - bh)) ≤ 3 * r₁ / 2 := (sqNorm_le_sq_iff (by linarith)).mp h2
    have hlo := s.J_taylor_lower D S' hn bh (x - bh) (lo := lm * sqNorm (x - bh)) fun t ht ↦
      (H.hess_S' hn h ((sqrt_sqNorm_seg_le bh (x - bh) ht).trans (hxr.trans (by linarith))) _).1
    rw [add_sub_cancel, hgrad, zero_dotProduct, hJbh, add_zero] at hlo
    simp only [hG, hGb, Vc, Real.exp_le_exp]
    have : s.minJ D S' + lm * r₁ ^ 2 / 8 ≤ s.J D S' x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hn'.le]
  have hbd := abs_integral_fderiv_ball_le hGd (fun x ↦ (Real.exp_pos _).le) bh hr₁0
    (Real.exp_pos _).le hshell u
  rw [hcard] at hbd
  have hfd : ∫ x in eball bh r₁, fderiv ℝ G x u
      = -(n : ℝ) * lcInt K (s.Vc D S') (fun x ↦ s.grad D S' x ⬝ᵥ u) := by
    unfold lcInt
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [hG]
    rw [s.fderiv_exp_neg_Vc D S' hn]
    ring
  rw [hfd, abs_mul, abs_neg, abs_of_pos hn'] at hbd
  have hZ := H.core_Z_lower hn h hlp hbh hS' hr₁0 (by linarith) hχ
  rw [← hk, ← hK] at hZ
  set Z := lcInt K (s.Vc D S') (fun _ ↦ 1) with hZdef
  set sq := Real.sqrt (2 * Real.pi / (n * lp)) ^ k with hsq
  have hsq0 : 0 < sq := by positivity
  have hZlow0 : 0 < Real.exp (-(n * s.minJ D S')) * sq / 2 := by positivity
  have hZ0 : 0 < Z := lt_of_lt_of_le hZlow0 hZ
  have hbv := ballVol_pos k
  have hnum0 : 0 ≤ 2 * Gb * ballVol k * (k * r₁ ^ (k - 1) * √(sqNorm u)) := by positivity
  unfold lcMean
  rw [abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0]
  have h5 : |lcInt K (s.Vc D S') (fun x ↦ s.grad D S' x ⬝ᵥ u)|
      ≤ 2 * Gb * ballVol k * (k * r₁ ^ (k - 1) * √(sqNorm u)) / n := by
    rw [le_div_iff₀ hn']; linarith
  have hGbe : Gb = Real.exp (-(n * s.minJ D S')) * Real.exp (-(n * lm * r₁ ^ 2 / 8)) := by
    rw [hGb, ← Real.exp_add]; congr 1; ring
  have h6 : 2 * Gb * ballVol k * (k * r₁ ^ (k - 1) * √(sqNorm u)) / n
      = Tbd n k lm lp r₁ / n * √(sqNorm u) * (Real.exp (-(n * s.minJ D S')) * sq / 2) := by
    rw [hGbe]; unfold Tbd; field_simp; ring
  have h7 : 0 ≤ Tbd n k lm lp r₁ / n * √(sqNorm u) :=
    mul_nonneg (div_nonneg (Tbd_nonneg n k lm lp hr₁0.le) hn'.le) (Real.sqrt_nonneg _)
  calc _ ≤ _ := h5
    _ = _ := h6
    _ ≤ _ := mul_le_mul_of_nonneg_left hZ h7

end NestedHyp

end Scales

end BayesEIVR
