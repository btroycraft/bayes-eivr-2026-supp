import BayesEIVR.AppA.OmitAux3

/-!
# Tools for the omission comparison, IV: the conditional measures

Paper: Appendix A, proof of Theorem `appA:thm:omit`, the paragraph "We first study the conditional
measures on the path": the flux identity, the bound `‖𝐪_t‖ ≤ T_∂` and display `appA:eq:om-cond`.

At a point `(b⋆, d)` of the profile path (`OmitPt`), the conditional measure is
`ν ∝ e^{-V} 1_K` with `V(b) = n J_U(b, d)` (`Vs`) and `K = {‖b - (b̂_U)_S‖ ≤ r₀}`. Expectations are
`lcMean K V`. This file proves that `ν` is strongly log-concave with `Σ = (nλ₋)⁻¹ I`
(`slice_lc`), the lower bound on its normalizer (`slice_Z_lower`), the bound on the flux term
(`slice_boundary`), and the bounds `appA:eq:om-cond` on the mean and the second moment of
`h = b - b⋆` (`slice_mean`, `slice_m2`).

Departures. The flux term is bounded by translating the ball (`abs_integral_fderiv_ball_le`), as
in the nested bound, so the boundary quantity is `T_∂ = Tbd n |S| (λ₋/4) λ₊ r₀`, with exponent
`nλ₋r₀²/32` in place of `nλ₋r₀²/8`; `b⋆` is within `r₀/4` of the center of `K` (the paper has
`r₀/2`); `μ̄ = (2/λ₋){T_∂/n + M₃|S|/(nλ₋)}` and `E‖h‖² ≤ 2|S|/(nλ₋) + 2μ̄²`.
-/

open MeasureTheory Set Matrix

namespace BayesEIVR

/-- `gauss_ball_lower` for a ball about any center. -/
lemma gauss_ball_lower_shift {ι : Type*} [Fintype ι] [Nonempty ι] {c ρ : ℝ} (hc : 0 < c)
    (hρ : 0 < ρ) (hχ : 4 * (Fintype.card ι : ℝ) ≤ c * ρ ^ 2) (ℓ c₀ : ι → ℝ) :
    √(2 * Real.pi / c) ^ Fintype.card ι / 2
      ≤ ∫ x in eball c₀ ρ, Real.exp (-(ℓ ⬝ᵥ (x - c₀)) - c * sqNorm (x - c₀) / 2) := by
  have h := gauss_ball_lower hc hρ hχ ℓ
  have hm1 : MeasurableSet (eball c₀ ρ) := (isCompact_eball _ _).measurableSet
  have hm0 : MeasurableSet (eball (0 : ι → ℝ) ρ) := (isCompact_eball _ _).measurableSet
  set f : (ι → ℝ) → ℝ := fun u ↦ Real.exp (-(ℓ ⬝ᵥ u) - c * sqNorm u / 2) with hf
  have e : ∫ x in eball c₀ ρ, f (x - c₀) = ∫ u in eball (0 : ι → ℝ) ρ, f u := by
    rw [← integral_indicator hm1, ← integral_indicator hm0,
      ← integral_sub_right_eq_self (fun y ↦ (eball (0 : ι → ℝ) ρ).indicator f y) c₀]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ eball c₀ ρ
    · have hx' : x - c₀ ∈ eball (0 : ι → ℝ) ρ := by simpa [mem_eball] using hx
      simp only [indicator_of_mem hx, indicator_of_mem hx']
    · have hx' : x - c₀ ∉ eball (0 : ι → ℝ) ρ := by simpa [mem_eball] using hx
      simp only [indicator_of_notMem hx, indicator_of_notMem hx']
  rw [e]; exact h

namespace Scales

variable {s : Scales} {n p : ℕ} {D : Data n p} {S U : Finset (Fin p)}
  {c : U → ℝ} {r lm lp M3 Bbar Cy Θ : ℝ} {bhU : U → ℝ}

/-- `μ̄`, the bound on the mean displacement of the conditional measure (`appA:eq:om-cond`). -/
noncomputable def omMuBar (n k : ℕ) (lm lp M3 r0 : ℝ) : ℝ :=
  2 / lm * (M3 * ((k : ℝ) / (n * lm)) + NestedHyp.Tbd n k (lm / 4) lp r0 / n)

namespace OmitHyp

variable (H : s.OmitHyp D U c r lm lp M3 Bbar Cy Θ bhU)
include H

section Slice

variable (hn : 0 < n) (hr : 0 < r) (h : S ⊆ U) {r0 : ℝ} (hr0 : 0 < r0) (hr08 : r0 ≤ r / 8)
  {d : Blk S U → ℝ} {bs : S → ℝ} (P : s.OmitPt D h bhU r0 d bs)
include hr hr0 hr08 P

/-- The slice over the ball of radius `3r₀/2` lies in the ball of (O2). -/
lemma slice_ball {b : S → ℝ} (hb : b ∈ eball (rS h bhU) (3 * r0 / 2)) :
    √(sqNorm (join b d - c)) ≤ r := by
  have hd2 : sqNorm (d - rD S bhU) ≤ (r0 / 4) ^ 2 :=
    (sqNorm_le_sq_iff (by linarith)).mpr P.d_near
  exact H.mem_ball (H.join_near hr h hb hd2 (by nlinarith))

omit hr hr08 H in
lemma bs_mem : bs ∈ eball (rS h bhU) (3 * r0 / 2) :=
  (sqNorm_le_sq_iff (by linarith)).mpr (P.b_near.trans (by linarith))

omit hr hr08 H P in
lemma K_subset : eball (rS h bhU) r0 ⊆ eball (rS h bhU) (3 * r0 / 2) := fun b hb ↦
  (sqNorm_le_sq_iff (by linarith)).mpr
    (((sqNorm_le_sq_iff hr0.le).mp hb).trans (by linarith))

omit hr hr08 H in
/-- On `K`, `‖b - b⋆‖ ≤ 5r₀/4`. -/
lemma K_dist {b : S → ℝ} (hb : b ∈ eball (rS h bhU) r0) : √(sqNorm (b - bs)) ≤ 5 * r0 / 4 := by
  have h1 := sqrt_sqNorm_sub_le' b (rS h bhU) bs
  have h2 : √(sqNorm (b - rS h bhU)) ≤ r0 := (sqNorm_le_sq_iff hr0.le).mp hb
  have h3 : √(sqNorm (rS h bhU - bs)) ≤ r0 / 4 := by rw [sqNorm_sub_comm']; exact P.b_near
  linarith

lemma slice_hess {b : S → ℝ} (hb : b ∈ eball (rS h bhU) (3 * r0 / 2)) (e : S → ℝ) :
    lm * sqNorm e ≤ pad U e ⬝ᵥ (s.hess D U (join b d) *ᵥ pad U e) ∧
      pad U e ⬝ᵥ (s.hess D U (join b d) *ᵥ pad U e) ≤ lp * sqNorm e := by
  have := H.o2_hess _ (H.slice_ball hr h hr0 hr08 P hb) (pad U e)
  rwa [sqNorm_pad h] at this

include hn in
/-- Strong convexity of the slice about its stationary point `b⋆`. -/
lemma slice_taylor {b : S → ℝ} (hb : b ∈ eball (rS h bhU) (3 * r0 / 2)) :
    s.J D U (join bs d) + lm / 2 * sqNorm (b - bs) ≤ s.J D U (join b d) ∧
      s.J D U (join b d) ≤ s.J D U (join bs d) + lp / 2 * sqNorm (b - bs) := by
  have hx := H.slice_ball hr h hr0 hr08 P (bs_mem h hr0 P)
  have hy := H.slice_ball hr h hr0 hr08 P hb
  have e : join b d - join bs d = pad U (b - bs) := by
    rw [join_sub, sub_self, join_zero_right]
  have h1 := H.taylor_lower hn hr hx hy
  have h2 := H.taylor_upper hn hr hx hy
  rw [e, P.stat, sqNorm_pad h] at h1 h2
  constructor <;> linarith

include hn in
/-- The conditional measure is strongly log-concave on `K` with `Σ = (nλ₋)⁻¹ I`. -/
lemma slice_lc {b : S → ℝ} (hb : b ∈ eball (rS h bhU) r0) (e : S → ℝ) :
    (n * lm) * sqNorm e ≤ iteratedFDeriv ℝ 2 (s.Vs D U d) b ![e, e] := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [s.iteratedFDeriv_two_Vs D hn]
  have := (H.slice_hess hr h hr0 hr08 P (K_subset h hr0 hb) e).1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith

include hn in
/-- The normalizer of the conditional measure:
`∫_K e^{-V} ≥ e^{-V(b⋆)} (2π/(nλ₊))^{|S|/2}/2` when `nλ₊r₀² ≥ 16|S|`. -/
lemma slice_Z_lower (hlp : 0 < lp) (hS : 1 ≤ S.card)
    (hχ : 16 * (S.card : ℝ) ≤ n * lp * r0 ^ 2) :
    Real.exp (-(n * s.J D U (join bs d))) * √(2 * Real.pi / (n * lp)) ^ S.card / 2
      ≤ lcInt (eball (rS h bhU) r0) (s.Vs D U d) (fun _ ↦ 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nonempty S := Finset.Nonempty.to_subtype (Finset.card_pos.mp hS)
  set K := eball (rS h bhU) r0 with hK
  set K₀ := eball bs (r0 / 2) with hK₀
  have hKc : IsCompact K := isCompact_eball _ _
  have hK₀c : IsCompact K₀ := isCompact_eball _ _
  have hsub : K₀ ⊆ K := by
    intro b hb
    have h1 := sqrt_sqNorm_sub_le' b bs (rS h bhU)
    have h2 : √(sqNorm (b - bs)) ≤ r0 / 2 := (sqNorm_le_sq_iff (by linarith)).mp hb
    exact (sqNorm_le_sq_iff hr0.le).mpr (by linarith [P.b_near])
  have hVc : Continuous (s.Vs D U d) := s.continuous_Vs D hn d
  have hgauss := gauss_ball_lower_shift (c := n * lp) (ρ := r0 / 2) (by positivity)
    (by positivity) (by rw [Fintype.card_coe]; nlinarith) (0 : S → ℝ) bs
  rw [Fintype.card_coe] at hgauss
  have hcont : Continuous fun b : S → ℝ ↦ Real.exp (-(n * s.J D U (join bs d)))
      * Real.exp (-((0 : S → ℝ) ⬝ᵥ (b - bs)) - n * lp * sqNorm (b - bs) / 2) := by fun_prop
  have h1 : ∫ b in K₀, Real.exp (-(n * s.J D U (join bs d)))
        * Real.exp (-((0 : S → ℝ) ⬝ᵥ (b - bs)) - n * lp * sqNorm (b - bs) / 2)
      ≤ ∫ b in K₀, 1 * Real.exp (-(s.Vs D U d b)) := by
    refine setIntegral_mono_on (hcont.continuousOn.integrableOn_compact hK₀c)
      ((integrableOn_mul_exp hKc hVc (continuous_const (y := (1 : ℝ)))).mono_set hsub)
      hK₀c.measurableSet fun b hb ↦ ?_
    have hup := (H.slice_taylor hn hr h hr0 hr08 P (K_subset h hr0 (hsub hb))).2
    rw [one_mul, ← Real.exp_add, Real.exp_le_exp, zero_dotProduct]
    simp only [Vs, Js]
    nlinarith [mul_le_mul_of_nonneg_left hup hn'.le]
  have h2 : ∫ b in K₀, 1 * Real.exp (-(s.Vs D U d b)) ≤ lcInt K (s.Vs D U d) (fun _ ↦ 1) :=
    setIntegral_mono_set (integrableOn_mul_exp hKc hVc (continuous_const (y := (1 : ℝ))))
      (ae_of_all _ fun b ↦ by positivity) (ae_of_all _ hsub)
  rw [integral_const_mul] at h1
  have h3 := mul_le_mul_of_nonneg_left hgauss (Real.exp_pos (-(n * s.J D U (join bs d)))).le
  calc _ = Real.exp (-(n * s.J D U (join bs d))) * (√(2 * Real.pi / (n * lp)) ^ S.card / 2) := by
        ring
    _ ≤ _ := h3
    _ ≤ _ := h1
    _ ≤ _ := h2

include hn in
/-- The flux term of the conditional measure (the flux identity and `‖𝐪_t‖ ≤ T_∂` in the proof of
`appA:thm:omit`): `|E_ν[∇_b J_U(b, d) · e]| ≤ (T_∂/n) ‖e‖`. -/
lemma slice_boundary (hlm : 0 < lm) (hlp : 0 < lp) (hS : 1 ≤ S.card)
    (hχ : 16 * (S.card : ℝ) ≤ n * lp * r0 ^ 2) (e : S → ℝ) :
    |lcMean (eball (rS h bhU) r0) (s.Vs D U d) (fun b ↦ s.grad D U (join b d) ⬝ᵥ pad U e)|
      ≤ NestedHyp.Tbd n S.card (lm / 4) lp r0 / n * √(sqNorm e) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set K := eball (rS h bhU) r0 with hK
  set k := S.card with hk
  have hcard : Fintype.card S = k := Fintype.card_coe S
  set G : (S → ℝ) → ℝ := fun x ↦ Real.exp (-(s.Vs D U d x)) with hG
  have hGd : ContDiff ℝ 1 G := (((s.contDiff_Vs D hn d).of_le le_top).neg).exp
  set Gb : ℝ := Real.exp (-(n * (s.J D U (join bs d) + lm * r0 ^ 2 / 32))) with hGb
  have hshell : ∀ x, (r0 / 2) ^ 2 ≤ sqNorm (x - rS h bhU) →
      sqNorm (x - rS h bhU) ≤ (3 * r0 / 2) ^ 2 → G x ≤ Gb := by
    intro x h1 h2
    have hlo := (H.slice_taylor hn hr h hr0 hr08 P h2).1
    have h3 : r0 / 2 ≤ √(sqNorm (x - rS h bhU)) := Real.le_sqrt_of_sq_le h1
    have h4 := sqrt_sqNorm_sub_le' x bs (rS h bhU)
    have h5 : r0 / 4 ≤ √(sqNorm (x - bs)) := by linarith [P.b_near]
    have h6 : (r0 / 4) ^ 2 ≤ sqNorm (x - bs) := by
      have := pow_le_pow_left₀ (by positivity) h5 2
      rwa [Real.sq_sqrt (sqNorm_nonneg _)] at this
    simp only [hG, hGb, Vs, Js, Real.exp_le_exp]
    have : s.J D U (join bs d) + lm * r0 ^ 2 / 32 ≤ s.J D U (join x d) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hn'.le]
  have hbd := abs_integral_fderiv_ball_le hGd (fun x ↦ (Real.exp_pos _).le) (rS h bhU) hr0
    (Real.exp_pos _).le hshell e
  rw [hcard] at hbd
  have hfd : ∫ x in eball (rS h bhU) r0, fderiv ℝ G x e
      = -(n : ℝ) * lcInt K (s.Vs D U d) (fun b ↦ s.grad D U (join b d) ⬝ᵥ pad U e) := by
    unfold lcInt
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [hG]
    rw [s.fderiv_exp_neg_Vs D hn]
    ring
  rw [hfd, abs_mul, abs_neg, abs_of_pos hn'] at hbd
  have hZ := H.slice_Z_lower hn hr h hr0 hr08 P hlp hS hχ
  rw [← hk, ← hK] at hZ
  set Z := lcInt K (s.Vs D U d) (fun _ ↦ 1) with hZdef
  set sq := Real.sqrt (2 * Real.pi / (n * lp)) ^ k with hsq
  have hsq0 : 0 < sq := by positivity
  have hZlow0 : 0 < Real.exp (-(n * s.J D U (join bs d))) * sq / 2 := by positivity
  have hZ0 : 0 < Z := lt_of_lt_of_le hZlow0 hZ
  have hbv := ballVol_pos k
  unfold lcMean
  rw [abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0]
  have h5 : |lcInt K (s.Vs D U d) (fun b ↦ s.grad D U (join b d) ⬝ᵥ pad U e)|
      ≤ 2 * Gb * ballVol k * (k * r0 ^ (k - 1) * √(sqNorm e)) / n := by
    rw [le_div_iff₀ hn']; linarith
  have hGbe : Gb = Real.exp (-(n * s.J D U (join bs d)))
      * Real.exp (-(n * (lm / 4) * r0 ^ 2 / 8)) := by
    rw [hGb, ← Real.exp_add]; congr 1; ring
  have h6 : 2 * Gb * ballVol k * (k * r0 ^ (k - 1) * √(sqNorm e)) / n
      = NestedHyp.Tbd n k (lm / 4) lp r0 / n * √(sqNorm e)
        * (Real.exp (-(n * s.J D U (join bs d))) * sq / 2) := by
    rw [hGbe]; unfold NestedHyp.Tbd; field_simp; ring
  have h7 : 0 ≤ NestedHyp.Tbd n k (lm / 4) lp r0 / n * √(sqNorm e) :=
    mul_nonneg (div_nonneg (NestedHyp.Tbd_nonneg n k (lm / 4) lp hr0.le) hn'.le)
      (Real.sqrt_nonneg _)
  calc _ ≤ _ := h5
    _ = _ := h6
    _ ≤ _ := mul_le_mul_of_nonneg_left hZ h7

omit hr hr08 H P in
include hn in
/-- The mean of `b - b⋆` under the conditional measure, tested against `u`. -/
lemma slice_mean_dot (u : S → ℝ) :
    lcMean (eball (rS h bhU) r0) (s.Vs D U d) (fun b ↦ u ⬝ᵥ (b - bs))
      = u ⬝ᵥ (lcMeanVec (eball (rS h bhU) r0) (s.Vs D U d) - bs) := by
  have hK : IsCompact (eball (rS h bhU) r0) := isCompact_eball _ _
  have hK0 : 0 < volume (eball (rS h bhU) r0) := volume_eball_pos _ hr0
  have hVc : Continuous (s.Vs D U d) := s.continuous_Vs D hn d
  have e : (fun x : S → ℝ ↦ u ⬝ᵥ (x - bs)) = fun x ↦ (u ⬝ᵥ x) - u ⬝ᵥ bs := by
    funext x; rw [dotProduct_sub]
  rw [e, lcMean_sub hK hK0 hVc (by fun_prop) continuous_const, lcMean_dot hK hVc,
    lcMean_const hK hK0 hVc, dotProduct_sub]

include hn in
/-- `E‖h‖² ≤ 2|S|/(nλ₋) + 2‖μ‖²` for `h = b - b⋆` with mean `μ`. -/
lemma slice_m2_mean (hlm : 0 < lm) :
    lcMean (eball (rS h bhU) r0) (s.Vs D U d) (fun b ↦ sqNorm (b - bs))
      ≤ 2 * ((S.card : ℝ) / (n * lm))
        + 2 * sqNorm (lcMeanVec (eball (rS h bhU) r0) (s.Vs D U d) - bs) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set K := eball (rS h bhU) r0 with hKdef
  set V := s.Vs D U d with hVdef
  have hK : IsCompact K := isCompact_eball _ _
  have hKc : Convex ℝ K := convex_eball _ _
  have hK0 : 0 < volume K := volume_eball_pos _ hr0
  have hVc : Continuous V := s.continuous_Vs D hn d
  have hsq := lc_sqNorm_le hK hKc hK0 ((s.contDiff_Vs D hn d).of_le le_top)
    (by positivity : (0 : ℝ) < n * lm) fun b hb e ↦ H.slice_lc hn hr h hr0 hr08 P hb e
  rw [Fintype.card_coe] at hsq
  set m := lcMeanVec K V with hm
  have hdecomp : ∀ x : S → ℝ, x - bs = (x - m) + (m - bs) := fun x ↦ by abel
  have h1 := lcMean_mono hK hVc (f := fun x ↦ sqNorm (x - bs))
    (g := fun x ↦ 2 * sqNorm (m - bs) + 2 * sqNorm (x - m) + 0 * sqNorm (x - m))
    (by fun_prop) (by fun_prop) fun x _ ↦ by
      rw [hdecomp x]; linarith [sqNorm_add_le_two (x - m) (m - bs)]
  rw [lcMean_lin hK hK0 hVc (by fun_prop) (by fun_prop)] at h1
  linarith

include hn in
/-- The mean displacement of the conditional measure, `‖μ_t‖ ≤ μ̄` (`appA:eq:om-cond`). -/
lemma slice_mean (hlm : 0 < lm) (hlp : 0 < lp) (hM3 : 0 ≤ M3) (hS : 1 ≤ S.card)
    (hε : M3 * r0 ≤ lm / 3) (hχ : 16 * (S.card : ℝ) ≤ n * lp * r0 ^ 2) :
    √(sqNorm (lcMeanVec (eball (rS h bhU) r0) (s.Vs D U d) - bs))
      ≤ omMuBar n S.card lm lp M3 r0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm2 := H.slice_m2_mean hn hr h hr0 hr08 P hlm
  have hμdot := fun u ↦ slice_mean_dot (s := s) (D := D) (bhU := bhU) (d := d) (bs := bs)
    hn h hr0 u
  set K := eball (rS h bhU) r0 with hKdef
  set V := s.Vs D U d with hVdef
  set A := subS h (s.hess D U (join bs d)) with hAdef
  set k := S.card with hk
  set δ := (k : ℝ) / (n * lm) with hδ
  set Tb := NestedHyp.Tbd n k (lm / 4) lp r0 with hTb
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hS
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hTb0 : 0 ≤ Tb := NestedHyp.Tbd_nonneg n k (lm / 4) lp hr0.le
  have hμb0 : 0 ≤ omMuBar n k lm lp M3 r0 := by rw [omMuBar]; positivity
  have hK : IsCompact K := isCompact_eball _ _
  have hK0 : 0 < volume K := volume_eball_pos _ hr0
  have hVc : Continuous V := s.continuous_Vs D hn d
  have hAb := fun u ↦ H.slice_hess hr h hr0 hr08 P (bs_mem h hr0 P) u
  set μ := lcMeanVec K V - bs with hμ
  have hxK : ∀ x ∈ K, √(sqNorm (x - bs)) ≤ 5 * r0 / 4 := fun x hx ↦ K_dist h hr0 P hx
  have hμr : √(sqNorm μ) ≤ 5 * r0 / 4 := by
    refine sqrt_sqNorm_le_of_dot (by positivity) fun w ↦ ?_
    rw [dotProduct_comm, ← hμdot w]
    have := lcMean_abs_le hK hVc (f := fun x ↦ w ⬝ᵥ (x - bs))
      (g := fun _ ↦ 5 * r0 / 4 * √(sqNorm w)) (by fun_prop) continuous_const fun x hx ↦ by
        have h1 := abs_dot_le w (x - bs)
        have h2 := mul_le_mul_of_nonneg_left (hxK x hx) (Real.sqrt_nonneg (sqNorm w))
        linarith
    rwa [lcMean_const hK hK0 hVc] at this
  set ν := √(sqNorm μ) with hν
  have hν0 : 0 ≤ ν := Real.sqrt_nonneg _
  have hν2 : ν ^ 2 = sqNorm μ := Real.sq_sqrt (sqNorm_nonneg _)
  have hAμ : ∀ x : S → ℝ, (A *ᵥ μ) ⬝ᵥ (x - bs)
      = pad U (x - bs) ⬝ᵥ (s.hess D U (join bs d) *ᵥ pad U μ) := fun x ↦ by
    rw [dotProduct_comm, hAdef, dot_subS]
  have hq : μ ⬝ᵥ (A *ᵥ μ) = lcMean K V (fun x ↦ (A *ᵥ μ) ⬝ᵥ (x - bs)) := by
    rw [hμdot, dotProduct_comm]
  have hgc : Continuous fun b : S → ℝ ↦ s.grad D U (join b d) ⬝ᵥ pad U μ :=
    ((s.continuous_grad D U).comp (continuous_join_left d)).dotProduct continuous_const
  have hT := H.slice_boundary hn hr h hr0 hr08 P hlm hlp hS hχ μ
  have hxs := H.slice_ball hr h hr0 hr08 P (bs_mem h hr0 P)
  have hR : |lcMean K V (fun x ↦ (A *ᵥ μ) ⬝ᵥ (x - bs) - s.grad D U (join x d) ⬝ᵥ pad U μ)|
      ≤ M3 / 2 * ν * (2 * δ + 2 * sqNorm μ) := by
    have h1 := lcMean_abs_le hK hVc
      (f := fun x ↦ (A *ᵥ μ) ⬝ᵥ (x - bs) - s.grad D U (join x d) ⬝ᵥ pad U μ)
      (g := fun x ↦ 0 + M3 / 2 * ν * sqNorm (x - bs) + 0 * sqNorm (x - bs))
      (((by fun_prop : Continuous fun x : S → ℝ ↦ (A *ᵥ μ) ⬝ᵥ (x - bs))).sub hgc)
      (by fun_prop) fun x hx ↦ by
        have hxb := H.slice_ball hr h hr0 hr08 P (K_subset h hr0 hx)
        have hx' : join bs d ∈ eball c r := (mem_eball_sqrt hr).mpr hxs
        have hy' : join x d ∈ eball c r := (mem_eball_sqrt hr).mpr hxb
        have e : join x d - join bs d = pad U (x - bs) := by
          rw [join_sub, sub_self, join_zero_right]
        have h2 := s.grad_taylor2_le D U hn (join bs d) (pad U (x - bs)) (pad U μ) (M := M3)
          fun t ht ↦ H.o2_d3 _ (by
            have := (mem_eball_sqrt hr).mp (seg_mem_eball hx' hy' ht)
            rwa [e] at this)
        have e2 : join bs d + pad U (x - bs) = join x d := by rw [← e]; abel
        rw [e2, P.stat, sub_zero, Real.sq_sqrt (sqNorm_nonneg _), sqNorm_pad h, sqNorm_pad h,
          ← hAμ x] at h2
        rw [abs_sub_comm]
        linarith
    rw [lcMean_lin hK hK0 hVc (by fun_prop) (by fun_prop)] at h1
    have h3 : 0 ≤ M3 / 2 * ν := by positivity
    have h4 := mul_le_mul_of_nonneg_left hm2 h3
    linarith
  rw [lcMean_sub hK hK0 hVc (by fun_prop) hgc, ← hq] at hR
  have h5 : lm * ν ^ 2 ≤ μ ⬝ᵥ (A *ᵥ μ) := by
    rw [hν2, hAdef, dot_subS]; exact (hAb μ).1
  have h6 : μ ⬝ᵥ (A *ᵥ μ) ≤ Tb / n * ν + M3 / 2 * ν * (2 * δ + 2 * ν ^ 2) := by
    rw [hν2]
    have := (abs_le.mp hR).2
    have := (abs_le.mp hT).2
    linarith
  have h7 : M3 * ν ≤ lm / 2 := by
    have := mul_le_mul_of_nonneg_left hμr hM3
    nlinarith
  rcases hν0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact hμb0
  · have h8 : lm * ν ≤ Tb / n + M3 * δ + M3 * ν * ν := by
      have e6 : Tb / n * ν + M3 / 2 * ν * (2 * δ + 2 * ν ^ 2)
          = (Tb / n + M3 * δ + M3 * ν * ν) * ν := by ring
      have e5 : lm * ν ^ 2 = lm * ν * ν := by ring
      have : lm * ν * ν ≤ (Tb / n + M3 * δ + M3 * ν * ν) * ν := by
        rw [← e6, ← e5]; exact h5.trans h6
      exact le_of_mul_le_mul_right this hpos
    have h9 : lm / 2 * ν ≤ Tb / n + M3 * δ := by
      have := mul_le_mul_of_nonneg_right h7 hν0
      linarith
    rw [omMuBar]
    have e : 2 / lm * (M3 * δ + Tb / n) = (Tb / n + M3 * δ) / (lm / 2) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith

include hn in
/-- The second moment of the conditional measure, `E‖h‖² ≤ 2|S|/(nλ₋) + 2μ̄²`
(`appA:eq:om-cond`). -/
lemma slice_m2 (hlm : 0 < lm) (hlp : 0 < lp) (hM3 : 0 ≤ M3) (hS : 1 ≤ S.card)
    (hε : M3 * r0 ≤ lm / 3) (hχ : 16 * (S.card : ℝ) ≤ n * lp * r0 ^ 2) :
    lcMean (eball (rS h bhU) r0) (s.Vs D U d) (fun b ↦ sqNorm (b - bs))
      ≤ 2 * ((S.card : ℝ) / (n * lm)) + 2 * omMuBar n S.card lm lp M3 r0 ^ 2 := by
  have h1 := H.slice_m2_mean hn hr h hr0 hr08 P hlm
  have h2 := H.slice_mean hn hr h hr0 hr08 P hlm hlp hM3 hS hε hχ
  have h3 : sqNorm (lcMeanVec (eball (rS h bhU) r0) (s.Vs D U d) - bs)
      ≤ omMuBar n S.card lm lp M3 r0 ^ 2 :=
    (sqNorm_le_sq_iff ((Real.sqrt_nonneg _).trans h2)).mpr h2
  linarith

end Slice

end OmitHyp

/-- Orders of the moment bounds of the conditional measure (the last paragraph of the step on
the conditional measures in the proof of `appA:thm:omit`): `μ̄ ≤ C₄|S|/n` and
`2|S|/(nλ₋) + 2μ̄² ≤ C₅|S|/n` with `C₄ = (2/λ₋)(1 + M₃/λ₋)` and `C₅ = 2/λ₋ + 2C₄²`. -/
lemma omMuBar_orders {n k : ℕ} {lm lp M3 r0 : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n) (hlm : 0 < lm)
    (hM3 : 0 ≤ M3) (hr0 : 0 ≤ r0) (hT : NestedHyp.Tbd n k (lm / 4) lp r0 ≤ 1) :
    0 ≤ omMuBar n k lm lp M3 r0 ∧
    omMuBar n k lm lp M3 r0 ≤ 2 / lm * (1 + M3 / lm) * ((k : ℝ) / n) ∧
    2 * ((k : ℝ) / (n * lm)) + 2 * omMuBar n k lm lp M3 r0 ^ 2
      ≤ (2 / lm + 2 * (2 / lm * (1 + M3 / lm)) ^ 2) * ((k : ℝ) / n) := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hT0 := NestedHyp.Tbd_nonneg n k (lm / 4) lp hr0
  have hκ0 : 0 ≤ (k : ℝ) / n := by positivity
  have hκ1 : (k : ℝ) / n ≤ 1 := by rw [div_le_one hn']; exact hkn'
  have h0 : 0 ≤ omMuBar n k lm lp M3 r0 := by rw [omMuBar]; positivity
  have h1 : omMuBar n k lm lp M3 r0 ≤ 2 / lm * (1 + M3 / lm) * ((k : ℝ) / n) := by
    rw [omMuBar]
    have e1 : M3 * ((k : ℝ) / (n * lm)) = M3 / lm * ((k : ℝ) / n) := by field_simp
    have e2 : NestedHyp.Tbd n k (lm / 4) lp r0 / n ≤ (k : ℝ) / n := by
      apply div_le_div_of_nonneg_right _ hn'.le
      linarith
    rw [e1]
    have h2 : 0 ≤ 2 / lm := by positivity
    have := mul_le_mul_of_nonneg_left
      (add_le_add_right e2 (M3 / lm * ((k : ℝ) / n))) h2
    calc _ ≤ 2 / lm * (M3 / lm * ((k : ℝ) / n) + (k : ℝ) / n) := this
      _ = _ := by ring
  refine ⟨h0, h1, ?_⟩
  set C4 := 2 / lm * (1 + M3 / lm) with hC4
  have hC40 : 0 ≤ C4 := by rw [hC4]; positivity
  have h3 : omMuBar n k lm lp M3 r0 ^ 2 ≤ C4 ^ 2 * ((k : ℝ) / n) := by
    have h4 : omMuBar n k lm lp M3 r0 ^ 2 ≤ (C4 * ((k : ℝ) / n)) ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    have h5 : (C4 * ((k : ℝ) / n)) ^ 2 ≤ C4 ^ 2 * ((k : ℝ) / n) := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith
    linarith
  have e3 : 2 * ((k : ℝ) / (n * lm)) = 2 / lm * ((k : ℝ) / n) := by field_simp
  rw [e3]
  linarith

end Scales

end BayesEIVR
