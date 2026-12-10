import BayesEIVR.AppA.NestedAux10

/-!
# The relative nested bound

Paper: Appendix A, Definition `appA:def:N` (Hypotheses for the nested comparison) and Theorem
`appA:thm:nested` (Relative nested bound), display `appA:eq:main`.

For a nested pair `∅ ≠ S' ⊊ S` with added block `D = S \ S'`, the theorem bounds
`log(m_S/m_{S'})` without forming the two normalized integrals. Definition `appA:def:N` is
`Scales.NestedHyp` (file `NestedAux3`), the realized score bias `L̃_D` of `appA:eq:leak` is
`Scales.Ltilde` (file `NestedAux2`), and `{(∇²J_S(b̂_{S'}, 0_D)⁻¹)_{DD}}⁻¹` is
`omitCurv (Dpred S' S) (s.hess D S (pad S b̂_{S'}))`.

The proof follows the paper: the fiber identity splits `m_S` at a core ball of `S'`
(`NestedAux8`), the tails are bounded by volume and Gaussian estimates (`NestedAux6`,
`NestedAux9`), the core is treated by the exponential-moment bound for strongly log-concave
measures (`NestedAux1`, `NestedAux7`), and the mean score is controlled by the Brascamp–Lieb
moment bounds and the mean identity (`NestedAux4`, `NestedAux5`).

Departures from the paper.
* The exponential-moment bound (part (a) of the log-concave fact) is derived directly from the
  Prékopa–Leindler inequality with weights `(1 - τ, τ)` and `τ → 1`, in place of the logarithmic
  Sobolev inequality and Herbst's argument.
* The Gaussian vector `ξ` of `appA:eq:nest-dec` is not introduced: the integral over the added
  coordinates `d` is kept, the exponential-moment bound is applied to `b' ↦ n s(b')ᵀd` at fixed
  `d`, and the Gaussian integral over `d` is evaluated at the end. This gives the same bound
  `appA:eq:nest-core` and avoids matrix square roots.
* The boundary term of the mean identity `appA:eq:mean` is bounded by translating the ball in
  place of the divergence theorem, with `T_∂` carrying `e^{-nλ₋r₁²/8}` in place of
  `e^{-nλ₋r₁²/2}`.
* The radii are `r₂ = ε r̄₂`, `r₁ = ε r̄₁` with `r̄₂ = min{1, r/4, λ₋²/(80λ₊(M₃ + 1))}` and
  `r̄₁ = min{λ₋r̄₂/(8λ₊), (Θ_min/(2λ₊))^{1/2}}`; the tails are bounded by volume and Gaussian
  estimates on `ℝ^S` and on the fiber (no chi-square tail in `d`, and `log 3 ≤ 2` in place of
  `log(1 + T₁) + T₃ ≤ 2`); the third-moment constant is `5` in place of `8√e`. The constants
  `c₁`, `c₂`, `c₃` are the explicit `nestedC1`, `nestedC2`, `nestedC3`; `c₂` is a polynomial in
  `λ₋⁻¹`, `λ₊`, `M₃`, `M₄`, `B̄`, `C_y`, `ω` and `(σ²τ_β²)⁻¹` with nonnegative coefficients.
-/

open MeasureTheory Set Matrix

namespace BayesEIVR

namespace Scales

variable {s : Scales} {n p : ℕ} {D : Data n p} {S' S : Finset (Fin p)}
  {c : S' → ℝ} {r lm lp M3 M4 Bbar Cy Θ : ℝ} {bh : S' → ℝ}

namespace NestedHyp

variable (H : s.NestedHyp D S' S c r lm lp M3 M4 Bbar Cy Θ bh)
include H

set_option maxHeartbeats 1000000 in
-- the proof is one long chain of estimates and exceeds the default limit
/-- The quadratic form of the mean score (`appA:eq:nest-v`, `appA:eq:W` and the order of the
corrections): `n zᵀ(𝐇₀⁻¹)_{DD}z/(2a₂) ≤ (1 + ε/2) nγ + (c₂/ε){…}` for `a₂ ≥ 1 - ε/8`. -/
lemma nested_quad (hn : 0 < n) (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm) (hlmlp : lm ≤ lp)
    (hM3 : 0 ≤ M3) (hM4 : 0 ≤ M4) (hbh : s.IsMinimizer D S' bh) (hS' : 1 ≤ S'.card)
    (hk'n : S'.card ≤ n) {ε r₁ a₂ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hr₁0 : 0 < r₁)
    (hr₁ : r₁ ≤ r / 3) (hr₁1 : r₁ ≤ 1) (hεc : M3 * r₁ ≤ lm / 2)
    (hχ : 4 * (S'.card : ℝ) ≤ n * lp * r₁ ^ 2) (hTb : Tbd n S'.card lm lp r₁ ≤ 1)
    (ha₂ : 1 - ε / 8 ≤ a₂)
    (hg4 : M3 * (lp * √(2 * (s.minJ D S' - s.minJ D S) / lm)) / lm ^ 2 ≤ ε / 8)
    (hg7 : lp * √(2 * (s.minJ D S' - s.minJ D S) / lm) ≤ lp)
    (hg8 : lp * √(2 * (s.minJ D S' - s.minJ D S) / lm) / lm ≤ r / 2) :
    n * (zvec s D S' S bh r₁ ⬝ᵥ ((omitCurv (Dpred S' S) (s.hess D S (pad S bh)))⁻¹
        *ᵥ zvec s D S' S bh r₁)) / (2 * a₂)
      ≤ (1 + ε / 2) * (n * (s.minJ D S' - s.minJ D S))
        + nestedC2 s lm lp M3 M4 Bbar Cy / ε *
          ((S'.card : ℝ) ^ 2 * sqNorm (s.Ltilde D S' S bh) / n
            + (S'.card : ℝ) ^ 2 / n ^ 2 * (n * (s.minJ D S' - s.minJ D S)) + 1 / n
            + (S'.card : ℝ) ^ 3 / n ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlp : 0 < lp := lt_of_lt_of_le hlm hlmlp
  have hCy := H.Cy_nonneg hn
  have hB := H.Bbar_nonneg
  have hr₁h : r₁ ≤ r / 2 := by linarith
  have hγ0 : 0 ≤ s.minJ D S' - s.minJ D S := gamma_nonneg h
  have hg00 : 0 ≤ lp * √(2 * (s.minJ D S' - s.minJ D S) / lm) := by positivity
  have hg0 : ∀ y : Blk S' S → ℝ, |s.grad D S (pad S bh) ⬝ᵥ padD S' y|
      ≤ lp * √(2 * (s.minJ D S' - s.minJ D S) / lm) * √(sqNorm y) := by
    intro y
    have := H.grad0_le hn h hr hlm hlp hbh (padD S' y)
    rwa [sqNorm_padD h] at this
  obtain ⟨hm2, hcop, hm3⟩ := H.core_moments hn h hlm hlp hM3 hbh hS' hr₁0 hr₁ hεc hχ
  have hTbn := fun u ↦ H.core_boundary hn h hlm hlp hbh hS' hr₁0 hr₁ hχ u
  have hTb0 := Tbd_nonneg n S'.card lm lp hr₁0.le
  obtain ⟨hμb0, hom2, hocop, hom3⟩ := moment_orders hS' hk'n hlm hM3 hTb0 hTb
  have hδ0 : 0 ≤ delta2 n S'.card lm := by unfold delta2; positivity
  have hm20 : 0 ≤ 2 * delta2 n S'.card lm + 2 * muBar n S'.card lm lp M3 r₁ ^ 2 := by
    positivity
  have hcop0 : 0 ≤ 4 / (n * lm) + 2 * muBar n S'.card lm lp M3 r₁ ^ 2 := by positivity
  have hm30 : 0 ≤ 4 * (5 * (delta2 n S'.card lm * √(delta2 n S'.card lm))
      + muBar n S'.card lm lp M3 r₁ ^ 3) := by positivity
  have hT0 : 0 ≤ Tbd n S'.card lm lp r₁ / n := by positivity
  have hT1 : Tbd n S'.card lm lp r₁ / n ≤ 1 / n := div_le_div_of_nonneg_right hTb hn'.le
  have hL0 : 0 ≤ √(sqNorm (s.Ltilde D S' S bh)) := Real.sqrt_nonneg _
  have hscore := fun y ↦ H.core_score hn h hr hlm hlp hM4 hbh hr₁0 hr₁h hr₁1 hcop0 hT0 hg00
    hm2 hcop hm3 hTbn y (hg0 y)
  have hg0γ : (lp * √(2 * (s.minJ D S' - s.minJ D S) / lm)) ^ 2
      ≤ 2 * lp ^ 2 / lm * (s.minJ D S' - s.minJ D S) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  have hSE2 := scoreErr_sq_le s (M3 := M3) hS' hk'n hlm hlmlp hM4 hB hCy hm20 hm30 hcop0 hT0
    hg00 hL0 hγ0 hom2 hocop hom3 hT1 hg7 hg0γ
  rw [Real.sq_sqrt (sqNorm_nonneg _)] at hSE2
  obtain ⟨hSE0, -⟩ := scoreErr_le_sum s (L := √(sqNorm (s.Ltilde D S' S bh))) hlm hlp hM4 hB
    hCy hm20 hm30 hcop0 hT0 hg00 hL0 hg7
  -- the Schur complement
  have hH₀T : (s.hess D S (pad S bh))ᵀ = s.hess D S (pad S bh) := s.hess_transpose D S _
  have hpos := fun z ↦ (H.hess0 h hr z).1
  have hupp := fun z ↦ (H.hess0 h hr z).2
  have hSchT := omitCurv_transpose (Dpred S' S) hH₀T
  have hSlo := fun d : Blk S' S → ℝ ↦ (schurD_bounds hH₀T hlm hpos hupp d).1
  have hSdet := isUnit_det_of_pd hSchT hlm hSlo
  have hSiT := inv_transpose_of_symm hSchT
  have hSi0 := fun x ↦ inv_psd hSchT hlm hSlo x
  have hq0 := H.quad_grad0_le hn h hr hlm hlp hM3 hbh hg8
  have hgrS' : ∀ j : S, (j : Fin p) ∈ S' → s.grad D S (pad S bh) j = 0 := by
    intro j hj
    have := s.grad_pad_mem D h bh j hj
    rw [s.grad_eq_zero_of_isMinimizer D S' hn hbh] at this
    simpa using this
  have hsq0 := quad_inv_schurD hH₀T hlm hpos (s.grad D S (pad S bh)) hgrS'
  -- abbreviations
  set γ := s.minJ D S' - s.minJ D S with hγdef
  set g0 := lp * √(2 * γ / lm) with hg0def
  set SE := scoreErr s lm lp M4 Bbar Cy
    (2 * delta2 n S'.card lm + 2 * muBar n S'.card lm lp M3 r₁ ^ 2)
    (4 * (5 * (delta2 n S'.card lm * √(delta2 n S'.card lm)) + muBar n S'.card lm lp M3 r₁ ^ 3))
    (4 / (n * lm) + 2 * muBar n S'.card lm lp M3 r₁ ^ 2) (Tbd n S'.card lm lp r₁ / n) g0
    (√(sqNorm (s.Ltilde D S' S bh))) with hSE
  set Sch := omitCurv (Dpred S' S) (s.hess D S (pad S bh)) with hSch
  set z := zvec s D S' S bh r₁ with hz
  set gr := s.grad D S (pad S bh) with hgr
  set sh : Blk S' S → ℝ := -(rD S' gr) with hsh
  set w := z - sh with hw
  have hwn : √(sqNorm w) ≤ SE := by
    refine sqrt_sqNorm_le_of_dot hSE0 fun y ↦ ?_
    have h1 := hscore y
    rw [← zvec_dot hn h r₁ y] at h1
    have e : w ⬝ᵥ y = z ⬝ᵥ y - -(gr ⬝ᵥ padD S' y) := by
      rw [hw, hsh, sub_dotProduct, neg_dotProduct, dot_padD h]
    rw [e]; exact h1
  have hzw : z = sh + w := by rw [hw]; abel
  have hy := quad_add_le_young hSiT hSi0 (t := ε / 8) (by positivity) sh w
  rw [← hzw] at hy
  have hsq : sh ⬝ᵥ (Sch⁻¹ *ᵥ sh) = gr ⬝ᵥ ((s.hess D S (pad S bh))⁻¹ *ᵥ gr) := by
    rw [hsq0, hsh, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have hwq : w ⬝ᵥ (Sch⁻¹ *ᵥ w) ≤ SE ^ 2 / lm := by
    have h1 := quad_inv_le hlm hSlo hSdet w
    have h2 : sqNorm w ≤ SE ^ 2 := (sqNorm_le_sq_iff hSE0).mpr hwn
    exact h1.trans (div_le_div_of_nonneg_right h2 hlm.le)
  have h3 : sh ⬝ᵥ (Sch⁻¹ *ᵥ sh) ≤ 2 * (1 + ε / 8) * γ := by
    rw [hsq]
    refine hq0.trans (mul_le_mul_of_nonneg_right ?_ hγ0)
    linarith
  have hQ : n * (z ⬝ᵥ (Sch⁻¹ *ᵥ z))
      ≤ (1 + ε / 8) * (2 * (1 + ε / 8) * (n * γ)) + (1 + (ε / 8)⁻¹) * (n * SE ^ 2 / lm) := by
    have h4 := mul_le_mul_of_nonneg_left hy hn'.le
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ n * (1 + ε / 8))
    have h6 := mul_le_mul_of_nonneg_left hwq (by positivity : (0 : ℝ) ≤ n * (1 + (ε / 8)⁻¹))
    have e1 : (n : ℝ) * ((1 + ε / 8) * (sh ⬝ᵥ (Sch⁻¹ *ᵥ sh))
        + (1 + (ε / 8)⁻¹) * (w ⬝ᵥ (Sch⁻¹ *ᵥ w)))
        = n * (1 + ε / 8) * (sh ⬝ᵥ (Sch⁻¹ *ᵥ sh))
          + n * (1 + (ε / 8)⁻¹) * (w ⬝ᵥ (Sch⁻¹ *ᵥ w)) := by ring
    have e2 : (1 + ε / 8) * (2 * (1 + ε / 8) * (n * γ)) + (1 + (ε / 8)⁻¹) * (n * SE ^ 2 / lm)
        = n * (1 + ε / 8) * (2 * (1 + ε / 8) * γ) + n * (1 + (ε / 8)⁻¹) * (SE ^ 2 / lm) := by
      ring
    rw [e2]; rw [e1] at h4
    linarith
  have hC60 : 0 ≤ nestC6 s lm lp M3 M4 Bbar Cy := by unfold nestC6; positivity
  have hTs0 : 0 ≤ (S'.card : ℝ) ^ 2 * sqNorm (s.Ltilde D S' S bh) / n
      + (S'.card : ℝ) ^ 2 / n ^ 2 * (n * γ) + 1 / n + (S'.card : ℝ) ^ 3 / n ^ 2 := by
    have t1 : 0 ≤ (S'.card : ℝ) ^ 2 * sqNorm (s.Ltilde D S' S bh) / n :=
      div_nonneg (mul_nonneg (sq_nonneg _) (sqNorm_nonneg _)) hn'.le
    have t2 : 0 ≤ (S'.card : ℝ) ^ 2 / n ^ 2 * (n * γ) :=
      mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hn'.le hγ0)
    have t3 : 0 ≤ 1 / (n : ℝ) := div_nonneg zero_le_one hn'.le
    have t4 : 0 ≤ (S'.card : ℝ) ^ 3 / n ^ 2 :=
      div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (sq_nonneg _)
    linarith
  exact final_arith hε0 hε1 hlm ha₂ (by positivity) hSE2 hC60 hTs0 hQ

end NestedHyp

set_option maxHeartbeats 1000000 in
-- the proof is one long chain of estimates and exceeds the default limit
/-- Theorem `appA:thm:nested` (Relative nested bound), display `appA:eq:main`, with the explicit
constants `c₁ = nestedC1`, `c₂ = nestedC2`, `c₃ = nestedC3` and for `M₃, M₄ ≥ 0`; see `nested`
for the statement with existential constants.

Status: proved. -/
theorem nested_core (s : Scales) {r lm lp M3 M4 Bbar Cy Θ : ℝ} (hr : 0 < r) (hlm : 0 < lm)
    (hlmlp : lm ≤ lp) (hΘ : 0 < Θ) (hM3 : 0 ≤ M3) (hM4 : 0 ≤ M4) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) {n p : ℕ} {D : Data n p} {S' S : Finset (Fin p)} {c bh : S' → ℝ}
    (hSS : S' ⊂ S) (hS' : S'.Nonempty) (hk'n : S'.card ≤ n) (hbh : s.IsMinimizer D S' bh)
    (H : s.NestedHyp D S' S c r lm lp M3 M4 Bbar Cy Θ bh)
    (hγ : s.minJ D S' - s.minJ D S ≤ nestedC1 r lm lp M3 Θ * ε ^ 2)
    (hnε : nestedC3 s r lm lp M3 Cy Θ * ((S.card : ℝ) + 2)
      * Real.log (nestedC3 s r lm lp M3 Cy Θ * n) ≤ n * ε ^ 2) :
    Real.log (s.m D S / s.m D S') ≤
        -((S.card - S'.card : ℕ) : ℝ) / 2 * Real.log (n / (2 * Real.pi))
        - Real.log (omitCurv (Dpred S' S) (s.hess D S (pad S bh))).det / 2
        + ((S.card - S'.card : ℕ) : ℝ) / 2 * Real.log (16 / 15)
        + (1 + ε / 2) * (n * (s.minJ D S' - s.minJ D S))
        + nestedC2 s lm lp M3 M4 Bbar Cy / ε *
          ((S'.card : ℝ) ^ 2 * sqNorm (s.Ltilde D S' S bh) / n
            + (S'.card : ℝ) ^ 2 / n ^ 2 * (n * (s.minJ D S' - s.minJ D S)) + 1 / n
            + (S'.card : ℝ) ^ 3 / n ^ 2) + 2 ∧
      ∀ z : Blk S' S → ℝ,
        lm * sqNorm z ≤ z ⬝ᵥ (omitCurv (Dpred S' S) (s.hess D S (pad S bh)) *ᵥ z) := by
  have h : S' ⊆ S := hSS.subset
  have hS'1 : 1 ≤ S'.card := Finset.card_pos.mpr hS'
  have hn : 0 < n := lt_of_lt_of_le hS'1 hk'n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlp : 0 < lp := lt_of_lt_of_le hlm hlmlp
  have hpi := Real.pi_pos
  have hCy := H.Cy_nonneg hn
  have hkk : S'.card < S.card := Finset.card_lt_card hSS
  have hγ0 : 0 ≤ s.minJ D S' - s.minJ D S := NestedHyp.gamma_nonneg h
  obtain ⟨hr₁0, hr₂0, hr₁1, h12, hr₁3, -, hrΘ', hεc, ha₂lo, ha₂1⟩ :=
    nest_params hr hlm hlmlp hM3 hΘ hε0 hε1
  have hρ0 : 0 ≤ √(2 * (s.minJ D S' - s.minJ D S) / lm) := Real.sqrt_nonneg _
  have hρ2 : √(2 * (s.minJ D S' - s.minJ D S) / lm) ^ 2
      = 2 * (s.minJ D S' - s.minJ D S) / lm := Real.sq_sqrt (by positivity)
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8⟩ :=
    gamma_conds hr hlm hlmlp hM3 hΘ hε0 hε1 hρ0 hρ2 hγ
  obtain ⟨hχ, hTbd, hTfib, hToff⟩ :=
    nested_tails s hr hlm hlmlp hM3 hΘ hCy hε0 hε1 hn hk'n hkk.le hg6 hg5 hnε
  have ht0 : 0 < ε * lm / (80 * lp) := by positivity
  have ha₂0 : 0 < nestA2 lm lp M3 (ε * rb1 r lm lp M3 Θ) (ε * rb2 r lm lp M3)
      (ε * lm / (80 * lp)) := by linarith
  have hrΘ : lp * (ε * rb1 r lm lp M3 Θ) ^ 2 ≤ Θ / 2 := by
    have : ε ^ 2 * Θ ≤ 1 * Θ := mul_le_mul_of_nonneg_right (by nlinarith) hΘ.le
    linarith
  have hsplit := H.m_split hn h hr hlm hlp hΘ hM3 hbh hr₁0 hr₂0 h12 hεc ht0 ha₂0 hg1 hg2 hg3
    hrΘ
  have hZlow := H.core_Z_lower hn h hlp hbh hS'1 hr₁0 (by linarith) hχ
  have hZm : lcInt (eball bh (ε * rb1 r lm lp M3 Θ)) (s.Vc D S') (fun _ ↦ 1) ≤ s.m D S' := by
    unfold lcInt Scales.m
    simp only [one_mul]
    exact setIntegral_le_integral (s.integrable_exp_neg_J D hn S')
      (ae_of_all _ fun b ↦ (Real.exp_pos _).le)
  have hH₀T : (s.hess D S (pad S bh))ᵀ = s.hess D S (pad S bh) := s.hess_transpose D S _
  have hSb := fun d : Blk S' S → ℝ ↦ schurD_bounds hH₀T hlm (fun z ↦ (H.hess0 h hr z).1)
    (fun z ↦ (H.hess0 h hr z).2) d
  have hSchT := omitCurv_transpose (Dpred S' S) hH₀T
  obtain ⟨hlog, hgVlow⟩ := gaussVal_log (S' := S') (S := S) hn hlm hlp hSchT
    (fun d ↦ (hSb d).1) (fun d ↦ ((hSb d).2.1).trans (hSb d).2.2) ha₂0 ha₂1
    (zvec s D S' S bh (ε * rb1 r lm lp M3 Θ))
  have hcard : Fintype.card (Blk S' S) = S.card - S'.card := Scales.card_Blk h
  have hmS := (s.m_pos_and_le D S hn).1
  have hm' := (s.m_pos_and_le D S' hn).1
  have hq : 0 < √(2 * Real.pi / (n * lp)) := Real.sqrt_pos.mpr (by positivity)
  have hlog' : Real.log (gaussVal s D S' S bh (nestA2 lm lp M3 (ε * rb1 r lm lp M3 Θ)
        (ε * rb2 r lm lp M3) (ε * lm / (80 * lp))) (ε * rb1 r lm lp M3 Θ))
      = -(Fintype.card (Blk S' S) : ℝ) / 2 * Real.log (n / (2 * Real.pi))
        - Real.log (omitCurv (Dpred S' S) (s.hess D S (pad S bh))).det / 2
        + (Fintype.card (Blk S' S) : ℝ) / 2 * Real.log (1 / nestA2 lm lp M3
          (ε * rb1 r lm lp M3 Θ) (ε * rb2 r lm lp M3) (ε * lm / (80 * lp)))
        + n * (zvec s D S' S bh (ε * rb1 r lm lp M3 Θ) ⬝ᵥ
          ((omitCurv (Dpred S' S) (s.hess D S (pad S bh)))⁻¹
            *ᵥ zvec s D S' S bh (ε * rb1 r lm lp M3 Θ)))
          / (2 * nestA2 lm lp M3 (ε * rb1 r lm lp M3 Θ) (ε * rb2 r lm lp M3)
            (ε * lm / (80 * lp))) := hlog
  have hgVlow' : √(2 * Real.pi / (n * lp)) ^ (S.card - S'.card)
      ≤ gaussVal s D S' S bh (nestA2 lm lp M3 (ε * rb1 r lm lp M3 Θ)
        (ε * rb2 r lm lp M3) (ε * lm / (80 * lp))) (ε * rb1 r lm lp M3 Θ) := by
    rw [← hcard]; exact hgVlow
  have hgV0 : 0 < gaussVal s D S' S bh (nestA2 lm lp M3 (ε * rb1 r lm lp M3 Θ)
      (ε * rb2 r lm lp M3) (ε * lm / (80 * lp))) (ε * rb1 r lm lp M3 Θ) :=
    lt_of_lt_of_le (pow_pos hq _) hgVlow'
  have hToff' : 2 * Real.exp (n * (s.minJ D S' - s.minJ D S))
      * Toff s n S.card lm Cy Θ (ε * rb1 r lm lp M3 Θ)
      ≤ √(2 * Real.pi / (n * lp)) ^ (S'.card + (S.card - S'.card)) := by
    rw [Nat.add_sub_cancel' hkk.le]; exact hToff
  have hratio := ratio_arith hmS hm' hq hgV0 hsplit hZlow hZm hTfib hToff' hgVlow'
  have hquad := H.nested_quad hn h hr hlm hlmlp hM3 hM4 hbh hS'1 hk'n hε0 hε1 hr₁0 hr₁3 hr₁1
    hεc hχ hTbd ha₂lo hg4 hg7 hg8
  refine ⟨?_, fun z ↦ (hSb z).1⟩
  have hloga : Real.log (1 / nestA2 lm lp M3 (ε * rb1 r lm lp M3 Θ) (ε * rb2 r lm lp M3)
      (ε * lm / (80 * lp))) ≤ Real.log (16 / 15) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ ha₂0 (by norm_num)]
    linarith
  have hdD0 : (0 : ℝ) ≤ ((S.card - S'.card : ℕ) : ℝ) / 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hloga hdD0
  rw [hcard] at hlog'
  linarith

/-- Positivity of the constants of Theorem `appA:thm:nested`. -/
lemma nested_consts (s : Scales) {r lm lp M3 M4 Bbar Cy Θ : ℝ} (hr : 0 < r) (hlm : 0 < lm)
    (hlmlp : lm ≤ lp) (hΘ : 0 < Θ) (hM3 : 0 ≤ M3) :
    0 < nestedC1 r lm lp M3 Θ ∧ 1 ≤ nestedC2 s lm lp M3 M4 Bbar Cy ∧
      1 ≤ nestedC3 s r lm lp M3 Cy Θ := by
  have hlp : 0 < lp := lt_of_lt_of_le hlm hlmlp
  have hω := s.ω_pos
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  refine ⟨nestedC1_pos hr hlm hlp hM3 hΘ, ?_, ?_⟩
  · have hC60 : 0 ≤ nestC6 s lm lp M3 M4 Bbar Cy := by unfold nestC6; positivity
    unfold nestedC2
    have : 0 ≤ 5 * nestC6 s lm lp M3 M4 Bbar Cy / lm := by positivity
    linarith
  · unfold nestedC3
    have h3 : (3 : ℝ) ≤ max (max (max 3 (tailC2 s lp Cy Θ)) (1 / etaC r lm lp M3 Θ))
        (4 / (lp * rb1 r lm lp M3 Θ ^ 2)) :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    linarith

/-- Theorem `appA:thm:nested` (Relative nested bound), display `appA:eq:main`. For all constants
of Definition `appA:def:N` there are `c₁ > 0` and `c₂, c₃ ≥ 1`, depending only on those constants,
on `ω` and on `σ²τ_β²`, such that for every `ε ∈ (0, ½]`, every nested pair `∅ ≠ S' ⊊ S` with
`|S'| ≤ n`, every global minimizer `b̂_{S'}` of `J_{S'}` and all data satisfying (N1)-(N4): if
`min J_{S'} - min J_S ≤ c₁ε²` and `nε² ≥ c₃(|S| + 2) log(c₃n)`, then

`log(m_S/m_{S'}) ≤ -(|D|/2) log(n/(2π)) - ½ log det{(𝐇₀⁻¹)_{DD}}⁻¹ + (|D|/2) log(16/15)
  + (1 + ε/2) n(min J_{S'} - min J_S)
  + (c₂/ε){|S'|²‖L̃_D‖²/n + (|S'|²/n²) n(min J_{S'} - min J_S) + 1/n + |S'|³/n²} + 2`,

with `𝐇₀ = ∇²J_S(b̂_{S'}, 0_D)`, and `{(𝐇₀⁻¹)_{DD}}⁻¹ ⪰ λ₋ I`.

The constant `c₂` is the explicit `nestedC2`, a polynomial in `λ₋⁻¹`, `λ₊`, `M₃`, `M₄`, `B̄`,
`C_y`, `ω` and `(σ²τ_β²)⁻¹`; `c₁` and `c₃` are `nestedC1` and `nestedC3` at `|M₃|` (the
hypotheses force `M₃ ≥ 0`). Here `{(𝐇₀⁻¹)_{DD}}⁻¹` is `omitCurv` and `L̃_D` is `Ltilde`
(`appA:eq:leak`). The constants are quantified before `ε`, `n`, the supports and the data.
See the module docstring for the departures in the proof.

Status: proved. -/
theorem nested (s : Scales) (r lm lp M3 M4 Bbar Cy Θ : ℝ) (hr : 0 < r) (hlm : 0 < lm)
    (hlmlp : lm ≤ lp) (hΘ : 0 < Θ) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ ∧ c₂ = nestedC2 s lm lp M3 M4 Bbar Cy ∧
      ∀ (ε : ℝ) (n p : ℕ) (D : Data n p) (S' S : Finset (Fin p)) (c bh : S' → ℝ),
        0 < ε → ε ≤ 1 / 2 → S' ⊂ S → S'.Nonempty → S'.card ≤ n → s.IsMinimizer D S' bh →
        s.NestedHyp D S' S c r lm lp M3 M4 Bbar Cy Θ bh →
        s.minJ D S' - s.minJ D S ≤ c₁ * ε ^ 2 →
        c₃ * ((S.card : ℝ) + 2) * Real.log (c₃ * n) ≤ n * ε ^ 2 →
        Real.log (s.m D S / s.m D S') ≤
            -((S.card - S'.card : ℕ) : ℝ) / 2 * Real.log (n / (2 * Real.pi))
            - Real.log (omitCurv (Dpred S' S) (s.hess D S (pad S bh))).det / 2
            + ((S.card - S'.card : ℕ) : ℝ) / 2 * Real.log (16 / 15)
            + (1 + ε / 2) * (n * (s.minJ D S' - s.minJ D S))
            + c₂ / ε *
              ((S'.card : ℝ) ^ 2 * sqNorm (s.Ltilde D S' S bh) / n
                + (S'.card : ℝ) ^ 2 / n ^ 2 * (n * (s.minJ D S' - s.minJ D S)) + 1 / n
                + (S'.card : ℝ) ^ 3 / n ^ 2) + 2 ∧
          ∀ z : Blk S' S → ℝ,
            lm * sqNorm z ≤ z ⬝ᵥ (omitCurv (Dpred S' S) (s.hess D S (pad S bh)) *ᵥ z) := by
  obtain ⟨h1, -, h3⟩ := nested_consts s (M4 := M4) (Bbar := Bbar) (Cy := Cy) hr hlm hlmlp hΘ
    (abs_nonneg M3)
  have h2' : 1 ≤ nestedC2 s lm lp M3 M4 Bbar Cy := by
    have hC60 : 0 ≤ nestC6 s lm lp M3 M4 Bbar Cy := by unfold nestC6; positivity
    unfold nestedC2
    have : 0 ≤ 5 * nestC6 s lm lp M3 M4 Bbar Cy / lm := by positivity
    linarith
  refine ⟨nestedC1 r lm lp |M3| Θ, nestedC2 s lm lp M3 M4 Bbar Cy,
    nestedC3 s r lm lp |M3| Cy Θ, h1, h2', h3, rfl, ?_⟩
  intro ε n p D S' S c bh hε0 hε1 hSS hS' hk'n hbh H hγ hnε
  -- `M₃ ≥ 0` and `M₄ ≥ 0` follow from the operator-norm bounds
  have hM3 : 0 ≤ M3 := by
    have hb : √(sqNorm (pad S bh - pad S c)) ≤ r :=
      H.mem_ball' hSS.subset (NestedHyp.bh_mem bh hr)
    have h4 := H.n2_d3 _ hb (fun _ _ ↦ 1)
    obtain ⟨j, hj⟩ := hS'
    have hpos : 0 < ∏ a : Fin 3, √(sqNorm ((fun (_ : Fin 3) (_ : S) ↦ (1 : ℝ)) a)) := by
      refine Finset.prod_pos fun a _ ↦ Real.sqrt_pos.mpr ?_
      have : (0 : ℝ) < (1 : ℝ) ^ 2 := by norm_num
      exact Finset.sum_pos (fun i _ ↦ this) ⟨⟨j, hSS.subset hj⟩, Finset.mem_univ _⟩
    by_contra hneg
    rw [not_le] at hneg
    have := (abs_nonneg _).trans h4
    nlinarith [mul_neg_of_neg_of_pos hneg hpos]
  have hM4 : 0 ≤ M4 := by
    have h4 := H.n3 bh (NestedHyp.bh_mem bh hr) (fun _ _ ↦ 1)
    obtain ⟨j, hj⟩ := hS'
    have hpos : 0 < ∏ a : Fin 4, √(sqNorm ((fun (_ : Fin 4) (_ : S') ↦ (1 : ℝ)) a)) := by
      refine Finset.prod_pos fun a _ ↦ Real.sqrt_pos.mpr ?_
      have : (0 : ℝ) < (1 : ℝ) ^ 2 := by norm_num
      exact Finset.sum_pos (fun i _ ↦ this) ⟨⟨j, hj⟩, Finset.mem_univ _⟩
    by_contra hneg
    rw [not_le] at hneg
    have := (abs_nonneg _).trans h4
    nlinarith [mul_neg_of_neg_of_pos hneg hpos]
  rw [abs_of_nonneg hM3] at hγ hnε
  exact nested_core s hr hlm hlmlp hΘ hM3 hM4 hε0 hε1 hSS hS' hk'n hbh H hγ hnε

end Scales

end BayesEIVR
