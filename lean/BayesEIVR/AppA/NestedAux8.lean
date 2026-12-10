import BayesEIVR.AppA.NestedAux7

/-!
# Tools for the relative nested bound, VIII: the split of the coefficient integral

Paper: Appendix A, proof of Theorem `appA:thm:nested`, displays `appA:eq:nest-off`,
`appA:eq:nest-fib` and `appA:eq:nest-core`.

The integral `m_S = ∫ e^{-nJ_S}` is split at the core `𝒦` of `S'`:
`m_S ≤ e^{-n min J_S} T_off + Z_𝒦 (𝒢 + T_fib)`, where `Z_𝒦 = ∫_𝒦 e^{-nJ_{S'}}`, `𝒢` is the Gaussian
integral with matrix `n a₂ {(𝐇₀⁻¹)_{DD}}⁻¹` and linear term `n z` (`z` the mean score), `T_fib`
bounds the part of the fiber integral with `‖d‖ > r₂` and `T_off` the part off the core
(`m_split`).
-/

open MeasureTheory Set Matrix

namespace BayesEIVR

namespace Scales

variable {s : Scales} {n p : ℕ} {D : Data n p} {S' S : Finset (Fin p)}
  {c : S' → ℝ} {r lm lp M3 M4 Bbar Cy Θ : ℝ} {bh : S' → ℝ}

/-- `a₀ = 1 - M₃(r₁ + r₂)/λ₋`. -/
noncomputable def nestA0 (lm M3 r₁ r₂ : ℝ) : ℝ := 1 - M3 * (r₁ + r₂) / lm

/-- `a₂`, the factor in front of the Schur complement after the exponential-moment bound. -/
noncomputable def nestA2 (lm lp M3 r₁ r₂ t : ℝ) : ℝ :=
  1 - ((1 + t) / (1 - M3 * r₁ / lm) - nestA0 lm M3 r₁ r₂) * (lp / lm)
    - (1 + t⁻¹) * (M3 * r₁ / lm) ^ 2 / (1 - M3 * r₁ / lm)

/-- The mean score `z = E_{ν_c}[s(b')]` of the added coordinates. -/
noncomputable def zvec (s : Scales) (D : Data n p) (S' S : Finset (Fin p)) (bh : S' → ℝ)
    (r₁ : ℝ) : Blk S' S → ℝ :=
  fun j ↦ lcMean (eball bh r₁) (s.Vc D S') (fun x ↦ -(s.grad D S (pad S x) j.1))

/-- The bound on the part of the fiber integral with `‖d‖ > r₂` (as `T₁` of `appA:eq:tails`). -/
noncomputable def Tfib (s : Scales) (n dD : ℕ) (lm Cy Θ r₂ : ℝ) : ℝ :=
  Real.exp (-(n * min (lm * r₂ ^ 2 / 4) (Θ / 2)))
      * (ballVol dD * √((Real.exp (Cy + Θ / 2 + 2) - 1) / s.ω) ^ dD)
    + Real.exp (-(n : ℝ)) * √(2 * Real.pi * (s.σ ^ 2 * s.τβ ^ 2)) ^ dD

/-- The bound on the integral off the core (as `T₃` of `appA:eq:tails`). -/
noncomputable def Toff (s : Scales) (n k : ℕ) (lm Cy Θ r₁ : ℝ) : ℝ :=
  Real.exp (-(n * min Θ (lm * r₁ ^ 2 / 8)))
      * (ballVol k * √((Real.exp (Cy + 2) - 1) / s.ω) ^ k)
    + Real.exp (-(n : ℝ)) * √(2 * Real.pi * (s.σ ^ 2 * s.τβ ^ 2)) ^ k

/-- The upper bound for `e^{-nJ_S(b', d)}` on the core and `‖d‖ ≤ r₂`. -/
noncomputable def coreG (s : Scales) (D : Data n p) (S' S : Finset (Fin p)) (bh : S' → ℝ)
    (a₀ : ℝ) (x : S' → ℝ) (d : Blk S' S → ℝ) : ℝ :=
  Real.exp (-(n * (s.grad D S (pad S x) ⬝ᵥ padD S' d))) * Real.exp (-(s.Vc D S' x))
    * Real.exp (-(n * a₀ / 2 * (padD S' d ⬝ᵥ (s.hess D S (pad S bh) *ᵥ padD S' d))))

lemma continuous_coreG (hn : 0 < n) (a₀ : ℝ) :
    Continuous (fun q : (S' → ℝ) × (Blk S' S → ℝ) ↦ coreG s D S' S bh a₀ q.1 q.2) := by
  have h1 : Continuous fun q : (S' → ℝ) × (Blk S' S → ℝ) ↦ padD S' q.2 :=
    continuous_padD.comp continuous_snd
  have h2 : Continuous fun q : (S' → ℝ) × (Blk S' S → ℝ) ↦ s.grad D S (pad S q.1) :=
    (s.continuous_grad D S).comp (continuous_pad.comp continuous_fst)
  have h3 : Continuous fun q : (S' → ℝ) × (Blk S' S → ℝ) ↦ s.Vc D S' q.1 :=
    (s.continuous_Vc D S' hn).comp continuous_fst
  unfold coreG
  exact (((continuous_const.mul (h2.dotProduct h1)).neg.rexp).mul h3.neg.rexp).mul
    ((continuous_const.mul (h1.dotProduct (continuous_const.matrix_mulVec h1))).neg.rexp)

lemma continuous_coreG_right (a₀ : ℝ) (x : S' → ℝ) :
    Continuous (fun d : Blk S' S → ℝ ↦ coreG s D S' S bh a₀ x d) := by
  unfold coreG
  exact ((continuous_const.mul (continuous_const.dotProduct continuous_padD)).neg.rexp.mul
    continuous_const).mul ((continuous_const.mul
      (continuous_padD.dotProduct (continuous_const.matrix_mulVec continuous_padD))).neg.rexp)

lemma rS_join (h : S' ⊆ S) (x : S' → ℝ) (d : Blk S' S → ℝ) : rS h (join x d) = x := by
  funext i; simp [rS, join, i.2]

lemma continuous_rS (h : S' ⊆ S) : Continuous (rS h : (S → ℝ) → S' → ℝ) :=
  continuous_pi fun _ ↦ continuous_apply _

lemma continuous_join_right (x : S' → ℝ) :
    Continuous fun d : Blk S' S → ℝ ↦ join x d := by
  have e : (fun d : Blk S' S → ℝ ↦ join x d) = fun d ↦ pad S x + padD S' d :=
    funext (join_eq x)
  rw [e]; exact continuous_const.add continuous_padD

/-- The fiber integrand is integrable. -/
lemma integrable_fiber (s : Scales) (D : Data n p) (hn : 0 < n) (h : S' ⊆ S) (x : S' → ℝ) :
    Integrable fun d : Blk S' S → ℝ ↦
      Real.exp (-(n * (s.J D S (join x d) - s.J D S' x))) := by
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  have hc : (0 : ℝ) < s.σ ^ 2 * s.τβ ^ 2 := by positivity
  have hcont : Continuous fun d : Blk S' S → ℝ ↦
      Real.exp (-(n * (s.J D S (join x d) - s.J D S' x))) :=
    (continuous_const.mul (((s.continuous_J D S hn).comp (continuous_join_right x)).sub
      continuous_const)).neg.rexp
  refine ((integrable_exp_neg_sqNorm_div hc).const_mul
    (Real.exp (n * s.J D S' x))).mono' hcont.aestronglyMeasurable (ae_of_all _ fun d ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  have h1 := s.sqNorm_div_le_n_mul_J D S hn (join x d)
  have h2 : sqNorm d / (2 * (s.σ ^ 2 * s.τβ ^ 2))
      ≤ sqNorm (join x d) / (2 * s.σ ^ 2 * s.τβ ^ 2) := by
    rw [sqNorm_join h, show 2 * s.σ ^ 2 * s.τβ ^ 2 = 2 * (s.σ ^ 2 * s.τβ ^ 2) by ring]
    exact div_le_div_of_nonneg_right (by linarith [sqNorm_nonneg x]) (by positivity)
  have e : -(sqNorm d) / (2 * (s.σ ^ 2 * s.τβ ^ 2))
      = -(sqNorm d / (2 * (s.σ ^ 2 * s.τβ ^ 2))) := by ring
  rw [e]; linarith

lemma zvec_dot (hn : 0 < n) (h : S' ⊆ S) (r₁ : ℝ) (d : Blk S' S → ℝ) :
    zvec s D S' S bh r₁ ⬝ᵥ d = lcMean (eball bh r₁) (s.Vc D S')
      (fun x ↦ -(s.grad D S (pad S x) ⬝ᵥ padD S' d)) := by
  have hK : IsCompact (eball bh r₁) := isCompact_eball bh r₁
  have hVc : Continuous (s.Vc D S') := s.continuous_Vc D S' hn
  set f : Blk S' S → (S' → ℝ) → ℝ := fun j x ↦ d j * (-(s.grad D S (pad S x) j.1)) with hf
  have hfc : ∀ j, Continuous (f j) := fun j ↦ continuous_const.mul
    ((continuous_apply j.1).comp ((s.continuous_grad D S).comp continuous_pad)).neg
  have e : (fun x : S' → ℝ ↦ -(s.grad D S (pad S x) ⬝ᵥ padD S' d))
      = fun x ↦ ∑ j : Blk S' S, f j x := by
    funext x
    rw [dot_padD h]
    change -(∑ j : Blk S' S, s.grad D S (pad S x) j.1 * d j) = _
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [hf]; ring
  rw [e, lcMean_fintype_sum hK hVc hfc]
  change ∑ j : Blk S' S, zvec s D S' S bh r₁ j * d j = _
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have e2 : lcMean (eball bh r₁) (s.Vc D S') (f j)
      = d j * lcMean (eball bh r₁) (s.Vc D S') (fun x ↦ -(s.grad D S (pad S x) j.1)) :=
    lcMean_const_mul (d j) _
  rw [e2, mul_comm]
  rfl

/-- The Gaussian integral `𝒢 = ∫ exp(-(n a₂/2) dᵀ{(𝐇₀⁻¹)_{DD}}⁻¹d + n zᵀd) dd` in closed form. -/
noncomputable def gaussVal (s : Scales) (D : Data n p) (S' S : Finset (Fin p)) (bh : S' → ℝ)
    (a₂ r₁ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) ^ Fintype.card (Blk S' S)
      / Real.sqrt (((n : ℝ) * a₂) • omitCurv (Dpred S' S) (s.hess D S (pad S bh))).det
    * Real.exp (((n : ℝ) • zvec s D S' S bh r₁) ⬝ᵥ
        ((((n : ℝ) * a₂) • omitCurv (Dpred S' S) (s.hess D S (pad S bh)))⁻¹
          *ᵥ ((n : ℝ) • zvec s D S' S bh r₁)) / 2)

lemma coreG_nonneg (a₀ : ℝ) (x : S' → ℝ) (d : Blk S' S → ℝ) :
    0 ≤ coreG s D S' S bh a₀ x d := by
  unfold coreG; positivity

namespace NestedHyp

variable (H : s.NestedHyp D S' S c r lm lp M3 M4 Bbar Cy Θ bh)
include H

/-- The integral off the core (`appA:eq:nest-off`). -/
lemma off_core_integral (hn : 0 < n) (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm)
    (hbh : s.IsMinimizer D S' bh) {r₁ : ℝ} (hr₁0 : 0 < r₁)
    (hγ : 2 * (s.minJ D S' - s.minJ D S) / lm ≤ (r₁ / 4) ^ 2) :
    ∫ b in {b : S → ℝ | r₁ ^ 2 < sqNorm (rS h b - bh)}, Real.exp (-(n * s.J D S b))
      ≤ Real.exp (-(n * s.minJ D S)) * Toff s n S.card lm Cy Θ r₁ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hω := s.ω_pos
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  have hCy := H.Cy_nonneg hn
  set E₃ : Set (S → ℝ) := {b | r₁ ^ 2 < sqNorm (rS h b - bh)} with hE₃
  have hE₃m : MeasurableSet E₃ :=
    (isOpen_lt continuous_const
      (continuous_sqNorm.comp ((continuous_rS h).sub continuous_const))).measurableSet
  have e : ∀ b : S → ℝ, Real.exp (-(n * s.J D S b))
      = Real.exp (-(n * s.minJ D S)) * Real.exp (-(n * (s.J D S b - s.minJ D S))) := by
    intro b; rw [← Real.exp_add]; congr 1; ring
  simp_rw [e]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hR0 : 0 ≤ (Real.exp (Cy + 2) - 1) / s.ω :=
    div_nonneg (by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ Cy + 2)]) hω.le
  have := setIntegral_le_ball_add_gauss hE₃m
    (Φ := fun b ↦ Real.exp (-(n * (s.J D S b - s.minJ D S)))) (fun b ↦ (Real.exp_pos _).le)
    (R := √((Real.exp (Cy + 2) - 1) / s.ω)) (a := Real.exp (-(n * min Θ (lm * r₁ ^ 2 / 8))))
    (b := Real.exp (-(n : ℝ))) (c := s.σ ^ 2 * s.τβ ^ 2) (Real.sqrt_nonneg _)
    (Real.exp_pos _).le (Real.exp_pos _).le (by positivity)
    (fun b hb _ ↦ by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (H.off_core_lower hn h hr hlm hbh hr₁0 hγ b hb) hn'.le)
    (fun b _ hb ↦ by
      rw [Real.sq_sqrt hR0] at hb
      exact H.off_gauss hn h hbh hb)
  rw [Fintype.card_coe] at this
  exact this

/-- The part of the fiber integral with `‖d‖ > r₂`, on the core. -/
lemma fiber_tail_integral (hn : 0 < n) (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm)
    (hlp : 0 < lp) (hΘ : 0 < Θ) (hbh : s.IsMinimizer D S' bh) {r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁)
    (hr₂0 : 0 ≤ r₂) (hr₁ : r₁ ≤ r / 2)
    (hg : lp * √(2 * (s.minJ D S' - s.minJ D S) / lm) + lp * r₁ ≤ lm * r₂ / 4)
    (hγΘ : s.minJ D S' - s.minJ D S ≤ Θ / 4) (hrΘ : lp * r₁ ^ 2 ≤ Θ / 2) {x : S' → ℝ}
    (hx : x ∈ eball bh r₁) :
    ∫ d in {d : Blk S' S → ℝ | r₂ ^ 2 < sqNorm d},
        Real.exp (-(n * (s.J D S (join x d) - s.J D S' x)))
      ≤ Tfib s n (S.card - S'.card) lm Cy Θ r₂ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hω := s.ω_pos
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  have hCy := H.Cy_nonneg hn
  have hEm : MeasurableSet {d : Blk S' S → ℝ | r₂ ^ 2 < sqNorm d} :=
    (isOpen_lt continuous_const continuous_sqNorm).measurableSet
  have hR0 : 0 ≤ (Real.exp (Cy + Θ / 2 + 2) - 1) / s.ω :=
    div_nonneg (by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ Cy + Θ / 2 + 2)]) hω.le
  have := setIntegral_le_ball_add_gauss hEm
    (Φ := fun d ↦ Real.exp (-(n * (s.J D S (join x d) - s.J D S' x))))
    (fun d ↦ (Real.exp_pos _).le)
    (R := √((Real.exp (Cy + Θ / 2 + 2) - 1) / s.ω))
    (a := Real.exp (-(n * min (lm * r₂ ^ 2 / 4) (Θ / 2))))
    (b := Real.exp (-(n : ℝ))) (c := s.σ ^ 2 * s.τβ ^ 2) (Real.sqrt_nonneg _)
    (Real.exp_pos _).le (Real.exp_pos _).le (by positivity)
    (fun d hd _ ↦ by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left
        (H.fiber_tail_lower hn h hr hlm hlp hbh hr₁0 hr₂0 hr₁ hg hγΘ hrΘ hx hd) hn'.le)
    (fun d _ hd ↦ by
      rw [Real.sq_sqrt hR0] at hd
      exact H.fiber_gauss hn h hlp hbh hr₁0 hr₁ hrΘ hx hd)
  rw [Scales.card_Blk h] at this
  exact this

/-- The core part of the split (`appA:eq:nest-dec` and `appA:eq:nest-core`): after exchanging
the integrals, the exponential-moment bound `mgf_fiber` and the Gaussian integral over `d`. -/
lemma core_integral (hn : 0 < n) (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp)
    (hM3 : 0 ≤ M3) {r₁ r₂ t : ℝ} (hr₁0 : 0 < r₁) (hr₂0 : 0 < r₂) (hr₁ : r₁ ≤ r / 2)
    (hε : M3 * r₁ ≤ lm / 2) (ht : 0 < t) (ha₂ : 0 < nestA2 lm lp M3 r₁ r₂ t) :
    Integrable (fun x ↦ ∫ d in eball (0 : Blk S' S → ℝ) r₂,
        coreG s D S' S bh (nestA0 lm M3 r₁ r₂) x d) (volume.restrict (eball bh r₁)) ∧
    ∫ x in eball bh r₁, ∫ d in eball (0 : Blk S' S → ℝ) r₂,
        coreG s D S' S bh (nestA0 lm M3 r₁ r₂) x d
      ≤ lcInt (eball bh r₁) (s.Vc D S') (fun _ ↦ 1)
        * gaussVal s D S' S bh (nestA2 lm lp M3 r₁ r₂ t) r₁ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set K := eball bh r₁ with hKdef
  set Bd := eball (0 : Blk S' S → ℝ) r₂ with hBddef
  set V := s.Vc D S' with hVdef
  set a₀ := nestA0 lm M3 r₁ r₂ with ha₀
  set a₂ := nestA2 lm lp M3 r₁ r₂ t with ha₂def
  have hK : IsCompact K := isCompact_eball bh r₁
  have hBd : IsCompact Bd := isCompact_eball 0 r₂
  have hK0 : 0 < volume K := volume_eball_pos bh hr₁0
  have hVc : Continuous V := s.continuous_Vc D S' hn
  set G := coreG s D S' S bh a₀ with hG
  have hGc := continuous_coreG (s := s) (D := D) (S' := S') (S := S) (bh := bh) hn a₀
  have hint : Integrable (Function.uncurry G)
      ((volume.restrict K).prod (volume.restrict Bd)) := by
    rw [Measure.prod_restrict]
    exact hGc.continuousOn.integrableOn_compact (hK.prod hBd)
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_integral_swap hint]
  set Z := lcInt K V (fun _ ↦ 1) with hZdef
  have hZ : 0 < Z := lcInt_one_pos hK hK0 hVc
  set Sch := omitCurv (Dpred S' S) (s.hess D S (pad S bh)) with hSch
  set z := zvec s D S' S bh r₁ with hz
  set Bm : Matrix (Blk S' S) (Blk S' S) ℝ := ((n : ℝ) * a₂) • Sch with hBm
  have hH₀T := s.hess_transpose D S (pad S bh)
  have hSb := fun d : Blk S' S → ℝ ↦ schurD_bounds hH₀T hlm (fun z ↦ (H.hess0 h hr z).1)
    (fun z ↦ (H.hess0 h hr z).2) d
  have hBq : ∀ d : Blk S' S → ℝ, d ⬝ᵥ Bm *ᵥ d = n * a₂ * (d ⬝ᵥ Sch *ᵥ d) := by
    intro d; simp only [hBm, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hBT : Bmᵀ = Bm := by
    rw [hBm, transpose_smul, omitCurv_transpose (Dpred S' S) hH₀T]
  have hBpd : Bm.PosDef := (posDef_iff_quad hBT).mpr fun d hd ↦ by
    rw [hBq]
    exact mul_pos (by positivity) (lt_of_lt_of_le (mul_pos hlm (sqNorm_pos hd)) (hSb d).1)
  set Γ : (Blk S' S → ℝ) → ℝ := fun d ↦
    Z * Real.exp (-(d ⬝ᵥ (Bm *ᵥ d)) / 2 + ((n : ℝ) • z) ⬝ᵥ d) with hΓ
  have hΓi : Integrable Γ := (integrable_exp_quad_add_linear Bm hBpd _).const_mul _
  have hΓ0 : ∀ d, 0 ≤ Γ d := fun d ↦ by simp only [hΓ]; positivity
  set εc := M3 * r₁ / lm with hεcdef
  have hεc0 : 0 ≤ εc := by positivity
  have hεc1 : εc < 1 := by
    have : εc ≤ 1 / 2 := by rw [hεcdef, div_le_iff₀ hlm]; linarith
    linarith
  have ha₀1 : a₀ ≤ 1 := by
    rw [ha₀, nestA0]
    have : 0 ≤ M3 * (r₁ + r₂) / lm := by positivity
    linarith
  have hptw : ∀ d : Blk S' S → ℝ, ∫ x in K, G x d ≤ Γ d := by
    intro d
    set q₀ := padD S' d ⬝ᵥ (s.hess D S (pad S bh) *ᵥ padD S' d) with hq₀
    have e1 : ∫ x in K, G x d = lcInt K V
        (fun x ↦ Real.exp (-(n * (s.grad D S (pad S x) ⬝ᵥ padD S' d))))
          * Real.exp (-(n * a₀ / 2 * q₀)) := by
      simp only [hG, coreG]
      rw [integral_mul_const]
      rfl
    rw [e1]
    have hm := H.mgf_fiber hn h hr hlm hM3 hr₁0 hr₁ hε ht d
    rw [← zvec_dot hn h r₁ d] at hm
    set G2 := Gd2 s D S' S bh lm M3 r₁ t d with hG2
    have hq : a₂ * (d ⬝ᵥ Sch *ᵥ d) ≤ a₀ * q₀ - G2 / (1 - εc) :=
      quad_dom hlm hlp.le hεc0 hεc1 ht (hSb d).1 (hSb d).2.2 ha₀1
        (by field_simp) (sqNorm_nonneg d)
    have e2 : n / (2 * (1 - εc)) * G2 = n / 2 * (G2 / (1 - εc)) := by
      have : (1 : ℝ) - εc ≠ 0 := by linarith
      field_simp
    have h3 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ n / 2)
    calc _ ≤ (Z * Real.exp (n * (z ⬝ᵥ d) + n / (2 * (1 - εc)) * G2))
          * Real.exp (-(n * a₀ / 2 * q₀)) :=
          mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
      _ = Z * Real.exp (n * (z ⬝ᵥ d) + n / (2 * (1 - εc)) * G2 + -(n * a₀ / 2 * q₀)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ Γ d := by
          simp only [hΓ]
          refine mul_le_mul_of_nonneg_left ?_ hZ.le
          rw [Real.exp_le_exp, hBq, smul_dotProduct, smul_eq_mul, e2]
          linarith
  have hLint : ∫ d in Bd, ∫ x in K, G x d ≤ ∫ d, Γ d := by
    calc ∫ d in Bd, ∫ x in K, G x d ≤ ∫ d in Bd, Γ d :=
          integral_mono_of_nonneg
            (ae_of_all _ fun d ↦ integral_nonneg fun x ↦ coreG_nonneg a₀ x d)
            hΓi.restrict (ae_of_all _ hptw)
      _ ≤ ∫ d, Γ d := setIntegral_le_integral hΓi (ae_of_all _ hΓ0)
  refine hLint.trans (le_of_eq ?_)
  simp only [hΓ]
  rw [integral_const_mul, integral_exp_quad_add_linear Bm hBpd]
  rfl

set_option maxHeartbeats 1000000 in
-- the proof is one long chain of estimates and exceeds the default limit
/-- The split of `m_S` at the core: `m_S ≤ e^{-n min J_S} T_off + Z_𝒦 (𝒢 + T_fib)`. -/
theorem m_split (hn : 0 < n) (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp)
    (hΘ : 0 < Θ) (hM3 : 0 ≤ M3) (hbh : s.IsMinimizer D S' bh) {r₁ r₂ t : ℝ} (hr₁0 : 0 < r₁)
    (hr₂0 : 0 < r₂) (h12 : r₁ + r₂ ≤ r / 2) (hε : M3 * r₁ ≤ lm / 2) (ht : 0 < t)
    (ha₂ : 0 < nestA2 lm lp M3 r₁ r₂ t)
    (hγ : 2 * (s.minJ D S' - s.minJ D S) / lm ≤ (r₁ / 4) ^ 2)
    (hg : lp * √(2 * (s.minJ D S' - s.minJ D S) / lm) + lp * r₁ ≤ lm * r₂ / 4)
    (hγΘ : s.minJ D S' - s.minJ D S ≤ Θ / 4) (hrΘ : lp * r₁ ^ 2 ≤ Θ / 2) :
    s.m D S ≤ Real.exp (-(n * s.minJ D S)) * Toff s n S.card lm Cy Θ r₁
      + lcInt (eball bh r₁) (s.Vc D S') (fun _ ↦ 1)
        * (gaussVal s D S' S bh (nestA2 lm lp M3 r₁ r₂ t) r₁
          + Tfib s n (S.card - S'.card) lm Cy Θ r₂) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr₁h : r₁ ≤ r / 2 := by linarith
  set K := eball bh r₁ with hKdef
  set Bd := eball (0 : Blk S' S → ℝ) r₂ with hBddef
  set V := s.Vc D S' with hVdef
  set a₀ := nestA0 lm M3 r₁ r₂ with ha₀
  have hK : IsCompact K := isCompact_eball bh r₁
  have hKm := hK.measurableSet
  have hBd : IsCompact Bd := isCompact_eball 0 r₂
  have hBdm := hBd.measurableSet
  have hVc : Continuous V := s.continuous_Vc D S' hn
  set G := coreG s D S' S bh a₀ with hG
  set Tf := Tfib s n (S.card - S'.card) lm Cy Θ r₂ with hTf
  set Z := lcInt K V (fun _ ↦ 1) with hZdef
  have hintS := s.integrable_exp_neg_J D hn S
  set E₃ : Set (S → ℝ) := {b | r₁ ^ 2 < sqNorm (rS h b - bh)} with hE₃
  have hE₃m : MeasurableSet E₃ :=
    (isOpen_lt continuous_const
      (continuous_sqNorm.comp ((continuous_rS h).sub continuous_const))).measurableSet
  have hsplit := integral_add_compl hE₃m hintS
  have hoff := H.off_core_integral hn h hr hlm hbh hr₁0 hγ
  obtain ⟨hGint, hGbound⟩ := H.core_integral hn h hr hlm hlp hM3 hr₁0 hr₂0 hr₁h hε ht ha₂
  have hcore : ∫ b in E₃ᶜ, Real.exp (-(n * s.J D S b))
      ≤ Z * (gaussVal s D S' S bh (nestA2 lm lp M3 r₁ r₂ t) r₁ + Tf) := by
    rw [← integral_indicator hE₃m.compl, integral_split h (hintS.indicator hE₃m.compl)]
    set F : (S' → ℝ) → ℝ := fun x ↦
      ∫ d : Blk S' S → ℝ, Real.exp (-(n * (s.J D S (join x d) - s.J D S' x))) with hF
    have hinner : ∀ x : S' → ℝ,
        ∫ d : Blk S' S → ℝ, E₃ᶜ.indicator (fun b ↦ Real.exp (-(n * s.J D S b))) (join x d)
          = K.indicator (fun x ↦ Real.exp (-(V x)) * F x) x := by
      intro x
      have hmem : ∀ d : Blk S' S → ℝ, join x d ∈ E₃ᶜ ↔ x ∈ K := by
        intro d
        change ¬ (r₁ ^ 2 < sqNorm (rS h (join x d) - bh)) ↔ sqNorm (x - bh) ≤ r₁ ^ 2
        rw [rS_join h, not_lt]
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        simp only [hF]
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun d ↦ ?_)
        simp only
        rw [indicator_of_mem ((hmem d).mpr hx), ← Real.exp_add]
        congr 1
        simp only [hVdef, Vc]; ring
      · rw [indicator_of_notMem hx]
        have h0 : ∀ d : Blk S' S → ℝ,
            E₃ᶜ.indicator (fun b ↦ Real.exp (-(n * s.J D S b))) (join x d) = 0 := fun d ↦
          indicator_of_notMem (fun hd ↦ hx ((hmem d).mp hd)) _
        simp only [h0, integral_zero]
    simp_rw [hinner]
    rw [integral_indicator hKm]
    have hI2 : Integrable (fun x ↦ Tf * ((1 : ℝ) * Real.exp (-(V x)))) (volume.restrict K) :=
      (integrableOn_mul_exp hK hVc continuous_const).const_mul Tf
    have hbound : ∫ x in K, Real.exp (-(V x)) * F x
        ≤ ∫ x in K, ((∫ d in Bd, G x d) + Tf * ((1 : ℝ) * Real.exp (-(V x)))) := by
      refine integral_mono_of_nonneg
        (ae_of_all _ fun x ↦ mul_nonneg (Real.exp_pos _).le
          (integral_nonneg fun d ↦ (Real.exp_pos _).le))
        (hGint.add hI2) ((ae_restrict_iff' hKm).mpr (ae_of_all _ fun x hx ↦ ?_))
      have hφi := s.integrable_fiber D hn h x
      have hsp := integral_add_compl hBdm hφi
      have hcompl : Bdᶜ = {d : Blk S' S → ℝ | r₂ ^ 2 < sqNorm d} := by
        ext d
        change ¬ (sqNorm (d - 0) ≤ r₂ ^ 2) ↔ r₂ ^ 2 < sqNorm d
        rw [sub_zero, not_le]
      have htail := H.fiber_tail_integral hn h hr hlm hlp hΘ hbh hr₁0.le hr₂0.le hr₁h hg hγΘ
        hrΘ hx
      rw [← hcompl] at htail
      have hGxc : Continuous fun d : Blk S' S → ℝ ↦ G x d :=
        continuous_coreG_right a₀ x
      have hin : Real.exp (-(V x)) * ∫ d in Bd,
          Real.exp (-(n * (s.J D S (join x d) - s.J D S' x))) ≤ ∫ d in Bd, G x d := by
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg
          (ae_of_all _ fun d ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          (hGxc.continuousOn.integrableOn_compact hBd)
          ((ae_restrict_iff' hBdm).mpr (ae_of_all _ fun d hd ↦ ?_))
        have hd' : sqNorm d ≤ r₂ ^ 2 := by
          have : sqNorm (d - 0) ≤ r₂ ^ 2 := hd
          rwa [sub_zero] at this
        have hfl := H.fiber_lower hn h hr hlm hM3 hr₁0.le hr₂0.le h12 hx hd'
        have h4 := mul_le_mul_of_nonneg_left hfl hn'.le
        simp only [hG, coreG]
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have key : ∀ v A g q : ℝ, (n : ℝ) * (g + (1 - M3 * (r₁ + r₂) / lm) / 2 * q) ≤ n * A →
            -v + -(n * A) ≤ -(n * g) + -v + -(n * (1 - M3 * (r₁ + r₂) / lm) / 2 * q) := by
          intro v A g q hh; linarith
        exact key _ _ _ _ h4
      simp only [hF]
      rw [← hsp, mul_add]
      have h2 := mul_le_mul_of_nonneg_left htail (Real.exp_pos (-(V x))).le
      linarith
    refine hbound.trans ?_
    have hZe : ∫ x in K, (1 : ℝ) * Real.exp (-(V x)) = Z := rfl
    have hGint' : Integrable (fun x ↦ ∫ d in Bd, G x d) (volume.restrict K) := hGint
    have hadd : ∫ x in K, ((∫ d in Bd, G x d) + Tf * ((1 : ℝ) * Real.exp (-(V x))))
        = (∫ x in K, ∫ d in Bd, G x d) + Tf * Z := by
      rw [integral_add hGint' hI2, integral_const_mul, hZe]
    rw [hadd]
    have h5 : (∫ x in K, ∫ d in Bd, G x d)
        ≤ Z * gaussVal s D S' S bh (nestA2 lm lp M3 r₁ r₂ t) r₁ := hGbound
    have e6 : Z * (gaussVal s D S' S bh (nestA2 lm lp M3 r₁ r₂ t) r₁ + Tf)
        = Z * gaussVal s D S' S bh (nestA2 lm lp M3 r₁ r₂ t) r₁ + Tf * Z := by ring
    rw [e6]
    linarith
  have e : s.m D S = ∫ b, Real.exp (-(n * s.J D S b)) := rfl
  rw [e, ← hsplit]
  exact add_le_add hoff hcore

end NestedHyp

end Scales

end BayesEIVR
