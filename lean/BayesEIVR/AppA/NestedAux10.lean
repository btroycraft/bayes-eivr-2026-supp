import BayesEIVR.AppA.NestedAux9

/-!
# Tools for the relative nested bound, X: the Gaussian value and the final arithmetic

Paper: Appendix A, proof of Theorem `appA:thm:nested`, displays `appA:eq:nest-core`,
`appA:eq:nest-v` and `appA:eq:g0`.

`gaussVal_log` is the closed form of the logarithm of the Gaussian integral of
`appA:eq:nest-core`; `quad_grad0_le` is the bound `ŝᵀ(𝐇₀⁻¹)_{DD}ŝ ≤ 2(1 + ε₊)γ` from
`appA:lem:nested`(iii); `gamma_conds` derives the consequences `appA:eq:g0` of
`γ ≤ c₁ε²`; `final_arith` is the last comparison of constants.
-/

open MeasureTheory Set Matrix

namespace BayesEIVR

namespace Scales

variable {s : Scales} {n p : ℕ} {D : Data n p} {S' S : Finset (Fin p)}
  {c : S' → ℝ} {r lm lp M3 M4 Bbar Cy Θ : ℝ} {bh : S' → ℝ}

/-- Closed form of the Gaussian value, its logarithm and its lower bound. -/
lemma gaussVal_log (hn : 0 < n) {Sch : Matrix (Blk S' S) (Blk S' S) ℝ} (hlm : 0 < lm)
    (hlp : 0 < lp) (hT : Schᵀ = Sch)
    (hlo : ∀ d : Blk S' S → ℝ, lm * sqNorm d ≤ d ⬝ᵥ (Sch *ᵥ d))
    (hup : ∀ d : Blk S' S → ℝ, d ⬝ᵥ (Sch *ᵥ d) ≤ lp * sqNorm d) {a₂ : ℝ} (ha₂ : 0 < a₂)
    (ha₂1 : a₂ ≤ 1) (z : Blk S' S → ℝ) :
    Real.log (Real.sqrt (2 * Real.pi) ^ Fintype.card (Blk S' S)
        / Real.sqrt (((n : ℝ) * a₂) • Sch).det
      * Real.exp (((n : ℝ) • z) ⬝ᵥ ((((n : ℝ) * a₂) • Sch)⁻¹ *ᵥ ((n : ℝ) • z)) / 2))
      = -(Fintype.card (Blk S' S) : ℝ) / 2 * Real.log (n / (2 * Real.pi))
        - Real.log Sch.det / 2 + (Fintype.card (Blk S' S) : ℝ) / 2 * Real.log (1 / a₂)
        + n * (z ⬝ᵥ (Sch⁻¹ *ᵥ z)) / (2 * a₂) ∧
    Real.sqrt (2 * Real.pi / (n * lp)) ^ Fintype.card (Blk S' S)
      ≤ Real.sqrt (2 * Real.pi) ^ Fintype.card (Blk S' S)
        / Real.sqrt (((n : ℝ) * a₂) • Sch).det
      * Real.exp (((n : ℝ) • z) ⬝ᵥ ((((n : ℝ) * a₂) • Sch)⁻¹ *ᵥ ((n : ℝ) • z)) / 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  set dD := Fintype.card (Blk S' S) with hdD
  set cc := (n : ℝ) * a₂ with hcc
  have hcc0 : 0 < cc := by positivity
  have hdetpos : 0 < Sch.det := det_pos_of_quad hT hlm hlo
  have hdet : IsUnit Sch.det := hdetpos.ne'.isUnit
  have hinv : (cc • Sch)⁻¹ = cc⁻¹ • Sch⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, nonsing_inv_mul _ hdet,
      inv_mul_cancel₀ hcc0.ne', one_smul]
  have hE : ((n : ℝ) • z) ⬝ᵥ ((cc • Sch)⁻¹ *ᵥ ((n : ℝ) • z)) / 2
      = n * (z ⬝ᵥ (Sch⁻¹ *ᵥ z)) / (2 * a₂) := by
    rw [hinv]
    simp only [smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hcc]; field_simp
  have hdetc : (cc • Sch).det = cc ^ dD * Sch.det := by rw [det_smul]
  have hqinv0 : 0 ≤ z ⬝ᵥ (Sch⁻¹ *ᵥ z) := inv_psd hT hlm hlo z
  have hE0 : 0 ≤ n * (z ⬝ᵥ (Sch⁻¹ *ᵥ z)) / (2 * a₂) := by positivity
  rw [hE, hdetc]
  have hprod : 0 < cc ^ dD * Sch.det := by positivity
  have hsq2 : 0 < Real.sqrt (2 * Real.pi) ^ dD := by positivity
  have hsqd : 0 < Real.sqrt (cc ^ dD * Sch.det) := Real.sqrt_pos.mpr hprod
  constructor
  · rw [Real.log_mul (div_pos hsq2 hsqd).ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div hsq2.ne' hsqd.ne', Real.log_pow, Real.log_sqrt (by positivity),
      Real.log_sqrt hprod.le, Real.log_mul (by positivity) hdetpos.ne', Real.log_pow,
      Real.log_div hn'.ne' (by positivity), Real.log_div one_ne_zero ha₂.ne', Real.log_one,
      hcc, Real.log_mul hn'.ne' ha₂.ne']
    ring
  · have hdle : Sch.det ≤ lp ^ dD :=
      det_le_pow hT (fun d ↦ (mul_nonneg hlm.le (sqNorm_nonneg d)).trans (hlo d)) hup
    have hcle : cc ^ dD ≤ (n : ℝ) ^ dD :=
      pow_le_pow_left₀ hcc0.le (by rw [hcc]; exact mul_le_of_le_one_right hn'.le ha₂1) dD
    have hple : cc ^ dD * Sch.det ≤ ((n : ℝ) * lp) ^ dD :=
      (mul_le_mul hcle hdle hdetpos.le (by positivity)).trans (le_of_eq (mul_pow _ _ _).symm)
    have hsle : Real.sqrt (cc ^ dD * Sch.det) ≤ Real.sqrt ((n : ℝ) * lp) ^ dD := by
      rw [← sqrt_pow_eq (by positivity)]
      exact Real.sqrt_le_sqrt hple
    have e1 : Real.sqrt (2 * Real.pi / (n * lp)) ^ dD
        = Real.sqrt (2 * Real.pi) ^ dD / Real.sqrt ((n : ℝ) * lp) ^ dD := by
      rw [Real.sqrt_div (by positivity), div_pow]
    rw [e1]
    have h1 : Real.sqrt (2 * Real.pi) ^ dD / Real.sqrt ((n : ℝ) * lp) ^ dD
        ≤ Real.sqrt (2 * Real.pi) ^ dD / Real.sqrt (cc ^ dD * Sch.det) :=
      div_le_div_of_nonneg_left hsq2.le hsqd hsle
    have h2 : (1 : ℝ) ≤ Real.exp (n * (z ⬝ᵥ (Sch⁻¹ *ᵥ z)) / (2 * a₂)) :=
      Real.one_le_exp hE0
    calc _ ≤ Real.sqrt (2 * Real.pi) ^ dD / Real.sqrt (cc ^ dD * Sch.det) := h1
      _ = Real.sqrt (2 * Real.pi) ^ dD / Real.sqrt (cc ^ dD * Sch.det) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

namespace NestedHyp

variable (H : s.NestedHyp D S' S c r lm lp M3 M4 Bbar Cy Θ bh)
include H

/-- `∇J_S(x₀)ᵀ 𝐇₀⁻¹ ∇J_S(x₀) ≤ 2(1 + ε₊)γ` with `ε₊ = M₃g₀/λ₋²`, `g₀ = λ₊(2γ/λ₋)^{1/2}`
(the lower bound of `appA:lem:nested`(iii), as used in `appA:eq:nest-v`). -/
lemma quad_grad0_le (hn : 0 < n) (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp)
    (hM3 : 0 ≤ M3) (hbh : s.IsMinimizer D S' bh)
    (hsm : lp * √(2 * (s.minJ D S' - s.minJ D S) / lm) / lm ≤ r / 2) :
    s.grad D S (pad S bh) ⬝ᵥ ((s.hess D S (pad S bh))⁻¹ *ᵥ s.grad D S (pad S bh))
      ≤ 2 * (1 + M3 * (lp * √(2 * (s.minJ D S' - s.minJ D S) / lm)) / lm ^ 2)
        * (s.minJ D S' - s.minJ D S) := by
  set g0 := lp * √(2 * (s.minJ D S' - s.minJ D S) / lm) with hg0
  have hg00 : 0 ≤ g0 := by positivity
  set x₀ := pad S bh with hx₀
  set H₀ := s.hess D S x₀ with hH₀
  set gr0 := s.grad D S x₀ with hgr
  have hH₀T : H₀ᵀ = H₀ := s.hess_transpose D S x₀
  have hpos := fun z ↦ (H.hess0 h hr z).1
  have hpd : H₀.PosDef := (posDef_iff_quad hH₀T).mpr fun z hz ↦
    lt_of_lt_of_le (mul_pos hlm (sqNorm_pos hz)) (hpos z)
  have hdet : IsUnit H₀.det := hpd.det_pos.ne'.isUnit
  have hgn : √(sqNorm gr0) ≤ g0 := by
    refine sqrt_sqNorm_le_of_dot hg00 fun w ↦ ?_
    exact H.grad0_le hn h hr hlm hlp hbh w
  set ep := M3 * g0 / lm ^ 2 with hep
  have hep0 : 0 ≤ ep := by positivity
  have hl : √(sqNorm (H₀⁻¹ *ᵥ gr0)) ≤ g0 / lm := by
    have h1 := sqNorm_inv_mulVec_le hlm hpos hdet gr0
    have h2 : sqNorm gr0 ≤ g0 ^ 2 := (sqNorm_le_sq_iff hg00).mpr hgn
    have h3 : sqNorm (H₀⁻¹ *ᵥ gr0) ≤ (g0 / lm) ^ 2 := by
      rw [div_pow]
      exact h1.trans (div_le_div_of_nonneg_right h2 (by positivity))
    exact (sqNorm_le_sq_iff (by positivity)).mp h3
  have key := s.nested_lower D hn x₀ hpd (ε := ep) (by linarith) (by
    intro u hu z
    set l := -((1 + ep)⁻¹ • (H₀⁻¹ *ᵥ gr0)) with hldef
    have hln : √(sqNorm l) ≤ g0 / lm := by
      rw [hldef, sqNorm_neg, sqrt_sqNorm_smul, abs_of_pos (by positivity)]
      have : (1 + ep)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      calc (1 + ep)⁻¹ * √(sqNorm (H₀⁻¹ *ᵥ gr0)) ≤ 1 * √(sqNorm (H₀⁻¹ *ᵥ gr0)) :=
            mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
        _ ≤ g0 / lm := by rw [one_mul]; exact hl
    have huln : √(sqNorm (u • l)) ≤ g0 / lm := by
      rw [sqrt_sqNorm_smul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hu.2).trans hln
    have hinc := s.hess_increment_le D S hn x₀ (u • l) z z (M := M3) fun t ht ↦
      H.n2_d3 _ (H.mem_ball h ((sqrt_sqNorm_seg_le _ _ ht).trans (huln.trans hsm)))
    rw [Real.mul_self_sqrt (sqNorm_nonneg z)] at hinc
    have h1 : M3 * (√(sqNorm (u • l)) * sqNorm z) ≤ ep * (z ⬝ᵥ (H₀ *ᵥ z)) := by
      have h2 : M3 * (√(sqNorm (u • l)) * sqNorm z) ≤ M3 * (g0 / lm * sqNorm z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huln (sqNorm_nonneg z)) hM3
      have h3 : M3 * (g0 / lm) * (lm * sqNorm z) ≤ M3 * (g0 / lm) * (z ⬝ᵥ (H₀ *ᵥ z)) :=
        mul_le_mul_of_nonneg_left (hpos z) (by positivity)
      have e1 : M3 * (g0 / lm * sqNorm z) = M3 * (g0 / lm) * (lm * sqNorm z) / lm ^ 2 * lm := by
        field_simp
      have e2 : ep * (z ⬝ᵥ (H₀ *ᵥ z)) = M3 * (g0 / lm) * (z ⬝ᵥ (H₀ *ᵥ z)) / lm ^ 2 * lm := by
        rw [hep]; field_simp
      rw [e2]
      refine h2.trans ?_
      rw [e1]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right h3 (by positivity)) hlm.le
    have := (abs_le.mp hinc).2
    linarith)
  rw [(s.J_pad_min D h hbh).1] at key
  have h1ε : 0 < 2 * (1 + ep) := by positivity
  rw [div_le_iff₀ h1ε] at key
  linarith

end NestedHyp

/-- Consequences `appA:eq:g0` of `γ ≤ c₁ε²`, for `r₁ = ε r̄₁`, `r₂ = ε r̄₂` and
`ρ = (2γ/λ₋)^{1/2}`. -/
lemma gamma_conds (hr : 0 < r) (hlm : 0 < lm) (hlmlp : lm ≤ lp) (hM3 : 0 ≤ M3) (hΘ : 0 < Θ)
    {ε γ ρ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ^ 2 = 2 * γ / lm) (hγ : γ ≤ nestedC1 r lm lp M3 Θ * ε ^ 2) :
    2 * γ / lm ≤ (ε * rb1 r lm lp M3 Θ / 4) ^ 2 ∧
    lp * ρ + lp * (ε * rb1 r lm lp M3 Θ) ≤ lm * (ε * rb2 r lm lp M3) / 4 ∧
    γ ≤ Θ / 4 ∧ M3 * (lp * ρ) / lm ^ 2 ≤ ε / 8 ∧ γ ≤ ε ^ 2 ∧
    γ ≤ 1 / 4 * min (Θ * ε ^ 2) (lm * (ε * rb1 r lm lp M3 Θ) ^ 2 / 8) ∧
    lp * ρ ≤ lp ∧ lp * ρ / lm ≤ r / 2 := by
  have hlp : 0 < lp := lt_of_lt_of_le hlm hlmlp
  have h2 := rb2_pos hr hlm hlp hM3
  have h1 := rb1_pos hr hlm hlp hM3 hΘ
  obtain ⟨hR2a, hR2b, -, -, -, -⟩ := rb_bounds hr hlm hlmlp hM3 hΘ
  obtain ⟨-, -, -, -, -, hlpr, -, -, -, -⟩ := nest_params hr hlm hlmlp hM3 hΘ hε0 hε1
  set R2 := rb2 r lm lp M3 with hR2
  set R1 := rb1 r lm lp M3 Θ with hR1
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hc1 : nestedC1 r lm lp M3 Θ ≤ Θ / 4 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hc2 : nestedC1 r lm lp M3 Θ ≤ lm * R1 ^ 2 / 32 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans
      (min_le_right _ _)))
  have hc3 : nestedC1 r lm lp M3 Θ ≤ lm ^ 3 * R2 ^ 2 / (128 * lp ^ 2) :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc4 : nestedC1 r lm lp M3 Θ ≤ lm ^ 5 / (128 * lp ^ 2 * (M3 + 1) ^ 2) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hc5 : nestedC1 r lm lp M3 Θ ≤ 1 := min_le_right _ _
  have g1 : γ ≤ Θ / 4 * ε ^ 2 := hγ.trans (mul_le_mul_of_nonneg_right hc1 hε2.le)
  have g2 : γ ≤ lm * R1 ^ 2 / 32 * ε ^ 2 := hγ.trans (mul_le_mul_of_nonneg_right hc2 hε2.le)
  have g3 : γ ≤ lm ^ 3 * R2 ^ 2 / (128 * lp ^ 2) * ε ^ 2 :=
    hγ.trans (mul_le_mul_of_nonneg_right hc3 hε2.le)
  have g4 : γ ≤ lm ^ 5 / (128 * lp ^ 2 * (M3 + 1) ^ 2) * ε ^ 2 :=
    hγ.trans (mul_le_mul_of_nonneg_right hc4 hε2.le)
  have g5 : γ ≤ ε ^ 2 := hγ.trans (by nlinarith)
  -- `ρ ≤ λ₋r₂/(8λ₊)`
  have hρa : ρ ≤ lm * (ε * R2) / (8 * lp) := by
    refine (pow_le_pow_iff_left₀ hρ0 (by positivity) two_ne_zero).mp ?_
    rw [hρ, div_le_iff₀ hlm]
    have e : (lm * (ε * R2) / (8 * lp)) ^ 2 * lm
        = 2 * (lm ^ 3 * R2 ^ 2 / (128 * lp ^ 2) * ε ^ 2) := by field_simp; ring
    rw [e]; linarith
  have hlpρ : lp * ρ ≤ lm * (ε * R2) / 8 := by
    have := mul_le_mul_of_nonneg_left hρa hlp.le
    have e : lp * (lm * (ε * R2) / (8 * lp)) = lm * (ε * R2) / 8 := by field_simp
    linarith
  -- `ρ ≤ ελ₋²/(8λ₊(M₃ + 1))`
  have hρb : ρ ≤ ε * lm ^ 2 / (8 * lp * (M3 + 1)) := by
    refine (pow_le_pow_iff_left₀ hρ0 (by positivity) two_ne_zero).mp ?_
    rw [hρ, div_le_iff₀ hlm]
    have e : (ε * lm ^ 2 / (8 * lp * (M3 + 1))) ^ 2 * lm
        = 2 * (lm ^ 5 / (128 * lp ^ 2 * (M3 + 1) ^ 2) * ε ^ 2) := by field_simp; ring
    rw [e]; linarith
  have hεR2 : ε * R2 ≤ 1 / 2 * R2 := mul_le_mul_of_nonneg_right hε1 h2.le
  refine ⟨?_, by linarith, by nlinarith, ?_, g5, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hlm]
    have e : (ε * R1 / 4) ^ 2 * lm = 2 * (lm * R1 ^ 2 / 32 * ε ^ 2) := by ring
    rw [e]; linarith
  · rw [div_le_iff₀ (by positivity)]
    have h3 : M3 * (lp * ρ) ≤ M3 * (lp * (ε * lm ^ 2 / (8 * lp * (M3 + 1)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρb hlp.le) hM3
    have e : M3 * (lp * (ε * lm ^ 2 / (8 * lp * (M3 + 1))))
        = M3 / (M3 + 1) * (ε / 8 * lm ^ 2) := by field_simp
    have h4 : M3 / (M3 + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h5 : M3 / (M3 + 1) * (ε / 8 * lm ^ 2) ≤ 1 * (ε / 8 * lm ^ 2) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    linarith
  · rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4), le_min_iff]
    constructor
    · linarith
    · have e : 1 / 4 * (lm * (ε * R1) ^ 2 / 8) = lm * R1 ^ 2 / 32 * ε ^ 2 := by ring
      rw [e]; exact g2
  · have h3 : lm * (ε * R2) / 8 ≤ lp := by
      have : lm * (ε * R2) ≤ lm * 1 := mul_le_mul_of_nonneg_left (by linarith) hlm.le
      linarith
    linarith
  · rw [div_le_iff₀ hlm]
    have h3 : lm * (ε * R2) / 8 ≤ r / 2 * lm := by
      have : ε * R2 ≤ r := by linarith
      nlinarith
    linarith

/-- The final comparison of constants: from `n zᵀ(𝐇₀⁻¹)_{DD}z ≤ (1 + ε/8)·2(1 + ε/8) nγ
+ (1 + 8/ε) n‖w‖²/λ₋` and `n‖w‖² ≤ C₆ T` to the coefficients `1 + ε/2` and `c₂/ε`. -/
lemma final_arith {ε a₂ lm γn Q X C6 T : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hlm : 0 < lm)
    (ha₂lo : 1 - ε / 8 ≤ a₂) (hγn : 0 ≤ γn) (hX : X ≤ C6 * T) (hC6 : 0 ≤ C6) (hT : 0 ≤ T)
    (hQ : Q ≤ (1 + ε / 8) * (2 * (1 + ε / 8) * γn) + (1 + (ε / 8)⁻¹) * (X / lm)) :
    Q / (2 * a₂) ≤ (1 + ε / 2) * γn + (1 + 5 * C6 / lm) / ε * T := by
  have ha₂0 : 0 < a₂ := by linarith
  have ha₂15 : 15 / 16 ≤ a₂ := by linarith
  rw [div_le_iff₀ (by positivity)]
  have h1 : (1 + ε / 8) * (2 * (1 + ε / 8) * γn) ≤ (1 + ε / 2) * γn * (2 * a₂) := by
    have h2 : (1 + ε / 8) * (1 + ε / 8) ≤ (1 + ε / 2) * (1 - ε / 8) := by nlinarith
    have h3 : (1 + ε / 2) * (1 - ε / 8) ≤ (1 + ε / 2) * a₂ :=
      mul_le_mul_of_nonneg_left ha₂lo (by positivity)
    have h4 := mul_le_mul_of_nonneg_right (h2.trans h3) hγn
    linarith
  have h5 : (1 + (ε / 8)⁻¹) * (X / lm) ≤ (1 + 5 * C6 / lm) / ε * T * (2 * a₂) := by
    have h6 : X / lm ≤ C6 * T / lm := div_le_div_of_nonneg_right hX hlm.le
    have h7 : 1 + (ε / 8)⁻¹ ≤ 9 / ε := by
      rw [inv_div, le_div_iff₀ hε0]
      have : 8 / ε * ε = 8 := by field_simp
      nlinarith
    have h13 : 0 ≤ (1 + 5 * C6 / lm) / ε * T * (2 * a₂) := by positivity
    by_cases hXn : 0 ≤ X / lm
    · have h9 : (1 + (ε / 8)⁻¹) * (X / lm) ≤ 9 / ε * (C6 * T / lm) :=
        mul_le_mul h7 h6 hXn (by positivity)
      have h10 : 9 / ε * (C6 * T / lm) ≤ 5 * C6 / lm / ε * T * (2 * a₂) := by
        have e : 5 * C6 / lm / ε * T * (2 * a₂) = 9 / ε * (C6 * T / lm) * (10 * a₂ / 9) := by
          field_simp; ring
        rw [e]
        exact le_mul_of_one_le_right (by positivity) (by linarith)
      have h11 : 5 * C6 / lm / ε * T * (2 * a₂) ≤ (1 + 5 * C6 / lm) / ε * T * (2 * a₂) := by
        have : 5 * C6 / lm / ε ≤ (1 + 5 * C6 / lm) / ε :=
          div_le_div_of_nonneg_right (by linarith) hε0.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hT) (by positivity)
      linarith
    · rw [not_le] at hXn
      have h12 : (1 + (ε / 8)⁻¹) * (X / lm) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hXn.le
      linarith
  linarith

set_option maxHeartbeats 1000000 in
-- the proof is one long chain of estimates and exceeds the default limit
/-- The tail quantities are small under `nε² ≥ c₃(|S| + 2) log(c₃n)` (the claim
`T₁, T₃, T_∂ ≤ 1` of the proof of `appA:thm:nested`), together with `nλ₊r₁² ≥ 4|S'|`. -/
lemma nested_tails (s : Scales) (hr : 0 < r) (hlm : 0 < lm) (hlmlp : lm ≤ lp) (hM3 : 0 ≤ M3)
    (hΘ : 0 < Θ) (hCy : 0 ≤ Cy) {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {n k' k : ℕ}
    (hn : 0 < n) (hk'n : k' ≤ n) (hk'k : k' ≤ k)
    (hγ1 : γ ≤ 1 / 4 * min (Θ * ε ^ 2) (lm * (ε * rb1 r lm lp M3 Θ) ^ 2 / 8))
    (hγ2 : γ ≤ ε ^ 2)
    (hnε : nestedC3 s r lm lp M3 Cy Θ * ((k : ℝ) + 2)
      * Real.log (nestedC3 s r lm lp M3 Cy Θ * n) ≤ n * ε ^ 2) :
    4 * (k' : ℝ) ≤ n * lp * (ε * rb1 r lm lp M3 Θ) ^ 2 ∧
    NestedHyp.Tbd n k' lm lp (ε * rb1 r lm lp M3 Θ) ≤ 1 ∧
    Tfib s n (k - k') lm Cy Θ (ε * rb2 r lm lp M3)
      ≤ √(2 * Real.pi / (n * lp)) ^ (k - k') ∧
    2 * Real.exp (n * γ) * Toff s n k lm Cy Θ (ε * rb1 r lm lp M3 Θ)
      ≤ √(2 * Real.pi / (n * lp)) ^ k := by
  have hlp : 0 < lp := lt_of_lt_of_le hlm hlmlp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hω := s.ω_pos
  have h2 := rb2_pos hr hlm hlp hM3
  have h1 := rb1_pos hr hlm hlp hM3 hΘ
  have hηc := etaC_pos hr hlm hlp hM3 hΘ
  obtain ⟨hr₁0, hr₂0, hr₁1, -, -, -, -, -, -, -⟩ := nest_params hr hlm hlmlp hM3 hΘ hε0 hε1
  set R2 := rb2 r lm lp M3 with hR2
  set R1 := rb1 r lm lp M3 Θ with hR1
  set ηc := etaC r lm lp M3 Θ with hηcdef
  set C₂ := tailC2 s lp Cy Θ with hC₂
  set c₃ := nestedC3 s r lm lp M3 Cy Θ with hc₃
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 ≤ 1 := by nlinarith
  -- the constants
  have hc₃a : 3 ≤ c₃ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _)))
  have hc₃b : C₂ ≤ c₃ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hc₃c : 1 / ηc ≤ c₃ := (le_max_right _ _).trans (le_max_left _ _)
  have hc₃d : 4 / (lp * R1 ^ 2) ≤ c₃ := le_max_right _ _
  have hC₂1 : 1 ≤ C₂ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₂lp : lp ≤ C₂ := (le_max_right _ _).trans (le_max_left _ _)
  have hC₂R : lp * ((Real.exp (Cy + Θ / 2 + 2) - 1) / s.ω) ≤ C₂ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC₂σ : lp * (s.σ ^ 2 * s.τβ ^ 2) ≤ C₂ := (le_max_right _ _).trans (le_max_right _ _)
  have hC₂R' : lp * ((Real.exp (Cy + 2) - 1) / s.ω) ≤ C₂ := by
    refine le_trans ?_ hC₂R
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hω.le) hlp.le
    have : Real.exp (Cy + 2) ≤ Real.exp (Cy + Θ / 2 + 2) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hηc1 : ηc ≤ lm * R2 ^ 2 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hηc2 : ηc ≤ Θ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηc3 : ηc ≤ 3 / 4 * min Θ (lm * R1 ^ 2 / 8) := (min_le_right _ _).trans (min_le_left _ _)
  have hηc4 : ηc ≤ 3 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  -- `log(c₃ n) ≥ 1`
  set x := c₃ * n with hx
  have hx3 : 3 ≤ x := by rw [hx]; nlinarith
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hx3
  have hk0 : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
  have hL0 : 0 ≤ ((k : ℝ) + 2) * Real.log x := by positivity
  have hnε' : c₃ * (((k : ℝ) + 2) * Real.log x) ≤ n * ε ^ 2 := by
    rw [← mul_assoc]; exact hnε
  set η := ηc * ε ^ 2 with hη
  have hηc₃ : 1 ≤ ηc * c₃ := by
    have := mul_le_mul_of_nonneg_left hc₃c hηc.le
    rwa [mul_one_div_cancel hηc.ne'] at this
  have hηn : ((k : ℝ) + 2) * Real.log x ≤ n * η := by
    have h3 : ((k : ℝ) + 2) * Real.log x ≤ ηc * c₃ * (((k : ℝ) + 2) * Real.log x) :=
      le_mul_of_one_le_left hL0 hηc₃
    have h4 := mul_le_mul_of_nonneg_left hnε' hηc.le
    rw [hη]
    calc _ ≤ ηc * c₃ * (((k : ℝ) + 2) * Real.log x) := h3
      _ = ηc * (c₃ * (((k : ℝ) + 2) * Real.log x)) := by ring
      _ ≤ ηc * (n * ε ^ 2) := h4
      _ = _ := by ring
  have hsmall := tail_small hn hc₃a hC₂1 hc₃b hηn
  -- the conditions on `η`
  have hm : min Θ (lm * R1 ^ 2 / 8) * ε ^ 2 = min (Θ * ε ^ 2) (lm * (ε * R1) ^ 2 / 8) := by
    rw [min_mul_of_nonneg _ _ hε2.le]; congr 1; ring
  have hη3 : η ≤ 3 / 4 * min (Θ * ε ^ 2) (lm * (ε * R1) ^ 2 / 8) := by
    rw [hη, ← hm]
    calc ηc * ε ^ 2 ≤ 3 / 4 * min Θ (lm * R1 ^ 2 / 8) * ε ^ 2 :=
          mul_le_mul_of_nonneg_right hηc3 hε2.le
      _ = _ := by ring
  have hmle1 : min (Θ * ε ^ 2) (lm * (ε * R1) ^ 2 / 8) ≤ lm * (ε * R1) ^ 2 / 8 :=
    min_le_right _ _
  have hmle2 : min (Θ * ε ^ 2) (lm * (ε * R1) ^ 2 / 8) ≤ min Θ (lm * (ε * R1) ^ 2 / 8) :=
    min_le_min (by nlinarith) le_rfl
  have hm0 : 0 ≤ min (Θ * ε ^ 2) (lm * (ε * R1) ^ 2 / 8) := le_min (by positivity) (by positivity)
  have hηa : η ≤ lm * (ε * R1) ^ 2 / 8 := by linarith
  have hηb : η ≤ min (lm * (ε * R2) ^ 2 / 4) (Θ / 2) := by
    refine le_min ?_ ?_
    · calc η = ηc * ε ^ 2 := hη
        _ ≤ lm * R2 ^ 2 / 4 * ε ^ 2 := mul_le_mul_of_nonneg_right hηc1 hε2.le
        _ = _ := by ring
    · have := mul_le_mul hηc2 hε21 hε2.le (by positivity)
      rw [hη]; linarith
  have hηc' : η ≤ 3 / 4 := by
    have := mul_le_mul hηc4 hε21 hε2.le (by norm_num)
    rw [hη]; linarith
  have hηd : η ≤ min Θ (lm * (ε * R1) ^ 2 / 8) - γ := by linarith
  have hηe : η ≤ 1 - γ := by
    have : η ≤ 3 / 4 * ε ^ 2 := by rw [hη]; exact mul_le_mul_of_nonneg_right hηc4 hε2.le
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h3 : c₃ * ((k : ℝ) + 2) ≤ n * ε ^ 2 := by
      have : c₃ * ((k : ℝ) + 2) ≤ c₃ * (((k : ℝ) + 2) * Real.log x) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hk0 hlog1) (by linarith)
      linarith
    have h4 : 4 ≤ c₃ * (lp * R1 ^ 2) := by
      have := mul_le_mul_of_nonneg_right hc₃d (by positivity : 0 ≤ lp * R1 ^ 2)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have hkk : (k' : ℝ) ≤ k := by exact_mod_cast hk'k
    have h5 : 4 * ((k : ℝ) + 2) ≤ c₃ * (lp * R1 ^ 2) * ((k : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right h4 hk0
    have h6 : c₃ * ((k : ℝ) + 2) * (lp * R1 ^ 2) ≤ n * ε ^ 2 * (lp * R1 ^ 2) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    have e : (n : ℝ) * lp * (ε * R1) ^ 2 = n * ε ^ 2 * (lp * R1 ^ 2) := by ring
    rw [e]; nlinarith
  · exact Tbd_le_one hn hlp hr₁0 hr₁1 hk'n hk'k hC₂1 hC₂lp hηa hsmall
  · exact Tfib_le s hn hlp hCy hΘ (Nat.sub_le k k') hC₂1 hC₂R hC₂σ hηb (by linarith) hsmall
  · exact Toff_le s hn hlp hCy hC₂1 hC₂R' hC₂σ hηd hηe hsmall

/-- From the split of `m_S` to the ratio: `log(m_S/m_{S'}) ≤ log 𝒢 + 2`. -/
lemma ratio_arith {mS m' Z gV Tf To q a b N : ℝ} {k' dD : ℕ} (hmS : 0 < mS) (hm' : 0 < m')
    (hq : 0 < q) (hgV0 : 0 < gV)
    (hsplit : mS ≤ Real.exp (-(N * b)) * To + Z * (gV + Tf))
    (hZlow : Real.exp (-(N * a)) * q ^ k' / 2 ≤ Z) (hZm : Z ≤ m') (hTf : Tf ≤ q ^ dD)
    (hTo : 2 * Real.exp (N * (a - b)) * To ≤ q ^ (k' + dD)) (hgV : q ^ dD ≤ gV) :
    Real.log (mS / m') ≤ Real.log gV + 2 := by
  have hZ0 : 0 < Z := lt_of_lt_of_le (by positivity) hZlow
  have h1 : Real.exp (-(N * b)) * To ≤ Z * gV := by
    have e : Real.exp (-(N * b)) = Real.exp (-(N * a)) * Real.exp (N * (a - b)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (N * (a - b)) * To ≤ q ^ (k' + dD) / 2 := by linarith
    calc Real.exp (-(N * b)) * To = Real.exp (-(N * a)) * (Real.exp (N * (a - b)) * To) := by
          rw [e]; ring
      _ ≤ Real.exp (-(N * a)) * (q ^ (k' + dD) / 2) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = (Real.exp (-(N * a)) * q ^ k' / 2) * q ^ dD := by rw [pow_add]; ring
      _ ≤ Z * gV := mul_le_mul hZlow hgV (by positivity) hZ0.le
  have h3 : Z * (gV + Tf) ≤ 2 * (Z * gV) := by
    have := mul_le_mul_of_nonneg_left (hTf.trans hgV) hZ0.le
    linarith
  have h4 : mS ≤ 3 * (m' * gV) := by
    have := mul_le_mul_of_nonneg_right hZm hgV0.le
    linarith
  have h5 : mS / m' ≤ 3 * gV := by
    rw [div_le_iff₀ hm']; linarith
  have h6 : Real.log (mS / m') ≤ Real.log (3 * gV) :=
    Real.log_le_log (div_pos hmS hm') h5
  rw [Real.log_mul (by norm_num) hgV0.ne'] at h6
  have h7 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  linarith

end Scales

end BayesEIVR
