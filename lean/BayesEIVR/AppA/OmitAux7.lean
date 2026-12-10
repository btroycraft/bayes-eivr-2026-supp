import BayesEIVR.AppA.OmitAux6

/-!
# Tools for the omission comparison, VII: the mean functional and the mean score bias

Paper: Appendix A, proof of Theorem `appA:thm:omit`: display `appA:eq:exact` in expectation, the
mean functional `appA:eq:om-meanfn` with the identity `appA:eq:mean-lin`, and the step "Combining
the pieces" (the five bounds on the terms of `appA:eq:exact`).

`mean_fn` is `appA:eq:om-meanfn`: with the matrix `E[v⋆/v_x] 𝐇_bb + E[Υ] I` (`omMe`), the linear
functional `aᵀμ_t` of the conditional mean is bounded through covariances, the flux term and
`b⋆ᵀe`. `score_bias` is the resulting bound on the mean score bias
`⟨𝐛_t, u⟩ = n{E_{ν_t}[uᵀ∇_d J_U(·, d_t)] - uᵀ∇_d J_U(x_t)}`:
`|⟨𝐛_t, u⟩| ≤ {c₃|S|δ + c₄|S|‖L̃_O‖ + c₅(|S|²/n)‖H_{OS}‖_op + c₆}‖u‖`, `δ = ‖d̂_S‖`,
with the explicit constants `omitC3`, …, `omitC6`.

Departure. In place of the eigenvalue argument for `‖𝐇_bb e‖ ≤ 2v_r‖a‖` the bound
`‖𝐇_bb e‖ ≤ λ₊‖e‖` is used, which changes `C₁₄` by the factor `λ₊/λ₋`.
-/

open MeasureTheory Set Matrix

namespace BayesEIVR

/-- The arithmetic of the step "Combining the pieces" in the proof of `appA:thm:omit`: the five
bounds on the terms of `appA:eq:exact` add up to
`{c₃|S|δ + c₄|S|‖L̃_O‖ + c₅(|S|²/n)‖H_{OS}‖_op + c₆}‖u‖`. Here `ρk = |S|/n` and `κ2 = |S|²/n`. -/
lemma om_arith {ω lm lp C6 C7 C8 C9 C10 C11 C12 C14 C15 Cyy k ρk κ2 δ L Hn un an : ℝ}
    {X1 zu sθ sT sκ nE gg WW aμ : ℝ}
    (hω : 0 ≤ ω) (hlm : 0 < lm) (hlp : 0 ≤ lp) (hC7 : 0 ≤ C7) (hC8 : 0 ≤ C8)
    (hC10 : 0 ≤ C10) (hC11 : C11 = C7 * C8 + C10) (hC12 : 0 ≤ C12)
    (hC14 : 0 ≤ C14) (hC15 : 0 ≤ C15) (hCyy : 0 ≤ Cyy) (hρk : ρk ≤ 1)
    (hκ2 : κ2 ≤ k) (hδ : 0 ≤ δ) (hun : 0 ≤ un)
    (han0 : 0 ≤ an) (hX1 : |X1| ≤ an) (hzu : |zu| ≤ 2 * ω * |gg| + C7 * |WW|)
    (hsθ : |sθ| ≤ C8 * k) (hsT : |sT| ≤ C9 * k) (hsκ : |sκ| ≤ C10 * k)
    (hnE : |nE| ≤ C12 * an / lm) (han : an ≤ lp / lm * un)
    (hg : |gg| ≤ lp * (lp / lm * δ) * un) (hW : |WW| ≤ (L + (1 + C6) * δ) * un)
    (haμ : k * |aμ| ≤ C14 * an * ρk + C11 * κ2 * (Cyy * un * (Hn + C15 * δ))) :
    |X1 + zu * sθ + gg * sT + WW * sκ - (sκ * aμ + nE)|
      ≤ (((2 * ω * C8 + C9) * (lp * (lp / lm)) + C11 * (1 + C6) + C10 * C11 * Cyy * C15) * k * δ
          + C11 * k * L + C10 * C11 * Cyy * κ2 * Hn
          + lp / lm * (1 + C12 / lm + C10 * C14)) * un := by
  have hC11' : 0 ≤ C11 := by rw [hC11]; positivity
  set G := lp * (lp / lm * δ) * un with hG
  set Wb := (L + (1 + C6) * δ) * un with hWb
  have hG0 : 0 ≤ G := (abs_nonneg _).trans hg
  have hWb0 : 0 ≤ Wb := (abs_nonneg _).trans hW
  -- the six terms
  have t2 : |zu * sθ| ≤ (2 * ω * G + C7 * Wb) * (C8 * k) := by
    rw [abs_mul]
    have h1 : 2 * ω * |gg| + C7 * |WW| ≤ 2 * ω * G + C7 * Wb :=
      add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
        (mul_le_mul_of_nonneg_left hW hC7)
    exact mul_le_mul (hzu.trans h1) hsθ (abs_nonneg _) (by positivity)
  have t3 : |gg * sT| ≤ G * (C9 * k) := by
    rw [abs_mul]; exact mul_le_mul hg hsT (abs_nonneg _) hG0
  have t4 : |WW * sκ| ≤ Wb * (C10 * k) := by
    rw [abs_mul]; exact mul_le_mul hW hsκ (abs_nonneg _) hWb0
  have t5 : |sκ * aμ| ≤ C10 * (C14 * an * ρk + C11 * κ2 * (Cyy * un * (Hn + C15 * δ))) := by
    rw [abs_mul]
    calc |sκ| * |aμ| ≤ C10 * k * |aμ| := mul_le_mul_of_nonneg_right hsκ (abs_nonneg _)
      _ = C10 * (k * |aμ|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left haμ hC10
  -- monotone substitutions
  have u1 : C14 * an * ρk ≤ C14 * (lp / lm * un) := by
    have h1 : C14 * an * ρk ≤ C14 * an * 1 :=
      mul_le_mul_of_nonneg_left hρk (by positivity)
    have h2 : C14 * an ≤ C14 * (lp / lm * un) := mul_le_mul_of_nonneg_left han hC14
    linarith
  have u2 : C11 * κ2 * (Cyy * un * (C15 * δ)) ≤ C11 * k * (Cyy * un * (C15 * δ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ2 hC11') (by positivity)
  have u3 : C12 * an / lm ≤ C12 * (lp / lm * un) / lm :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left han hC12) hlm.le
  have u4 : C10 * (C14 * an * ρk) ≤ C10 * (C14 * (lp / lm * un)) :=
    mul_le_mul_of_nonneg_left u1 hC10
  have u5 : C10 * (C11 * κ2 * (Cyy * un * (C15 * δ)))
      ≤ C10 * (C11 * k * (Cyy * un * (C15 * δ))) := mul_le_mul_of_nonneg_left u2 hC10
  have e5 : C10 * (C14 * an * ρk + C11 * κ2 * (Cyy * un * (Hn + C15 * δ)))
      = C10 * (C14 * an * ρk) + C10 * C11 * Cyy * κ2 * Hn * un
        + C10 * (C11 * κ2 * (Cyy * un * (C15 * δ))) := by ring
  have eR : (((2 * ω * C8 + C9) * (lp * (lp / lm)) + C11 * (1 + C6) + C10 * C11 * Cyy * C15)
          * k * δ + C11 * k * L + C10 * C11 * Cyy * κ2 * Hn
          + lp / lm * (1 + C12 / lm + C10 * C14)) * un
      = lp / lm * un + (2 * ω * G + C7 * Wb) * (C8 * k) + G * (C9 * k) + Wb * (C10 * k)
        + (C10 * (C14 * (lp / lm * un)) + C10 * C11 * Cyy * κ2 * Hn * un
          + C10 * (C11 * k * (Cyy * un * (C15 * δ))))
        + C12 * (lp / lm * un) / lm := by
    rw [hG, hWb, hC11]; ring
  rw [eR]
  have b1 := abs_le.mp hX1
  have b2 := abs_le.mp t2
  have b3 := abs_le.mp t3
  have b4 := abs_le.mp t4
  have b5 := abs_le.mp t5
  have b6 := abs_le.mp hnE
  rw [e5] at b5
  rw [abs_le]
  constructor <;> linarith

namespace Scales

/-- `C₁₁ = C₇C₈ + C₁₀`, the bound on `|ξ_t|/|S|`. -/
noncomputable def omC11 (s : Scales) (r lm lp M3 Bbar Cy : ℝ) : ℝ :=
  omC7 s * omC8 s r lm M3 Bbar + omC10 s r lm lp M3 Bbar Cy

/-- `C₁₄`, the coefficient of `‖a‖/n` in `appA:eq:om-meanfn`. -/
noncomputable def omC14 (s : Scales) (r lm lp Bbar Cy : ℝ) : ℝ :=
  (1 + omC13 s r Bbar * lp / lm + omC12 s r lp Bbar Cy / lm) * (2 * omVr s r Bbar / lm)

/-- The bound `2v_rB_r/λ₋²` on the vector to the right of `𝐇_db` in `appA:eq:om-meanfn`. -/
noncomputable def omCyy (s : Scales) (r lm Bbar : ℝ) : ℝ :=
  2 * omVr s r Bbar * omBr r Bbar / lm ^ 2

/-- The constant `c₃` of Theorem `appA:thm:omit`. -/
noncomputable def omitC3 (s : Scales) (r lm lp M3 Bbar Cy : ℝ) : ℝ :=
  (2 * s.ω * omC8 s r lm M3 Bbar + omC9 s r lm M3 Bbar) * (lp * (lp / lm))
    + omC11 s r lm lp M3 Bbar Cy * (1 + omC6 s r lm lp M3 Bbar)
    + omC10 s r lm lp M3 Bbar Cy * omC11 s r lm lp M3 Bbar Cy * omCyy s r lm Bbar
      * omC15 s r lm lp Bbar

/-- The constant `c₄ = C₁₁` of Theorem `appA:thm:omit`. -/
noncomputable def omitC4 (s : Scales) (r lm lp M3 Bbar Cy : ℝ) : ℝ :=
  omC11 s r lm lp M3 Bbar Cy

/-- The constant `c₅` of Theorem `appA:thm:omit`. -/
noncomputable def omitC5 (s : Scales) (r lm lp M3 Bbar Cy : ℝ) : ℝ :=
  omC10 s r lm lp M3 Bbar Cy * omC11 s r lm lp M3 Bbar Cy * omCyy s r lm Bbar

/-- The constant `c₆` of Theorem `appA:thm:omit`. -/
noncomputable def omitC6 (s : Scales) (r lm lp M3 Bbar Cy : ℝ) : ℝ :=
  lp / lm * (1 + omC12 s r lp Bbar Cy / lm
    + omC10 s r lm lp M3 Bbar Cy * omC14 s r lm lp Bbar Cy)

variable {s : Scales} {n p : ℕ} {D : Data n p} {S U : Finset (Fin p)}
  {c : U → ℝ} {r lm lp M3 Bbar Cy Θ : ℝ} {bhU : U → ℝ}

/-- `E_{ν}[v⋆/v_x]`. -/
noncomputable def omA1 (s : Scales) (D : Data n p) (h : S ⊆ U) (bhU : U → ℝ) (r0 : ℝ)
    (d : Blk S U → ℝ) (bs : S → ℝ) : ℝ :=
  lcMean (eball (rS h bhU) r0) (s.Vs D U d) (fun b ↦ s.v (join bs d) / s.v (join b d))

/-- `E_{ν}[Υ]`. -/
noncomputable def omA2 (s : Scales) (D : Data n p) (h : S ⊆ U) (bhU : U → ℝ) (r0 : ℝ)
    (d : Blk S U → ℝ) (bs : S → ℝ) : ℝ :=
  lcMean (eball (rS h bhU) r0) (s.Vs D U d)
    (fun b ↦ (s.κ D U (join b d) - s.κ D U (join bs d)) / s.v (join b d))

/-- The matrix `E[v⋆/v_x] 𝐇_bb + E[Υ] I` on the left of `appA:eq:mean-lin`. -/
noncomputable def omMe (s : Scales) (D : Data n p) (h : S ⊆ U) (bhU : U → ℝ) (r0 : ℝ)
    (d : Blk S U → ℝ) (bs : S → ℝ) : Matrix S S ℝ :=
  omA1 s D h bhU r0 d bs • subS h (s.hess D U (join bs d))
    + omA2 s D h bhU r0 d bs • (1 : Matrix S S ℝ)

namespace OmitHyp

variable (H : s.OmitHyp D U c r lm lp M3 Bbar Cy Θ bhU)
include H

section Slice

variable (hn : 0 < n) (hr : 0 < r) (h : S ⊆ U) {r0 : ℝ} (hr0 : 0 < r0) (hr08 : r0 ≤ r / 8)
  {d : Blk S U → ℝ} {bs : S → ℝ} (P : s.OmitPt D h bhU r0 d bs)
  (hlm : 0 < lm) (hlp : 0 < lp) (hM3 : 0 ≤ M3) (hr01 : r0 ≤ 1)
  (hS : 1 ≤ S.card) (hSn : S.card ≤ n) (hε : M3 * r0 ≤ lm / 3)
  (hχ : 16 * (S.card : ℝ) ≤ n * lp * r0 ^ 2)
  (hT : NestedHyp.Tbd n S.card (lm / 4) lp r0 ≤ 1)
  (hα : omC10 s r lm lp M3 Bbar Cy * S.card ≤ lm / (2 * omVr s r Bbar) * n)
include hn hr hr0 hr08 P hlm hlp hM3 hr01 hS hSn hε hχ hT hα

/-- The matrix of `appA:eq:mean-lin` is symmetric and at least `λ₋/(2v_r)` (the eigenvalue step
after `appA:eq:mean-lin` in the proof of `appA:thm:omit`). -/
lemma Me_facts :
    (omMe s D h bhU r0 d bs)ᵀ = omMe s D h bhU r0 d bs ∧
      ∀ z : S → ℝ, lm / (2 * omVr s r Bbar) * sqNorm z
        ≤ z ⬝ᵥ (omMe s D h bhU r0 d bs *ᵥ z) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hω := s.ω_pos
  have hB0 := H.omBr_nonneg hr
  have hVr0 : 0 < omVr s r Bbar := by unfold omVr; positivity
  obtain ⟨-, -, hsκ, hα1⟩ := H.slice_scalars hn hr h hr0 hr08 P hlm hlp hM3 hr01 hS hSn hε hχ hT
  have hsn := H.slice_near hr h hr0 hr08 P (bs_mem h hr0 P)
  have hHT : (subS h (s.hess D U (join bs d)))ᵀ = subS h (s.hess D U (join bs d)) :=
    subS_transpose h (s.hess_transpose D U _)
  constructor
  · unfold omMe
    rw [transpose_add, transpose_smul, transpose_smul, hHT, transpose_one]
  · intro z
    have hα2 : |omA2 s D h bhU r0 d bs| ≤ lm / (2 * omVr s r Bbar) := by
      have h1 : (n : ℝ) * |omA2 s D h bhU r0 d bs| ≤ lm / (2 * omVr s r Bbar) * n := by
        rw [abs_mul, abs_of_pos hn'] at hsκ
        exact hsκ.trans hα
      have h2 : (n : ℝ) * |omA2 s D h bhU r0 d bs| ≤ n * (lm / (2 * omVr s r Bbar)) := by
        linarith
      exact le_of_mul_le_mul_left h2 hn'
    have hlo := (H.hbb_bounds h hsn z).1
    have hq0 := sqNorm_nonneg z
    unfold omMe
    rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, ← sqNorm_eq_dot]
    have h3 : 1 / omVr s r Bbar * (lm * sqNorm z)
        ≤ omA1 s D h bhU r0 d bs * (z ⬝ᵥ (subS h (s.hess D U (join bs d)) *ᵥ z)) :=
      mul_le_mul hα1 hlo (by positivity) (le_trans (by positivity) hα1)
    have h4 : -(lm / (2 * omVr s r Bbar)) * sqNorm z ≤ omA2 s D h bhU r0 d bs * sqNorm z :=
      mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hα2).1]) hq0
    have e : lm / (2 * omVr s r Bbar) * sqNorm z
        = 1 / omVr s r Bbar * (lm * sqNorm z) + -(lm / (2 * omVr s r Bbar)) * sqNorm z := by
      field_simp; ring
    rw [e]
    linarith

/-- Display `appA:eq:om-meanfn` in the proof of `appA:thm:omit`, before the bound on `b⋆ᵀe`:
`|aᵀμ_t| ≤ C₁₄‖a‖/n + C₁₁(|S|/n)|b⋆ᵀe|`, `e = (E[v⋆/v_x]𝐇_bb + E[Υ]I)⁻¹a`. -/
lemma mean_fn (a : S → ℝ) :
    |a ⬝ᵥ (lcMeanVec (eball (rS h bhU) r0) (s.Vs D U d) - bs)|
      ≤ omC14 s r lm lp Bbar Cy * √(sqNorm a) / n
        + omC11 s r lm lp M3 Bbar Cy * ((S.card : ℝ) / n)
          * |bs ⬝ᵥ ((omMe s D h bhU r0 d bs)⁻¹ *ᵥ a)| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hω := s.ω_pos
  have hB0 := H.omBr_nonneg hr
  have hVr0 : 0 < omVr s r Bbar := by unfold omVr; positivity
  obtain ⟨hsθ, -, hsκ, hα1⟩ :=
    H.slice_scalars hn hr h hr0 hr08 P hlm hlp hM3 hr01 hS hSn hε hχ hT
  obtain ⟨hMeT, hMelo⟩ := H.Me_facts hn hr h hr0 hr08 P hlm hlp hM3 hr01 hS hSn hε hχ hT hα
  have hsn := H.slice_near hr h hr0 hr08 P (bs_mem h hr0 P)
  have hcA := fun y ↦ H.slice_cov_v hn hr h hr0 hr08 P hlm hlp y
  have hcC := fun y ↦ H.slice_cov_ups hn hr h hr0 hr08 P hlm hlp y
  have hbd := fun e ↦ H.slice_boundary hn hr h hr0 hr08 P hlm hlp hS hχ e
  obtain ⟨hι0, -, hvι⟩ := iota_bounds (s := s) hn (join bs d)
  set K := eball (rS h bhU) r0 with hKdef
  set V := s.Vs D U d with hVdef
  have hK : IsCompact K := isCompact_eball _ _
  have hK0 : 0 < volume K := volume_eball_pos _ hr0
  have hVc : Continuous V := s.continuous_Vs D hn d
  set μ := lcMeanVec K V - bs with hμ
  set Hbb := subS h (s.hess D U (join bs d)) with hHbb
  set Me := omMe s D h bhU r0 d bs with hMe
  have hMeEq : Me = omA1 s D h bhU r0 d bs • Hbb + omA2 s D h bhU r0 d bs • (1 : Matrix S S ℝ) :=
    rfl
  set α₁ := omA1 s D h bhU r0 d bs with hα₁
  set α₂ := omA2 s D h bhU r0 d bs with hα₂
  have hc0 : 0 < lm / (2 * omVr s r Bbar) := by positivity
  have hdet := isUnit_det_of_pd hMeT hc0 hMelo
  set e := Me⁻¹ *ᵥ a with he
  set ye := Hbb *ᵥ e with hye
  have hMee : Me *ᵥ e = a := mulVec_inv_mulVec hdet a
  have hae : a ⬝ᵥ μ = α₁ * (ye ⬝ᵥ μ) + α₂ * (e ⬝ᵥ μ) := by
    rw [← hMee, hMeEq, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, add_dotProduct,
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  -- continuity
  have hvc : Continuous fun b : S → ℝ ↦ s.v (join b d) :=
    (s.contDiff_v U).continuous.comp (continuous_join_left d)
  have hvne : ∀ b : S → ℝ, s.v (join b d) ≠ 0 := fun b ↦ (s.v_pos _).ne'
  have hFR : Continuous fun b : S → ℝ ↦ s.v (join bs d) / s.v (join b d) :=
    (contDiff_slice_v d bs).continuous
  have hFD : Continuous fun b : S → ℝ ↦
      (s.κ D U (join b d) - s.κ D U (join bs d)) / s.v (join b d) :=
    (contDiff_slice_ups d bs).continuous
  have hFB : Continuous fun b : S → ℝ ↦ bs ⬝ᵥ (b - bs) / s.v (join b d) :=
    (by fun_prop : Continuous fun b : S → ℝ ↦ bs ⬝ᵥ (b - bs)).div hvc hvne
  have hFA : Continuous fun b : S → ℝ ↦
      s.v (join bs d) / s.v (join b d) * (ye ⬝ᵥ (b - bs)) := hFR.mul (by fun_prop)
  have hFC : Continuous fun b : S → ℝ ↦
      (s.κ D U (join b d) - s.κ D U (join bs d)) / s.v (join b d) * (e ⬝ᵥ (b - bs)) :=
    hFD.mul (by fun_prop)
  -- the identity `appA:eq:mean-lin`
  set c1 := -(s.v (join bs d) * s.rankOneCoef n (join bs d) * (bs ⬝ᵥ e)) with hc1
  set FA : (S → ℝ) → ℝ := fun b ↦ s.v (join bs d) / s.v (join b d) * (ye ⬝ᵥ (b - bs))
    with hFAdef
  set FB : (S → ℝ) → ℝ := fun b ↦ bs ⬝ᵥ (b - bs) / s.v (join b d) with hFBdef
  set FC : (S → ℝ) → ℝ := fun b ↦
    (s.κ D U (join b d) - s.κ D U (join bs d)) / s.v (join b d) * (e ⬝ᵥ (b - bs)) with hFCdef
  set FD : (S → ℝ) → ℝ := fun b ↦
    (s.κ D U (join b d) - s.κ D U (join bs d)) / s.v (join b d) with hFDdef
  have hlinc : Continuous fun b : S → ℝ ↦ 0 + c1 * FB b + (bs ⬝ᵥ e) * FD b :=
    (continuous_const.add (continuous_const.mul hFB)).add (continuous_const.mul hFD)
  have hABc : Continuous fun b : S → ℝ ↦ FA b + (0 + c1 * FB b + (bs ⬝ᵥ e) * FD b) :=
    hFA.add hlinc
  have hpt : (fun b : S → ℝ ↦ s.grad D U (join b d) ⬝ᵥ pad U e)
      = fun b ↦ (FA b + (0 + c1 * FB b + (bs ⬝ᵥ e) * FD b)) + FC b := by
    funext b
    have e1 : pad U (b - bs) ⬝ᵥ (s.hess D U (join bs d) *ᵥ pad U e) = ye ⬝ᵥ (b - bs) :=
      (dot_subS h _ (b - bs) e).symm.trans (dotProduct_comm _ _)
    rw [s.mean_lin_pt hn h P.stat b e, e1, dotProduct_comm (b - bs) e]
    simp only [hFAdef, hFBdef, hFCdef, hFDdef, hc1]
    ring
  have hα₂eq : lcMean K V FD = α₂ := rfl
  have hmean : lcMean K V (fun b ↦ s.grad D U (join b d) ⬝ᵥ pad U e)
      = lcMean K V FA + (c1 * lcMean K V FB + (bs ⬝ᵥ e) * α₂) + lcMean K V FC := by
    rw [hpt, lcMean_add hK hK0 hVc hABc hFC, lcMean_add hK hK0 hVc hFA hlinc,
      lcMean_lin hK hK0 hVc hFB hFD, zero_add, hα₂eq]
  -- norms of `e` and `𝐇_bb e`
  have hen : √(sqNorm e) ≤ 2 * omVr s r Bbar / lm * √(sqNorm a) := by
    have := sqrt_sqNorm_inv_mulVec_le hMeT hc0 hMelo a
    refine this.trans (le_of_eq ?_)
    field_simp
  have hyen : √(sqNorm ye) ≤ lp * √(sqNorm e) := by
    refine sqrt_sqNorm_le_of_dot (by positivity) fun w ↦ ?_
    rw [dotProduct_comm, hye, hHbb, dot_subS]
    have := H.abs_hess_le hlm hlp hsn (pad U w) (pad U e)
    rw [sqNorm_pad h, sqNorm_pad h] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  -- the four terms
  have hT1 : |lcMean K V (fun b ↦ s.grad D U (join b d) ⬝ᵥ pad U e)| ≤ √(sqNorm e) / n := by
    refine (hbd e).trans ?_
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hn'.le
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hT
  have hT2 : |lcMean K V FA - α₁ * (ye ⬝ᵥ μ)|
      ≤ omC13 s r Bbar * √(sqNorm ye) / (n * lm) := hcA ye
  have hT3 : |lcMean K V FC - α₂ * (e ⬝ᵥ μ)|
      ≤ omC12 s r lp Bbar Cy * √(sqNorm e) / (n * lm) := hcC e
  have hsθ' : |(n : ℝ) * lcMean K V FB| ≤ omC8 s r lm M3 Bbar * S.card := hsθ
  have hsκ' : |(n : ℝ) * α₂| ≤ omC10 s r lm lp M3 Bbar Cy * S.card := hsκ
  have hFBb : |lcMean K V FB| ≤ omC8 s r lm M3 Bbar * ((S.card : ℝ) / n) := by
    rw [abs_mul, abs_of_pos hn'] at hsθ'
    rw [mul_div_assoc', le_div_iff₀ hn']
    linarith
  have hα2b : |α₂| ≤ omC10 s r lm lp M3 Bbar Cy * ((S.card : ℝ) / n) := by
    rw [abs_mul, abs_of_pos hn'] at hsκ'
    rw [mul_div_assoc', le_div_iff₀ hn']
    linarith
  have hT4 : |c1 * lcMean K V FB + (bs ⬝ᵥ e) * α₂|
      ≤ omC11 s r lm lp M3 Bbar Cy * ((S.card : ℝ) / n) * |bs ⬝ᵥ e| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, hc1, abs_neg, abs_mul,
      abs_of_nonneg (mul_nonneg (s.v_pos _).le hι0)]
    have h1 : s.v (join bs d) * s.rankOneCoef n (join bs d) * |bs ⬝ᵥ e| * |lcMean K V FB|
        ≤ omC7 s * |bs ⬝ᵥ e| * (omC8 s r lm M3 Bbar * ((S.card : ℝ) / n)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hvι (abs_nonneg _)) hFBb (abs_nonneg _)
        (mul_nonneg (omC7_nonneg s) (abs_nonneg _))
    have h2 : |bs ⬝ᵥ e| * |α₂|
        ≤ |bs ⬝ᵥ e| * (omC10 s r lm lp M3 Bbar Cy * ((S.card : ℝ) / n)) :=
      mul_le_mul_of_nonneg_left hα2b (abs_nonneg _)
    unfold omC11
    linarith
  -- assemble
  have hC130 : 0 ≤ omC13 s r Bbar := by unfold omC13; positivity
  have hC120 : 0 ≤ omC12 s r lp Bbar Cy := by
    have h16 : 0 ≤ omC16 s r lp Bbar Cy :=
      (abs_nonneg _).trans (H.ball_bounds hn hr hlp hsn).2.2.2.2
    have := omC7_nonneg s
    unfold omC12; positivity
  have hid : a ⬝ᵥ μ = lcMean K V (fun b ↦ s.grad D U (join b d) ⬝ᵥ pad U e)
      - (lcMean K V FA - α₁ * (ye ⬝ᵥ μ)) - (lcMean K V FC - α₂ * (e ⬝ᵥ μ))
      - (c1 * lcMean K V FB + (bs ⬝ᵥ e) * α₂) := by
    rw [hae, hmean]; ring
  rw [hid]
  have b1 := abs_le.mp hT1
  have b2 := abs_le.mp hT2
  have b3 := abs_le.mp hT3
  have b4 := abs_le.mp hT4
  have hse0 := Real.sqrt_nonneg (sqNorm e)
  have v2 : omC13 s r Bbar * √(sqNorm ye) / (n * lm)
      ≤ omC13 s r Bbar * (lp * √(sqNorm e)) / (n * lm) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hyen hC130) (by positivity)
  have hsum : √(sqNorm e) / n + omC13 s r Bbar * (lp * √(sqNorm e)) / (n * lm)
        + omC12 s r lp Bbar Cy * √(sqNorm e) / (n * lm)
      ≤ omC14 s r lm lp Bbar Cy * √(sqNorm a) / n := by
    have e1 : √(sqNorm e) / n + omC13 s r Bbar * (lp * √(sqNorm e)) / (n * lm)
          + omC12 s r lp Bbar Cy * √(sqNorm e) / (n * lm)
        = (1 + omC13 s r Bbar * lp / lm + omC12 s r lp Bbar Cy / lm) * √(sqNorm e) / n := by
      field_simp
    have e2 : omC14 s r lm lp Bbar Cy * √(sqNorm a) / n
        = (1 + omC13 s r Bbar * lp / lm + omC12 s r lp Bbar Cy / lm)
          * (2 * omVr s r Bbar / lm * √(sqNorm a)) / n := by
      unfold omC14; ring
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ hn'.le
    exact mul_le_mul_of_nonneg_left hen (by positivity)
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 1000000 in
-- the proof is one long chain of estimates and exceeds the default limit
/-- The bound on the mean score bias of the conditional measure, tested against `u` (the step
"Combining the pieces" in the proof of `appA:thm:omit`, through `appA:eq:exact`):
`|⟨𝐛_t, u⟩| ≤ {c₃|S|δ + c₄|S|‖L̃_O‖ + c₅(|S|²/n)‖H_{OS}‖_op + c₆}‖u‖`, where
`⟨𝐛_t, u⟩ = n{E_{ν_t}[uᵀ∇_d J_U(·, d_t)] - uᵀ∇_d J_U(x_t)}` and `δ` bounds `‖d_t‖`. -/
lemma score_bias {δ : ℝ} (hdδ : √(sqNorm d) ≤ δ)
    (hxδ : √(sqNorm (join bs d - bhU)) ≤ lp / lm * δ) {bS : S → ℝ}
    (hx1 : √(sqNorm (pad U bS - bhU)) ≤ r / 2)
    (hx1δ : √(sqNorm (pad U bS - bhU)) ≤ lp / lm * δ) (u : Blk S U → ℝ) :
    |n * (lcMean (eball (rS h bhU) r0) (s.Vs D U d)
          (fun b ↦ s.grad D U (join b d) ⬝ᵥ padD S u)
        - s.grad D U (join bs d) ⬝ᵥ padD S u)|
      ≤ (omitC3 s r lm lp M3 Bbar Cy * S.card * δ
          + omitC4 s r lm lp M3 Bbar Cy * S.card * √(sqNorm (s.Ltilde D S U bS))
          + omitC5 s r lm lp M3 Bbar Cy * ((S.card : ℝ) ^ 2 / n)
            * opNormRect (blkOS h (s.H D U))
          + omitC6 s r lm lp M3 Bbar Cy) * √(sqNorm u) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS
  have hkn : (S.card : ℝ) ≤ n := by exact_mod_cast hSn
  have hω := s.ω_pos
  have hB0 := H.omBr_nonneg hr
  have hVr0 : 0 < omVr s r Bbar := by unfold omVr; positivity
  have hδ0 : 0 ≤ δ := (Real.sqrt_nonneg _).trans hdδ
  obtain ⟨hsθ, hsT, hsκ, hα1⟩ :=
    H.slice_scalars hn hr h hr0 hr08 P hlm hlp hM3 hr01 hS hSn hε hχ hT
  obtain ⟨hMeT, hMelo⟩ := H.Me_facts hn hr h hr0 hr08 P hlm hlp hM3 hr01 hS hSn hε hχ hT hα
  have hsn := H.slice_near hr h hr0 hr08 P (bs_mem h hr0 P)
  obtain ⟨hxsB, -, -, -, hκs⟩ := H.ball_bounds hn hr hlp hsn
  obtain ⟨hι0, -, hvι⟩ := iota_bounds (s := s) hn (join bs d)
  set K := eball (rS h bhU) r0 with hKdef
  set V := s.Vs D U d with hVdef
  have hK : IsCompact K := isCompact_eball _ _
  have hK0 : 0 < volume K := volume_eball_pos _ hr0
  have hVc : Continuous V := s.continuous_Vs D hn d
  set μ := lcMeanVec K V - bs with hμ
  set Hbb := subS h (s.hess D U (join bs d)) with hHbb
  have hHT : Hbbᵀ = Hbb := subS_transpose h (s.hess_transpose D U _)
  have hlo := fun z ↦ (H.hbb_bounds h hsn z).1
  have hdetH := isUnit_det_of_pd hHT hlm hlo
  have hHiT : (Hbb⁻¹)ᵀ = Hbb⁻¹ := inv_transpose_of_symm hHT
  set cu := rS h (s.hess D U (join bs d) *ᵥ padD S u) with hcu
  set a := Hbb⁻¹ *ᵥ cu with ha
  set un := √(sqNorm u) with hun
  have hun0 : 0 ≤ un := Real.sqrt_nonneg _
  have haA : ∀ a' : S → ℝ, pad U a' ⬝ᵥ (s.hess D U (join bs d) *ᵥ pad U a)
      = pad U a' ⬝ᵥ (s.hess D U (join bs d) *ᵥ padD S u) := fun a' ↦ by
    calc pad U a' ⬝ᵥ (s.hess D U (join bs d) *ᵥ pad U a)
        = a' ⬝ᵥ (Hbb *ᵥ a) := (dot_subS h _ a' a).symm
      _ = a' ⬝ᵥ cu := by rw [ha, mulVec_inv_mulVec hdetH]
      _ = _ := (pad_dot' h a' _).symm
  have hcun : √(sqNorm cu) ≤ lp * un := by
    refine sqrt_sqNorm_le_of_dot (by positivity) fun w ↦ ?_
    rw [dotProduct_comm, hcu, ← pad_dot' h]
    have := H.abs_hess_le hlm hlp hsn (pad U w) (padD S u)
    rw [sqNorm_pad h, sqNorm_padD h] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have han : √(sqNorm a) ≤ lp / lm * un := by
    refine (sqrt_sqNorm_inv_mulVec_le hHT hlm hlo cu).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hcun hlm.le
  set g := s.grad D U (join bs d) ⬝ᵥ padD S u with hg
  have hgb : |g| ≤ lp * (lp / lm * δ) * un := by
    refine (H.abs_g_le hn hr h hr0 hr08 P hlm u).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxδ hun0) hlp.le
  set W := d ⬝ᵥ u - bs ⬝ᵥ a with hW
  have hWb := H.W_bound hn hr h hr0 hr08 P hlm hlp hM3 hdδ hxδ hx1 hx1δ u
  rw [← hHbb, ← hcu, ← ha, ← hW] at hWb
  -- continuity
  have hvc : Continuous fun b : S → ℝ ↦ s.v (join b d) :=
    (s.contDiff_v U).continuous.comp (continuous_join_left d)
  have hvne : ∀ b : S → ℝ, s.v (join b d) ≠ 0 := fun b ↦ (s.v_pos _).ne'
  have hFR : Continuous fun b : S → ℝ ↦ s.v (join bs d) / s.v (join b d) :=
    (contDiff_slice_v d bs).continuous
  have hFT : Continuous fun b : S → ℝ ↦ s.v (join bs d) / s.v (join b d) - 1 :=
    hFR.sub continuous_const
  have hFD : Continuous fun b : S → ℝ ↦
      (s.κ D U (join b d) - s.κ D U (join bs d)) / s.v (join b d) :=
    (contDiff_slice_ups d bs).continuous
  have hFB : Continuous fun b : S → ℝ ↦ bs ⬝ᵥ (b - bs) / s.v (join b d) :=
    (by fun_prop : Continuous fun b : S → ℝ ↦ bs ⬝ᵥ (b - bs)).div hvc hvne
  have hFE : Continuous fun b : S → ℝ ↦
      (s.κ D U (join b d) - s.κ D U (join bs d)) / s.v (join b d) * (a ⬝ᵥ (b - bs)) :=
    hFD.mul (by fun_prop)
  have hgc : ∀ w : U → ℝ, Continuous fun b : S → ℝ ↦ s.grad D U (join b d) ⬝ᵥ w := fun w ↦
    ((s.continuous_grad D U).comp (continuous_join_left d)).dotProduct continuous_const
  -- the identity `appA:eq:exact` in expectation
  set zu := 2 * s.ω * g - s.v (join bs d) * s.rankOneCoef n (join bs d) * W with hzu
  set F1 : (S → ℝ) → ℝ := fun b ↦ s.grad D U (join b d) ⬝ᵥ pad U a with hF1def
  set FB : (S → ℝ) → ℝ := fun b ↦ bs ⬝ᵥ (b - bs) / s.v (join b d) with hFBdef
  set FT : (S → ℝ) → ℝ := fun b ↦ s.v (join bs d) / s.v (join b d) - 1 with hFTdef
  set FD : (S → ℝ) → ℝ := fun b ↦
    (s.κ D U (join b d) - s.κ D U (join bs d)) / s.v (join b d) with hFDdef
  set FE : (S → ℝ) → ℝ := fun b ↦
    (s.κ D U (join b d) - s.κ D U (join bs d)) / s.v (join b d) * (a ⬝ᵥ (b - bs)) with hFEdef
  have hl1 : Continuous fun b : S → ℝ ↦ 0 + zu * FB b + g * FT b :=
    (continuous_const.add (continuous_const.mul hFB)).add (continuous_const.mul hFT)
  have hl2 : Continuous fun b : S → ℝ ↦ 0 + W * FD b + (-1) * FE b :=
    (continuous_const.add (continuous_const.mul hFD)).add (continuous_const.mul hFE)
  have hl3 : Continuous fun b : S → ℝ ↦ F1 b + (0 + zu * FB b + g * FT b) :=
    (hgc _).add hl1
  have hpt : (fun b : S → ℝ ↦ s.grad D U (join b d) ⬝ᵥ padD S u - g)
      = fun b ↦ (F1 b + (0 + zu * FB b + g * FT b)) + (0 + W * FD b + (-1) * FE b) := by
    funext b
    rw [s.exact_score hn h P.stat haA b]
    simp only [hF1def, hFBdef, hFTdef, hFDdef, hFEdef, hzu, hW, hg]
    ring
  set m1 := lcMean K V F1 with hm1
  set mB := lcMean K V FB with hmB
  set mT := lcMean K V FT with hmT
  set mD := lcMean K V FD with hmD
  set mE := lcMean K V FE with hmE
  have hmean : lcMean K V (fun b ↦ s.grad D U (join b d) ⬝ᵥ padD S u) - g
      = m1 + (zu * mB + g * mT) + (W * mD - mE) := by
    have e0 : lcMean K V (fun b ↦ s.grad D U (join b d) ⬝ᵥ padD S u - g)
        = lcMean K V (fun b ↦ s.grad D U (join b d) ⬝ᵥ padD S u) - g := by
      rw [lcMean_sub hK hK0 hVc (hgc _) continuous_const, lcMean_const hK hK0 hVc]
    rw [← e0, hpt, lcMean_add hK hK0 hVc hl3 hl2, lcMean_add hK hK0 hVc (hgc _) hl1,
      lcMean_lin hK hK0 hVc hFB hFT, lcMean_lin hK hK0 hVc hFD hFE]
    ring
  have hsθ' : |(n : ℝ) * mB| ≤ omC8 s r lm M3 Bbar * S.card := hsθ
  have hsT' : |(n : ℝ) * mT| ≤ omC9 s r lm M3 Bbar * S.card := hsT
  have hsκ' : |(n : ℝ) * mD| ≤ omC10 s r lm lp M3 Bbar Cy * S.card := hsκ
  -- the covariance term
  have hcov : |mE - mD * (a ⬝ᵥ μ)| ≤ omC12 s r lp Bbar Cy * √(sqNorm a) / (n * lm) :=
    H.slice_cov_ups hn hr h hr0 hr08 P hlm hlp a
  have hC120 : 0 ≤ omC12 s r lp Bbar Cy := by
    have h16 : 0 ≤ omC16 s r lp Bbar Cy := (abs_nonneg _).trans hκs
    have := omC7_nonneg s
    unfold omC12; positivity
  have hnE : |(n : ℝ) * (mE - mD * (a ⬝ᵥ μ))| ≤ omC12 s r lp Bbar Cy * √(sqNorm a) / lm := by
    rw [abs_mul, abs_of_pos hn']
    calc (n : ℝ) * |mE - mD * (a ⬝ᵥ μ)|
        ≤ n * (omC12 s r lp Bbar Cy * √(sqNorm a) / (n * lm)) :=
          mul_le_mul_of_nonneg_left hcov hn'.le
      _ = _ := by field_simp
  -- the flux term
  have hX1 : |(n : ℝ) * m1| ≤ √(sqNorm a) := by
    have : |m1| ≤ NestedHyp.Tbd n S.card (lm / 4) lp r0 / n * √(sqNorm a) :=
      H.slice_boundary hn hr h hr0 hr08 P hlm hlp hS hχ a
    rw [abs_mul, abs_of_pos hn']
    calc (n : ℝ) * |m1| ≤ n * (NestedHyp.Tbd n S.card (lm / 4) lp r0 / n * √(sqNorm a)) :=
          mul_le_mul_of_nonneg_left this hn'.le
      _ = NestedHyp.Tbd n S.card (lm / 4) lp r0 * √(sqNorm a) := by field_simp
      _ ≤ _ := mul_le_of_le_one_left (Real.sqrt_nonneg _) hT
  -- `z_u`
  have hzub : |zu| ≤ 2 * s.ω * |g| + omC7 s * |W| := by
    rw [hzu]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * s.ω)]
    · rw [abs_mul, abs_of_nonneg (mul_nonneg (s.v_pos _).le hι0)]
      exact mul_le_mul_of_nonneg_right hvι (abs_nonneg _)
  -- the mean functional
  set Me := omMe s D h bhU r0 d bs with hMe
  have hmf : |a ⬝ᵥ μ| ≤ omC14 s r lm lp Bbar Cy * √(sqNorm a) / n
      + omC11 s r lm lp M3 Bbar Cy * ((S.card : ℝ) / n) * |bs ⬝ᵥ (Me⁻¹ *ᵥ a)| :=
    H.mean_fn hn hr h hr0 hr08 P hlm hlp hM3 hr01 hS hSn hε hχ hT hα a
  have hc0 : 0 < lm / (2 * omVr s r Bbar) := by positivity
  have hMeiT : (Me⁻¹)ᵀ = Me⁻¹ := inv_transpose_of_symm hMeT
  set y := Hbb⁻¹ *ᵥ (Me⁻¹ *ᵥ bs) with hy
  have hbse : bs ⬝ᵥ (Me⁻¹ *ᵥ a)
      = pad U y ⬝ᵥ (s.hess D U (join bs d) *ᵥ padD S u) := by
    calc bs ⬝ᵥ (Me⁻¹ *ᵥ a) = a ⬝ᵥ (Me⁻¹ *ᵥ bs) := dot_mulVec_symm hMeiT bs a
      _ = (Me⁻¹ *ᵥ bs) ⬝ᵥ (Hbb⁻¹ *ᵥ cu) := dotProduct_comm _ _
      _ = cu ⬝ᵥ y := dot_mulVec_symm hHiT _ _
      _ = y ⬝ᵥ cu := dotProduct_comm _ _
      _ = _ := (pad_dot' h y _).symm
  have hbsB : √(sqNorm bs) ≤ omBr r Bbar := by
    refine (Real.sqrt_le_sqrt ?_).trans hxsB
    rw [sqNorm_join h]; linarith [sqNorm_nonneg d]
  have hyn : √(sqNorm y) ≤ omCyy s r lm Bbar := by
    have h1 := sqrt_sqNorm_inv_mulVec_le hHT hlm hlo (Me⁻¹ *ᵥ bs)
    have h2 := sqrt_sqNorm_inv_mulVec_le hMeT hc0 hMelo bs
    have h3 : √(sqNorm (Me⁻¹ *ᵥ bs)) ≤ omBr r Bbar / (lm / (2 * omVr s r Bbar)) :=
      h2.trans (div_le_div_of_nonneg_right hbsB hc0.le)
    refine h1.trans ((div_le_div_of_nonneg_right h3 hlm.le).trans (le_of_eq ?_))
    unfold omCyy; field_simp
  have hcross := H.cross_bound hn hr h hr0 hr08 P hlm hlp hdδ hxδ y u
  have hC150 : 0 ≤ omC15 s r lm lp Bbar := by
    have := omC7_nonneg s
    unfold omC15; positivity
  have hHn0 : 0 ≤ opNormRect (blkOS h (s.H D U)) := opNormRect_nonneg _
  have hbseb : |bs ⬝ᵥ (Me⁻¹ *ᵥ a)|
      ≤ omCyy s r lm Bbar * un
        * (opNormRect (blkOS h (s.H D U)) + omC15 s r lm lp Bbar * δ) := by
    rw [hbse]
    refine hcross.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hyn hun0) (by positivity)
  have hC110 : 0 ≤ omC11 s r lm lp M3 Bbar Cy := by
    have h8 : 0 ≤ omC8 s r lm M3 Bbar * (S.card : ℝ) := (abs_nonneg _).trans hsθ
    have h10 : 0 ≤ omC10 s r lm lp M3 Bbar Cy * (S.card : ℝ) := (abs_nonneg _).trans hsκ
    have h8' : 0 ≤ omC8 s r lm M3 Bbar := nonneg_of_mul_nonneg_left h8 (by linarith)
    have h10' : 0 ≤ omC10 s r lm lp M3 Bbar Cy := nonneg_of_mul_nonneg_left h10 (by linarith)
    have := omC7_nonneg s
    unfold omC11; positivity
  have hC80 : 0 ≤ omC8 s r lm M3 Bbar :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hsθ) (by linarith)
  have hC90 : 0 ≤ omC9 s r lm M3 Bbar :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hsT) (by linarith)
  have hC100 : 0 ≤ omC10 s r lm lp M3 Bbar Cy :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hsκ) (by linarith)
  have hC140 : 0 ≤ omC14 s r lm lp Bbar Cy := by
    have : 0 ≤ omC13 s r Bbar := by unfold omC13; positivity
    unfold omC14; positivity
  have hCyy0 : 0 ≤ omCyy s r lm Bbar := by unfold omCyy; positivity
  have hkaμ : (S.card : ℝ) * |a ⬝ᵥ μ|
      ≤ omC14 s r lm lp Bbar Cy * √(sqNorm a) * ((S.card : ℝ) / n)
        + omC11 s r lm lp M3 Bbar Cy * ((S.card : ℝ) ^ 2 / n)
          * (omCyy s r lm Bbar * un
            * (opNormRect (blkOS h (s.H D U)) + omC15 s r lm lp Bbar * δ)) := by
    have h1 := mul_le_mul_of_nonneg_left hmf (by positivity : (0 : ℝ) ≤ S.card)
    have h2 : omC11 s r lm lp M3 Bbar Cy * ((S.card : ℝ) / n) * |bs ⬝ᵥ (Me⁻¹ *ᵥ a)|
        ≤ omC11 s r lm lp M3 Bbar Cy * ((S.card : ℝ) / n)
          * (omCyy s r lm Bbar * un
            * (opNormRect (blkOS h (s.H D U)) + omC15 s r lm lp Bbar * δ)) :=
      mul_le_mul_of_nonneg_left hbseb (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ S.card)
    have e1 : (S.card : ℝ) * (omC14 s r lm lp Bbar Cy * √(sqNorm a) / n)
        = omC14 s r lm lp Bbar Cy * √(sqNorm a) * ((S.card : ℝ) / n) := by ring
    have e2 : (S.card : ℝ) * (omC11 s r lm lp M3 Bbar Cy * ((S.card : ℝ) / n)
          * (omCyy s r lm Bbar * un
            * (opNormRect (blkOS h (s.H D U)) + omC15 s r lm lp Bbar * δ)))
        = omC11 s r lm lp M3 Bbar Cy * ((S.card : ℝ) ^ 2 / n)
          * (omCyy s r lm Bbar * un
            * (opNormRect (blkOS h (s.H D U)) + omC15 s r lm lp Bbar * δ)) := by ring
    rw [mul_add, e1] at h1
    rw [e2] at h3
    linarith
  have hρk : (S.card : ℝ) / n ≤ 1 := by rw [div_le_one hn']; exact hkn
  have hκ2 : (S.card : ℝ) ^ 2 / n ≤ S.card := by
    rw [div_le_iff₀ hn']; nlinarith
  -- assemble
  have hfinal := om_arith (ω := s.ω) (lm := lm) (lp := lp) (C6 := omC6 s r lm lp M3 Bbar)
    (C7 := omC7 s) (C8 := omC8 s r lm M3 Bbar) (C9 := omC9 s r lm M3 Bbar)
    (C10 := omC10 s r lm lp M3 Bbar Cy) (C11 := omC11 s r lm lp M3 Bbar Cy)
    (C12 := omC12 s r lp Bbar Cy) (C14 := omC14 s r lm lp Bbar Cy)
    (C15 := omC15 s r lm lp Bbar) (Cyy := omCyy s r lm Bbar) (k := S.card)
    (ρk := (S.card : ℝ) / n) (κ2 := (S.card : ℝ) ^ 2 / n) (δ := δ)
    (L := √(sqNorm (s.Ltilde D S U bS))) (Hn := opNormRect (blkOS h (s.H D U))) (un := un)
    (an := √(sqNorm a)) (X1 := n * m1) (zu := zu) (sθ := n * mB) (sT := n * mT)
    (sκ := n * mD) (nE := n * (mE - mD * (a ⬝ᵥ μ))) (gg := g) (WW := W) (aμ := a ⬝ᵥ μ)
    hω.le hlm hlp.le (omC7_nonneg s) hC80 hC100 rfl hC120 hC140 hC150 hCyy0
    hρk hκ2 hδ0 hun0 (Real.sqrt_nonneg _) hX1 hzub hsθ' hsT' hsκ' hnE han hgb hWb hkaμ
  have eL : (n : ℝ) * (lcMean K V (fun b ↦ s.grad D U (join b d) ⬝ᵥ padD S u) - g)
      = n * m1 + zu * (n * mB) + g * (n * mT) + W * (n * mD)
        - (n * mD * (a ⬝ᵥ μ) + n * (mE - mD * (a ⬝ᵥ μ))) := by
    rw [hmean]; ring
  rw [eL]
  refine hfinal.trans (le_of_eq ?_)
  unfold omitC3 omitC4 omitC5 omitC6
  ring

end Slice

end OmitHyp

end Scales

end BayesEIVR
