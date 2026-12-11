import BayesEIVR.AppI.Design

/-!
# Appendix I: Curvature and variance ratios

Paper: Appendix I, Lemma `appI:lem:curv` (Curvature and variance ratios; `main.tex`, lines
6045--6083).

On the design event `designEvent s B G n`, the population Hessian `∇²E₀[J_{S₀}](β⋆)` and the
score covariance `Ψ⋆` are within `O({(|S₀| + log n) / n}^{1/2})` in operator norm of their
matched counterparts `matchedHess s β_{0,S₀}` and `matchedPsi s β_{0,S₀}`. Since
`matchedPsi s β ⪯ matchedHess s β` and `matchedHess s β_{0,S₀} ⪰ α τ_x² / v(β₀) I`, Weyl's
inequality gives the lower bound on `λ_min(∇²E₀[J_{S₀}](β⋆))` and the upper bound on `ν̄²`.

## Main results

* `matchedPsi`: the matched score-covariance matrix `Ψᵐ` (`main.tex`, line 6062).
* `matchedPsi_le_matchedHess`: Loewner comparison `Ψᵐ ⪯ Hᵐ` proved directly on quadratic forms.
* `psi_perturb_bound`: `‖Ψ⋆ - Ψᵐ‖_op ≤ psiPerturbC s B * (‖G_{S₀} - τ_x² I‖_op + ‖β⋆ - β_{0,S₀}‖
  + |q⋆ - (1 - α)² τ_x² ‖β₀‖²|)` with explicit `psiPerturbC s B` independent of `|S₀|`.
* `gaussian_curv`: Lemma `appI:lem:curv`, with explicit constant `curvC s B` depending only on
  `s` and `B`.

## Departures

* The standing assumptions `G.Setting` and `G.C1 B` of Subsection `appI:sec:setting` are explicit
  hypotheses.
* The lemma is purely deterministic on `designEvent s B G n` (via `design_det`), so it does not
  require `GordonBounds` or `G2`.
* `Ψᵐ ⪯ Hᵐ` is proved directly term-by-term on quadratic forms rather than via common
  eigenvectors.
* The constant `C = curvC s B` is an explicit closed-form function of `s` and `B` only.
-/

open Filter Topology Matrix

namespace BayesEIVR.AppI

/-! ### The matched matrix `Ψᵐ` and the comparison `Ψᵐ ⪯ Hᵐ` -/

section MatchedPsi

/-- The matched score-covariance matrix `Ψᵐ` (`main.tex`, line 6062):
`v(β)⁻² {(α² τ_x² (1 + α ω ‖β‖²) + α ω v(β)) I - (α² ω² v(β) / (1 + α ω ‖β‖²)) β βᵀ}`. -/
noncomputable def matchedPsi (s : Scales) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → ℝ) : Matrix ι ι ℝ :=
  (1 / s.v β ^ 2) •
    ((s.α ^ 2 * s.τx ^ 2 * (1 + s.α * s.ω * sqNorm β) + s.α * s.ω * s.v β) •
        (1 : Matrix ι ι ℝ) -
      (s.α ^ 2 * s.ω ^ 2 * s.v β / (1 + s.α * s.ω * sqNorm β)) • vecMulVec β β)

lemma matchedPsi_transpose (s : Scales) {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ι → ℝ) :
    (matchedPsi s β)ᵀ = matchedPsi s β := by
  rw [matchedPsi, transpose_smul, transpose_sub, transpose_smul, transpose_one, transpose_smul,
    transpose_vecMulVec]

/-- Loewner comparison `Ψᵐ ⪯ Hᵐ` on quadratic forms, without eigenvector decomposition. -/
lemma matchedPsi_le_matchedHess (s : Scales) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β y : ι → ℝ) :
    y ⬝ᵥ (matchedPsi s β *ᵥ y) ≤ y ⬝ᵥ (matchedHess s β *ᵥ y) := by
  have hα := s.α_pos
  have hα1 : s.α < 1 := s.α_lt_one
  have hω := s.ω_pos
  have hτ2 : 0 < s.τx ^ 2 := pow_pos s.τx_pos 2
  have hv := s.v_pos β
  have ha : 0 < 1 + s.α * s.ω * sqNorm β := by
    have := sqNorm_nonneg β; positivity
  have hsqy : 0 ≤ sqNorm y := sqNorm_nonneg y
  have hsqβ : 0 ≤ sqNorm β := sqNorm_nonneg β
  have hαω : s.α ^ 2 * s.τx ^ 2 + s.α * s.ω = s.α * s.τx ^ 2 := by
    linarith [s.identities.1, s.identities.2.1]
  have hωid : s.ω = (1 - s.α) * s.τx ^ 2 := s.identities.2.2
  -- Expand both quadratic forms
  have hL : y ⬝ᵥ (matchedPsi s β *ᵥ y) =
      (s.α ^ 2 * s.τx ^ 2 * (1 + s.α * s.ω * sqNorm β) + s.α * s.ω * s.v β) / s.v β ^ 2 *
        sqNorm y -
      (s.α ^ 2 * s.ω ^ 2 / (s.v β * (1 + s.α * s.ω * sqNorm β))) * (β ⬝ᵥ y) ^ 2 := by
    simp only [matchedPsi, smul_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec_eq,
      dotProduct_smul, dotProduct_sub, smul_eq_mul, ← sqNorm_eq_dot, dotProduct_comm y β]
    have hvne := hv.ne'
    have hane := ha.ne'
    field_simp
  have hR : y ⬝ᵥ (matchedHess s β *ᵥ y) =
      s.α * s.τx ^ 2 / s.v β * sqNorm y + 2 * s.ω ^ 2 / s.v β ^ 2 * (β ⬝ᵥ y) ^ 2 := by
    simp only [matchedHess, add_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec_eq,
      dotProduct_add, dotProduct_smul, smul_eq_mul, ← sqNorm_eq_dot, dotProduct_comm y β]
    ring
  have hcoeff :
      (s.α ^ 2 * s.τx ^ 2 * (1 + s.α * s.ω * sqNorm β) + s.α * s.ω * s.v β) / s.v β ^ 2 ≤
        s.α * s.τx ^ 2 / s.v β := by
    rw [div_le_div_iff₀ (pow_pos hv 2) hv]
    have hnum : s.α ^ 2 * s.τx ^ 2 * (1 + s.α * s.ω * sqNorm β) + s.α * s.ω * s.v β ≤
        s.α * s.τx ^ 2 * s.v β := by
      have hdiff : s.α * s.τx ^ 2 * s.v β -
          (s.α ^ 2 * s.τx ^ 2 * (1 + s.α * s.ω * sqNorm β) + s.α * s.ω * s.v β) =
          s.α ^ 2 * (1 - s.α) * s.τx ^ 2 * s.ω * sqNorm β := by
        unfold Scales.v
        linear_combination -(1 + s.ω * sqNorm β) * hαω
      have hpos : 0 ≤ s.α ^ 2 * (1 - s.α) * s.τx ^ 2 * s.ω * sqNorm β := by
        have : 0 ≤ 1 - s.α := by linarith
        positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_right hnum hv.le
    linarith [show s.α * s.τx ^ 2 * s.v β * s.v β = s.α * s.τx ^ 2 * s.v β ^ 2 by ring]
  have hdrop1 : 0 ≤ s.α ^ 2 * s.ω ^ 2 / (s.v β * (1 + s.α * s.ω * sqNorm β)) * (β ⬝ᵥ y) ^ 2 := by
    positivity
  have hdrop2 : 0 ≤ 2 * s.ω ^ 2 / s.v β ^ 2 * (β ⬝ᵥ y) ^ 2 := by positivity
  rw [hL, hR]
  have h1 := mul_le_mul_of_nonneg_right hcoeff hsqy
  linarith

end MatchedPsi

/-! ### Perturbation bound `‖Ψ⋆ - Ψᵐ‖_op` -/

section PsiPerturb

/-- Explicit constant for the perturbation bound `‖Ψ⋆ - Ψᵐ‖_op` in `psi_perturb_bound`,
depending only on `s` and `B`. -/
noncomputable def psiPerturbC (s : Scales) (B : ℝ) : ℝ :=
  s.α ^ 2 * (1 + s.α * s.ω * (B + 1) ^ 2) +
    (s.α ^ 2 * s.τx ^ 2 * (s.α * s.ω + 2 * s.ω * (1 + s.α * s.ω * B ^ 2)) +
      s.α * s.ω * (s.α * s.ω + 2 * s.ω * (1 + s.ω * B ^ 2)) +
      s.α ^ 2 * s.ω ^ 2 * (B + 1) ^ 2 *
        (s.α * s.ω + (1 + s.ω * B ^ 2) * (2 * s.ω + s.α * s.ω)) +
      s.α ^ 2 * s.ω ^ 2) * (2 * B + 1) +
    s.α * s.ω + s.α ^ 2 * s.ω ^ 2 * (B + 1) ^ 2

lemma psiPerturbC_nonneg (s : Scales) {B : ℝ} (hB0 : 0 ≤ B) : 0 ≤ psiPerturbC s B := by
  have := s.α_pos; have := s.ω_pos; have := s.τx_pos
  unfold psiPerturbC; positivity

/-- Perturbation bound on `Ψ⋆ - Ψᵐ` in operator norm, with constant `psiPerturbC s B`
independent of `|S₀|`. -/
lemma psi_perturb_bound (s : Scales) {n p : ℕ} (θ : Truth n p) {B : ℝ}
    (hB : √(sqNorm θ.β0) ≤ B)
    (hΔ1 : √(sqNorm (s.betaStar θ - restr θ.supp θ.β0)) ≤ 1) :
    let β0S := restr θ.supp θ.β0
    let βs := s.betaStar θ
    let EG := opNormSym (θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ))
    let Δ := √(sqNorm (βs - β0S))
    let Δq := |s.qStar θ - (1 - s.α) ^ 2 * s.τx ^ 2 * sqNorm θ.β0|
    opNormSym (s.PsiStar θ - matchedPsi s β0S) ≤ psiPerturbC s B * (EG + Δ + Δq) := by
  intro β0S βs EG Δ Δq
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  have hα := s.α_pos
  have hω := s.ω_pos
  have hτ2 : 0 < s.τx ^ 2 := pow_pos s.τx_pos 2
  have hEG0 : 0 ≤ EG := opNormSym_nonneg _
  have hΔ0 : 0 ≤ Δ := Real.sqrt_nonneg _
  have hΔq0 : 0 ≤ Δq := abs_nonneg _
  have hβ0_sq : sqNorm β0S = sqNorm θ.β0 := sqNorm_restr (θ.β0_zero_off (subset_refl _))
  have hβ0_norm : √(sqNorm β0S) ≤ B := by rwa [hβ0_sq]
  have hβ0_sq_le : sqNorm β0S ≤ B ^ 2 := Scales.sqNorm_le_of_sqrt_le' hβ0_norm
  have hβs_norm : √(sqNorm βs) ≤ B + 1 := by
    have h1 := sqrt_sqNorm_add_le (βs - β0S) β0S
    rw [sub_add_cancel] at h1
    linarith
  have hβs_sq_le : sqNorm βs ≤ (B + 1) ^ 2 := Scales.sqNorm_le_of_sqrt_le' hβs_norm
  -- Shortcuts for `a_s`, `a_0`, `v_s`, `v_0`
  set as := 1 + s.α * s.ω * sqNorm βs
  set a0 := 1 + s.α * s.ω * sqNorm β0S
  set vs := s.v βs
  set v0 := s.v β0S
  have hvs1 : 1 ≤ vs := s.one_le_v βs
  have hv01 : 1 ≤ v0 := s.one_le_v β0S
  have hvs_pos : 0 < vs := s.v_pos βs
  have hv0_pos : 0 < v0 := s.v_pos β0S
  have has1 : 1 ≤ as := by have := sqNorm_nonneg βs; simp only [as]; nlinarith [mul_pos hα hω]
  have ha01 : 1 ≤ a0 := by have := sqNorm_nonneg β0S; simp only [a0]; nlinarith [mul_pos hα hω]
  have has_pos : 0 < as := by linarith
  have ha0_pos : 0 < a0 := by linarith
  have has_le : as ≤ 1 + s.α * s.ω * (B + 1) ^ 2 := by
    simp only [as]; nlinarith [mul_pos hα hω]
  have ha0_le : a0 ≤ 1 + s.α * s.ω * B ^ 2 := by
    simp only [a0]; nlinarith [mul_pos hα hω]
  have hv0_le : v0 ≤ 1 + s.ω * B ^ 2 := by
    simp only [v0, Scales.v]; nlinarith
  -- Key identity: `a0 + (1 - α)² τ_x² ‖β₀‖² = v0`
  have ha0_v0 : a0 + (1 - s.α) ^ 2 * s.τx ^ 2 * sqNorm θ.β0 = v0 := by
    have hωid : s.ω = (1 - s.α) * s.τx ^ 2 := s.identities.2.2
    simp only [a0, v0, Scales.v, hβ0_sq]
    linear_combination -(1 - s.α) * sqNorm θ.β0 * hωid
  -- Basic differences
  have hsq_diff : |sqNorm βs - sqNorm β0S| ≤ (2 * B + 1) * Δ := by
    have heq : sqNorm βs - sqNorm β0S = (βs - β0S) ⬝ᵥ (βs + β0S) := by
      simp only [sqNorm_eq_dot, sub_dotProduct, dotProduct_add, dotProduct_comm β0S βs]; ring
    rw [heq]
    refine (abs_dot_le _ _).trans ?_
    have hadd : √(sqNorm (βs + β0S)) ≤ 2 * B + 1 := by linarith [sqrt_sqNorm_add_le βs β0S]
    calc Δ * √(sqNorm (βs + β0S)) ≤ Δ * (2 * B + 1) := mul_le_mul_of_nonneg_left hadd hΔ0
      _ = (2 * B + 1) * Δ := by ring
  have ha_diff : |as - a0| ≤ s.α * s.ω * (2 * B + 1) * Δ := by
    have heq : as - a0 = s.α * s.ω * (sqNorm βs - sqNorm β0S) := by simp only [as, a0]; ring
    rw [heq, abs_mul, abs_of_pos (mul_pos hα hω)]
    calc s.α * s.ω * |sqNorm βs - sqNorm β0S|
        ≤ s.α * s.ω * ((2 * B + 1) * Δ) := mul_le_mul_of_nonneg_left hsq_diff (by positivity)
      _ = s.α * s.ω * (2 * B + 1) * Δ := by ring
  have hv_diff : |vs - v0| ≤ s.ω * (2 * B + 1) * Δ := by
    have heq : vs - v0 = s.ω * (sqNorm βs - sqNorm β0S) := by simp only [vs, v0, Scales.v]; ring
    rw [heq, abs_mul, abs_of_pos hω]
    calc s.ω * |sqNorm βs - sqNorm β0S|
        ≤ s.ω * ((2 * B + 1) * Δ) := mul_le_mul_of_nonneg_left hsq_diff hω.le
      _ = s.ω * (2 * B + 1) * Δ := by ring
  have hinv_v2 : |1 / vs ^ 2 - 1 / v0 ^ 2| ≤ 2 * s.ω * (2 * B + 1) * Δ := by
    have heq : 1 / vs ^ 2 - 1 / v0 ^ 2 =
        -(vs - v0) * (1 / vs + 1 / v0) / (vs * v0) := by field_simp; ring
    rw [heq, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / vs + 1 / v0),
      abs_of_pos (mul_pos hvs_pos hv0_pos)]
    have hprod1 : 1 ≤ vs * v0 := one_le_mul_of_one_le_of_one_le hvs1 hv01
    have hinv2 : 1 / vs + 1 / v0 ≤ 2 := by
      have h1 : 1 / vs ≤ 1 := div_le_one_of_le₀ hvs1 hvs_pos.le
      have h2 : 1 / v0 ≤ 1 := div_le_one_of_le₀ hv01 hv0_pos.le
      linarith
    refine (div_le_self (by positivity) hprod1).trans ?_
    calc |vs - v0| * (1 / vs + 1 / v0)
        ≤ (s.ω * (2 * B + 1) * Δ) * 2 := mul_le_mul hv_diff hinv2 (by positivity) (by positivity)
      _ = 2 * s.ω * (2 * B + 1) * Δ := by ring
  have hinv_a : |1 / as - 1 / a0| ≤ s.α * s.ω * (2 * B + 1) * Δ := by
    have heq : 1 / as - 1 / a0 = -(as - a0) / (as * a0) := by field_simp; ring
    rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos has_pos ha0_pos)]
    exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le has1 ha01)).trans ha_diff
  have haq_diff : |(as + s.qStar θ) - v0| ≤ s.α * s.ω * (2 * B + 1) * Δ + Δq := by
    have heq : (as + s.qStar θ) - v0 =
        (as - a0) + (s.qStar θ - (1 - s.α) ^ 2 * s.τx ^ 2 * sqNorm θ.β0) := by
      linarith [ha0_v0]
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add ha_diff le_rfl)
  -- Decompose `PsiStar - matchedPsi` into 5 elementary matrices
  let P1 : Matrix θ.supp θ.supp ℝ :=
    (s.α ^ 2 * as / vs ^ 2) • (θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ))
  let P2 : Matrix θ.supp θ.supp ℝ :=
    (s.α ^ 2 * s.τx ^ 2 * (as / vs ^ 2 - a0 / v0 ^ 2)) • (1 : Matrix θ.supp θ.supp ℝ)
  let P3 : Matrix θ.supp θ.supp ℝ :=
    (s.α * s.ω * ((as + s.qStar θ) / vs ^ 2 - v0 / v0 ^ 2)) • (1 : Matrix θ.supp θ.supp ℝ)
  let P4 : Matrix θ.supp θ.supp ℝ :=
    (-(s.α ^ 2 * s.ω ^ 2 * ((as + s.qStar θ) / (vs ^ 2 * as) - v0 / (v0 ^ 2 * a0)))) •
      vecMulVec βs βs
  let P5 : Matrix θ.supp θ.supp ℝ :=
    (-(s.α ^ 2 * s.ω ^ 2 * v0 / (v0 ^ 2 * a0))) • (vecMulVec βs βs - vecMulVec β0S β0S)
  have hdecomp : s.PsiStar θ - matchedPsi s β0S = P1 + P2 + P3 + P4 + P5 := by
    unfold Scales.PsiStar matchedPsi
    ext i j
    simp only [P1, P2, P3, P4, P5, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    have h1 : vs ≠ 0 := hvs_pos.ne'
    have h2 : v0 ≠ 0 := hv0_pos.ne'
    have h3 : as ≠ 0 := has_pos.ne'
    have h4 : a0 ≠ 0 := ha0_pos.ne'
    change (1 / vs ^ 2) * (s.α ^ 2 * as * θ.Gblk s θ.supp θ.supp i j +
        s.α * s.ω * (as + s.qStar θ) *
          ((1 : Matrix θ.supp θ.supp ℝ) i j - s.α * s.ω / as * vecMulVec βs βs i j)) -
      (1 / v0 ^ 2) * ((s.α ^ 2 * s.τx ^ 2 * a0 + s.α * s.ω * v0) *
          (1 : Matrix θ.supp θ.supp ℝ) i j -
        s.α ^ 2 * s.ω ^ 2 * v0 / a0 * vecMulVec β0S β0S i j) = _
    field_simp
    ring
  -- Bound each of the 5 pieces
  have hP1 : opNormSym P1 ≤ s.α ^ 2 * (1 + s.α * s.ω * (B + 1) ^ 2) * EG := by
    rw [opNormSym_smul, abs_of_pos (by positivity)]
    have hc : s.α ^ 2 * as / vs ^ 2 ≤ s.α ^ 2 * (1 + s.α * s.ω * (B + 1) ^ 2) :=
      (div_le_self (by positivity) (one_le_pow₀ hvs1)).trans
        (mul_le_mul_of_nonneg_left has_le (sq_nonneg _))
    exact mul_le_mul_of_nonneg_right hc hEG0
  have hP2 : opNormSym P2 ≤
      s.α ^ 2 * s.τx ^ 2 * (s.α * s.ω + 2 * s.ω * (1 + s.α * s.ω * B ^ 2)) * (2 * B + 1) * Δ := by
    rw [opNormSym_smul]
    refine (mul_le_of_le_one_right (abs_nonneg _) opNormSym_one_le).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < s.α ^ 2 * s.τx ^ 2)]
    have hsplit : as / vs ^ 2 - a0 / v0 ^ 2 =
        (as - a0) / vs ^ 2 + a0 * (1 / vs ^ 2 - 1 / v0 ^ 2) := by ring
    have hdiff : |as / vs ^ 2 - a0 / v0 ^ 2| ≤
        (s.α * s.ω + 2 * s.ω * (1 + s.α * s.ω * B ^ 2)) * (2 * B + 1) * Δ := by
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      have h1 : |(as - a0) / vs ^ 2| ≤ s.α * s.ω * (2 * B + 1) * Δ := by
        rw [abs_div, abs_of_pos (pow_pos hvs_pos 2)]
        exact (div_le_self (abs_nonneg _) (one_le_pow₀ hvs1)).trans ha_diff
      have h2 : |a0 * (1 / vs ^ 2 - 1 / v0 ^ 2)| ≤
          (1 + s.α * s.ω * B ^ 2) * (2 * s.ω * (2 * B + 1) * Δ) := by
        rw [abs_mul, abs_of_pos ha0_pos]
        exact mul_le_mul ha0_le hinv_v2 (abs_nonneg _) (by positivity)
      linarith only [h1, h2]
    calc s.α ^ 2 * s.τx ^ 2 * |as / vs ^ 2 - a0 / v0 ^ 2|
        ≤ s.α ^ 2 * s.τx ^ 2 *
            ((s.α * s.ω + 2 * s.ω * (1 + s.α * s.ω * B ^ 2)) * (2 * B + 1) * Δ) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = _ := by ring
  have hP3 : opNormSym P3 ≤
      s.α * s.ω * (s.α * s.ω + 2 * s.ω * (1 + s.ω * B ^ 2)) * (2 * B + 1) * Δ +
      s.α * s.ω * Δq := by
    rw [opNormSym_smul]
    refine (mul_le_of_le_one_right (abs_nonneg _) opNormSym_one_le).trans ?_
    rw [abs_mul, abs_of_pos (mul_pos hα hω)]
    have hsplit : (as + s.qStar θ) / vs ^ 2 - v0 / v0 ^ 2 =
        ((as + s.qStar θ) - v0) / vs ^ 2 + v0 * (1 / vs ^ 2 - 1 / v0 ^ 2) := by ring
    have hdiff : |(as + s.qStar θ) / vs ^ 2 - v0 / v0 ^ 2| ≤
        (s.α * s.ω + 2 * s.ω * (1 + s.ω * B ^ 2)) * (2 * B + 1) * Δ + Δq := by
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      have h1 : |((as + s.qStar θ) - v0) / vs ^ 2| ≤ s.α * s.ω * (2 * B + 1) * Δ + Δq := by
        rw [abs_div, abs_of_pos (pow_pos hvs_pos 2)]
        exact (div_le_self (abs_nonneg _) (one_le_pow₀ hvs1)).trans haq_diff
      have h2 : |v0 * (1 / vs ^ 2 - 1 / v0 ^ 2)| ≤
          (1 + s.ω * B ^ 2) * (2 * s.ω * (2 * B + 1) * Δ) := by
        rw [abs_mul, abs_of_pos hv0_pos]
        exact mul_le_mul hv0_le hinv_v2 (abs_nonneg _) (by positivity)
      linarith only [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left hdiff (mul_pos hα hω).le
    linarith only [hmul]
  have hP4 : opNormSym P4 ≤
      s.α ^ 2 * s.ω ^ 2 * (B + 1) ^ 2 *
        (s.α * s.ω + (1 + s.ω * B ^ 2) * (2 * s.ω + s.α * s.ω)) * (2 * B + 1) * Δ +
      s.α ^ 2 * s.ω ^ 2 * (B + 1) ^ 2 * Δq := by
    rw [opNormSym_smul, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < s.α ^ 2 * s.ω ^ 2)]
    have hinv_va : |1 / (vs ^ 2 * as) - 1 / (v0 ^ 2 * a0)| ≤
        (2 * s.ω + s.α * s.ω) * (2 * B + 1) * Δ := by
      have hsplit : 1 / (vs ^ 2 * as) - 1 / (v0 ^ 2 * a0) =
          (1 / vs ^ 2 - 1 / v0 ^ 2) / as + (1 / v0 ^ 2) * (1 / as - 1 / a0) := by
        have := hvs_pos.ne'; have := hv0_pos.ne'; have := has_pos.ne'; have := ha0_pos.ne'
        field_simp; ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      have h1 : |(1 / vs ^ 2 - 1 / v0 ^ 2) / as| ≤ 2 * s.ω * (2 * B + 1) * Δ := by
        rw [abs_div, abs_of_pos has_pos]
        exact (div_le_self (abs_nonneg _) has1).trans hinv_v2
      have h2 : |(1 / v0 ^ 2) * (1 / as - 1 / a0)| ≤ s.α * s.ω * (2 * B + 1) * Δ := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / v0 ^ 2)]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (div_le_one_of_le₀ (one_le_pow₀ hv01) (by positivity))).trans hinv_a
      linarith only [h1, h2]
    have hdiff : |(as + s.qStar θ) / (vs ^ 2 * as) - v0 / (v0 ^ 2 * a0)| ≤
        (s.α * s.ω + (1 + s.ω * B ^ 2) * (2 * s.ω + s.α * s.ω)) * (2 * B + 1) * Δ + Δq := by
      have hsplit : (as + s.qStar θ) / (vs ^ 2 * as) - v0 / (v0 ^ 2 * a0) =
          ((as + s.qStar θ) - v0) / (vs ^ 2 * as) +
            v0 * (1 / (vs ^ 2 * as) - 1 / (v0 ^ 2 * a0)) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      have h1 : |((as + s.qStar θ) - v0) / (vs ^ 2 * as)| ≤
          s.α * s.ω * (2 * B + 1) * Δ + Δq := by
        rw [abs_div, abs_of_pos (mul_pos (pow_pos hvs_pos 2) has_pos)]
        exact (div_le_self (abs_nonneg _)
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hvs1) has1)).trans haq_diff
      have h2 : |v0 * (1 / (vs ^ 2 * as) - 1 / (v0 ^ 2 * a0))| ≤
          (1 + s.ω * B ^ 2) * ((2 * s.ω + s.α * s.ω) * (2 * B + 1) * Δ) := by
        rw [abs_mul, abs_of_pos hv0_pos]
        exact mul_le_mul hv0_le hinv_va (abs_nonneg _) (by positivity)
      linarith only [h1, h2]
    have hmul1 : s.α ^ 2 * s.ω ^ 2 * |(as + s.qStar θ) / (vs ^ 2 * as) - v0 / (v0 ^ 2 * a0)| *
        opNormSym (vecMulVec βs βs) ≤
        s.α ^ 2 * s.ω ^ 2 *
          ((s.α * s.ω + (1 + s.ω * B ^ 2) * (2 * s.ω + s.α * s.ω)) * (2 * B + 1) * Δ + Δq) *
          (B + 1) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdiff (by positivity))
        ((opNormSym_vecMulVec_le βs).trans hβs_sq_le) (opNormSym_nonneg _) (by positivity)
    linarith only [hmul1]
  have hP5 : opNormSym P5 ≤ s.α ^ 2 * s.ω ^ 2 * (2 * B + 1) * Δ := by
    rw [opNormSym_smul, abs_neg, abs_of_pos (by positivity)]
    have hc : s.α ^ 2 * s.ω ^ 2 * v0 / (v0 ^ 2 * a0) ≤ s.α ^ 2 * s.ω ^ 2 := by
      have heq : s.α ^ 2 * s.ω ^ 2 * v0 / (v0 ^ 2 * a0) = s.α ^ 2 * s.ω ^ 2 / (v0 * a0) := by
        field_simp
      rw [heq]
      exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hv01 ha01)
    have hvm : opNormSym (vecMulVec βs βs - vecMulVec β0S β0S) ≤ (2 * B + 1) * Δ := by
      calc opNormSym (vecMulVec βs βs - vecMulVec β0S β0S)
          ≤ Δ * (√(sqNorm βs) + √(sqNorm β0S)) := opNormSym_vecMulVec_sub_le βs β0S
        _ ≤ Δ * (2 * B + 1) := mul_le_mul_of_nonneg_left (by linarith) hΔ0
        _ = (2 * B + 1) * Δ := by ring
    calc s.α ^ 2 * s.ω ^ 2 * v0 / (v0 ^ 2 * a0) *
          opNormSym (vecMulVec βs βs - vecMulVec β0S β0S)
        ≤ s.α ^ 2 * s.ω ^ 2 * ((2 * B + 1) * Δ) :=
          mul_le_mul hc hvm (opNormSym_nonneg _) (by positivity)
      _ = s.α ^ 2 * s.ω ^ 2 * (2 * B + 1) * Δ := by ring
  have htot : opNormSym (s.PsiStar θ - matchedPsi s β0S) ≤
      opNormSym P1 + opNormSym P2 + opNormSym P3 + opNormSym P4 + opNormSym P5 := by
    rw [hdecomp]
    exact (opNormSym_add_le _ _).trans (add_le_add
      ((opNormSym_add_le _ _).trans (add_le_add
        ((opNormSym_add_le _ _).trans (add_le_add (opNormSym_add_le _ _) le_rfl))
        le_rfl))
      le_rfl)
  -- Collect coefficients of `EG`, `Δ`, `Δq`
  set K1 := s.α ^ 2 * (1 + s.α * s.ω * (B + 1) ^ 2)
  set K2 := (s.α ^ 2 * s.τx ^ 2 * (s.α * s.ω + 2 * s.ω * (1 + s.α * s.ω * B ^ 2)) +
      s.α * s.ω * (s.α * s.ω + 2 * s.ω * (1 + s.ω * B ^ 2)) +
      s.α ^ 2 * s.ω ^ 2 * (B + 1) ^ 2 *
        (s.α * s.ω + (1 + s.ω * B ^ 2) * (2 * s.ω + s.α * s.ω)) +
      s.α ^ 2 * s.ω ^ 2) * (2 * B + 1)
  set K3 := s.α * s.ω + s.α ^ 2 * s.ω ^ 2 * (B + 1) ^ 2
  have hKeq : psiPerturbC s B = K1 + K2 + K3 := by unfold psiPerturbC; simp only [K1, K2, K3]; ring
  have hK10 : 0 ≤ K1 := by positivity
  have hK20 : 0 ≤ K2 := by positivity
  have hK30 : 0 ≤ K3 := by positivity
  have hsum : opNormSym (s.PsiStar θ - matchedPsi s β0S) ≤ K1 * EG + K2 * Δ + K3 * Δq := by
    have hK2_exp :
        s.α ^ 2 * s.τx ^ 2 * (s.α * s.ω + 2 * s.ω * (1 + s.α * s.ω * B ^ 2)) * (2 * B + 1) * Δ +
        s.α * s.ω * (s.α * s.ω + 2 * s.ω * (1 + s.ω * B ^ 2)) * (2 * B + 1) * Δ +
        s.α ^ 2 * s.ω ^ 2 * (B + 1) ^ 2 *
          (s.α * s.ω + (1 + s.ω * B ^ 2) * (2 * s.ω + s.α * s.ω)) * (2 * B + 1) * Δ +
        s.α ^ 2 * s.ω ^ 2 * (2 * B + 1) * Δ = K2 * Δ := by
      simp only [K2]; ring
    have hK3_exp : s.α * s.ω * Δq + s.α ^ 2 * s.ω ^ 2 * (B + 1) ^ 2 * Δq = K3 * Δq := by
      simp only [K3]; ring
    linarith only [htot, hP1, hP2, hP3, hP4, hP5, hK2_exp, hK3_exp]
  rw [hKeq]
  have h1 : K1 ≤ K1 + K2 + K3 := by linarith only [hK20, hK30]
  have h2 : K2 ≤ K1 + K2 + K3 := by linarith only [hK10, hK30]
  have h3 : K3 ≤ K1 + K2 + K3 := by linarith only [hK10, hK20]
  calc opNormSym (s.PsiStar θ - matchedPsi s β0S)
      ≤ K1 * EG + K2 * Δ + K3 * Δq := hsum
    _ ≤ (K1 + K2 + K3) * EG + (K1 + K2 + K3) * Δ + (K1 + K2 + K3) * Δq :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 hEG0)
          (mul_le_mul_of_nonneg_right h2 hΔ0)) (mul_le_mul_of_nonneg_right h3 hΔq0)
    _ = (K1 + K2 + K3) * (EG + Δ + Δq) := by ring

end PsiPerturb

/-! ### Lemma `appI:lem:curv` -/

section CurvMain

/-- Explicit constant `C` for Lemma `appI:lem:curv`, depending only on `s` and `B`. -/
noncomputable def curvC (s : Scales) (B : ℝ) : ℝ :=
  let K := max (designC s B) (psiPerturbC s B * (14 * s.τx ^ 2 + 2 * designC s B))
  let C1 := s.α * s.τx ^ 2 / (1 + s.ω * B ^ 2)
  max (designC s B) (4 * K / C1)

/-- Purely linear-algebraic core of Lemma `appI:lem:curv`: given operator-norm perturbation bounds
on `∇²E₀[J_{S₀}](β⋆) - Hᵐ` and `Ψ⋆ - Ψᵐ`, deduce the lower bound on `λ_min` and the upper bound on
`ν̄²`. -/
private lemma curv_fixed (s : Scales) {n p : ℕ} (θ : Truth n p) {B C1 eH eK : ℝ}
    (hs0 : 1 ≤ θ.supp.card) (hB : √(sqNorm θ.β0) ≤ B)
    (hC1 : C1 = s.α * s.τx ^ 2 / (1 + s.ω * B ^ 2))
    (heK0 : 0 ≤ eK) (hη_half : eK / C1 ≤ 1 / 2)
    (hH_err : opNormSym (s.popHess θ θ.supp (s.betaStar θ) -
      matchedHess s (restr θ.supp θ.β0)) ≤ eH)
    (hH_errK : opNormSym (s.popHess θ θ.supp (s.betaStar θ) -
      matchedHess s (restr θ.supp θ.β0)) ≤ eK)
    (hΨ_err : opNormSym (s.PsiStar θ - matchedPsi s (restr θ.supp θ.β0)) ≤ eK) :
    s.α * s.τx ^ 2 / (1 + s.ω * sqNorm θ.β0) - eH ≤
      lamMin (s.popHess θ θ.supp (s.betaStar θ)) ∧
    s.nuBarSq θ ≤ 1 + 4 * (eK / C1) := by
  have hα := s.α_pos
  have hω := s.ω_pos
  have hτ2 : 0 < s.τx ^ 2 := pow_pos s.τx_pos 2
  have hC1_pos : 0 < C1 := by
    rw [hC1]; have : 0 < 1 + s.ω * B ^ 2 := by positivity
    positivity
  set β0S := restr θ.supp θ.β0
  have hβ0_sq : sqNorm β0S = sqNorm θ.β0 := sqNorm_restr (θ.β0_zero_off (subset_refl _))
  have hv0_eq : s.v β0S = 1 + s.ω * sqNorm θ.β0 := by simp only [Scales.v, hβ0_sq]
  have hHm_quad : ∀ y : θ.supp → ℝ,
      s.α * s.τx ^ 2 / (1 + s.ω * sqNorm θ.β0) * sqNorm y ≤ y ⬝ᵥ (matchedHess s β0S *ᵥ y) := by
    intro y
    rw [matchedHess, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec_eq,
      dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← sqNorm_eq_dot, hv0_eq, dotProduct_comm y β0S]
    have hnonneg :
        0 ≤ 2 * s.ω ^ 2 / (1 + s.ω * sqNorm θ.β0) ^ 2 * ((β0S ⬝ᵥ y) * (β0S ⬝ᵥ y)) := by
      have : 0 ≤ (β0S ⬝ᵥ y) * (β0S ⬝ᵥ y) := mul_self_nonneg _
      have : 0 ≤ 1 + s.ω * sqNorm θ.β0 := by have := sqNorm_nonneg θ.β0; positivity
      positivity
    linarith
  have hHm_C1 : ∀ y : θ.supp → ℝ, C1 * sqNorm y ≤ y ⬝ᵥ (matchedHess s β0S *ᵥ y) := by
    intro y
    have hsq_le : sqNorm θ.β0 ≤ B ^ 2 := Scales.sqNorm_le_of_sqrt_le' hB
    have hle : C1 ≤ s.α * s.τx ^ 2 / (1 + s.ω * sqNorm θ.β0) := by
      rw [hC1]
      exact div_le_div_of_nonneg_left (by positivity)
        (by have := sqNorm_nonneg θ.β0; positivity) (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hle (sqNorm_nonneg y)).trans (hHm_quad y)
  have hsymmH : (s.popHess θ θ.supp (s.betaStar θ) - matchedHess s β0S)ᵀ =
      s.popHess θ θ.supp (s.betaStar θ) - matchedHess s β0S := by
    rw [transpose_sub, s.popHess_transpose, matchedHess_transpose]
  have hsymmΨ : (s.PsiStar θ - matchedPsi s β0S)ᵀ = s.PsiStar θ - matchedPsi s β0S := by
    have hΨT : (s.PsiStar θ)ᵀ = s.PsiStar θ := by
      unfold Scales.PsiStar
      rw [transpose_smul, transpose_add, transpose_smul, transpose_smul, transpose_sub,
        transpose_one, transpose_smul, transpose_vecMulVec, Truth.Gblk, transpose_submatrix,
        θ.G_transpose s]
    rw [transpose_sub, hΨT, matchedPsi_transpose]
  constructor
  · have hne : Nonempty θ.supp := (Finset.card_pos.mp hs0).to_subtype
    refine le_lamMin fun y ↦ ?_
    have hb := abs_bilin_le_opNormSym hsymmH y y
    rw [mul_assoc, Real.mul_self_sqrt (sqNorm_nonneg y), sub_mulVec, dotProduct_sub] at hb
    have hlow := (abs_le.mp (hb.trans (mul_le_mul_of_nonneg_right hH_err (sqNorm_nonneg y)))).1
    have h1 := hHm_quad y
    linarith only [hlow, h1]
  · set η := eK / C1
    have hη0 : 0 ≤ η := by positivity
    have heK_eq : eK = η * C1 := by simp only [η]; rw [div_mul_cancel₀ _ hC1_pos.ne']
    refine Real.iSup_le (fun y ↦ ?_) (by positivity)
    have hHm_pos : 0 < y.1 ⬝ᵥ (matchedHess s β0S *ᵥ y.1) :=
      lt_of_lt_of_le (mul_pos hC1_pos (sqNorm_pos y.2)) (hHm_C1 y.1)
    have heK_le : eK * sqNorm y.1 ≤ η * (y.1 ⬝ᵥ (matchedHess s β0S *ᵥ y.1)) := by
      rw [heK_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hHm_C1 y.1) hη0
    have hΨ_up : y.1 ⬝ᵥ (s.PsiStar θ *ᵥ y.1) ≤ (1 + η) * (y.1 ⬝ᵥ (matchedHess s β0S *ᵥ y.1)) := by
      have hb := abs_bilin_le_opNormSym hsymmΨ y.1 y.1
      rw [mul_assoc, Real.mul_self_sqrt (sqNorm_nonneg y.1), sub_mulVec, dotProduct_sub] at hb
      have h1 := (abs_le.mp (hb.trans (mul_le_mul_of_nonneg_right hΨ_err (sqNorm_nonneg y.1)))).2
      have h2 := matchedPsi_le_matchedHess s β0S y.1
      linarith only [h1, h2, heK_le]
    have hH_lo : (1 - η) * (y.1 ⬝ᵥ (matchedHess s β0S *ᵥ y.1)) ≤
        y.1 ⬝ᵥ (s.popHess θ θ.supp (s.betaStar θ) *ᵥ y.1) := by
      have hb := abs_bilin_le_opNormSym hsymmH y.1 y.1
      rw [mul_assoc, Real.mul_self_sqrt (sqNorm_nonneg y.1), sub_mulVec, dotProduct_sub] at hb
      have h1 := (abs_le.mp (hb.trans (mul_le_mul_of_nonneg_right hH_errK (sqNorm_nonneg y.1)))).1
      linarith only [h1, heK_le]
    have hH_pos : 0 < y.1 ⬝ᵥ (s.popHess θ θ.supp (s.betaStar θ) *ᵥ y.1) := by
      have h1 : 0 < (1 - η) * (y.1 ⬝ᵥ (matchedHess s β0S *ᵥ y.1)) :=
        mul_pos (by linarith only [hη_half]) hHm_pos
      linarith only [h1, hH_lo]
    have hratio : y.1 ⬝ᵥ (s.PsiStar θ *ᵥ y.1) /
        y.1 ⬝ᵥ (s.popHess θ θ.supp (s.betaStar θ) *ᵥ y.1) ≤ (1 + η) / (1 - η) := by
      rw [div_le_div_iff₀ hH_pos (by linarith only [hη_half] : 0 < 1 - η)]
      have h1 := mul_le_mul_of_nonneg_right hΨ_up (by linarith only [hη_half] : 0 ≤ 1 - η)
      have h2 := mul_le_mul_of_nonneg_left hH_lo (by linarith only [hη0] : 0 ≤ 1 + η)
      linarith only [h1, h2]
    have hfrac : (1 + η) / (1 - η) ≤ 1 + 4 * η := by
      rw [div_le_iff₀ (by linarith only [hη_half] : 0 < 1 - η)]
      nlinarith only [hη0, hη_half]
    exact hratio.trans hfrac

/-- Lemma `appI:lem:curv` (Curvature and variance ratios): for all large `n`, every realization
`X ∈ designEvent s B G n` satisfies
`λ_min(∇²E₀[J_{S₀}](β⋆)) ≥ α τ_x² / (1 + ω ‖β₀‖²) - C {(|S₀| + log n) / n}^{1/2}` and
`ν̄² ≤ 1 + C {(|S₀| + log n) / n}^{1/2}`, with explicit constant `C = curvC s B` depending only
on `s` and `B`.

Status: proved. -/
theorem gaussian_curv {s : Scales} {B CR : ℝ} {G : GaussProblem}
    (hSet : G.Setting) (hC1 : G.C1 B) (hG1 : G.G1 CR) (hG3 : G.G3) :
    ∀ᶠ n in atTop, ∀ X ∈ designEvent s B G n,
      let θ := G.truth n X
      s.α * s.τx ^ 2 / (1 + s.ω * sqNorm (G.β0 n)) -
          curvC s B * √(((G.s0 n : ℝ) + Real.log n) / n) ≤
        lamMin (s.popHess θ (G.S0 n) (s.betaStar θ)) ∧
      s.nuBarSq θ ≤ 1 + curvC s B * √(((G.s0 n : ℝ) + Real.log n) / n) := by
  have hB0 : 0 ≤ B := G.B_nonneg_of_C1 hC1
  have hα := s.α_pos
  have hω := s.ω_pos
  have hτ2 : 0 < s.τx ^ 2 := pow_pos s.τx_pos 2
  set C1 := s.α * s.τx ^ 2 / (1 + s.ω * B ^ 2)
  have hC1_pos : 0 < C1 := by
    have : 0 < 1 + s.ω * B ^ 2 := by positivity
    positivity
  set K := max (designC s B) (psiPerturbC s B * (14 * s.τx ^ 2 + 2 * designC s B))
  have hpsiC0 : 0 ≤ psiPerturbC s B := psiPerturbC_nonneg s hB0
  have hdesC0 : 0 ≤ designC s B := by
    unfold designC popPerturbC
    have hC20 := s.calC2_nonneg B
    have hC30 : 0 ≤ s.calC3 B := by
      unfold Scales.calC3; have := s.σ_pos; have := s.τβ_pos; positivity
    have : 0 ≤ 1 - s.α := by linarith [s.α_lt_one]
    have := s.σ_pos; have := s.τβ_pos
    positivity
  have hK0 : 0 ≤ K := hdesC0.trans (le_max_left _ _)
  have hcurv_ge1 : designC s B ≤ curvC s B := le_max_left _ _
  have hcurv_ge2 : 4 * K / C1 ≤ curvC s B := le_max_right _ _
  have hrate2 := (gaussian_rates_a hSet hG1 hG3).2.2.1
  have hθ_lim : Tendsto (fun n ↦ K * √(((G.s0 n : ℝ) + Real.log n) / n) / C1) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hrate2
    rw [Real.sqrt_zero] at h1
    simpa using (h1.const_mul K).div_const C1
  have hθ_half := (tendsto_order.1 hθ_lim).2 (1 / 2) (by norm_num)
  filter_upwards [design_clauses12_ident (s := s) hSet hC1 hG1 hG3,
    (design_det (s := s) hSet hC1 hG1 hG3).1, hθ_half] with
    n ⟨_, hs0_1, _, _, _, hB, _, _, _, _, _, hident⟩ ⟨_, _, _, hdet⟩ hhalf
  intro X hX
  let θ := G.truth n X
  let β0S := restr θ.supp θ.β0
  set tn := √(((G.s0 n : ℝ) + Real.log n) / n)
  have htn0 : 0 ≤ tn := Real.sqrt_nonneg _
  have hdetX := hdet X hX
  have hEG : opNormSym (θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ)) ≤
      14 * s.τx ^ 2 * tn := hdetX.2.2.2.2.2.2.1
  have h5 :
      s.calErr θ +
        s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) +
        |s.qStar θ - (1 - s.α) * s.ω * sqNorm (s.betaStar θ)| / s.v (s.betaStar θ) +
        |s.qStar θ - (1 - s.α) ^ 2 * s.τx ^ 2 * sqNorm θ.β0| +
        opNormSym (s.popHess θ θ.supp (s.betaStar θ) - matchedHess s β0S) ≤
      designC s B * tn := hdetX.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, hdist, hDr⟩ := hident X hX.1 hX.2.1
  have hcal0 : 0 ≤ s.calErr θ := Real.sqrt_nonneg _
  have hhD0 : 0 ≤ s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) :=
    (Real.sqrt_nonneg _).trans hdist
  have hqω0 : 0 ≤ |s.qStar θ - (1 - s.α) * s.ω * sqNorm (s.betaStar θ)| / s.v (s.betaStar θ) :=
    div_nonneg (abs_nonneg _) (s.v_pos _).le
  have hq0 : 0 ≤ |s.qStar θ - (1 - s.α) ^ 2 * s.τx ^ 2 * sqNorm θ.β0| := abs_nonneg _
  have hH0 : 0 ≤ opNormSym (s.popHess θ θ.supp (s.betaStar θ) - matchedHess s β0S) :=
    opNormSym_nonneg _
  have hH_err : opNormSym (s.popHess θ θ.supp (s.betaStar θ) - matchedHess s β0S) ≤
      designC s B * tn := by linarith only [h5, hcal0, hhD0, hqω0, hq0]
  have hhD_err : s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) ≤
      designC s B * tn := by linarith only [h5, hcal0, hqω0, hq0, hH0]
  have hq_err : |s.qStar θ - (1 - s.α) ^ 2 * s.τx ^ 2 * sqNorm θ.β0| ≤
      designC s B * tn := by linarith only [h5, hcal0, hhD0, hqω0, hH0]
  have hΔ_err : √(sqNorm (s.betaStar θ - β0S)) ≤ designC s B * tn := hdist.trans hhD_err
  have hΔ1 : √(sqNorm (s.betaStar θ - β0S)) ≤ 1 := by
    have := designR_le_one s B; linarith only [hdist, hDr, this]
  have hΨ_err : opNormSym (s.PsiStar θ - matchedPsi s β0S) ≤ K * tn := by
    have h1 := psi_perturb_bound s θ hB hΔ1
    have h2 : opNormSym (θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ)) +
          √(sqNorm (s.betaStar θ - β0S)) +
          |s.qStar θ - (1 - s.α) ^ 2 * s.τx ^ 2 * sqNorm θ.β0| ≤
        (14 * s.τx ^ 2 + 2 * designC s B) * tn := by
      linarith only [hEG, hΔ_err, hq_err]
    calc opNormSym (s.PsiStar θ - matchedPsi s β0S)
        ≤ psiPerturbC s B * ((14 * s.τx ^ 2 + 2 * designC s B) * tn) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hpsiC0)
      _ = (psiPerturbC s B * (14 * s.τx ^ 2 + 2 * designC s B)) * tn := by ring
      _ ≤ K * tn := mul_le_mul_of_nonneg_right (le_max_right _ _) htn0
  have hH_errK : opNormSym (s.popHess θ θ.supp (s.betaStar θ) - matchedHess s β0S) ≤ K * tn :=
    hH_err.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) htn0)
  obtain ⟨hlam, hnu⟩ := curv_fixed s θ (C1 := C1) hs0_1 hB rfl
    (mul_nonneg hK0 htn0) hhalf.le hH_err hH_errK hΨ_err
  have hcurv1 : designC s B * tn ≤ curvC s B * tn := mul_le_mul_of_nonneg_right hcurv_ge1 htn0
  have hcurv2 : 4 * (K * tn / C1) ≤ curvC s B * tn := by
    calc 4 * (K * tn / C1) = (4 * K / C1) * tn := by ring
      _ ≤ curvC s B * tn := mul_le_mul_of_nonneg_right hcurv_ge2 htn0
  exact ⟨(sub_le_sub_left hcurv1 _).trans hlam, hnu.trans (add_le_add le_rfl hcurv2)⟩

end CurvMain

end BayesEIVR.AppI
