import BayesEIVR.AppC.Schur

/-!
# Variance ratios

Paper: Appendix C, subsection "Variance ratios": the matrix `Ψ⋆`, the sandwich covariance, the
variance ratios `ν_O` and `ν̄`, Lemma `appC:lem:sandwich` (Bounds on the variance ratios), the
proof of Proposition `prop:C2`, Proposition `appC:prop:calibrated` (Variance ratios in a
calibrated active block); Section 3, Condition C2 and its uniform form `eq:C2-unif`.

Definitions: `Ψ⋆` is `PsiStar`, the sandwich covariance `H⁻¹Ψ⋆H⁻¹` with
`H = ∇²E₀[J_{S₀}](β⋆) = popHess θ θ.supp β⋆` is `sandwich`, `ν̄²` is `nuBarSq` and `ν̄ = nuBar`,
`ν_O²` is `nuSq` and `ν_O = nu`. Condition C2 at one `n` is `C2At`, its uniform form
`eq:C2-unif` is `C2unifAt`; for a problem sequence they are `Problem.C2` and `Problem.C2unif`.
`min_{j ∈ S₀} |β₀ⱼ|` is `Truth.betaMin`.

Results: `nuBarSq_eq_sup_sandwich` (the two forms of `ν̄²`), `nuBarSq_bounds`,
`sandwich_le_nuBarSq` (`H⁻¹Ψ⋆H⁻¹ ⪯ ν̄²H⁻¹`), `nuSq_le_nuBarSq`, `nuSq_single` (the
single-coordinate form of `ν_{{j}}²`), `PsiStar_bounds`, `sandwich_lemma` (Lemma
`appC:lem:sandwich`, constant `sandwichC1`), `C2At_of_unif`, `Problem.W_pos_of_B1` and
`Problem.C2_of_unif` (the uniform form implies C2), `prop_C2` (Proposition `prop:C2`, constant
`propC2C`), `calibrated_fixed` and `Problem.calibrated` (Proposition `appC:prop:calibrated`,
constant `calibC`), with the facts about the value `calVal` in `calVal_eq`, `calVal_le_one`,
`calVal_eq_one_iff`, `calVal_sqNorm_eq_one_iff`, `Problem.calVal_bdd_away`,
`Problem.calVal_tendsto_one` and `Problem.nuSq_sub_calVal_tendsto`. The proof of the calibrated
case diagonalizes `H` and `Ψ⋆` in the basis `{β⋆, β⋆^⊥}` (`eigMat`, `eigMat_mul`, `inv_eigMat`)
and reduces to the scalar lemmas `nu_perp_identity` (`appC:eq:nu-perp`), `calib_nu_scalar` and
`calib_scalar`.

Conventions and departures.
- `ν̄` is defined without matrix square roots: `ν̄²` is the generalized Rayleigh supremum
  `sup_{y ≠ 0} yᵀΨ⋆y / yᵀHy`, which equals `λ₁(H^{-1/2}Ψ⋆H^{-1/2})` (substitute `y = H^{-1/2}z`).
  `nuBarSq_eq_sup_sandwich` proves that it is also the largest ratio
  `uᵀH⁻¹Ψ⋆H⁻¹u / uᵀH⁻¹u`, as the paper notes, and `sandwich_lemma` proves
  `H⁻¹Ψ⋆H⁻¹ ⪯ ν̄²H⁻¹`. For `S₀ = ∅` the supremum is over the empty set and `ν̄² = 0`.
- `ν_O² = n wᵀ(H⁻¹Ψ⋆H⁻¹)_{OO}w/(2|O|Δ_O)` with `w = {(H⁻¹)_{OO}}⁻¹β⋆_O`, and `ν_O² = ν̄²` when
  `β⋆_O = 0`; `ν_O = √(ν_O²)`. The `O`-blocks are taken with the predicate `j ∈ O` on `S₀`, as
  in `AppC/Schur.lean`.
- All results on a single problem are at a fixed `n ≥ 1` with the hypotheses of
  `identification` (C1, D1 with `0 ≤ δ ≤ τ_x²`, the radius condition, `ε₀ > 0`, D2). Lemma
  `appC:lem:sandwich` has the explicit constant `c₁ = sandwichC1`, which depends only on
  `τ_x, τ_z, B, κ, r`.
- Condition C2 at one `n` (`C2At`, `C2unifAt`) is stated for an arbitrary `w`, in place of
  `W = Λ + ½ log n`; `Problem.C2` uses `W = Problem.W`. The count
  `|{O' ⊆ S₀ : |O'| = |O|, Δ_{O'} ≤ Δ_O}|` is the cardinality of a filter of
  `powersetCard |O| S₀`. In `Problem.C2` and `Problem.C2unif` the fixed `ε ∈ (0, 1]` is a
  parameter. The uniform form implies C2 whenever `W > 0` (`C2At_of_unif`), in particular under
  B1 (`Problem.C2_of_unif`).
- Proposition `prop:C2` (`prop_C2`) is stated at a fixed `n` and for every `w > 0` (the paper's
  `W = Λ + ½ log n > 0`); A1 enters only as `|S₀| ≤ s̄`. The beta-min level
  `min_{j ∈ S₀}|β₀ⱼ|` is `Truth.betaMin`, and `(x)₊` is `max x 0`. The constant is
  `C = 1 + 2(1 + ωB²)c₁/(ε₀ατ_x²)` (`propC2C`). The two sufficient conditions are stated with
  `ε ≥ 0`.
- Proposition `appC:prop:calibrated`: the fixed-`n` form `calibrated_fixed` assumes the
  hypotheses of `identification`, D3 and `G_{S₀} = τ_x²I`, and gives `β⋆ = θ⋆β_{0,S₀}` with
  `θ⋆ ∈ (0, 1/ε₀]`, `|d⋆ - αω| ≤ C/n` and `|ν_{{j}}² - V| ≤ C(β₀ⱼ² + 1/n)` with an explicit `C`
  depending only on the scales, `B` and `ε₀` (`calibC`). `Problem.calibrated` is the statement
  for a problem sequence. The value `V = {1 + ω(1 - α + α²)‖β₀‖²}/(1 + ω‖β₀‖²)` is `calVal`
  evaluated at `‖β₀‖²`. "`liminf ‖β₀‖ > 0`" is written as `∃ c > 0, c ≤ ‖β₀‖` for all large `n`,
  and the limit claims are stated for sequences: `‖β₀‖ → 0`, and, for coordinates, for a
  sequence `j_n ∈ S₀` with `β₀,j_n → 0`.
-/

open Matrix Filter Topology

namespace BayesEIVR

/-! ### Linear algebra -/

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `uᵀ(H⁻¹MH⁻¹)u = (H⁻¹u)ᵀM(H⁻¹u)` for symmetric `H`. -/
lemma quad_conj_inv {H : Matrix ι ι ℝ} (hH : Hᵀ = H) (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    u ⬝ᵥ ((H⁻¹ * M * H⁻¹) *ᵥ u) = (H⁻¹ *ᵥ u) ⬝ᵥ (M *ᵥ (H⁻¹ *ᵥ u)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec,
    dot_mulVec_symm' (inv_transpose_of_symm hH) (M *ᵥ (H⁻¹ *ᵥ u)) u, dotProduct_comm]

/-- For symmetric `H` with `λI ⪯ H ⪯ λ̄I`, `λ > 0`: `λ²‖H⁻¹u‖² ≤ ‖u‖² ≤ λ̄²‖H⁻¹u‖²`. -/
lemma sqNorm_inv_mulVec_bounds {H : Matrix ι ι ℝ} (hH : Hᵀ = H) {lam lamBar : ℝ}
    (hlam : 0 < lam) (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x))
    (hup : ∀ x, x ⬝ᵥ (H *ᵥ x) ≤ lamBar * sqNorm x) (u : ι → ℝ) :
    lam ^ 2 * sqNorm (H⁻¹ *ᵥ u) ≤ sqNorm u ∧ sqNorm u ≤ lamBar ^ 2 * sqNorm (H⁻¹ *ᵥ u) := by
  have hdet := isUnit_det_of_pd hH hlam hpos
  set y := H⁻¹ *ᵥ u with hy
  have hHy : H *ᵥ y = u := by rw [hy, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hpsd : ∀ z, 0 ≤ z ⬝ᵥ (H *ᵥ z) := fun z ↦
    le_trans (mul_nonneg hlam.le (sqNorm_nonneg _)) (hpos z)
  have hy0 := sqNorm_nonneg y
  have hu0 := sqNorm_nonneg u
  constructor
  · have h1 := hpos y
    rw [hHy] at h1
    have h2 := dot_sq_le y u
    rcases hy0.lt_or_eq with hp | h0
    · have h3 : (lam * sqNorm y) ^ 2 ≤ sqNorm y * sqNorm u :=
        le_trans (pow_le_pow_left₀ (by positivity) h1 2) h2
      have : lam ^ 2 * sqNorm y * sqNorm y ≤ sqNorm u * sqNorm y := by nlinarith
      exact le_of_mul_le_mul_right this hp
    · rw [← h0]; simpa using hu0
  · have e : u ⬝ᵥ (H *ᵥ y) = sqNorm u := by rw [hHy, sqNorm_eq_dot]
    have h1 := psd_cauchy_schwarz hH hpsd u y
    rw [e] at h1
    have h2 := hup u
    have h3 := hup y
    have h4 := hpsd u
    have h5 := hpsd y
    have h6 := mul_le_mul h2 h3 h5 (h4.trans h2)
    rcases hu0.lt_or_eq with hp | h0
    · have : sqNorm u * sqNorm u ≤ lamBar ^ 2 * sqNorm y * sqNorm u := by nlinarith
      exact le_of_mul_le_mul_right this hp
    · rw [← h0]; positivity

/-- The matrix `aI + ((b - a)/‖β‖²)ββᵀ`, with eigenvalue `b` on `β` and `a` on `β^⊥`. -/
noncomputable def eigMat (β : ι → ℝ) (a b : ℝ) : Matrix ι ι ℝ :=
  a • (1 : Matrix ι ι ℝ) + ((b - a) / sqNorm β) • vecMulVec β β

omit [DecidableEq ι] in
lemma vecMulVec_self_mul (β : ι → ℝ) :
    vecMulVec β β * vecMulVec β β = sqNorm β • vecMulVec β β := by
  rw [vecMulVec_mul_vecMulVec, ← sqNorm_eq_dot]
  ext i k
  simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma eigMat_mul {β : ι → ℝ} (hN : sqNorm β ≠ 0) (a b c d : ℝ) :
    eigMat β a b * eigMat β c d = eigMat β (a * c) (b * d) := by
  unfold eigMat
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    vecMulVec_self_mul, smul_smul]
  ext i k
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

lemma eigMat_one (β : ι → ℝ) : eigMat β 1 1 = 1 := by
  simp [eigMat]

lemma inv_eigMat {β : ι → ℝ} (hN : sqNorm β ≠ 0) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (eigMat β a b)⁻¹ = eigMat β a⁻¹ b⁻¹ :=
  inv_eq_right_inv (by rw [eigMat_mul hN, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, eigMat_one])

lemma eigMat_diag (β : ι → ℝ) (a b : ℝ) (j : ι) :
    eigMat β a b j j = a + (b - a) / sqNorm β * β j ^ 2 := by
  simp only [eigMat, Matrix.add_apply, Matrix.smul_apply, one_apply_eq, vecMulVec_apply,
    smul_eq_mul]
  ring

end Generic

/-! ### Definitions -/

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- The matrix `Ψ⋆ = v(β⋆)⁻²{α²(1 + αω‖β⋆‖²)G_{S₀}
+ αω(1 + αω‖β⋆‖² + q⋆)(I - αω β⋆β⋆ᵀ/(1 + αω‖β⋆‖²))}` of Appendix C. -/
noncomputable def PsiStar : Matrix θ.supp θ.supp ℝ :=
  (1 / s.v (s.betaStar θ) ^ 2) •
    ((s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar θ))) • θ.Gblk s θ.supp θ.supp
      + (s.α * s.ω * (1 + s.α * s.ω * sqNorm (s.betaStar θ) + s.qStar θ)) •
        ((1 : Matrix θ.supp θ.supp ℝ) - (s.α * s.ω / (1 + s.α * s.ω * sqNorm (s.betaStar θ))) •
          vecMulVec (s.betaStar θ) (s.betaStar θ)))

/-- The sandwich covariance `{∇²E₀[J_{S₀}](β⋆)}⁻¹Ψ⋆{∇²E₀[J_{S₀}](β⋆)}⁻¹`. -/
noncomputable def sandwich : Matrix θ.supp θ.supp ℝ :=
  (s.popHess θ θ.supp (s.betaStar θ))⁻¹ * s.PsiStar θ * (s.popHess θ θ.supp (s.betaStar θ))⁻¹

/-- `ν̄²`, defined as the generalized Rayleigh supremum `sup_{y ≠ 0} yᵀΨ⋆y / yᵀHy` with
`H = ∇²E₀[J_{S₀}](β⋆)`; this is `λ₁(H^{-1/2}Ψ⋆H^{-1/2})`. -/
noncomputable def nuBarSq : ℝ :=
  ⨆ y : {y : θ.supp → ℝ // y ≠ 0},
    y.1 ⬝ᵥ (s.PsiStar θ *ᵥ y.1) / y.1 ⬝ᵥ (s.popHess θ θ.supp (s.betaStar θ) *ᵥ y.1)

/-- `ν̄ = (ν̄²)^{1/2}`. -/
noncomputable def nuBar : ℝ := √(s.nuBarSq θ)

/-- The squared variance ratio `ν_O² = n wᵀ(H⁻¹Ψ⋆H⁻¹)_{OO}w/(2|O|Δ_O)` with
`w = {(H⁻¹)_{OO}}⁻¹β⋆_O`, and `ν_O² = ν̄²` when `β⋆_O = 0`. -/
noncomputable def nuSq (O : Finset (Fin p)) : ℝ :=
  if s.betaStarO θ O = 0 then s.nuBarSq θ else
    n * ((s.omissionCurv₀ θ O *ᵥ s.betaStarO θ O) ⬝ᵥ
      (blk₁₁ (fun j : θ.supp ↦ (j : Fin p) ∈ O) (s.sandwich θ) *ᵥ
        (s.omissionCurv₀ θ O *ᵥ s.betaStarO θ O))) / (2 * O.card * s.DeltaO θ O)

/-- The variance ratio `ν_O = (ν_O²)^{1/2}`. -/
noncomputable def nu (O : Finset (Fin p)) : ℝ := √(s.nuSq θ O)

/-- The constant
`c₁ = α²{1 + αω(B + r)²}(τ_x² + κ) + αω{1 + αω(B + r)² + (τ_x² + κ)(B + α(B + r))²}` of
Lemma `appC:lem:sandwich`; it depends only on `τ_x, τ_z, B, κ, r`. -/
noncomputable def sandwichC1 (B κ r : ℝ) : ℝ :=
  s.α ^ 2 * (1 + s.α * s.ω * (B + r) ^ 2) * (s.τx ^ 2 + κ)
    + s.α * s.ω * (1 + s.α * s.ω * (B + r) ^ 2 + (s.τx ^ 2 + κ) * (B + s.α * (B + r)) ^ 2)

/-! ### Preliminary bounds -/

/-- `0 ⪯ G_{S₀} ⪯ (τ_x² + κ)I` from D1 on `S₀`. -/
lemma Gblk_supp_bounds {κ δ : ℝ}
    (hD1 : ∀ v : Fin p → ℝ, (∀ j ∉ θ.supp, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v) (y : θ.supp → ℝ) :
    0 ≤ y ⬝ᵥ (θ.Gblk s θ.supp θ.supp *ᵥ y) ∧
      y ⬝ᵥ (θ.Gblk s θ.supp θ.supp *ᵥ y) ≤ (s.τx ^ 2 + κ) * sqNorm y := by
  have hz : ∀ j ∉ θ.supp, extZero y j = 0 := fun j hj ↦ extZero_of_not_mem y hj
  have hq := quad_restr (θ.G s) hz
  rw [restr_extZero] at hq
  rw [Truth.Gblk, hq]
  refine ⟨θ.dot_G_nonneg s _, ?_⟩
  have := (hD1 _ hz).2
  rwa [sqNorm_extZero] at this

lemma lamPlus_sub_one_pos (B κ : ℝ) (hκ : 0 ≤ κ) : s.α * s.τx ^ 2 ≤ s.lamPlus B κ - 1 := by
  have hc := s.matchedC1_pos B
  have hω := s.ω_pos
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  have h1 : 0 ≤ κ * (s.α + 2 * s.ω * (B + 1) * (B + s.α * (B + 1))) ^ 2 := by positivity
  have h2 : 0 ≤ s.ω * s.τx ^ 2 * (B + s.α * (B + 1)) ^ 2 := by positivity
  have h3 : 0 ≤ 2 * s.ω ^ 2 * B ^ 2 := by positivity
  have h4 : 0 ≤ 1 / (s.σ ^ 2 * s.τβ ^ 2) := by positivity
  unfold lamPlus
  linarith

/-- Under the hypotheses of `identification`: `‖β⋆‖ ≤ B + r`, `0 ≤ q⋆` and
`q⋆ ≤ (τ_x² + κ)(B + α(B + r))²`. -/
lemma betaStar_bounds (hn : 0 < n) {sbar : ℕ} {B κ δ ε₀ r : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hr : s.RadiusCond B r) (hε : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r) :
    √(sqNorm (s.betaStar θ)) ≤ B + r ∧ sqNorm (s.betaStar θ) ≤ (B + r) ^ 2 ∧
      0 ≤ s.qStar θ ∧ s.qStar θ ≤ (s.τx ^ 2 + κ) * (B + s.α * (B + r)) ^ 2 := by
  obtain ⟨⟨-, -, hdist, hDr⟩, -, -⟩ := s.identification θ hn hB hκ hδ0 hδ hD1 hr hε hD2
  have hS : θ.supp ∈ θ.calU sbar := Truth.mem_calU.mpr ⟨subset_refl _, by simp⟩
  have hb0 : √(sqNorm (restr θ.supp θ.β0)) ≤ B := by
    rwa [sqNorm_restr (θ.β0_zero_off (subset_refl _))]
  have hr0 := hr.1
  have hnorm : √(sqNorm (s.betaStar θ)) ≤ B + r := by
    have := sqrt_sqNorm_add_le (s.betaStar θ - restr θ.supp θ.β0) (restr θ.supp θ.β0)
    rw [sub_add_cancel] at this
    linarith
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  have hα := s.α_pos
  have hdiff : √(sqNorm (restr θ.supp θ.β0 - s.α • s.betaStar θ)) ≤ B + s.α * (B + r) := by
    have h1 := sqrt_sqNorm_sub_le (restr θ.supp θ.β0) (s.α • s.betaStar θ)
    rw [sqrt_sqNorm_smul, abs_of_pos hα] at h1
    nlinarith
  have hG := s.Gblk_supp_bounds θ (hD1 _ hS) (restr θ.supp θ.β0 - s.α • s.betaStar θ)
  refine ⟨hnorm, Scales.sqNorm_le_of_sqrt_le' hnorm, hG.1, hG.2.trans ?_⟩
  have hk : 0 ≤ s.τx ^ 2 + κ := by positivity
  exact mul_le_mul_of_nonneg_left (Scales.sqNorm_le_of_sqrt_le' hdiff) hk

/-- The quadratic form of `Ψ⋆`. -/
lemma PsiStar_quad (y : θ.supp → ℝ) :
    y ⬝ᵥ (s.PsiStar θ *ᵥ y) = (1 / s.v (s.betaStar θ) ^ 2) *
      ((s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar θ))) *
          (y ⬝ᵥ (θ.Gblk s θ.supp θ.supp *ᵥ y))
        + (s.α * s.ω * (1 + s.α * s.ω * sqNorm (s.betaStar θ) + s.qStar θ)) *
          (sqNorm y - s.α * s.ω / (1 + s.α * s.ω * sqNorm (s.betaStar θ)) *
            (s.betaStar θ ⬝ᵥ y) ^ 2)) := by
  simp only [PsiStar, smul_mulVec, add_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec',
    dotProduct_smul, dotProduct_add, dotProduct_sub, smul_eq_mul, ← sqNorm_eq_dot]
  rw [dotProduct_comm y (s.betaStar θ)]
  ring

/-- `αω{1 + ω(B + r)²}⁻²I ⪯ Ψ⋆ ⪯ c₁I` under the hypotheses of `identification`. -/
lemma PsiStar_bounds (hn : 0 < n) {sbar : ℕ} {B κ δ ε₀ r : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hr : s.RadiusCond B r) (hε : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r) (y : θ.supp → ℝ) :
    s.α * s.ω / (1 + s.ω * (B + r) ^ 2) ^ 2 * sqNorm y ≤ y ⬝ᵥ (s.PsiStar θ *ᵥ y) ∧
      y ⬝ᵥ (s.PsiStar θ *ᵥ y) ≤ s.sandwichC1 B κ r * sqNorm y := by
  obtain ⟨-, hN, hq0, hq1⟩ := s.betaStar_bounds θ hn hB hκ hδ0 hδ hD1 hr hε hD2
  have hS : θ.supp ∈ θ.calU sbar := Truth.mem_calU.mpr ⟨subset_refl _, by simp⟩
  have hG := s.Gblk_supp_bounds θ (hD1 _ hS) y
  rw [s.PsiStar_quad θ y]
  have hP : (s.betaStar θ ⬝ᵥ y) ^ 2 ≤ sqNorm (s.betaStar θ) * sqNorm y := dot_sq_le _ _
  have hv : s.v (s.betaStar θ) = 1 + s.ω * sqNorm (s.betaStar θ) := rfl
  rw [hv]
  set N := sqNorm (s.betaStar θ)
  set q := s.qStar θ
  set G := y ⬝ᵥ (θ.Gblk s θ.supp θ.supp *ᵥ y)
  set P := (s.betaStar θ ⬝ᵥ y) ^ 2
  set Y := sqNorm y
  have hα := s.α_pos
  have hω := s.ω_pos
  have hN0 : 0 ≤ N := sqNorm_nonneg _
  have hY : 0 ≤ Y := sqNorm_nonneg _
  have hP0 : 0 ≤ P := sq_nonneg _
  have hr0 := hr.1
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  set a := 1 + s.α * s.ω * N with ha_def
  have ha : 1 ≤ a := by have : 0 ≤ s.α * s.ω * N := by positivity
                        linarith
  have ha0 : 0 < a := by linarith
  have hcP : s.α * s.ω / a * P ≤ s.α * s.ω / a * (N * Y) :=
    mul_le_mul_of_nonneg_left hP (by positivity)
  have e : Y - s.α * s.ω / a * (N * Y) = Y / a := by
    rw [ha_def]; field_simp; ring
  have hbr : Y / a ≤ Y - s.α * s.ω / a * P := by linarith
  have hbr2 : Y - s.α * s.ω / a * P ≤ Y := by
    have : 0 ≤ s.α * s.ω / a * P := by positivity
    linarith
  have hYa : 0 ≤ Y / a := by positivity
  have haq : a * (Y / a) = Y := by field_simp
  have hin_lo : s.α * s.ω * Y ≤
      s.α ^ 2 * a * G + s.α * s.ω * (a + q) * (Y - s.α * s.ω / a * P) := by
    have h1 : (a + q) * (Y / a) ≤ (a + q) * (Y - s.α * s.ω / a * P) :=
      mul_le_mul_of_nonneg_left hbr (by linarith)
    have h2 : Y ≤ (a + q) * (Y / a) := by nlinarith
    have h3 : 0 ≤ s.α ^ 2 * a * G := by have := hG.1; positivity
    have h4 : s.α * s.ω * Y ≤ s.α * s.ω * ((a + q) * (Y - s.α * s.ω / a * P)) :=
      mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
    linarith
  have hv1 : 1 ≤ 1 + s.ω * N := by have : 0 ≤ s.ω * N := by positivity
                                   linarith
  have hvB : 1 + s.ω * N ≤ 1 + s.ω * (B + r) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hN hω.le
    linarith
  constructor
  · have hin : s.α * s.ω * Y ≤ s.α ^ 2 * (1 + s.α * s.ω * N) * G
        + s.α * s.ω * (1 + s.α * s.ω * N + q) * (Y - s.α * s.ω / (1 + s.α * s.ω * N) * P) :=
      hin_lo
    have hv2 : (1 + s.ω * N) ^ 2 ≤ (1 + s.ω * (B + r) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hvB 2
    have hvp : 0 < (1 + s.ω * N) ^ 2 := by positivity
    calc s.α * s.ω / (1 + s.ω * (B + r) ^ 2) ^ 2 * Y
        = (s.α * s.ω * Y) / (1 + s.ω * (B + r) ^ 2) ^ 2 := by ring
      _ ≤ (s.α * s.ω * Y) / (1 + s.ω * N) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hvp hv2
      _ ≤ _ := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right hin hvp.le
  · have haB : a ≤ 1 + s.α * s.ω * (B + r) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hN (mul_pos hα hω).le
      rw [ha_def]; linarith
    have hin_hi : s.α ^ 2 * a * G + s.α * s.ω * (a + q) * (Y - s.α * s.ω / a * P) ≤
        s.sandwichC1 B κ r * Y := by
      have h1 : s.α ^ 2 * a * G ≤ s.α ^ 2 * (1 + s.α * s.ω * (B + r) ^ 2) * ((s.τx ^ 2 + κ) * Y) :=
        mul_le_mul (mul_le_mul_of_nonneg_left haB (by positivity)) hG.2 hG.1 (by positivity)
      have h2 : s.α * s.ω * (a + q) * (Y - s.α * s.ω / a * P) ≤
          s.α * s.ω * (1 + s.α * s.ω * (B + r) ^ 2 + (s.τx ^ 2 + κ) * (B + s.α * (B + r)) ^ 2)
            * Y := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hbr2
          (hYa.trans hbr) (by positivity)
      unfold sandwichC1
      linarith
    have hin0 : 0 ≤ s.α ^ 2 * a * G + s.α * s.ω * (a + q) * (Y - s.α * s.ω / a * P) := by
      have : 0 ≤ s.α * s.ω * Y := by positivity
      linarith
    have hvi : 1 / (1 + s.ω * N) ^ 2 ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ hv1) (by positivity)
    calc 1 / (1 + s.ω * N) ^ 2 * (s.α ^ 2 * a * G + s.α * s.ω * (a + q) *
          (Y - s.α * s.ω / a * P))
        ≤ 1 * (s.α ^ 2 * a * G + s.α * s.ω * (a + q) * (Y - s.α * s.ω / a * P)) :=
          mul_le_mul_of_nonneg_right hvi hin0
      _ ≤ s.sandwichC1 B κ r * Y := by rw [one_mul]; exact hin_hi

lemma sandwichC1_nonneg {B κ r : ℝ} (hκ : 0 ≤ κ) : 0 ≤ s.sandwichC1 B κ r := by
  have hα := s.α_pos
  have hω := s.ω_pos
  unfold sandwichC1; positivity

/-! ### The two forms of `ν̄²` -/

/-- If `H = ∇²E₀[J_{S₀}](β⋆) ⪰ λI` (`λ > 0`) and `Ψ⋆ ⪯ cI`, then `0 ≤ ν̄² ≤ c/λ` and
`yᵀΨ⋆y ≤ ν̄² yᵀHy` for every `y`.

Status: proved. -/
theorem nuBarSq_bounds {lam c : ℝ} (hlam : 0 < lam)
    (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (s.popHess θ θ.supp (s.betaStar θ) *ᵥ x))
    (hΨ0 : ∀ x, 0 ≤ x ⬝ᵥ (s.PsiStar θ *ᵥ x)) (hΨ : ∀ x, x ⬝ᵥ (s.PsiStar θ *ᵥ x) ≤ c * sqNorm x)
    (hc : 0 ≤ c) :
    0 ≤ s.nuBarSq θ ∧ s.nuBarSq θ ≤ c / lam ∧
      ∀ y, y ⬝ᵥ (s.PsiStar θ *ᵥ y) ≤ s.nuBarSq θ *
        (y ⬝ᵥ (s.popHess θ θ.supp (s.betaStar θ) *ᵥ y)) := by
  set H := s.popHess θ θ.supp (s.betaStar θ)
  have hHpos : ∀ y : θ.supp → ℝ, y ≠ 0 → 0 < y ⬝ᵥ (H *ᵥ y) := fun y hy ↦
    lt_of_lt_of_le (mul_pos hlam (sqNorm_pos hy)) (hpos y)
  have hf0 : ∀ y : {y : θ.supp → ℝ // y ≠ 0},
      0 ≤ y.1 ⬝ᵥ (s.PsiStar θ *ᵥ y.1) / y.1 ⬝ᵥ (H *ᵥ y.1) := fun y ↦
    div_nonneg (hΨ0 _) (hHpos _ y.2).le
  have hf : ∀ y : {y : θ.supp → ℝ // y ≠ 0},
      y.1 ⬝ᵥ (s.PsiStar θ *ᵥ y.1) / y.1 ⬝ᵥ (H *ᵥ y.1) ≤ c / lam := by
    intro y
    have h1 := hHpos _ y.2
    have h2 := sqNorm_pos y.2
    rw [div_le_div_iff₀ h1 hlam]
    calc y.1 ⬝ᵥ (s.PsiStar θ *ᵥ y.1) * lam ≤ c * sqNorm y.1 * lam :=
          mul_le_mul_of_nonneg_right (hΨ _) hlam.le
      _ = c * (lam * sqNorm y.1) := by ring
      _ ≤ c * y.1 ⬝ᵥ (H *ᵥ y.1) := mul_le_mul_of_nonneg_left (hpos _) hc
  have hbdd : BddAbove (Set.range fun y : {y : θ.supp → ℝ // y ≠ 0} ↦
      y.1 ⬝ᵥ (s.PsiStar θ *ᵥ y.1) / y.1 ⬝ᵥ (H *ᵥ y.1)) :=
    ⟨c / lam, by rintro _ ⟨y, rfl⟩; exact hf y⟩
  refine ⟨Real.iSup_nonneg hf0, Real.iSup_le hf (div_nonneg hc hlam.le), fun y ↦ ?_⟩
  by_cases hy : y = 0
  · subst hy; simp
  · have := le_ciSup hbdd ⟨y, hy⟩
    rwa [div_le_iff₀ (hHpos y hy)] at this

/-- The paper's description of `ν̄²`: if `H = ∇²E₀[J_{S₀}](β⋆) ⪰ λI` with `λ > 0`, then `ν̄²` is
the largest ratio `uᵀH⁻¹Ψ⋆H⁻¹u / uᵀH⁻¹u` over `u ≠ 0` (substitute `y = H⁻¹u`).

Status: proved. -/
theorem nuBarSq_eq_sup_sandwich {lam : ℝ} (hlam : 0 < lam)
    (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (s.popHess θ θ.supp (s.betaStar θ) *ᵥ x)) :
    s.nuBarSq θ = ⨆ u : {u : θ.supp → ℝ // u ≠ 0}, u.1 ⬝ᵥ (s.sandwich θ *ᵥ u.1) /
      u.1 ⬝ᵥ ((s.popHess θ θ.supp (s.betaStar θ))⁻¹ *ᵥ u.1) := by
  set H := s.popHess θ θ.supp (s.betaStar θ)
  have hH : Hᵀ = H := s.popHess_transpose θ _ _
  have hdet := isUnit_det_of_pd hH hlam hpos
  have hHH : ∀ y, H⁻¹ *ᵥ (H *ᵥ y) = y := fun y ↦ by
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have hHH' : ∀ u, H *ᵥ (H⁻¹ *ᵥ u) = u := fun u ↦ by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  let e : {y : θ.supp → ℝ // y ≠ 0} ≃ {u : θ.supp → ℝ // u ≠ 0} :=
    { toFun := fun y ↦ ⟨H *ᵥ y.1, fun h ↦ y.2 (by rw [← hHH y.1, h, mulVec_zero])⟩
      invFun := fun u ↦ ⟨H⁻¹ *ᵥ u.1, fun h ↦ u.2 (by rw [← hHH' u.1, h, mulVec_zero])⟩
      left_inv := fun y ↦ Subtype.ext (hHH y.1)
      right_inv := fun u ↦ Subtype.ext (hHH' u.1) }
  refine Equiv.iSup_congr e fun y ↦ ?_
  simp only [e, Equiv.coe_fn_mk, sandwich]
  rw [quad_conj_inv hH, hHH, dotProduct_comm (H *ᵥ y.1)]

/-- `H⁻¹Ψ⋆H⁻¹ ⪯ ν̄²H⁻¹`, given `yᵀΨ⋆y ≤ ν̄² yᵀHy` for every `y`.

Status: proved. -/
theorem sandwich_le_nuBarSq {lam : ℝ} (hlam : 0 < lam)
    (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (s.popHess θ θ.supp (s.betaStar θ) *ᵥ x))
    (hle : ∀ y, y ⬝ᵥ (s.PsiStar θ *ᵥ y) ≤ s.nuBarSq θ *
        (y ⬝ᵥ (s.popHess θ θ.supp (s.betaStar θ) *ᵥ y))) (u : θ.supp → ℝ) :
    u ⬝ᵥ (s.sandwich θ *ᵥ u) ≤
      s.nuBarSq θ * (u ⬝ᵥ ((s.popHess θ θ.supp (s.betaStar θ))⁻¹ *ᵥ u)) := by
  set H := s.popHess θ θ.supp (s.betaStar θ)
  have hH : Hᵀ = H := s.popHess_transpose θ _ _
  have hdet := isUnit_det_of_pd hH hlam hpos
  have hHH' : H *ᵥ (H⁻¹ *ᵥ u) = u := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have := hle (H⁻¹ *ᵥ u)
  rw [hHH', dotProduct_comm (H⁻¹ *ᵥ u) u] at this
  rw [sandwich, quad_conj_inv hH]
  exact this

/-- `ν_O² ≤ ν̄²` for `∅ ≠ O ⊆ S₀`, given `H ⪰ λI` (`λ > 0`), `n ≥ 1` and
`H⁻¹Ψ⋆H⁻¹ ⪯ ν̄²H⁻¹`.

Status: proved. -/
theorem nuSq_le_nuBarSq (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam)
    (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (s.popHess θ θ.supp (s.betaStar θ) *ᵥ x))
    (hle : ∀ u, u ⬝ᵥ (s.sandwich θ *ᵥ u) ≤
      s.nuBarSq θ * (u ⬝ᵥ ((s.popHess θ θ.supp (s.betaStar θ))⁻¹ *ᵥ u)))
    {O : Finset (Fin p)} (hO : O.Nonempty) :
    s.nuSq θ O ≤ s.nuBarSq θ := by
  unfold nuSq
  split_ifs with hb
  · exact le_rfl
  set H := s.popHess θ θ.supp (s.betaStar θ)
  set Op : θ.supp → Prop := fun j ↦ (j : Fin p) ∈ O
  have hH : Hᵀ = H := s.popHess_transpose θ _ _
  set b := s.betaStarO θ O
  set K := blk₁₁ Op H⁻¹
  have hK : IsUnit K.det := (isUnit_iff_isUnit_det _).mp (isUnit_blk₁₁_inv Op hH hlam hpos)
  set w := s.omissionCurv₀ θ O *ᵥ b
  have hKw : K *ᵥ w = b := by
    simp only [w, omissionCurv₀, omitCurv]
    rw [mulVec_mulVec, mul_nonsing_inv _ hK, one_mulVec]
  have hX : w ⬝ᵥ (blk₁₁ Op (s.sandwich θ) *ᵥ w) ≤ s.nuBarSq θ * (b ⬝ᵥ w) := by
    rw [quad_blk₁₁]
    refine (hle _).trans_eq ?_
    rw [← quad_blk₁₁, hKw, dotProduct_comm]
  have hbw : b ⬝ᵥ w = b ⬝ᵥ (s.omissionCurv₀ θ O *ᵥ b) := rfl
  have hup : ∀ x, x ⬝ᵥ (H *ᵥ x) ≤ (∑ i, ∑ j, |H i j|) * sqNorm x := fun x ↦
    le_of_abs_le (abs_quad_le H x)
  have hq : lam * sqNorm b ≤ b ⬝ᵥ (s.omissionCurv₀ θ O *ᵥ b) :=
    (omitCurv_bounds Op hH hlam hpos hup b).1
  have hbpos : 0 < sqNorm b := sqNorm_pos hb
  have hqpos : 0 < b ⬝ᵥ (s.omissionCurv₀ θ O *ᵥ b) := lt_of_lt_of_le (by positivity) hq
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (0 : ℝ) < O.card := by exact_mod_cast hO.card_pos
  have hD : 2 * O.card * s.DeltaO θ O = n * (b ⬝ᵥ (s.omissionCurv₀ θ O *ᵥ b)) := by
    rw [show s.DeltaO θ O = n * (b ⬝ᵥ (s.omissionCurv₀ θ O *ᵥ b)) / (2 * O.card) from rfl]
    field_simp
  rw [hD, div_le_iff₀ (by positivity)]
  rw [hbw] at hX
  nlinarith

/-- A quadratic form over an index type with a single element `k₀`. -/
lemma quad_subsingleton {T : Type*} [Fintype T] [Subsingleton T] (k0 : T) (M : Matrix T T ℝ)
    (x : T → ℝ) : x ⬝ᵥ (M *ᵥ x) = M k0 k0 * x k0 ^ 2 := by
  simp only [dotProduct, mulVec, Fintype.sum_subsingleton _ k0]
  ring

/-- The single-coordinate form of the variance ratio: if `H = ∇²E₀[J_{S₀}](β⋆) ⪰ λI` with
`λ > 0`, `n ≥ 1` and `β⋆_j ≠ 0`, then `ν_{{j}}² = (H⁻¹Ψ⋆H⁻¹)_{jj}/(H⁻¹)_{jj}`.

Status: proved. -/
theorem nuSq_single (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam)
    (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (s.popHess θ θ.supp (s.betaStar θ) *ᵥ x))
    (j : θ.supp) (hj : s.betaStar θ j ≠ 0) :
    s.nuSq θ {(j : Fin p)} = s.sandwich θ j j / (s.popHess θ θ.supp (s.betaStar θ))⁻¹ j j := by
  set H := s.popHess θ θ.supp (s.betaStar θ)
  have hH : Hᵀ = H := s.popHess_transpose θ _ _
  set Op : θ.supp → Prop := fun k ↦ (k : Fin p) ∈ ({(j : Fin p)} : Finset (Fin p))
  have : Subsingleton {k : θ.supp // Op k} := ⟨fun a b ↦ by
    have ha := a.2
    have hb := b.2
    simp only [Op, Finset.mem_singleton] at ha hb
    exact Subtype.ext (Subtype.ext (ha.trans hb.symm))⟩
  let k0 : {k : θ.supp // Op k} := ⟨j, Finset.mem_singleton_self _⟩
  set K := blk₁₁ Op H⁻¹
  have hKu : IsUnit K.det := (isUnit_iff_isUnit_det _).mp (isUnit_blk₁₁_inv Op hH hlam hpos)
  have hKK : K⁻¹ k0 k0 * K k0 k0 = 1 := by
    have := congrFun (congrFun (nonsing_inv_mul K hKu) k0) k0
    rwa [Matrix.mul_apply, Fintype.sum_subsingleton _ k0, one_apply_eq] at this
  have hK00 : K k0 k0 = H⁻¹ j j := rfl
  have hκ0 : 0 ≤ H⁻¹ j j := by
    have := inv_psd hH hlam hpos (Pi.single j 1); rwa [single_quad] at this
  have hκ : H⁻¹ j j ≠ 0 := fun h ↦ by rw [hK00, h, mul_zero] at hKK; exact zero_ne_one hKK
  have hS00 : K⁻¹ k0 k0 = 1 / H⁻¹ j j := by
    rw [hK00] at hKK; field_simp; exact hKK
  have hb : s.betaStarO θ {(j : Fin p)} ≠ 0 := fun h ↦ hj (congrFun h k0)
  unfold nuSq
  simp only [hb, ↓reduceIte]
  have hcard : (({(j : Fin p)} : Finset (Fin p)).card : ℝ) = 1 := by simp
  have hDel : s.DeltaO θ {(j : Fin p)} =
      n * (K⁻¹ k0 k0 * s.betaStar θ j ^ 2) / 2 := by
    rw [DeltaO, quad_subsingleton k0, hcard, mul_one]
    rfl
  have hw : (s.omissionCurv₀ θ {(j : Fin p)} *ᵥ s.betaStarO θ {(j : Fin p)}) k0 =
      K⁻¹ k0 k0 * s.betaStar θ j := by
    simp only [mulVec, dotProduct]
    rw [Fintype.sum_subsingleton _ k0]
    rfl
  rw [quad_subsingleton k0, hw, hDel, hcard, hS00]
  have hsw : blk₁₁ Op (s.sandwich θ) k0 k0 = s.sandwich θ j j := rfl
  rw [hsw]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-! ### Lemma `appC:lem:sandwich` -/

/-- Lemma `appC:lem:sandwich` (Bounds on the variance ratios), at a fixed `n ≥ 1`, under the
hypotheses of `identification` (C1, D1, the radius condition, D2), with
`c₁ = sandwichC1 B κ r` (depending only on `τ_x, τ_z, B, κ, r`):

(a) `αω[{1 + ω(B + r)²}(λ_+ - 1)]⁻²I ⪯ H⁻¹Ψ⋆H⁻¹ ⪯ c₁λ_D⁻²I` and `H⁻¹Ψ⋆H⁻¹ ⪯ ν̄²H⁻¹`, with
`H = ∇²E₀[J_{S₀}](β⋆)`;

(b) `ν_O ≤ ν̄` for every `∅ ≠ O ⊆ S₀` (in fact for every nonempty `O`), and `ν̄² ≤ c₁/λ_D`.

The bounds `0 ≤ ν̄²` and `yᵀΨ⋆y ≤ ν̄² yᵀHy` are recorded as well.

Status: proved. -/
theorem sandwich_lemma (hn : 0 < n) {sbar : ℕ} {B κ δ ε₀ r : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hr : s.RadiusCond B r) (hε : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r) :
    ((∀ u : θ.supp → ℝ,
        s.α * s.ω / ((1 + s.ω * (B + r) ^ 2) * (s.lamPlus B κ - 1)) ^ 2 * sqNorm u ≤
            u ⬝ᵥ (s.sandwich θ *ᵥ u) ∧
          u ⬝ᵥ (s.sandwich θ *ᵥ u) ≤ s.sandwichC1 B κ r / s.lamD θ B κ δ r ^ 2 * sqNorm u) ∧
      ∀ u : θ.supp → ℝ, u ⬝ᵥ (s.sandwich θ *ᵥ u) ≤
        s.nuBarSq θ * (u ⬝ᵥ ((s.popHess θ θ.supp (s.betaStar θ))⁻¹ *ᵥ u))) ∧
    ((∀ O : Finset (Fin p), O.Nonempty → s.nu θ O ≤ s.nuBar θ) ∧
      s.nuBarSq θ ≤ s.sandwichC1 B κ r / s.lamD θ B κ δ r) ∧
    0 ≤ s.nuBarSq θ ∧ ∀ y, y ⬝ᵥ (s.PsiStar θ *ᵥ y) ≤ s.nuBarSq θ *
        (y ⬝ᵥ (s.popHess θ θ.supp (s.betaStar θ) *ᵥ y)) := by
  set H := s.popHess θ θ.supp (s.betaStar θ)
  have hH : Hᵀ = H := s.popHess_transpose θ _ _
  have hb0 := (s.identities_c θ hn hB hκ hδ0 hδ hD1 hr hε hD2).2
  set lam := s.lamD θ B κ δ r
  set lamBar := s.lamPlus B κ - 1
  have hω := s.ω_pos
  have hα := s.α_pos
  have hlam : 0 < lam := by
    have := hD2.2.1
    have ha : 0 < s.α * s.τx ^ 2 := mul_pos s.α_pos (pow_pos s.τx_pos 2)
    exact lt_of_lt_of_le (by positivity) this
  have hlb : 0 < lamBar :=
    lt_of_lt_of_le (mul_pos hα (pow_pos s.τx_pos 2)) (s.lamPlus_sub_one_pos B κ hκ)
  have hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x) := fun x ↦ (hb0 x).1
  have hup : ∀ x, x ⬝ᵥ (H *ᵥ x) ≤ lamBar * sqNorm x := fun x ↦ (hb0 x).2
  have hΨ := s.PsiStar_bounds θ hn hB hκ hδ0 hδ hD1 hr hε hD2
  have hc1 := s.sandwichC1_nonneg (B := B) (r := r) hκ
  have hr0 := hr.1
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  have hΨ0 : ∀ x, 0 ≤ x ⬝ᵥ (s.PsiStar θ *ᵥ x) := fun x ↦
    le_trans (mul_nonneg (by positivity) (sqNorm_nonneg x)) (hΨ x).1
  obtain ⟨hν0, hνc, hνle⟩ := s.nuBarSq_bounds θ hlam hpos hΨ0 (fun x ↦ (hΨ x).2) hc1
  have hsle := s.sandwich_le_nuBarSq θ hlam hpos hνle
  refine ⟨⟨fun u ↦ ⟨?_, ?_⟩, hsle⟩, ⟨fun O hO ↦ ?_, hνc⟩, hν0, hνle⟩
  · obtain ⟨-, h2⟩ := sqNorm_inv_mulVec_bounds hH hlam hpos hup u
    rw [sandwich, quad_conj_inv hH]
    have h3 := (hΨ (H⁻¹ *ᵥ u)).1
    have hd : 0 < (1 + s.ω * (B + r) ^ 2) ^ 2 := by positivity
    calc s.α * s.ω / ((1 + s.ω * (B + r) ^ 2) * lamBar) ^ 2 * sqNorm u
        ≤ s.α * s.ω / ((1 + s.ω * (B + r) ^ 2) * lamBar) ^ 2 *
            (lamBar ^ 2 * sqNorm (H⁻¹ *ᵥ u)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = s.α * s.ω / (1 + s.ω * (B + r) ^ 2) ^ 2 * sqNorm (H⁻¹ *ᵥ u) := by
          field_simp
      _ ≤ _ := h3
  · obtain ⟨h1, -⟩ := sqNorm_inv_mulVec_bounds hH hlam hpos hup u
    rw [sandwich, quad_conj_inv hH]
    refine (hΨ (H⁻¹ *ᵥ u)).2.trans ?_
    have : sqNorm (H⁻¹ *ᵥ u) ≤ sqNorm u / lam ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc s.sandwichC1 B κ r * sqNorm (H⁻¹ *ᵥ u) ≤ s.sandwichC1 B κ r * (sqNorm u / lam ^ 2) :=
          mul_le_mul_of_nonneg_left this hc1
      _ = s.sandwichC1 B κ r / lam ^ 2 * sqNorm u := by ring
  · exact Real.sqrt_le_sqrt (s.nuSq_le_nuBarSq θ hn hlam hpos hsle hO)

end Scales

/-! ### The threshold for `ν ≥ 0` -/

section ThrZero

variable {w ℓ ν : ℝ}

lemma thr_zero_nu (hw : 0 < w) (hℓ : 0 ≤ ℓ) : thr w ℓ 0 = w + ℓ := by
  unfold thr
  split_ifs with h
  · have : ℓ = 0 := by
      have : (0 : ℝ) ^ 2 * w = 0 := by ring
      linarith
    subst this
    simp [Real.sq_sqrt hw.le]
  · ring

/-- `thr` is nondecreasing in `ℓ ≥ 0` for `ν ≥ 0`. -/
lemma thr_mono_ℓ (hw : 0 < w) (hν : 0 ≤ ν) {ℓ' : ℝ} (hℓ : 0 ≤ ℓ) (hll : ℓ ≤ ℓ') :
    thr w ℓ ν ≤ thr w ℓ' ν := by
  rcases hν.lt_or_eq with h | h
  · exact thr_monotoneOn_ℓ hw h hℓ (hℓ.trans hll) hll
  · subst h
    rw [thr_zero_nu hw hℓ, thr_zero_nu hw (hℓ.trans hll)]
    linarith

/-- `thr` is nondecreasing in `ν ≥ 0`. -/
lemma thr_mono_ν (hw : 0 < w) (hℓ : 0 ≤ ℓ) (hν : 0 ≤ ν) {ν' : ℝ} (hνν : ν ≤ ν') :
    thr w ℓ ν ≤ thr w ℓ ν' := by
  rcases hν.lt_or_eq with h | h
  · exact thr_monotoneOn_ν hw hℓ h (h.trans_le hνν) hνν
  · subst h
    rw [thr_zero_nu hw hℓ]
    rcases hνν.lt_or_eq with h' | h'
    · exact le_thr hw hℓ h'
    · rw [← h', thr_zero_nu hw hℓ]

/-- `thr(w, ℓ, ν) ≤ (1 + ν²)(w + ℓ)` for `ν ≥ 0`. -/
lemma thr_le_one_add (hw : 0 < w) (hℓ : 0 ≤ ℓ) (hν : 0 ≤ ν) :
    thr w ℓ ν ≤ (1 + ν ^ 2) * (w + ℓ) := by
  rcases hν.lt_or_eq with h | h
  · exact (le_min_iff.mp (thr_bounds hw hℓ h).2).1
  · subst h
    rw [thr_zero_nu hw hℓ]
    ring_nf; rfl

end ThrZero

/-! ### Condition C2 -/

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- The number `|{O' ⊆ S₀ : |O'| = |O|, Δ_{O'} ≤ Δ_O}|` of Condition C2. -/
noncomputable def omitCount (O : Finset (Fin p)) : ℕ :=
  ((θ.supp.powersetCard O.card).filter fun O' ↦ s.DeltaO θ O' ≤ s.DeltaO θ O).card

/-- Condition C2 at one `n`, with slack `ε` and the total per-variable penalty `w` in place of
`W = Λ + ½ log n`: for every nonempty `O ⊆ S₀`,
`Δ_O ≥ (1 + ε) thr(w, log |{O' ⊆ S₀ : |O'| = |O|, Δ_{O'} ≤ Δ_O}|/|O|, ν_O)`. -/
def C2At (w ε : ℝ) : Prop :=
  ∀ O : Finset (Fin p), O.Nonempty → O ⊆ θ.supp →
    (1 + ε) * thr w (Real.log (s.omitCount θ O) / O.card) (s.nu θ O) ≤ s.DeltaO θ O

/-- The uniform form `eq:C2-unif` of Condition C2 at one `n`: for every nonempty `O ⊆ S₀`,
`Δ_O ≥ (1 + ε) thr(w, |O|⁻¹ log C(|S₀|, |O|), ν_O)`. -/
def C2unifAt (w ε : ℝ) : Prop :=
  ∀ O : Finset (Fin p), O.Nonempty → O ⊆ θ.supp →
    (1 + ε) * thr w (Real.log (θ.supp.card.choose O.card) / O.card) (s.nu θ O) ≤ s.DeltaO θ O

/-- `1 ≤ |{O' ⊆ S₀ : |O'| = |O|, Δ_{O'} ≤ Δ_O}| ≤ C(|S₀|, |O|)` for `O ⊆ S₀`. -/
lemma omitCount_bounds {O : Finset (Fin p)} (hOS : O ⊆ θ.supp) :
    1 ≤ s.omitCount θ O ∧ s.omitCount θ O ≤ θ.supp.card.choose O.card := by
  refine ⟨Finset.card_pos.mpr ⟨O, Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨hOS, rfl⟩, le_rfl⟩⟩, ?_⟩
  exact (Finset.card_filter_le _ _).trans (Finset.card_powersetCard _ _).le

/-- The uniform form of C2 implies C2, at one `n` with `w > 0` and `ε ≥ -1`: there are at most
`C(|S₀|, |O|)` sets `O' ⊆ S₀` with `|O'| = |O|`, and `thr` is nondecreasing in its second
argument.

Status: proved. -/
theorem C2At_of_unif {w ε : ℝ} (hw : 0 < w) (hε : 0 ≤ 1 + ε) (h : s.C2unifAt θ w ε) :
    s.C2At θ w ε := by
  intro O hO hOS
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hε) (h O hO hOS)
  obtain ⟨h1, h2⟩ := s.omitCount_bounds θ hOS
  have h1' : (1 : ℝ) ≤ s.omitCount θ O := by exact_mod_cast h1
  have h2' : (s.omitCount θ O : ℝ) ≤ θ.supp.card.choose O.card := by exact_mod_cast h2
  have hc : (0 : ℝ) ≤ O.card := Nat.cast_nonneg _
  refine thr_mono_ℓ hw (Real.sqrt_nonneg _) (div_nonneg (Real.log_nonneg h1') hc)
    (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) h2') hc)

end Scales

/-! ### Proposition `prop:C2` -/

/-- The smallest active coefficient `min_{j ∈ S₀} |β₀ⱼ|` (`0` when `S₀ = ∅`). -/
noncomputable def Truth.betaMin {n p : ℕ} (θ : Truth n p) : ℝ := ⨅ j : θ.supp, |θ.β0 j|

lemma Truth.betaMin_le {n p : ℕ} (θ : Truth n p) {j : Fin p} (hj : j ∈ θ.supp) :
    θ.betaMin ≤ |θ.β0 j| :=
  ciInf_le (f := fun k : θ.supp ↦ |θ.β0 k|) ⟨0, by rintro _ ⟨k, rfl⟩; exact abs_nonneg _⟩
    (⟨j, hj⟩ : θ.supp)

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- The constant `C = 1 + 2(1 + ωB²)c₁/(ε₀ατ_x²)` of Proposition `prop:C2`, with
`c₁ = sandwichC1 B κ r`. -/
noncomputable def propC2C (B κ ε₀ r : ℝ) : ℝ :=
  1 + 2 * (1 + s.ω * B ^ 2) * s.sandwichC1 B κ r / (ε₀ * s.α * s.τx ^ 2)

/-- `‖β⋆_O‖² ≥ |O|(min_{j ∈ S₀}|β₀ⱼ| - h_D)₊²` for `O ⊆ S₀`, given `‖β⋆ - β_{0,S₀}‖ ≤ h`. -/
lemma sqNorm_betaStarO_ge {O : Finset (Fin p)} (hOS : O ⊆ θ.supp) {h : ℝ}
    (hd : √(sqNorm (s.betaStar θ - restr θ.supp θ.β0)) ≤ h) :
    O.card * max (θ.betaMin - h) 0 ^ 2 ≤ sqNorm (s.betaStarO θ O) := by
  set m := max (θ.betaMin - h) 0
  have hm0 : 0 ≤ m := le_max_right _ _
  have hk : ∀ k : {k : θ.supp // (k : Fin p) ∈ O}, m ^ 2 ≤ s.betaStarO θ O k ^ 2 := by
    intro k
    have h1 : |s.betaStar θ k.1 - θ.β0 k.1| ≤ h := by
      refine le_trans (Real.abs_le_sqrt ?_) hd
      exact Finset.single_le_sum (f := fun i ↦ (s.betaStar θ - restr θ.supp θ.β0) i ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ k.1)
    have h2 := θ.betaMin_le k.1.2
    have h3 : m ≤ |s.betaStar θ k.1| := by
      refine max_le ?_ (abs_nonneg _)
      have := abs_sub_abs_le_abs_sub (θ.β0 k.1) (s.betaStar θ k.1)
      rw [abs_sub_comm] at this
      linarith
    have := pow_le_pow_left₀ hm0 h3 2
    rwa [sq_abs] at this
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hk k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hc : Fintype.card {k : θ.supp // (k : Fin p) ∈ O} = O.card := by
    rw [Fintype.card_congr (subEqv hOS), Fintype.card_coe]
  rw [hc] at hsum
  exact hsum

/-- Proposition `prop:C2` (A primitive form of the omission rate), at a fixed `n ≥ 1`. Assume
A1 at this `n` (`|S₀| ≤ s̄`), C1, D1 and D2 (with the radius condition and `ε₀ > 0`, as in
`identification`), and `w > 0` (the paper's `W = Λ + ½ log n`). Then for every nonempty
`O ⊆ S₀`:
`Δ_O ≥ ½λ_D n(min_{j ∈ S₀}|β₀ⱼ| - h_D)₊²` and
`thr(w, |O|⁻¹ log C(|S₀|, |O|), ν_O) ≤ thr(w, log |S₀|, ν̄) ≤ C(w + log |S₀|)` with
`C = 1 + 2(1 + ωB²)c₁/(ε₀ατ_x²)` (`propC2C`). Consequently, for `ε ≥ 0`, the uniform form of C2
and C2 hold at this `n` whenever `½λ_D n(min|β₀ⱼ| - h_D)₊² ≥ (1 + ε)thr(w, log |S₀|, ν̄)`, and in
particular whenever `½λ_D n(min|β₀ⱼ| - h_D)₊² ≥ (1 + ε)C(w + log |S₀|)`.

Status: proved. -/
theorem prop_C2 (hn : 0 < n) {sbar : ℕ} {B κ δ ε₀ r : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hr : s.RadiusCond B r) (hε : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r)
    (hA1 : θ.supp.card ≤ sbar) {w : ℝ} (hw : 0 < w) :
    (∀ O : Finset (Fin p), O.Nonempty → O ⊆ θ.supp →
      s.lamD θ B κ δ r * n * max (θ.betaMin - s.hD θ B κ δ r) 0 ^ 2 / 2 ≤ s.DeltaO θ O ∧
      thr w (Real.log (θ.supp.card.choose O.card) / O.card) (s.nu θ O) ≤
        thr w (Real.log θ.supp.card) (s.nuBar θ) ∧
      thr w (Real.log θ.supp.card) (s.nuBar θ) ≤
        s.propC2C B κ ε₀ r * (w + Real.log θ.supp.card)) ∧
    (∀ ε : ℝ, 0 ≤ ε → (1 + ε) * thr w (Real.log θ.supp.card) (s.nuBar θ) ≤
        s.lamD θ B κ δ r * n * max (θ.betaMin - s.hD θ B κ δ r) 0 ^ 2 / 2 →
      s.C2unifAt θ w ε ∧ s.C2At θ w ε) ∧
    (∀ ε : ℝ, 0 ≤ ε → (1 + ε) * (s.propC2C B κ ε₀ r * (w + Real.log θ.supp.card)) ≤
        s.lamD θ B κ δ r * n * max (θ.betaMin - s.hD θ B κ δ r) 0 ^ 2 / 2 →
      s.C2unifAt θ w ε ∧ s.C2At θ w ε) := by
  obtain ⟨⟨-, -, hdist, -⟩, -, -⟩ := s.identification θ hn hB hκ hδ0 hδ hD1 hr hε hD2
  obtain ⟨⟨-, -⟩, ⟨hνO, hνc⟩, hν0, -⟩ := s.sandwich_lemma θ hn hB hκ hδ0 hδ hD1 hr hε hD2
  set lam := s.lamD θ B κ δ r
  set m := max (θ.betaMin - s.hD θ B κ δ r) 0
  have hα := s.α_pos
  have hω := s.ω_pos
  have ha : 0 < s.α * s.τx ^ 2 := mul_pos hα (pow_pos s.τx_pos 2)
  have hlam : 0 < lam := lt_of_lt_of_le (by positivity) hD2.2.1
  have hl0 : 0 ≤ Real.log θ.supp.card := Real.log_natCast_nonneg _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- the three displays
  have hgap : ∀ O : Finset (Fin p), O.Nonempty → O ⊆ θ.supp →
      lam * n * m ^ 2 / 2 ≤ s.DeltaO θ O := by
    intro O hO hOS
    have hcard : θ.supp.card - O.card + (∅ : Finset (Fin p)).card ≤ sbar := by
      rw [Finset.card_empty]; omega
    have h1 := (s.omission θ hn hB hκ hδ0 hδ hD1 hr hε hD2 hO hOS
      (Finset.disjoint_empty_right _) hcard).2.2.2.2
    have h2 := s.sqNorm_betaStarO_ge θ hOS hdist
    have hc : (0 : ℝ) < O.card := by exact_mod_cast hO.card_pos
    refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ lam * n)
    nlinarith
  have hthr1 : ∀ O : Finset (Fin p), O.Nonempty → O ⊆ θ.supp →
      thr w (Real.log (θ.supp.card.choose O.card) / O.card) (s.nu θ O) ≤
        thr w (Real.log θ.supp.card) (s.nuBar θ) := by
    intro O hO hOS
    have hc : (0 : ℝ) < O.card := by exact_mod_cast hO.card_pos
    have hk : O.card ≤ θ.supp.card := Finset.card_le_card hOS
    have hC1 : (1 : ℝ) ≤ θ.supp.card.choose O.card := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hk).ne'
    have hC2 : ((θ.supp.card.choose O.card : ℕ) : ℝ) ≤ (θ.supp.card : ℝ) ^ O.card := by
      exact_mod_cast Nat.choose_le_pow _ _
    have hℓ0 : 0 ≤ Real.log (θ.supp.card.choose O.card) / O.card :=
      div_nonneg (Real.log_nonneg hC1) hc.le
    have hℓ : Real.log (θ.supp.card.choose O.card) / O.card ≤ Real.log θ.supp.card := by
      rw [div_le_iff₀ hc]
      calc Real.log (θ.supp.card.choose O.card) ≤ Real.log ((θ.supp.card : ℝ) ^ O.card) :=
            Real.log_le_log (by linarith) hC2
        _ = Real.log θ.supp.card * O.card := by rw [Real.log_pow]; ring
    exact (thr_mono_ℓ hw (Real.sqrt_nonneg _) hℓ0 hℓ).trans
      (thr_mono_ν hw hl0 (Real.sqrt_nonneg _) (hνO O hO))
  have hthr2 : thr w (Real.log θ.supp.card) (s.nuBar θ) ≤
      s.propC2C B κ ε₀ r * (w + Real.log θ.supp.card) := by
    refine (thr_le_one_add hw hl0 (Real.sqrt_nonneg _)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [Real.sq_sqrt hν0, propC2C]
    have hc1 := s.sandwichC1_nonneg (B := B) (r := r) hκ
    have hden : 0 < ε₀ * (s.α * s.τx ^ 2) / (2 * (1 + s.ω * B ^ 2)) := by positivity
    have : s.sandwichC1 B κ r / lam ≤
        s.sandwichC1 B κ r / (ε₀ * (s.α * s.τx ^ 2) / (2 * (1 + s.ω * B ^ 2))) :=
      div_le_div_of_nonneg_left hc1 hden hD2.2.1
    have e : s.sandwichC1 B κ r / (ε₀ * (s.α * s.τx ^ 2) / (2 * (1 + s.ω * B ^ 2))) =
        2 * (1 + s.ω * B ^ 2) * s.sandwichC1 B κ r / (ε₀ * s.α * s.τx ^ 2) := by
      field_simp
    linarith
  have hcons : ∀ ε : ℝ, 0 ≤ ε → (1 + ε) * thr w (Real.log θ.supp.card) (s.nuBar θ) ≤
      lam * n * m ^ 2 / 2 → s.C2unifAt θ w ε ∧ s.C2At θ w ε := by
    intro ε hε0 hsuf
    have hu : s.C2unifAt θ w ε := fun O hO hOS ↦
      ((mul_le_mul_of_nonneg_left (hthr1 O hO hOS) (by linarith)).trans hsuf).trans
        (hgap O hO hOS)
    exact ⟨hu, s.C2At_of_unif θ hw (by linarith) hu⟩
  refine ⟨fun O hO hOS ↦ ⟨hgap O hO hOS, hthr1 O hO hOS, hthr2⟩, hcons, fun ε hε0 hsuf ↦ ?_⟩
  exact hcons ε hε0 ((mul_le_mul_of_nonneg_left hthr2 (by linarith)).trans hsuf)

end Scales

/-! ### Scalar algebra for the calibrated block -/

section CalScalar

/-- The comparison of `ν_{{j}}²` with `ψ_⊥/(v h_⊥)`, the identity `appC:eq:nu-perp` written with
`β_j² = ζ‖β⋆‖²`. -/
lemma nu_perp_identity {v hp hpar ψp ψpar cH cΨ N bj2 : ℝ} (hv : v ≠ 0) (hp0 : hp ≠ 0)
    (hN : N ≠ 0) (hH : hpar = hp + cH * N) (hψ : ψpar = ψp - cΨ * N) (hpar0 : hpar ≠ 0)
    (hden : hp + cH * (N - bj2) ≠ 0) :
    (ψp / hp ^ 2 + (ψpar / hpar ^ 2 - ψp / hp ^ 2) / N * bj2) /
        (v / hp + (v / hpar - v / hp) / N * bj2) - ψp / (v * hp) =
      -(bj2 * (hp * cΨ + cH * ψp)) / (v * hpar * (hp + cH * (N - bj2))) := by
  have e2 : v / hp + (v / hpar - v / hp) / N * bj2 =
      v * (hp + cH * (N - bj2)) / (hp * hpar) := by
    rw [hH] at hpar0 ⊢; field_simp; ring
  have e1 : ψp / hp ^ 2 + (ψpar / hpar ^ 2 - ψp / hp ^ 2) / N * bj2 =
      (ψp * hpar ^ 2 * (N - bj2) + ψpar * hp ^ 2 * bj2) / (hp ^ 2 * hpar ^ 2 * N) := by
    field_simp; ring
  rw [e1, e2]
  rw [hψ]
  rw [hH] at hpar0 ⊢
  field_simp
  ring

/-- The scalar bounds of the proof of `appC:prop:calibrated`. With `ω = (1 - α)T`,
`v = 1 + ωy²`, `R = 1 + αωy² + T(x - αy)²`, `d = αω + ω(v - R)/v + ve/S'` and
`α²T + d ≥ ε₀αT`, for `0 ≤ x ≤ B`, `0 ≤ y ≤ B/ε₀`, `|y - x| ≤ Ke`, `0 ≤ e`:
`|d - αω| ≤ C_d e` and `|ψ_⊥/(v h_⊥) - V(x²)| ≤ C_7 e`, with `h_⊥ = α²T + d`,
`ψ_⊥ = α²T(1 + αωy²) + αωR` and `V(x²) = {1 + ω(1 - α + α²)x²}/(1 + ωx²)`. -/
lemma calib_scalar {α ω T S' ε₀ B x y e K v R d : ℝ} (hα : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hωT : ω = (1 - α) * T) (hS' : 0 < S') (hε : 0 < ε₀) (hB : 0 ≤ B) (hx : 0 ≤ x)
    (hxB : x ≤ B) (hy : 0 ≤ y) (hyY : y ≤ B / ε₀) (he : 0 ≤ e) (hK : 0 ≤ K)
    (hd : |y - x| ≤ K * e) (hv : v = 1 + ω * y ^ 2)
    (hR : R = 1 + α * ω * y ^ 2 + T * (x - α * y) ^ 2)
    (hdS : d = α * ω + ω * (v - R) / v + v * e / S') (hperp : ε₀ * (α * T) ≤ α ^ 2 * T + d) :
    |d - α * ω| ≤ (ω * T * K * (B + B / ε₀) + (1 + ω * (B / ε₀) ^ 2) / S') * e ∧
    |(α ^ 2 * T * (1 + α * ω * y ^ 2) + α * ω * R) / (v * (α ^ 2 * T + d)) -
        (1 + ω * (1 - α + α ^ 2) * x ^ 2) / (1 + ω * x ^ 2)| ≤
      ((α ^ 3 * ω * T + α * ω * (T + ω)) * K * (B + B / ε₀) / (ε₀ * (α * T)) +
        (α ^ 2 * T * (1 + α * ω * B ^ 2) + α * ω * (1 + ω * B ^ 2)) *
          (ω * K * (B + B / ε₀) * (α * T) + (1 + ω * (B / ε₀) ^ 2) *
            (ω * T * K * (B + B / ε₀) + (1 + ω * (B / ε₀) ^ 2) / S')) /
          (ε₀ * (α * T) * (α * T))) * e := by
  have hω : 0 < ω := by rw [hωT]; exact mul_pos (by linarith) hT
  set Y := B / ε₀
  set Sm := B + Y with hSm
  have hY0 : 0 ≤ Y := div_nonneg hB hε.le
  have hxy : x + y ≤ Sm := by linarith
  have hv1 : 1 ≤ v := by
    have := mul_nonneg hω.le (sq_nonneg y); rw [hv]; linarith
  have hvY : v ≤ 1 + ω * Y ^ 2 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyY 2) hω.le
    rw [hv]; linarith
  have hv0 : 0 < v := by linarith
  -- `v - R`
  have hvR : v - R = T * (y - x) * ((1 - 2 * α) * y + x) := by
    rw [hv, hR, hωT]; ring
  have hlin : |(1 - 2 * α) * y + x| ≤ Sm := by
    have h1 : 0 ≤ α * y := by positivity
    have h2 : 0 ≤ (1 - α) * y := mul_nonneg (by linarith) hy
    rw [abs_le]; constructor <;> linarith
  have hdK : |y - x| * |(1 - 2 * α) * y + x| ≤ K * e * Sm :=
    mul_le_mul hd hlin (abs_nonneg _) (by positivity)
  have hvRb : |v - R| ≤ T * (K * e * Sm) := by
    rw [hvR, abs_mul, abs_mul, abs_of_pos hT, mul_assoc]
    exact mul_le_mul_of_nonneg_left hdK hT.le
  -- `d - αω`
  have hdd : d - α * ω = ω * (v - R) / v + v * e / S' := by rw [hdS]; ring
  have hdb : |d - α * ω| ≤ (ω * T * K * Sm + (1 + ω * Y ^ 2) / S') * e := by
    rw [hdd]
    refine (abs_add_le _ _).trans ?_
    have h1 : |ω * (v - R) / v| ≤ ω * T * K * Sm * e := by
      rw [abs_div, abs_mul, abs_of_pos hω, abs_of_pos hv0, div_le_iff₀ hv0]
      have : ω * |v - R| ≤ ω * (T * (K * e * Sm)) := mul_le_mul_of_nonneg_left hvRb hω.le
      have h0 : 0 ≤ ω * T * K * Sm * e := by
        have : 0 ≤ Sm := by linarith
        positivity
      have := le_mul_of_one_le_right h0 hv1
      linarith
    have h2 : |v * e / S'| ≤ (1 + ω * Y ^ 2) / S' * e := by
      rw [abs_of_nonneg (by positivity)]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvY he) hS'.le
    linarith
  refine ⟨hdb, ?_⟩
  -- the comparison of `ψ_⊥/(v h_⊥)` with its matched value
  set Cd := ω * T * K * Sm + (1 + ω * Y ^ 2) / S'
  have hSm0 : 0 ≤ Sm := by linarith
  have hCd : 0 ≤ Cd := by positivity
  set v0 := 1 + ω * x ^ 2
  have hv01 : 1 ≤ v0 := by have := mul_nonneg hω.le (sq_nonneg x); linarith
  have hyx2 : |y ^ 2 - x ^ 2| ≤ K * e * Sm := by
    rw [show y ^ 2 - x ^ 2 = (y - x) * (y + x) by ring, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ y + x)]
    exact mul_le_mul hd (by linarith) (by linarith) (by positivity)
  have hvv0 : v - v0 = ω * (y ^ 2 - x ^ 2) := by rw [hv]; ring
  have hvv0b : |v - v0| ≤ ω * (K * e * Sm) := by
    rw [hvv0, abs_mul, abs_of_pos hω]; exact mul_le_mul_of_nonneg_left hyx2 hω.le
  have hRv0b : |R - v0| ≤ (T + ω) * (K * e * Sm) := by
    have : R - v0 = -(v - R) + (v - v0) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]; linarith
  set A := α ^ 2 * T * (1 + α * ω * y ^ 2) + α * ω * R
  set A0 := α ^ 2 * T * (1 + α * ω * x ^ 2) + α * ω * v0
  set D := v * (α ^ 2 * T + d)
  set D0 := v0 * (α * T)
  have hAA : A - A0 = α ^ 3 * ω * T * (y ^ 2 - x ^ 2) + α * ω * (R - v0) := by ring
  have hAAb : |A - A0| ≤ (α ^ 3 * ω * T + α * ω * (T + ω)) * K * Sm * e := by
    rw [hAA]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (α ^ 3 * ω * T), abs_mul (α * ω),
      abs_of_pos (by positivity : (0 : ℝ) < α ^ 3 * ω * T),
      abs_of_pos (by positivity : (0 : ℝ) < α * ω)]
    have h1 := mul_le_mul_of_nonneg_left hyx2 (by positivity : (0 : ℝ) ≤ α ^ 3 * ω * T)
    have h2 := mul_le_mul_of_nonneg_left hRv0b (by positivity : (0 : ℝ) ≤ α * ω)
    linarith
  have hid : α ^ 2 * T + α * ω = α * T := by rw [hωT]; ring
  have hDD : D - D0 = (v - v0) * (α * T) + v * (d - α * ω) := by
    simp only [D, D0]; rw [← hid]; ring
  have hDDb : |D - D0| ≤ (ω * K * Sm * (α * T) + (1 + ω * Y ^ 2) * Cd) * e := by
    rw [hDD]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (v - v0), abs_mul v, abs_of_pos (by positivity : (0 : ℝ) < α * T),
      abs_of_pos hv0]
    have h1 := mul_le_mul_of_nonneg_right hvv0b (by positivity : (0 : ℝ) ≤ α * T)
    have h2 := mul_le_mul hvY hdb (abs_nonneg _) (by positivity)
    linarith
  have hD : ε₀ * (α * T) ≤ D := by
    have := mul_le_mul hv1 hperp (by positivity) hv0.le
    simp only [D]; linarith
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hD0 : α * T ≤ D0 := by
    have := mul_le_mul_of_nonneg_right hv01 (by positivity : (0 : ℝ) ≤ α * T)
    simp only [D0]; linarith
  have hD0pos : 0 < D0 := lt_of_lt_of_le (by positivity) hD0
  have hA0 : 0 ≤ A0 := by positivity
  have hA0B : A0 ≤ α ^ 2 * T * (1 + α * ω * B ^ 2) + α * ω * (1 + ω * B ^ 2) := by
    have hx2 : x ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hx hxB 2
    have h1 : α * ω * x ^ 2 ≤ α * ω * B ^ 2 := mul_le_mul_of_nonneg_left hx2 (by positivity)
    have h2 : ω * x ^ 2 ≤ ω * B ^ 2 := mul_le_mul_of_nonneg_left hx2 hω.le
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ α ^ 2 * T)
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ α * ω)
    simp only [A0, v0]; linarith
  have hV : (1 + ω * (1 - α + α ^ 2) * x ^ 2) / (1 + ω * x ^ 2) = A0 / D0 := by
    have hv0' : (0 : ℝ) < 1 + ω * x ^ 2 := by linarith
    rw [div_eq_div_iff hv0'.ne' hD0pos.ne']
    simp only [A0, D0, v0]
    rw [hωT]; ring
  rw [hV]
  have hsplit : A / D - A0 / D0 = (A - A0) / D + A0 * (D0 - D) / (D * D0) := by
    field_simp; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have t1 : |(A - A0) / D| ≤ (α ^ 3 * ω * T + α * ω * (T + ω)) * K * Sm * e / (ε₀ * (α * T)) := by
    rw [abs_div, abs_of_pos hDpos]
    exact div_le_div₀ (by positivity) hAAb (by positivity) hD
  have t2 : |A0 * (D0 - D) / (D * D0)| ≤
      (α ^ 2 * T * (1 + α * ω * B ^ 2) + α * ω * (1 + ω * B ^ 2)) *
        ((ω * K * Sm * (α * T) + (1 + ω * Y ^ 2) * Cd) * e) / (ε₀ * (α * T) * (α * T)) := by
    rw [abs_div, abs_mul, abs_of_nonneg hA0, abs_of_pos (mul_pos hDpos hD0pos), abs_sub_comm]
    exact div_le_div₀ (by positivity) (mul_le_mul hA0B hDDb (abs_nonneg _) (by positivity))
      (by positivity) (mul_le_mul hD hD0 (by positivity) hDpos.le)
  have e1 : (α ^ 3 * ω * T + α * ω * (T + ω)) * K * Sm * e / (ε₀ * (α * T)) =
      (α ^ 3 * ω * T + α * ω * (T + ω)) * K * Sm / (ε₀ * (α * T)) * e := by ring
  have e2 : (α ^ 2 * T * (1 + α * ω * B ^ 2) + α * ω * (1 + ω * B ^ 2)) *
        ((ω * K * Sm * (α * T) + (1 + ω * Y ^ 2) * Cd) * e) / (ε₀ * (α * T) * (α * T)) =
      (α ^ 2 * T * (1 + α * ω * B ^ 2) + α * ω * (1 + ω * B ^ 2)) *
        (ω * K * Sm * (α * T) + (1 + ω * Y ^ 2) * Cd) / (ε₀ * (α * T) * (α * T)) * e := by ring
  rw [e1] at t1
  rw [e2] at t2
  linarith

lemma eigMat_of_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → ℝ} (hN : sqNorm β ≠ 0)
    {v a c : ℝ} (hv : v ≠ 0) {H : Matrix ι ι ℝ}
    (h : v • H = a • (1 : Matrix ι ι ℝ) + c • vecMulVec β β) :
    H = eigMat β (a / v) ((a + c * sqNorm β) / v) := by
  have e1 : H = v⁻¹ • (v • H) := by rw [smul_smul, inv_mul_cancel₀ hv, one_smul]
  rw [e1, h]
  ext i k
  simp only [eigMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

lemma eigMat_of_psi {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → ℝ} (hN : sqNorm β ≠ 0)
    {w : ℝ} (hw : w ≠ 0) (a T c k : ℝ) :
    (1 / w) • (a • (T • (1 : Matrix ι ι ℝ)) + c • (1 - k • vecMulVec β β)) =
      eigMat β ((a * T + c) / w) ((a * T + c - c * k * sqNorm β) / w) := by
  ext i j
  simp only [eigMat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The bound on `ν_{{j}}² - ψ_⊥/(v h_⊥)` from `appC:eq:nu-perp`: with `h_∥ = h_⊥ + c_H N`,
`ψ_∥ = ψ_⊥ - c_Ψ N`, `0 ≤ β_j² ≤ N`, `v ≥ 1`, `h_⊥ ≥ m > 0` and the stated bounds on
`c_Ψ, c_H, ψ_⊥`, the difference is at most `β₀ⱼ²(c̄_Ψ/m + c̄_H ψ̄/m²)/ε₀²` when
`β_j² ≤ β₀ⱼ²/ε₀²`. -/
lemma calib_nu_scalar {v hp cH cΨ ψp N bj2 b0j2 ε₀ m cΨm cHm Ψm : ℝ} (hv1 : 1 ≤ v) (hm : 0 < m)
    (hpm : m ≤ hp) (hcH0 : 0 ≤ cH) (hN : 0 < N) (hb0 : 0 ≤ bj2) (hbN : bj2 ≤ N)
    (hb : bj2 ≤ b0j2 / ε₀ ^ 2) (hcΨ0 : 0 ≤ cΨ) (hcΨ : cΨ ≤ cΨm) (hψ0 : 0 ≤ ψp)
    (hψ : ψp ≤ Ψm) (hcH : cH ≤ cHm) :
    |(ψp / hp ^ 2 + ((ψp - cΨ * N) / (hp + cH * N) ^ 2 - ψp / hp ^ 2) / N * bj2) /
        (v / hp + (v / (hp + cH * N) - v / hp) / N * bj2) - ψp / (v * hp)| ≤
      (cΨm / m + cHm * Ψm / m ^ 2) / ε₀ ^ 2 * b0j2 := by
  have hp0 : 0 < hp := lt_of_lt_of_le hm hpm
  have hv0 : 0 < v := by linarith
  have hpar : hp ≤ hp + cH * N := by have := mul_nonneg hcH0 hN.le; linarith
  have hpar0 : 0 < hp + cH * N := lt_of_lt_of_le hp0 hpar
  have hden : 0 < hp + cH * (N - bj2) := by
    have := mul_nonneg hcH0 (sub_nonneg.mpr hbN); linarith
  rw [nu_perp_identity hv0.ne' hp0.ne' hN.ne' rfl rfl hpar0.ne' hden.ne']
  have hX : 0 ≤ bj2 * (hp * cΨ + cH * ψp) := by positivity
  have hY : 0 < v * (hp + cH * N) * (hp + cH * (N - bj2)) := by positivity
  rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg hX hY.le)]
  have hYge : hp * hp ≤ v * (hp + cH * N) * (hp + cH * (N - bj2)) := by
    have h1 : hp ≤ v * (hp + cH * N) := hpar.trans (le_mul_of_one_le_left hpar0.le hv1)
    exact mul_le_mul h1 (by have := mul_nonneg hcH0 (sub_nonneg.mpr hbN); linarith) hp0.le
      (by positivity)
  have hM : (hp * cΨ + cH * ψp) / (hp * hp) ≤ cΨm / m + cHm * Ψm / m ^ 2 := by
    have e : (hp * cΨ + cH * ψp) / (hp * hp) = cΨ / hp + cH * ψp / (hp * hp) := by
      field_simp
    rw [e]
    refine add_le_add (div_le_div₀ (hcΨ0.trans hcΨ) hcΨ hm hpm) ?_
    rw [sq]
    exact div_le_div₀ (mul_nonneg (hcH0.trans hcH) (hψ0.trans hψ))
      (mul_le_mul hcH hψ hψ0 (hcH0.trans hcH)) (mul_pos hm hm) (mul_le_mul hpm hpm hm.le hp0.le)
  have hM0 : 0 ≤ cΨm / m + cHm * Ψm / m ^ 2 := le_trans (by positivity) hM
  calc bj2 * (hp * cΨ + cH * ψp) / (v * (hp + cH * N) * (hp + cH * (N - bj2)))
      ≤ bj2 * (hp * cΨ + cH * ψp) / (hp * hp) :=
        div_le_div_of_nonneg_left hX (by positivity) hYge
    _ = bj2 * ((hp * cΨ + cH * ψp) / (hp * hp)) := by ring
    _ ≤ b0j2 / ε₀ ^ 2 * (cΨm / m + cHm * Ψm / m ^ 2) :=
        mul_le_mul hb hM (by positivity) (hb0.trans hb)
    _ = (cΨm / m + cHm * Ψm / m ^ 2) / ε₀ ^ 2 * b0j2 := by ring

end CalScalar

/-! ### Proposition `appC:prop:calibrated` at a fixed `n` -/

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- The value `V(x) = {1 + ω(1 - α + α²)x}/(1 + ωx)`, evaluated at `x = ‖β₀‖²` in
Proposition `appC:prop:calibrated`. -/
noncomputable def calVal (x : ℝ) : ℝ := (1 + s.ω * (1 - s.α + s.α ^ 2) * x) / (1 + s.ω * x)

/-- `K = 2B(1 + ωB²)/(σ²τ_β²ε₀ατ_x²)`, with `h_D ≤ K/n` in a calibrated active block. -/
noncomputable def calibK (B ε₀ : ℝ) : ℝ :=
  2 * B * (1 + s.ω * B ^ 2) / (s.σ ^ 2 * s.τβ ^ 2 * (ε₀ * (s.α * s.τx ^ 2)))

/-- The constant of `|d⋆ - αω| ≤ C_d/n`. -/
noncomputable def calibCd (B ε₀ : ℝ) : ℝ :=
  s.ω * s.τx ^ 2 * s.calibK B ε₀ * (B + B / ε₀) + (1 + s.ω * (B / ε₀) ^ 2) / (s.σ ^ 2 * s.τβ ^ 2)

/-- The constant of the `1/n` term in the bound on `ν_{{j}}²`. -/
noncomputable def calibC7 (B ε₀ : ℝ) : ℝ :=
  (s.α ^ 3 * s.ω * s.τx ^ 2 + s.α * s.ω * (s.τx ^ 2 + s.ω)) * s.calibK B ε₀ * (B + B / ε₀) /
      (ε₀ * (s.α * s.τx ^ 2)) +
    (s.α ^ 2 * s.τx ^ 2 * (1 + s.α * s.ω * B ^ 2) + s.α * s.ω * (1 + s.ω * B ^ 2)) *
      (s.ω * s.calibK B ε₀ * (B + B / ε₀) * (s.α * s.τx ^ 2) +
        (1 + s.ω * (B / ε₀) ^ 2) * s.calibCd B ε₀) /
      (ε₀ * (s.α * s.τx ^ 2) * (s.α * s.τx ^ 2))

/-- The bound `1 + αω(B/ε₀)² + τ_x²(B + αB/ε₀)²` on `E₀[r_{S₀}](β⋆)`. -/
noncomputable def calibR (B ε₀ : ℝ) : ℝ :=
  1 + s.α * s.ω * (B / ε₀) ^ 2 + s.τx ^ 2 * (B + s.α * (B / ε₀)) ^ 2

/-- The constant of the `β₀ⱼ²` term in the bound on `ν_{{j}}²`. -/
noncomputable def calibCnu (B ε₀ : ℝ) : ℝ :=
  (s.α ^ 2 * s.ω ^ 2 * s.calibR B ε₀ / (ε₀ * (s.α * s.τx ^ 2)) +
    (2 * s.ω ^ 2 + 4 * s.ω / (s.σ ^ 2 * s.τβ ^ 2)) *
      (s.α ^ 2 * s.τx ^ 2 * (1 + s.α * s.ω * (B / ε₀) ^ 2) + s.α * s.ω * s.calibR B ε₀) /
      (ε₀ * (s.α * s.τx ^ 2)) ^ 2) / ε₀ ^ 2

/-- The constant `C = C_d + C_ν + C_7` of Proposition `appC:prop:calibrated`; it depends only on
`σ, τ_x, τ_z, τ_β`, `B` and `ε₀`. -/
noncomputable def calibC (B ε₀ : ℝ) : ℝ := s.calibCd B ε₀ + s.calibCnu B ε₀ + s.calibC7 B ε₀

lemma calib_nonneg {B ε₀ : ℝ} (hB : 0 ≤ B) (hε : 0 < ε₀) :
    0 ≤ s.calibK B ε₀ ∧ 0 ≤ s.calibCd B ε₀ ∧ 0 ≤ s.calibCnu B ε₀ ∧ 0 ≤ s.calibC7 B ε₀ := by
  have hα := s.α_pos
  have hω := s.ω_pos
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  have hx := s.τx_pos
  have hK : 0 ≤ s.calibK B ε₀ := by unfold calibK; positivity
  have hCd : 0 ≤ s.calibCd B ε₀ := by unfold calibCd; positivity
  have hR : 0 ≤ s.calibR B ε₀ := by unfold calibR; positivity
  refine ⟨hK, hCd, ?_, ?_⟩
  · unfold calibCnu; positivity
  · unfold calibC7; positivity

/-- Proposition `appC:prop:calibrated` (Variance ratios in a calibrated active block), at a fixed
`n ≥ 1`. Assume the hypotheses of `identification` (C1, D1, the radius condition, `ε₀ > 0`, D2),
D3, and `G_{S₀} = τ_x²I`. Then `β⋆ = θ⋆β_{0,S₀}` with `θ⋆ ∈ (0, 1/ε₀]`, `|d⋆ - αω| ≤ C/n`, and
for every `j ∈ S₀`, `|ν_{{j}}² - V(‖β₀‖²)| ≤ C(β₀ⱼ² + 1/n)` with
`V(x) = {1 + ω(1 - α + α²)x}/(1 + ωx)` (`calVal`) and `C = calibC B ε₀`, which depends only
on the scales, `B` and `ε₀`.

Status: proved. -/
theorem calibrated_fixed (hn : 0 < n) {sbar : ℕ} {B κ δ ε₀ r r₃ : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hr : s.RadiusCond B r) (hε : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r)
    (hD3 : s.D3 θ B κ ε₀ δ r r₃)
    (hG : θ.Gblk s θ.supp θ.supp = s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ)) :
    (∃ t : ℝ, 0 < t ∧ t ≤ 1 / ε₀ ∧ s.betaStar θ = t • restr θ.supp θ.β0) ∧
    |s.dStar θ - s.α * s.ω| ≤ s.calibC B ε₀ / n ∧
    ∀ j : θ.supp, |s.nuSq θ {(j : Fin p)} - s.calVal (sqNorm θ.β0)| ≤
      s.calibC B ε₀ * (θ.β0 j ^ 2 + 1 / n) := by
  have hα := s.α_pos
  have hα1 := s.α_lt_one
  have hω := s.ω_pos
  have hT : 0 < s.τx ^ 2 := pow_pos s.τx_pos 2
  have hωT : s.ω = (1 - s.α) * s.τx ^ 2 := s.identities.2.2
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  have hS' : 0 < s.σ ^ 2 * s.τβ ^ 2 := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  have hm : 0 < ε₀ * (s.α * s.τx ^ 2) := by positivity
  obtain ⟨hK0, hCd0, hCnu0, hC70⟩ := s.calib_nonneg hB0 hε
  obtain ⟨⟨-, -, hdist, -⟩, -, -⟩ := s.identification θ hn hB hκ hδ0 hδ hD1 hr hε hD2
  obtain ⟨-, hvc, -⟩ := s.varcurv_star θ hn hB hκ hδ0 hδ hD1 hr hε hD2 hD3
  obtain ⟨hHid, hHb⟩ := s.identities_c θ hn hB hκ hδ0 hδ hD1 hr hε hD2
  have hb := s.identities_b θ hn
  have hlam : 0 < s.lamD θ B κ δ r := lt_of_lt_of_le (by positivity) hD2.2.1
  have hdS_def : s.dStar θ = s.α * s.ω + s.ω * ((1 - s.α) * s.ω * sqNorm (s.betaStar θ)
      - s.qStar θ) / s.v (s.betaStar θ) + s.v (s.betaStar θ) / (n * s.σ ^ 2 * s.τβ ^ 2) := rfl
  have hq_def : s.qStar θ = s.τx ^ 2 * sqNorm (restr θ.supp θ.β0 - s.α • s.betaStar θ) := by
    rw [qStar, hG, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← sqNorm_eq_dot]
  have hcal : s.calErr θ = 0 := by
    have : θ.AU s θ.supp = 0 := by rw [Truth.AU, hG, sub_self]
    rw [calErr, this, zero_mulVec]; simp [sqNorm]
  have hv1 : 1 ≤ s.v (s.betaStar θ) := s.one_le_v _
  have hv0 : 0 < s.v (s.betaStar θ) := by linarith
  -- `h_⊥ = α²τ_x² + d⋆ ≥ ε₀ατ_x²`
  obtain ⟨hp, hp_def⟩ : ∃ h : ℝ, h = s.α ^ 2 * s.τx ^ 2 + s.dStar θ := ⟨_, rfl⟩
  have hperp : ε₀ * (s.α * s.τx ^ 2) ≤ hp := by
    have h1 : 0 ≤ s.α ^ 2 * δ := by positivity
    have h2 : 0 ≤ s.v (s.betaStar θ) / (n * s.σ ^ 2 * s.τβ ^ 2) := by positivity
    rw [hp_def, hdS_def]
    linarith
  have hp0 : 0 < hp := lt_of_lt_of_le hm hperp
  -- `β⋆ = θ⋆β_{0,S₀}`
  rw [hG] at hb
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = s.α * s.τx ^ 2 / hp := ⟨_, rfl⟩
  have hβ : s.betaStar θ = t • restr θ.supp θ.β0 := by
    funext i
    have hi := congrFun hb i
    simp only [Pi.smul_apply, smul_mulVec, one_mulVec, Pi.sub_apply, smul_eq_mul] at hi ⊢
    rw [ht_def, div_mul_eq_mul_div, eq_div_iff hp0.ne', hp_def]
    linear_combination -hi
  have ht0 : 0 < t := by rw [ht_def]; positivity
  have ht1 : t ≤ 1 / ε₀ := by
    rw [ht_def, div_le_div_iff₀ hp0 hε]; linarith
  refine ⟨⟨t, ht0, ht1, hβ⟩, ?_⟩
  -- the scalars `x = ‖β₀‖` and `y = ‖β⋆‖ = θ⋆x`
  have hb0n : sqNorm (restr θ.supp θ.β0) = sqNorm θ.β0 :=
    sqNorm_restr (θ.β0_zero_off (subset_refl _))
  obtain ⟨x, hx_def⟩ : ∃ x, x = √(sqNorm (restr θ.supp θ.β0)) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx_def]; exact Real.sqrt_nonneg _
  have hxB : x ≤ B := by rw [hx_def, hb0n]; exact hB
  have hxx : sqNorm (restr θ.supp θ.β0) = x ^ 2 := by
    rw [hx_def, Real.sq_sqrt (sqNorm_nonneg _)]
  obtain ⟨y, hy_def⟩ : ∃ y, y = t * x := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy_def]; positivity
  have hyY : y ≤ B / ε₀ := by
    rw [hy_def]
    calc t * x ≤ 1 / ε₀ * B := mul_le_mul ht1 hxB hx0 (by positivity)
      _ = B / ε₀ := by ring
  have hN : sqNorm (s.betaStar θ) = y ^ 2 := by rw [hβ, sqNorm_smul, hxx, hy_def]; ring
  have hdist' : |y - x| ≤ s.hD θ B κ δ r := by
    have : √(sqNorm (s.betaStar θ - restr θ.supp θ.β0)) = |y - x| := by
      rw [hβ, show t • restr θ.supp θ.β0 - restr θ.supp θ.β0 = (t - 1) • restr θ.supp θ.β0 by
        rw [sub_smul, one_smul], sqrt_sqNorm_smul, ← hx_def, hy_def,
        show t * x - x = (t - 1) * x by ring, abs_mul, abs_of_nonneg hx0]
    rw [← this]; exact hdist
  have hhD : s.hD θ B κ δ r ≤ s.calibK B ε₀ * (1 / n) := by
    rw [hD, hcal, mul_zero, zero_add]
    have hl0 : 0 < ε₀ * (s.α * s.τx ^ 2) / (2 * (1 + s.ω * B ^ 2)) := by positivity
    calc B / (n * s.σ ^ 2 * s.τβ ^ 2) / s.lamD θ B κ δ r
        ≤ B / (n * s.σ ^ 2 * s.τβ ^ 2) / (ε₀ * (s.α * s.τx ^ 2) / (2 * (1 + s.ω * B ^ 2))) :=
          div_le_div_of_nonneg_left (by positivity) hl0 hD2.2.1
      _ = s.calibK B ε₀ * (1 / n) := by unfold calibK; field_simp
  have hq : s.qStar θ = s.τx ^ 2 * (x - s.α * y) ^ 2 := by
    rw [hq_def, hβ, smul_smul, show restr θ.supp θ.β0 - (s.α * t) • restr θ.supp θ.β0 =
      (1 - s.α * t) • restr θ.supp θ.β0 by rw [sub_smul, one_smul], sqNorm_smul, hxx, hy_def]
    ring
  have hvdef : s.v (s.betaStar θ) = 1 + s.ω * y ^ 2 := by rw [Scales.v, hN]
  have hdS : s.dStar θ = s.α * s.ω + s.ω * (s.v (s.betaStar θ) - (1 + s.α * s.ω * y ^ 2 +
      s.τx ^ 2 * (x - s.α * y) ^ 2)) / s.v (s.betaStar θ) +
        s.v (s.betaStar θ) * (1 / n) / (s.σ ^ 2 * s.τβ ^ 2) := by
    rw [hdS_def, hq, hN, hvdef]
    field_simp
    ring
  have hperp' : ε₀ * (s.α * s.τx ^ 2) ≤ s.α ^ 2 * s.τx ^ 2 + s.dStar θ := hp_def ▸ hperp
  obtain ⟨hdb, hAD⟩ := calib_scalar hα hα1 hT hωT hS' hε hB0 hx0 hxB hy0 hyY
    (by positivity : (0 : ℝ) ≤ 1 / n) hK0 (hdist'.trans hhD) hvdef rfl hdS hperp'
  have hCd : s.calibCd B ε₀ ≤ s.calibC B ε₀ := by unfold calibC; linarith
  have hC7 : s.calibC7 B ε₀ ≤ s.calibC B ε₀ := by unfold calibC; linarith
  have hCnu : s.calibCnu B ε₀ ≤ s.calibC B ε₀ := by unfold calibC; linarith
  refine ⟨?_, fun j ↦ ?_⟩
  · have : s.calibCd B ε₀ * (1 / n) ≤ s.calibC B ε₀ / n := by
      rw [div_eq_mul_one_div (s.calibC B ε₀)]
      exact mul_le_mul_of_nonneg_right hCd (by positivity)
    exact hdb.trans this
  -- the coordinate `j`
  have hbj : s.betaStar θ j = t * θ.β0 j := by rw [hβ]; rfl
  have hβ0j : θ.β0 j ≠ 0 := by
    have := j.2
    simp only [Truth.supp, Finset.mem_filter] at this
    exact this.2
  have hβj : s.betaStar θ j ≠ 0 := by rw [hbj]; exact mul_ne_zero ht0.ne' hβ0j
  have hNpos : 0 < sqNorm (s.betaStar θ) := sqNorm_pos (fun h ↦ hβj (by rw [h]; rfl))
  have hN0 : sqNorm (s.betaStar θ) ≠ 0 := hNpos.ne'
  have hbjN : s.betaStar θ j ^ 2 ≤ sqNorm (s.betaStar θ) :=
    Finset.single_le_sum (f := fun i ↦ s.betaStar θ i ^ 2) (fun i _ ↦ sq_nonneg _)
      (Finset.mem_univ j)
  have hν := s.nuSq_single θ hn hlam (fun x ↦ (hHb x).1) j hβj
  -- the Hessian and `Ψ⋆` in the eigenbasis of `β⋆`
  obtain ⟨cH, hcH⟩ : ∃ c : ℝ, c = 2 * s.ω / s.v (s.betaStar θ) *
      (s.ω + 2 * s.v (s.betaStar θ) / (n * s.σ ^ 2 * s.τβ ^ 2)) := ⟨_, rfl⟩
  rw [← hcH, hG, smul_smul, ← add_smul, ← hp_def] at hHid
  have hHeq := eigMat_of_smul hN0 hv0.ne' hHid
  have hcH0 : 0 ≤ cH := by rw [hcH]; positivity
  obtain ⟨Rr, hRr⟩ : ∃ R : ℝ, R = 1 + s.α * s.ω * sqNorm (s.betaStar θ) + s.qStar θ := ⟨_, rfl⟩
  have hΨeq : s.PsiStar θ = eigMat (s.betaStar θ)
      ((s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar θ)) * s.τx ^ 2 + s.α * s.ω * Rr) /
        s.v (s.betaStar θ) ^ 2)
      ((s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar θ)) * s.τx ^ 2 + s.α * s.ω * Rr -
        s.α * s.ω * Rr * (s.α * s.ω / (1 + s.α * s.ω * sqNorm (s.betaStar θ))) *
          sqNorm (s.betaStar θ)) / s.v (s.betaStar θ) ^ 2) := by
    rw [PsiStar, hG, ← hRr]
    exact eigMat_of_psi hN0 (pow_ne_zero 2 hv0.ne') _ _ _ _
  obtain ⟨ψp, hψp⟩ : ∃ ψ : ℝ,
      ψ = s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar θ)) * s.τx ^ 2 + s.α * s.ω * Rr :=
    ⟨_, rfl⟩
  obtain ⟨cΨ, hcΨ⟩ : ∃ c : ℝ,
      c = s.α * s.ω * Rr * (s.α * s.ω / (1 + s.α * s.ω * sqNorm (s.betaStar θ))) := ⟨_, rfl⟩
  rw [← hψp, ← hcΨ] at hΨeq
  have hHinv : (s.popHess θ θ.supp (s.betaStar θ))⁻¹ = eigMat (s.betaStar θ)
      (s.v (s.betaStar θ) / hp) (s.v (s.betaStar θ) / (hp + cH * sqNorm (s.betaStar θ))) := by
    have hpar0 : 0 < hp + cH * sqNorm (s.betaStar θ) := by positivity
    rw [hHeq, inv_eigMat hN0 (div_ne_zero hp0.ne' hv0.ne') (div_ne_zero hpar0.ne' hv0.ne'),
      inv_div, inv_div]
  have hsand : s.sandwich θ = eigMat (s.betaStar θ) (ψp / hp ^ 2)
      ((ψp - cΨ * sqNorm (s.betaStar θ)) / (hp + cH * sqNorm (s.betaStar θ)) ^ 2) := by
    have hpar0 : 0 < hp + cH * sqNorm (s.betaStar θ) := by positivity
    rw [sandwich, hHinv, hΨeq, eigMat_mul hN0, eigMat_mul hN0]
    congr 1
    · field_simp
    · field_simp
  rw [hν, hsand, hHinv, eigMat_diag, eigMat_diag]
  -- bounds on the scalars
  have hRr0 : Rr ≤ s.calibR B ε₀ := by
    have hY2 : y ^ 2 ≤ (B / ε₀) ^ 2 := pow_le_pow_left₀ hy0 hyY 2
    have hxy : (x - s.α * y) ^ 2 ≤ (B + s.α * (B / ε₀)) ^ 2 := by
      have hay : s.α * y ≤ s.α * (B / ε₀) := mul_le_mul_of_nonneg_left hyY hα.le
      have h0 : 0 ≤ s.α * y := mul_nonneg hα.le hy0
      have h1 : |x - s.α * y| ≤ B + s.α * (B / ε₀) := by
        rw [abs_le]; constructor <;> linarith
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at this
    have h1 := mul_le_mul_of_nonneg_left hY2 (mul_pos hα hω).le
    have h2 := mul_le_mul_of_nonneg_left hxy hT.le
    rw [hRr, calibR, hN, hq]
    linarith
  have hRrpos : 0 ≤ Rr := by
    have : 0 ≤ s.qStar θ := by rw [hq]; positivity
    rw [hRr]; positivity
  have ha1 : 1 ≤ 1 + s.α * s.ω * sqNorm (s.betaStar θ) := by
    have : 0 ≤ s.α * s.ω * sqNorm (s.betaStar θ) := by positivity
    linarith
  have hcΨb : cΨ ≤ s.α ^ 2 * s.ω ^ 2 * s.calibR B ε₀ := by
    have e : cΨ = s.α ^ 2 * s.ω ^ 2 * Rr / (1 + s.α * s.ω * sqNorm (s.betaStar θ)) := by
      rw [hcΨ]; field_simp
    rw [e]
    refine (div_le_self (by positivity) ha1).trans ?_
    exact mul_le_mul_of_nonneg_left hRr0 (by positivity)
  have hcΨ0 : 0 ≤ cΨ := by rw [hcΨ]; positivity
  have hcHb : cH ≤ 2 * s.ω ^ 2 + 4 * s.ω / (s.σ ^ 2 * s.τβ ^ 2) := by
    have e : cH = 2 * s.ω ^ 2 / s.v (s.betaStar θ) + 4 * s.ω / (n * (s.σ ^ 2 * s.τβ ^ 2)) := by
      rw [hcH]; field_simp; ring
    rw [e]
    have h1 : 2 * s.ω ^ 2 / s.v (s.betaStar θ) ≤ 2 * s.ω ^ 2 := div_le_self (by positivity) hv1
    have h2 : 4 * s.ω / (n * (s.σ ^ 2 * s.τβ ^ 2)) ≤ 4 * s.ω / (s.σ ^ 2 * s.τβ ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hS' (le_mul_of_one_le_left hS'.le hn1)
    linarith
  have hψpb : ψp ≤ s.α ^ 2 * s.τx ^ 2 * (1 + s.α * s.ω * (B / ε₀) ^ 2) +
      s.α * s.ω * s.calibR B ε₀ := by
    have hY2 : sqNorm (s.betaStar θ) ≤ (B / ε₀) ^ 2 := by
      rw [hN]; exact pow_le_pow_left₀ hy0 hyY 2
    have h1 := mul_le_mul_of_nonneg_left hY2 (mul_pos hα hω).le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ s.α ^ 2 * s.τx ^ 2)
    have h3 := mul_le_mul_of_nonneg_left hRr0 (mul_pos hα hω).le
    rw [hψp]
    linarith
  have hψp0 : 0 ≤ ψp := by rw [hψp]; positivity
  have hbj2 : s.betaStar θ j ^ 2 ≤ θ.β0 j ^ 2 / ε₀ ^ 2 := by
    rw [hbj, mul_pow, le_div_iff₀ (by positivity)]
    have ht2 : t ^ 2 ≤ (1 / ε₀) ^ 2 := pow_le_pow_left₀ ht0.le ht1 2
    have : t ^ 2 * ε₀ ^ 2 ≤ 1 := by
      calc t ^ 2 * ε₀ ^ 2 ≤ (1 / ε₀) ^ 2 * ε₀ ^ 2 :=
            mul_le_mul_of_nonneg_right ht2 (by positivity)
        _ = 1 := by field_simp
    calc t ^ 2 * θ.β0 j ^ 2 * ε₀ ^ 2 = (t ^ 2 * ε₀ ^ 2) * θ.β0 j ^ 2 := by ring
      _ ≤ 1 * θ.β0 j ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = θ.β0 j ^ 2 := one_mul _
  have hfirst := calib_nu_scalar hv1 hm hperp hcH0 hNpos (sq_nonneg _) hbjN hbj2 hcΨ0 hcΨb
    hψp0 hψpb hcHb
  -- the `1/n` term
  have hψAD : ψp / (s.v (s.betaStar θ) * hp) = (s.α ^ 2 * s.τx ^ 2 * (1 + s.α * s.ω * y ^ 2) +
      s.α * s.ω * (1 + s.α * s.ω * y ^ 2 + s.τx ^ 2 * (x - s.α * y) ^ 2)) /
        (s.v (s.betaStar θ) * (s.α ^ 2 * s.τx ^ 2 + s.dStar θ)) := by
    rw [hψp, hRr, hp_def, hN, hq]; ring
  have hVal : s.calVal (sqNorm θ.β0) =
      (1 + s.ω * (1 - s.α + s.α ^ 2) * x ^ 2) / (1 + s.ω * x ^ 2) := by
    rw [← hb0n, hxx]; rfl
  rw [← hψAD] at hAD
  rw [hVal]
  have hb0j : 0 ≤ θ.β0 j ^ 2 := sq_nonneg _
  have hinv : (0 : ℝ) ≤ 1 / n := by positivity
  have h1 := mul_le_mul_of_nonneg_right hCnu hb0j
  have h2 := mul_le_mul_of_nonneg_right hC7 hinv
  have hfirst' : _ ≤ s.calibCnu B ε₀ * θ.β0 j ^ 2 := hfirst
  have hsecond : _ ≤ s.calibC7 B ε₀ * (1 / n) := hAD
  refine (abs_sub_le _ (ψp / (s.v (s.betaStar θ) * hp)) _).trans ?_
  calc _ ≤ s.calibCnu B ε₀ * θ.β0 j ^ 2 + s.calibC7 B ε₀ * (1 / n) :=
        add_le_add hfirst' hsecond
    _ ≤ s.calibC B ε₀ * θ.β0 j ^ 2 + s.calibC B ε₀ * (1 / n) := add_le_add h1 h2
    _ = s.calibC B ε₀ * (θ.β0 j ^ 2 + 1 / n) := by ring

end Scales

namespace Problem

variable (P : Problem) (s : Scales)

/-- Condition C2 for a problem sequence: a fixed `ε ∈ (0, 1]` such that, for all large `n`,
`Δ_O ≥ (1 + ε) thr(W, log |{O' ⊆ S₀ : |O'| = |O|, Δ_{O'} ≤ Δ_O}|/|O|, ν_O)` for every nonempty
`O ⊆ S₀`, with `W = Λ + ½ log n`. -/
def C2 (ε : ℝ) : Prop := 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ n in atTop, s.C2At (P.θ n) (P.W s n) ε

/-- The uniform form `eq:C2-unif` of Condition C2 for a problem sequence. -/
def C2unif (ε : ℝ) : Prop := 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ n in atTop, s.C2unifAt (P.θ n) (P.W s n) ε

/-- Under B1, `W = Λ + ½ log n > 0` for all large `n` (as `log n > 0` for `n ≥ 2`).

Status: proved. -/
theorem W_pos_of_B1 (h : P.B1 s) : ∀ᶠ n in atTop, 0 < P.W s n := by
  filter_upwards [h.1, eventually_ge_atTop 2] with n hΛ hn
  have : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  unfold Problem.W
  linarith

/-- The uniform form of C2 implies C2 when `W > 0` for all large `n` (for instance under B1,
`W_pos_of_B1`).

Status: proved. -/
theorem C2_of_unif {ε : ℝ} (hW : ∀ᶠ n in atTop, 0 < P.W s n) (h : P.C2unif s ε) : P.C2 s ε := by
  refine ⟨h.1, h.2.1, ?_⟩
  filter_upwards [hW, h.2.2] with n hw hu
  exact s.C2At_of_unif _ hw (by linarith [h.1]) hu

end Problem

/-! ### The value `V` and Proposition `appC:prop:calibrated` for a problem sequence -/

namespace Scales

variable (s : Scales)

/-- `V(x) = 1 - α(1 - α)ωx/(1 + ωx)` for `x ≥ 0`.

Status: proved. -/
theorem calVal_eq {x : ℝ} (hx : 0 ≤ x) :
    s.calVal x = 1 - s.α * (1 - s.α) * s.ω * x / (1 + s.ω * x) := by
  have hω := s.ω_pos
  have : 0 < 1 + s.ω * x := by positivity
  unfold calVal
  field_simp
  ring

/-- `V(x) ≤ 1` for `x ≥ 0`.

Status: proved. -/
theorem calVal_le_one {x : ℝ} (hx : 0 ≤ x) : s.calVal x ≤ 1 := by
  have hω := s.ω_pos
  have hα := s.α_pos
  have h1 : 0 ≤ 1 - s.α := by linarith [s.α_lt_one]
  rw [s.calVal_eq hx]
  have : 0 ≤ s.α * (1 - s.α) * s.ω * x / (1 + s.ω * x) := by positivity
  linarith

/-- `V(x) = 1` iff `x = 0`, for `x ≥ 0`; with `x = ‖β₀‖²`, the value is one only if `β₀ = 0`.

Status: proved. -/
theorem calVal_eq_one_iff {x : ℝ} (hx : 0 ≤ x) : s.calVal x = 1 ↔ x = 0 := by
  have hω := s.ω_pos
  have hα := s.α_pos
  have h1 : 0 < 1 - s.α := by linarith [s.α_lt_one]
  rw [s.calVal_eq hx]
  constructor
  · intro h
    have h0 : s.α * (1 - s.α) * s.ω * x / (1 + s.ω * x) = 0 := by linarith
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · rcases mul_eq_zero.mp h0 with h2 | h2
      · exfalso; have : 0 < s.α * (1 - s.α) * s.ω := by positivity
        linarith
      · exact h2
    · exfalso; have : 0 < 1 + s.ω * x := by positivity
      linarith
  · rintro rfl; simp

/-- Proposition `appC:prop:calibrated`: `V(‖β₀‖²) = 1` only if `β₀ = 0`.

Status: proved. -/
theorem calVal_sqNorm_eq_one_iff {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    s.calVal (sqNorm b) = 1 ↔ b = 0 := by
  rw [s.calVal_eq_one_iff (sqNorm_nonneg b), sqNorm_eq_zero_iff]

end Scales

namespace Problem

variable (P : Problem) (s : Scales)

/-- Proposition `appC:prop:calibrated` (Variance ratios in a calibrated active block) for a
problem sequence. Assume C1 (with `B`), Condition `cond:calibration` and `G_{S₀} = τ_x²I` for all
large `n`. Then for all large `n`, `β⋆ = θ⋆β_{0,S₀}` with `θ⋆ ∈ (0, 1/ε₀]`; and there is a
constant `C ≥ 0` (`calibC B ε₀`, not depending on `n` or `j`) such that, for all large `n`,
`|d⋆ - αω| ≤ C/n` and `|ν_{{j}}² - V(‖β₀‖²)| ≤ C(β₀ⱼ² + 1/n)` for every `j ∈ S₀`.

Status: proved. -/
theorem calibrated {B κ ε₀ r r₃ : ℝ} {δD : ℕ → ℝ} (hC1 : P.C1 B)
    (hcal : P.Calibration s B κ ε₀ r r₃ δD)
    (hG : ∀ᶠ n in atTop, (P.θ n).Gblk s (P.θ n).supp (P.θ n).supp =
      s.τx ^ 2 • (1 : Matrix (P.θ n).supp (P.θ n).supp ℝ)) :
    (∀ᶠ n in atTop, ∃ t : ℝ, 0 < t ∧ t ≤ 1 / ε₀ ∧
      s.betaStar (P.θ n) = t • restr (P.θ n).supp (P.θ n).β0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, |s.dStar (P.θ n) - s.α * s.ω| ≤ C / n ∧
      ∀ j : (P.θ n).supp, |s.nuSq (P.θ n) {(j : Fin (P.p n))} -
        s.calVal (sqNorm (P.θ n).β0)| ≤ C * ((P.θ n).β0 j ^ 2 + 1 / n) := by
  obtain ⟨hε, -, hr, -, ⟨hκ, hD1⟩, hD23⟩ := hcal
  obtain ⟨n0, hn0⟩ := hC1.exists
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hn0
  have hev : ∀ᶠ n in atTop, ((∃ t : ℝ, 0 < t ∧ t ≤ 1 / ε₀ ∧
      s.betaStar (P.θ n) = t • restr (P.θ n).supp (P.θ n).β0) ∧
      |s.dStar (P.θ n) - s.α * s.ω| ≤ s.calibC B ε₀ / n ∧
      ∀ j : (P.θ n).supp, |s.nuSq (P.θ n) {(j : Fin (P.p n))} -
        s.calVal (sqNorm (P.θ n).β0)| ≤ s.calibC B ε₀ * ((P.θ n).β0 j ^ 2 + 1 / n)) := by
    filter_upwards [hC1, hD1, hD23, hG, eventually_ge_atTop 1] with n hB hd hD hGn hn
    exact s.calibrated_fixed (P.θ n) (by omega) hB hκ hd.1 hd.2.1.le hd.2.2 hr hε hD.1 hD.2 hGn
  obtain ⟨hK, hCd, hCnu, hC7⟩ := s.calib_nonneg hB0 hε
  refine ⟨hev.mono fun n h ↦ h.1, s.calibC B ε₀, ?_, hev.mono fun n h ↦ h.2⟩
  unfold Scales.calibC; positivity

/-- Proposition `appC:prop:calibrated`, "bounded away from one": if `‖β₀‖ ≥ c > 0` for all large
`n` (the paper's `liminf ‖β₀‖ > 0`), then `V(‖β₀‖²) ≤ 1 - η` for all large `n`, with
`η = α(1 - α)ωc²/(1 + ωc²) > 0`.

Status: proved. -/
theorem calVal_bdd_away {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in atTop, c ≤ √(sqNorm (P.θ n).β0)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, s.calVal (sqNorm (P.θ n).β0) ≤ 1 - η := by
  have hω := s.ω_pos
  have hα := s.α_pos
  have h1 : 0 < 1 - s.α := by linarith [s.α_lt_one]
  refine ⟨s.α * (1 - s.α) * s.ω * c ^ 2 / (1 + s.ω * c ^ 2), by positivity, ?_⟩
  filter_upwards [h] with n hn
  set x := sqNorm (P.θ n).β0
  have hx0 : 0 ≤ x := sqNorm_nonneg _
  have hcx : c ^ 2 ≤ x := by
    have := pow_le_pow_left₀ hc.le hn 2
    rwa [Real.sq_sqrt hx0] at this
  rw [s.calVal_eq hx0]
  have hmono : s.α * (1 - s.α) * s.ω * c ^ 2 / (1 + s.ω * c ^ 2) ≤
      s.α * (1 - s.α) * s.ω * x / (1 + s.ω * x) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hk : 0 < s.α * (1 - s.α) * s.ω := by positivity
    have := mul_le_mul_of_nonneg_left hcx hk.le
    nlinarith
  linarith

/-- Proposition `appC:prop:calibrated`, "tends to one": if `‖β₀‖ → 0`, then `V(‖β₀‖²) → 1`.

Status: proved. -/
theorem calVal_tendsto_one (h : Tendsto (fun n ↦ √(sqNorm (P.θ n).β0)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ s.calVal (sqNorm (P.θ n).β0)) atTop (𝓝 1) := by
  have h2 : Tendsto (fun n ↦ sqNorm (P.θ n).β0) atTop (𝓝 0) := by
    have := h.pow 2
    simp only [Real.sq_sqrt (sqNorm_nonneg _), ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at this
    exact this
  have hnum : Tendsto (fun n ↦ 1 + s.ω * (1 - s.α + s.α ^ 2) * sqNorm (P.θ n).β0) atTop
      (𝓝 (1 + s.ω * (1 - s.α + s.α ^ 2) * 0)) :=
    tendsto_const_nhds.add (h2.const_mul _)
  have hden : Tendsto (fun n ↦ 1 + s.ω * sqNorm (P.θ n).β0) atTop (𝓝 (1 + s.ω * 0)) :=
    tendsto_const_nhds.add (h2.const_mul _)
  have := hnum.div hden (by simp)
  simp only [mul_zero, add_zero, div_one] at this
  exact this

/-- Proposition `appC:prop:calibrated`, "the difference tends to zero": under the hypotheses of
`calibrated`, for a sequence of coordinates `j_n ∈ S₀` with `β₀,j_n → 0`,
`ν_{{j_n}}² - V(‖β₀‖²) → 0`.

Status: proved. -/
theorem nuSq_sub_calVal_tendsto {B κ ε₀ r r₃ : ℝ} {δD : ℕ → ℝ} (hC1 : P.C1 B)
    (hcal : P.Calibration s B κ ε₀ r r₃ δD)
    (hG : ∀ᶠ n in atTop, (P.θ n).Gblk s (P.θ n).supp (P.θ n).supp =
      s.τx ^ 2 • (1 : Matrix (P.θ n).supp (P.θ n).supp ℝ))
    (j : ∀ n, Fin (P.p n)) (hj : ∀ᶠ n in atTop, j n ∈ (P.θ n).supp)
    (hβ : Tendsto (fun n ↦ (P.θ n).β0 (j n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ s.nuSq (P.θ n) {j n} - s.calVal (sqNorm (P.θ n).β0)) atTop (𝓝 0) := by
  obtain ⟨-, C, hC0, hev⟩ := P.calibrated s hC1 hcal hG
  have hg : Tendsto (fun n : ℕ ↦ C * ((P.θ n).β0 (j n) ^ 2 + 1 / (n : ℝ))) atTop (𝓝 0) := by
    have := ((hβ.pow 2).add tendsto_one_div_atTop_nhds_zero_nat).const_mul C
    simpa using this
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [hev, hj] with n hn hjn
  rw [Real.norm_eq_abs]
  exact hn.2 ⟨j n, hjn⟩

end Problem

end BayesEIVR
