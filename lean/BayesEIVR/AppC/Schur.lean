import BayesEIVR.AppC.Identities

/-!
# Schur complements and the omission curvature

Paper: Appendix C, subsection "Omission curvature": Lemma `appC:lem:schur` (Schur complements), the
omission curvatures, Corollary `appC:cor:omission` (Bounds on the omission curvature); Section 3,
the per-omission gap `Δ_O`.

Representation. A matrix `H` is indexed by a finite type `ι`, and an index subset is a decidable
predicate, as in `Det.lean`: the omitted set is `O : ι → Prop` with block type `{j // O j}`, the
retained set is `R = ¬O`, and `blk₁₁ O H = H_{OO}`, `blk₁₂ O H = H_{OR}`, `blk₂₁ O H = H_{RO}`,
`blk₂₂ O H = H_{RR}`. The Schur complement of the retained block `{(H⁻¹)_{OO}}⁻¹` is
`omitCurv O H`. In the corollary, supports are `Finset (Fin p)`, `U = S₀ ∪ A`, the Hessians are
`popHess θ U (pad U β⋆)` (indexed by `U`) and `popHess θ θ.supp β⋆` (indexed by `S₀`), and the
omitted set is the predicate `j ∈ O` on `U` and on `S₀`; a vector `w ∈ ℝ^O` is read on both.

Lemma `appC:lem:schur`: (a) `omitCurv_le_quad`, `exists_quad_eq_omitCurv` (the minimum),
`omitCurv_eq_schur`, `omitCurv_eq_blk_of_all` (`R = ∅`); (b) `omitCurv_bounds`;
(c) `omitCurv_perturb`; (d) `omitCurv_sub`. The relabelling invariance `omitCurv_reindex` and the
diagonal case `inv_diag_bounds` (`O = {j}`) are used in the corollary. Corollary
`appC:cor:omission` is `Scales.omission`, with the cross-block bound `Scales.cross_block_le`;
`Δ_O` is `Scales.DeltaO`, `ξ_A` is `Scales.xiA`, and the omission curvatures are
`Scales.omissionCurv` and (for `A = ∅`, on `S₀`) `Scales.omissionCurv₀`.

Conventions and departures.
- Loewner orders are stated on quadratic forms and `‖H_{TA}‖_op` is `opNormRect`.
- `appC:lem:schur`(a) needs only `H` symmetric with `H ⪰ λI`, `λ > 0`; (c) and (d) need only the
  lower bounds and `λ ≤ λ̄` (the upper bound `H ⪯ λ̄I` is not used), and (d) does not need
  `A ≠ ∅`. The paper's (d) is stated with the indices of `O` read inside `T` (the vector `w_T`).
- The corollary assumes, as the paper, `∅ ≠ O ⊆ S₀`, `A ⊆ S₀ᶜ` (`Disjoint S₀ A`) and
  `|S₀| - |O| + |A| ≤ s̄` (natural subtraction, exact as `O ⊆ S₀`), plus the hypotheses of
  `identification` at a fixed `n ≥ 1`. The consequence for `Δ_O` is stated as
  `λ_D n‖β⋆_O‖²/(2|O|) ≤ Δ_O`.
-/

open Matrix

namespace BayesEIVR

section Schur

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Blocks and extension by zero -/

section Blocks

variable (O : ι → Prop) [DecidablePred O]

/-- The Schur complement `{(H⁻¹)_{OO}}⁻¹` of the retained block `R = ¬O` of `H`. -/
noncomputable def omitCurv (H : Matrix ι ι ℝ) : Matrix {j // O j} {j // O j} ℝ :=
  (blk₁₁ O H⁻¹)⁻¹

omit [Fintype ι] [DecidableEq ι] in
lemma joinP_apply_pos (u : {j // O j} → ℝ) (v : {j // ¬O j} → ℝ) (j : {j // O j}) :
    joinP O u v j = u j := by
  simp [joinP, j.2]

omit [Fintype ι] [DecidableEq ι] in
lemma joinP_apply_neg (u : {j // O j} → ℝ) (v : {j // ¬O j} → ℝ) (j : {j // ¬O j}) :
    joinP O u v j = v j := by
  simp [joinP, j.2]

omit [DecidableEq ι] in
lemma joinP_zero_dot (u : {j // O j} → ℝ) (x : ι → ℝ) :
    joinP O u 0 ⬝ᵥ x = u ⬝ᵥ fun j ↦ x j := by
  unfold dotProduct
  rw [← Fintype.sum_subtype_add_sum_subtype O]
  have h2 : ∑ j : {j // ¬O j}, joinP O u 0 j * x j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [joinP_apply_neg]; simp
  rw [h2, add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [joinP_apply_pos]

lemma quad_blk₁₁ (M : Matrix ι ι ℝ) (u : {j // O j} → ℝ) :
    u ⬝ᵥ (blk₁₁ O M *ᵥ u) = joinP O u 0 ⬝ᵥ (M *ᵥ joinP O u 0) := by
  rw [quad_joinP]; simp

lemma quad_blk₂₂ (M : Matrix ι ι ℝ) (u : {j // ¬O j} → ℝ) :
    u ⬝ᵥ (blk₂₂ O M *ᵥ u) = joinP O 0 u ⬝ᵥ (M *ᵥ joinP O 0 u) := by
  rw [quad_joinP]; simp

omit [DecidableEq ι] in
lemma sqNorm_le_of_restrict (z : ι → ℝ) :
    sqNorm (fun j : {j // O j} ↦ z j) ≤ sqNorm z := by
  unfold sqNorm
  rw [← Fintype.sum_subtype_add_sum_subtype O]
  have : 0 ≤ ∑ j : {j // ¬O j}, z j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

omit [DecidableEq ι] in
lemma blk_mul₁₁ (M N : Matrix ι ι ℝ) :
    blk₁₁ O (M * N) = blk₁₁ O M * blk₁₁ O N + blk₁₂ O M * blk₂₁ O N := by
  ext i k
  simp only [blk₁₁, blk₁₂, blk₂₁, submatrix_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype O]

omit [DecidableEq ι] in
lemma blk_mul₂₁ (M N : Matrix ι ι ℝ) :
    blk₂₁ O (M * N) = blk₂₁ O M * blk₁₁ O N + blk₂₂ O M * blk₂₁ O N := by
  ext i k
  simp only [blk₁₁, blk₂₂, blk₂₁, submatrix_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype O]

omit [Fintype ι] [DecidablePred O] in
lemma blk₁₁_one : blk₁₁ O (1 : Matrix ι ι ℝ) = 1 := by
  ext i k
  by_cases h : i = k
  · subst h; simp [blk₁₁]
  · rw [one_apply_ne h]
    simp only [blk₁₁, submatrix_apply]
    exact one_apply_ne fun h' ↦ h (Subtype.ext h')

omit [Fintype ι] [DecidablePred O] in
lemma blk₂₁_one : blk₂₁ O (1 : Matrix ι ι ℝ) = 0 := by
  ext i k
  simp only [blk₂₁, submatrix_apply, Matrix.zero_apply]
  exact one_apply_ne fun h ↦ i.2 (h ▸ k.2)

end Blocks

/-! ### Positive definite matrices -/

section PD

variable {H : Matrix ι ι ℝ} {lam : ℝ}

lemma isUnit_det_of_pd (hH : Hᵀ = H) (hlam : 0 < lam)
    (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x)) : IsUnit H.det :=
  (det_pos_of_quad hH hlam hpos).ne'.isUnit

lemma inv_transpose_of_symm (hH : Hᵀ = H) : (H⁻¹)ᵀ = H⁻¹ := by
  rw [transpose_nonsing_inv, hH]

/-- `yᵀH⁻¹y = zᵀHz` with `z = H⁻¹y`. -/
lemma quad_inv_eq (hdet : IsUnit H.det) (y : ι → ℝ) :
    y ⬝ᵥ (H⁻¹ *ᵥ y) = (H⁻¹ *ᵥ y) ⬝ᵥ (H *ᵥ (H⁻¹ *ᵥ y)) := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec, dotProduct_comm]

lemma inv_psd (hH : Hᵀ = H) (hlam : 0 < lam) (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x))
    (y : ι → ℝ) : 0 ≤ y ⬝ᵥ (H⁻¹ *ᵥ y) := by
  rw [quad_inv_eq (isUnit_det_of_pd hH hlam hpos)]
  exact le_trans (mul_nonneg hlam.le (sqNorm_nonneg _)) (hpos _)

variable (O : ι → Prop) [DecidablePred O]

lemma isUnit_blk₁₁_inv (hH : Hᵀ = H) (hlam : 0 < lam)
    (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x)) : IsUnit (blk₁₁ O H⁻¹) := by
  have hdet := isUnit_det_of_pd hH hlam hpos
  rw [← mulVec_injective_iff_isUnit]
  intro u u' huu
  have key : ∀ u : {j // O j} → ℝ, blk₁₁ O H⁻¹ *ᵥ u = 0 → u = 0 := by
    intro u hu
    have hq := quad_blk₁₁ O H⁻¹ u
    rw [hu, dotProduct_zero, quad_inv_eq hdet] at hq
    have h1 := hpos (H⁻¹ *ᵥ joinP O u 0)
    have h2 : sqNorm (H⁻¹ *ᵥ joinP O u 0) = 0 :=
      le_antisymm (by nlinarith) (sqNorm_nonneg _)
    rw [sqNorm_eq_zero_iff] at h2
    have h3 : joinP O u 0 = 0 := by
      have := congrArg (H *ᵥ ·) h2
      simpa [mulVec_mulVec, mul_nonsing_inv _ hdet] using this
    funext j
    have := congrFun h3 j
    rwa [joinP_apply_pos] at this
  have := key (u - u') (by rw [mulVec_sub, huu, sub_self])
  exact sub_eq_zero.mp this

lemma blk₁₁_inv_transpose (hH : Hᵀ = H) : (blk₁₁ O H⁻¹)ᵀ = blk₁₁ O H⁻¹ :=
  blk₁₁_transpose O (inv_transpose_of_symm hH)

lemma omitCurv_transpose (hH : Hᵀ = H) : (omitCurv O H)ᵀ = omitCurv O H := by
  rw [omitCurv, transpose_nonsing_inv, blk₁₁_inv_transpose O hH]

/-- `appC:lem:schur`(a), lower bound: `zᵀHz ≥ wᵀ{(H⁻¹)_{OO}}⁻¹w` whenever `z_O = w`.

Status: proved. -/
theorem omitCurv_le_quad (hH : Hᵀ = H) (hlam : 0 < lam)
    (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x)) (w : {j // O j} → ℝ) (z : ι → ℝ)
    (hz : ∀ j : {j // O j}, z j = w j) :
    w ⬝ᵥ (omitCurv O H *ᵥ w) ≤ z ⬝ᵥ (H *ᵥ z) := by
  have hdet := isUnit_det_of_pd hH hlam hpos
  set S := omitCurv O H
  have hK : (H⁻¹)ᵀ = H⁻¹ := inv_transpose_of_symm hH
  have hKpsd := inv_psd hH hlam hpos
  have hKoo := (isUnit_iff_isUnit_det _).mp (isUnit_blk₁₁_inv O hH hlam hpos)
  have hKS : blk₁₁ O H⁻¹ *ᵥ (S *ᵥ w) = w := by
    simp only [S, omitCurv]; rw [mulVec_mulVec, mul_nonsing_inv _ hKoo, one_mulVec]
  have hSsym := omitCurv_transpose O hH
  set u := S *ᵥ w
  set y := H *ᵥ z
  have hKy : H⁻¹ *ᵥ y = z := by simp [y, mulVec_mulVec, nonsing_inv_mul _ hdet]
  have hm1 : joinP O u 0 ⬝ᵥ (H⁻¹ *ᵥ y) = w ⬝ᵥ (S *ᵥ w) := by
    rw [hKy, joinP_zero_dot]
    have : (fun j : {j // O j} ↦ z j) = w := funext hz
    rw [this, dotProduct_comm]
  have hm2 : joinP O u 0 ⬝ᵥ (H⁻¹ *ᵥ joinP O u 0) = w ⬝ᵥ (S *ᵥ w) := by
    rw [← quad_blk₁₁, hKS, dotProduct_comm]
  have hy : y ⬝ᵥ (H⁻¹ *ᵥ y) = z ⬝ᵥ (H *ᵥ z) := by rw [hKy, dotProduct_comm]
  have hcs := psd_cauchy_schwarz hK hKpsd (joinP O u 0) y
  rw [hm1, hm2, hy] at hcs
  have hm0 : 0 ≤ w ⬝ᵥ (S *ᵥ w) := hm2 ▸ hKpsd _
  have hq0 : 0 ≤ z ⬝ᵥ (H *ᵥ z) := le_trans (mul_nonneg hlam.le (sqNorm_nonneg _)) (hpos z)
  nlinarith

/-- `appC:lem:schur`(a), attainment: some `z` with `z_O = w` has `zᵀHz = wᵀ{(H⁻¹)_{OO}}⁻¹w`.

Status: proved. -/
theorem exists_quad_eq_omitCurv (hH : Hᵀ = H) (hlam : 0 < lam)
    (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x)) (w : {j // O j} → ℝ) :
    ∃ z : ι → ℝ, (∀ j : {j // O j}, z j = w j) ∧
      z ⬝ᵥ (H *ᵥ z) = w ⬝ᵥ (omitCurv O H *ᵥ w) := by
  have hdet := isUnit_det_of_pd hH hlam hpos
  have hKoo := (isUnit_iff_isUnit_det _).mp (isUnit_blk₁₁_inv O hH hlam hpos)
  set S := omitCurv O H
  have hKS : blk₁₁ O H⁻¹ *ᵥ (S *ᵥ w) = w := by
    simp only [S, omitCurv]; rw [mulVec_mulVec, mul_nonsing_inv _ hKoo, one_mulVec]
  refine ⟨H⁻¹ *ᵥ joinP O (S *ᵥ w) 0, fun j ↦ ?_, ?_⟩
  · rw [mulVec_joinP_fst, mulVec_zero, Pi.zero_apply, add_zero, hKS]
  · rw [← quad_inv_eq hdet, ← quad_blk₁₁, hKS, dotProduct_comm]

lemma sqNorm_joinP_zero_left (u : {j // ¬O j} → ℝ) : sqNorm (joinP O 0 u) = sqNorm u := by
  rw [sqNorm_joinP]; simp [sqNorm]

lemma sqNorm_joinP_zero_right (u : {j // O j} → ℝ) : sqNorm (joinP O u 0) = sqNorm u := by
  rw [sqNorm_joinP]; simp [sqNorm]

lemma blk₁₁_pos (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x)) (u : {j // O j} → ℝ) :
    lam * sqNorm u ≤ u ⬝ᵥ (blk₁₁ O H *ᵥ u) := by
  rw [quad_blk₁₁, ← sqNorm_joinP_zero_right O u]; exact hpos _

lemma blk₂₂_pos (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x)) (u : {j // ¬O j} → ℝ) :
    lam * sqNorm u ≤ u ⬝ᵥ (blk₂₂ O H *ᵥ u) := by
  rw [quad_blk₂₂, ← sqNorm_joinP_zero_left O u]; exact hpos _

/-- `appC:lem:schur`(a), block form: `{(H⁻¹)_{OO}}⁻¹ = H_{OO} - H_{OR}H_{RR}⁻¹H_{RO}`.

Status: proved. -/
theorem omitCurv_eq_schur (hH : Hᵀ = H) (hlam : 0 < lam)
    (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x)) :
    omitCurv O H = blk₁₁ O H - blk₁₂ O H * (blk₂₂ O H)⁻¹ * blk₂₁ O H := by
  have hdet := isUnit_det_of_pd hH hlam hpos
  have hHK : H * H⁻¹ = 1 := mul_nonsing_inv H hdet
  have e11 := blk_mul₁₁ O H H⁻¹
  have e21 := blk_mul₂₁ O H H⁻¹
  rw [hHK, blk₁₁_one] at e11
  rw [hHK, blk₂₁_one] at e21
  have h22 : IsUnit (blk₂₂ O H).det :=
    (det_pos_of_quad (blk₂₂_transpose O hH) hlam (blk₂₂_pos O hpos)).ne'.isUnit
  have hK21 : blk₂₁ O H⁻¹ = -((blk₂₂ O H)⁻¹ * blk₂₁ O H * blk₁₁ O H⁻¹) := by
    have := congrArg (fun X ↦ (blk₂₂ O H)⁻¹ * X) e21
    simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc, nonsing_inv_mul _ h22,
      Matrix.one_mul] at this
    rw [eq_neg_iff_add_eq_zero, add_comm, ← this]
  unfold omitCurv
  apply inv_eq_left_inv
  rw [Matrix.sub_mul, e11, hK21]
  simp only [Matrix.mul_neg, Matrix.mul_assoc]
  abel

/-- `{(H⁻¹)_{OO}}⁻¹ = H_{OO}` when the retained block is empty.

Status: proved. -/
theorem omitCurv_eq_blk_of_all (hH : Hᵀ = H) (hlam : 0 < lam)
    (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x)) (hall : ∀ j, O j) :
    omitCurv O H = blk₁₁ O H := by
  have : IsEmpty {j // ¬O j} := ⟨fun j ↦ j.2 (hall j.1)⟩
  rw [omitCurv_eq_schur O hH hlam hpos]
  have : blk₁₂ O H * (blk₂₂ O H)⁻¹ * blk₂₁ O H = 0 := by
    ext i k; simp [Matrix.mul_apply]
  rw [this, sub_zero]

/-- `yᵀ(Pi.single j 1)`-type evaluation of a diagonal entry. -/
lemma single_quad (M : Matrix ι ι ℝ) (j : ι) :
    Pi.single j (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single j 1) = M j j := by
  simp [dotProduct, mulVec, Pi.single_apply]

lemma sqNorm_single (j : ι) : sqNorm (Pi.single j (1 : ℝ)) = 1 := by
  simp [sqNorm, Pi.single_apply]

/-- The diagonal bounds `λ ≤ 1/(H⁻¹)_{jj} ≤ λ̄` (the case `O = {j}` of `appC:lem:schur`(b)).

Status: proved. -/
theorem inv_diag_bounds (hH : Hᵀ = H) (hlam : 0 < lam)
    (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x)) {lamBar : ℝ}
    (hup : ∀ x, x ⬝ᵥ (H *ᵥ x) ≤ lamBar * sqNorm x) (j : ι) :
    lam ≤ 1 / H⁻¹ j j ∧ 1 / H⁻¹ j j ≤ lamBar := by
  have hdet := isUnit_det_of_pd hH hlam hpos
  set e : ι → ℝ := Pi.single j 1
  have hK := quad_inv_le hlam hpos hdet e
  rw [single_quad, sqNorm_single] at hK
  set z := H⁻¹ *ᵥ e
  have hHz : H *ᵥ z = e := by simp [z, mulVec_mulVec, mul_nonsing_inv _ hdet]
  have hpsd : ∀ x, 0 ≤ x ⬝ᵥ (H *ᵥ x) := fun x ↦
    le_trans (mul_nonneg hlam.le (sqNorm_nonneg _)) (hpos x)
  have hcs := psd_cauchy_schwarz hH hpsd e z
  rw [hHz, single_quad] at hcs
  have hee : e ⬝ᵥ e = 1 := by rw [← sqNorm_eq_dot, sqNorm_single]
  have hzz : z ⬝ᵥ e = H⁻¹ j j := by
    rw [dotProduct_comm]; exact single_quad H⁻¹ j
  rw [hee, hzz] at hcs
  have hHjj : H j j ≤ lamBar := by
    have := hup e; rwa [single_quad, sqNorm_single, mul_one] at this
  have hKjj0 : 0 ≤ H⁻¹ j j := by
    have := inv_psd hH hlam hpos e; rwa [single_quad] at this
  have hHjj0 : 0 ≤ H j j := by
    have := hpsd e; rwa [single_quad] at this
  have h1 : 1 ≤ lamBar * H⁻¹ j j := by nlinarith
  have hKpos : 0 < H⁻¹ j j := by
    rcases hKjj0.lt_or_eq with h | h
    · exact h
    · rw [← h] at h1; linarith
  constructor
  · rw [le_div_iff₀ hKpos]; rw [le_div_iff₀ hlam] at hK; linarith
  · rw [div_le_iff₀ hKpos]; linarith

/-- `appC:lem:schur`(b): `λI ⪯ {(H⁻¹)_{OO}}⁻¹ ⪯ H_{OO} ⪯ λ̄I`.

Status: proved. -/
theorem omitCurv_bounds (hH : Hᵀ = H) (hlam : 0 < lam)
    (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x)) {lamBar : ℝ}
    (hup : ∀ x, x ⬝ᵥ (H *ᵥ x) ≤ lamBar * sqNorm x) (w : {j // O j} → ℝ) :
    lam * sqNorm w ≤ w ⬝ᵥ (omitCurv O H *ᵥ w) ∧
      w ⬝ᵥ (omitCurv O H *ᵥ w) ≤ w ⬝ᵥ (blk₁₁ O H *ᵥ w) ∧
      w ⬝ᵥ (blk₁₁ O H *ᵥ w) ≤ lamBar * sqNorm w := by
  obtain ⟨z, hz, hzq⟩ := exists_quad_eq_omitCurv O hH hlam hpos w
  have hw : (fun j : {j // O j} ↦ z j) = w := funext hz
  have hzw := sqNorm_le_of_restrict O z
  rw [hw] at hzw
  refine ⟨?_, ?_, ?_⟩
  · rw [← hzq]
    exact le_trans (mul_le_mul_of_nonneg_left hzw hlam.le) (hpos z)
  · rw [quad_blk₁₁]
    exact omitCurv_le_quad O hH hlam hpos w _ fun j ↦ joinP_apply_pos O w 0 j
  · rw [quad_blk₁₁, ← sqNorm_joinP_zero_right O w]; exact hup _

/-- `appC:lem:schur`(c): if also `λI ⪯ H'` and `‖H - H'‖_op ≤ ε`, then
`{(H⁻¹)_{OO}}⁻¹ ⪰ (1 + ε/λ)⁻¹{(H'⁻¹)_{OO}}⁻¹ ⪰ (1 + λ̄ε/λ²)⁻¹{(H'⁻¹)_{OO}}⁻¹`. Only `λ ≤ λ̄`
and the lower bounds are used.

Status: proved. -/
theorem omitCurv_perturb (hH : Hᵀ = H) (hlam : 0 < lam)
    (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x)) {H' : Matrix ι ι ℝ} (hH' : H'ᵀ = H')
    (hpos' : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H' *ᵥ x)) {lamBar ε : ℝ} (hll : lam ≤ lamBar)
    (hε : opNormRect (H - H') ≤ ε) (w : {j // O j} → ℝ) :
    (1 + ε / lam)⁻¹ * (w ⬝ᵥ (omitCurv O H' *ᵥ w)) ≤ w ⬝ᵥ (omitCurv O H *ᵥ w) ∧
      (1 + lamBar * ε / lam ^ 2)⁻¹ * (w ⬝ᵥ (omitCurv O H' *ᵥ w)) ≤
        (1 + ε / lam)⁻¹ * (w ⬝ᵥ (omitCurv O H' *ᵥ w)) := by
  have hε0 : 0 ≤ ε := (opNormRect_nonneg _).trans hε
  obtain ⟨z, hz, hzq⟩ := exists_quad_eq_omitCurv O hH hlam hpos w
  have h1 := omitCurv_le_quad O hH' hlam hpos' w z hz
  have hd := abs_dot_le_opNormRect (H - H') z z
  have hzz : √(sqNorm z) * √(sqNorm z) = sqNorm z := Real.mul_self_sqrt (sqNorm_nonneg z)
  have hdiff : z ⬝ᵥ (H' *ᵥ z) ≤ z ⬝ᵥ (H *ᵥ z) + ε * sqNorm z := by
    have : z ⬝ᵥ ((H - H') *ᵥ z) = z ⬝ᵥ (H *ᵥ z) - z ⬝ᵥ (H' *ᵥ z) := by
      rw [sub_mulVec, dotProduct_sub]
    rw [this, mul_assoc, hzz] at hd
    have := mul_le_mul_of_nonneg_right hε (sqNorm_nonneg z)
    linarith [neg_abs_le (z ⬝ᵥ (H *ᵥ z) - z ⬝ᵥ (H' *ᵥ z))]
  have hzH := hpos z
  have hS' : 0 ≤ w ⬝ᵥ (omitCurv O H' *ᵥ w) := by
    obtain ⟨z', -, hz'q⟩ := exists_quad_eq_omitCurv O hH' hlam hpos' w
    rw [← hz'q]; exact le_trans (mul_nonneg hlam.le (sqNorm_nonneg _)) (hpos' z')
  constructor
  · rw [inv_mul_le_iff₀ (by positivity), ← hzq]
    have h2 : ε * sqNorm z ≤ ε / lam * z ⬝ᵥ (H *ᵥ z) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam]; nlinarith
    nlinarith
  · refine mul_le_mul_of_nonneg_right ?_ hS'
    refine inv_anti₀ (by positivity) ?_
    have : ε / lam ≤ lamBar * ε / lam ^ 2 := by
      rw [div_le_div_iff₀ hlam (by positivity)]
      have := mul_le_mul_of_nonneg_left hll (mul_nonneg hε0 hlam.le)
      nlinarith
    linarith

/-- `appC:lem:schur`(d): for `U = T ∪ A` (with `A = ¬T`) and `O ⊆ T`,
`{(H_{TT}⁻¹)_{OO}}⁻¹ ⪰ {(H⁻¹)_{OO}}⁻¹ ⪰ (1 + λ̄‖H_{TA}‖²_op/λ³)⁻¹{(H_{TT}⁻¹)_{OO}}⁻¹`. The vector
`w ∈ ℝ^O` is read on `O ⊆ T` as `w_T`. Only `λ ≤ λ̄` and the lower bound are used; `A ≠ ∅` is not
needed.

Status: proved. -/
theorem omitCurv_sub (T : ι → Prop) [DecidablePred T] (hOT : ∀ j, O j → T j) (hH : Hᵀ = H)
    (hlam : 0 < lam) (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x)) {lamBar : ℝ}
    (hll : lam ≤ lamBar) (w : {j // O j} → ℝ) :
    w ⬝ᵥ (omitCurv O H *ᵥ w) ≤
        (fun j : {j : {j // T j} // O j.1} ↦ w ⟨j.1.1, j.2⟩) ⬝ᵥ
          (omitCurv (fun j : {j // T j} ↦ O j.1) (blk₁₁ T H) *ᵥ
            fun j : {j : {j // T j} // O j.1} ↦ w ⟨j.1.1, j.2⟩) ∧
      (1 + lamBar * opNormRect (blk₁₂ T H) ^ 2 / lam ^ 3)⁻¹ *
          ((fun j : {j : {j // T j} // O j.1} ↦ w ⟨j.1.1, j.2⟩) ⬝ᵥ
            (omitCurv (fun j : {j // T j} ↦ O j.1) (blk₁₁ T H) *ᵥ
              fun j : {j : {j // T j} // O j.1} ↦ w ⟨j.1.1, j.2⟩)) ≤
        w ⬝ᵥ (omitCurv O H *ᵥ w) := by
  set wT : {j : {j // T j} // O j.1} → ℝ := fun j ↦ w ⟨j.1.1, j.2⟩
  set HT := blk₁₁ T H
  have hHT : HTᵀ = HT := blk₁₁_transpose T hH
  have hposT : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (HT *ᵥ x) := blk₁₁_pos T hpos
  constructor
  · obtain ⟨zT, hzT, hzTq⟩ :=
      exists_quad_eq_omitCurv (fun j : {j // T j} ↦ O j.1) hHT hlam hposT wT
    rw [← hzTq, quad_blk₁₁]
    refine omitCurv_le_quad O hH hlam hpos w _ fun j ↦ ?_
    have := joinP_apply_pos T zT 0 ⟨j.1, hOT _ j.2⟩
    simp only at this
    rw [this, hzT ⟨⟨j.1, hOT _ j.2⟩, j.2⟩]
  · obtain ⟨z, hz, hzq⟩ := exists_quad_eq_omitCurv O hH hlam hpos w
    set a : {j // T j} → ℝ := fun j ↦ z j
    set c : {j // ¬T j} → ℝ := fun j ↦ z j
    have hzj : z = joinP T a c := by
      funext j
      by_cases hj : T j
      · exact (joinP_apply_pos T a c ⟨j, hj⟩).symm
      · exact (joinP_apply_neg T a c ⟨j, hj⟩).symm
    set q := z ⬝ᵥ (H *ᵥ z)
    set op := opNormRect (blk₁₂ T H)
    have hST : wT ⬝ᵥ (omitCurv (fun j : {j // T j} ↦ O j.1) HT *ᵥ wT) ≤ a ⬝ᵥ (HT *ᵥ a) :=
      omitCurv_le_quad _ hHT hlam hposT wT a fun j ↦ hz ⟨j.1.1, j.2⟩
    have hsplit : q = a ⬝ᵥ (HT *ᵥ a) + 2 * (a ⬝ᵥ (blk₁₂ T H *ᵥ c))
        + c ⬝ᵥ (blk₂₂ T H *ᵥ c) := by
      have h21 : c ⬝ᵥ (blk₂₁ T H *ᵥ a) = a ⬝ᵥ (blk₁₂ T H *ᵥ c) := by
        rw [blk₂₁_eq_transpose T hH, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      simp only [q]
      rw [hzj, quad_joinP, h21]
      ring
    have hc := blk₂₂_pos T hpos c
    have hX := abs_dot_le_opNormRect (blk₁₂ T H) a c
    have ha : sqNorm a ≤ sqNorm z := sqNorm_le_of_restrict T z
    have hzq0 := hpos z
    have hop : 0 ≤ op := opNormRect_nonneg _
    set A := √(sqNorm a)
    set C := √(sqNorm c)
    have hA2 : A ^ 2 = sqNorm a := Real.sq_sqrt (sqNorm_nonneg a)
    have hC2 : C ^ 2 = sqNorm c := Real.sq_sqrt (sqNorm_nonneg c)
    have hamgm : 2 * (op * A * C) - lam * C ^ 2 ≤ op ^ 2 * A ^ 2 / lam := by
      rw [le_div_iff₀ hlam]; nlinarith [sq_nonneg (op * A - lam * C)]
    have hA2q : op ^ 2 * A ^ 2 / lam ≤ op ^ 2 / lam ^ 2 * q := by
      rw [hA2, div_mul_eq_mul_div, div_le_div_iff₀ hlam (by positivity)]
      have : lam * sqNorm a ≤ q := le_trans (mul_le_mul_of_nonneg_left ha hlam.le) hzq0
      have := mul_le_mul_of_nonneg_left this (mul_nonneg (sq_nonneg op) hlam.le)
      nlinarith
    have hq0 : 0 ≤ q := le_trans (mul_nonneg hlam.le (sqNorm_nonneg z)) hzq0
    have hqa : a ⬝ᵥ (HT *ᵥ a) ≤ (1 + op ^ 2 / lam ^ 2) * q := by
      have := neg_abs_le (a ⬝ᵥ (blk₁₂ T H *ᵥ c))
      rw [hC2] at hamgm
      nlinarith
    have hfac : (1 + op ^ 2 / lam ^ 2) * q ≤ (1 + lamBar * op ^ 2 / lam ^ 3) * q := by
      refine mul_le_mul_of_nonneg_right ?_ hq0
      have : op ^ 2 / lam ^ 2 ≤ lamBar * op ^ 2 / lam ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left hll (mul_nonneg (sq_nonneg op) (pow_nonneg hlam.le 2))
        nlinarith
      linarith
    have hlb : 0 < lamBar := hlam.trans_le hll
    rw [inv_mul_le_iff₀ (by positivity), ← hzq]
    linarith

/-- The omission curvature is invariant under a relabelling `e : ι' ≃ ι` of the indices.

Status: proved. -/
theorem omitCurv_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)
    (hH : Hᵀ = H) (hlam : 0 < lam) (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x))
    (w : {j // O j} → ℝ) :
    (fun i : {i // O (e i)} ↦ w ⟨e i, i.2⟩) ⬝ᵥ (omitCurv (fun i ↦ O (e i)) (H.submatrix e e) *ᵥ
      fun i : {i // O (e i)} ↦ w ⟨e i, i.2⟩) = w ⬝ᵥ (omitCurv O H *ᵥ w) := by
  have hq : ∀ x : ι' → ℝ, x ⬝ᵥ (H.submatrix e e *ᵥ x) = (x ∘ e.symm) ⬝ᵥ (H *ᵥ (x ∘ e.symm)) := by
    intro x
    rw [submatrix_mulVec_equiv]
    unfold dotProduct
    exact Fintype.sum_equiv e _ _ fun i ↦ by simp
  have hn : ∀ x : ι' → ℝ, sqNorm (x ∘ e.symm) = sqNorm x := fun x ↦
    Fintype.sum_equiv e.symm _ _ fun i ↦ rfl
  have hH' : (H.submatrix e e)ᵀ = H.submatrix e e := by rw [transpose_submatrix, hH]
  have hpos' : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H.submatrix e e *ᵥ x) := fun x ↦ by
    rw [hq, ← hn x]; exact hpos _
  apply le_antisymm
  · obtain ⟨z, hz, hzq⟩ := exists_quad_eq_omitCurv O hH hlam hpos w
    rw [← hzq]
    have := omitCurv_le_quad (fun i ↦ O (e i)) hH' hlam hpos' (fun i ↦ w ⟨e i, i.2⟩) (z ∘ e)
      fun i ↦ hz ⟨e i, i.2⟩
    rwa [hq, show (z ∘ e) ∘ e.symm = z by funext j; simp] at this
  · obtain ⟨z, hz, hzq⟩ :=
      exists_quad_eq_omitCurv (fun i ↦ O (e i)) hH' hlam hpos' (fun i ↦ w ⟨e i, i.2⟩)
    rw [← hzq, hq]
    refine omitCurv_le_quad O hH hlam hpos w _ fun j ↦ ?_
    have := hz ⟨e.symm j, by simpa using j.2⟩
    simp only [Function.comp_apply] at this ⊢
    rw [this]
    congr 1
    exact Subtype.ext (by simp)

end PD

end Schur

/-! ### Index sets inside a support -/

section Index

variable {p : ℕ}

/-- `{j ∈ S : j ∈ O} ≃ O` for `O ⊆ S`. -/
def subEqv {O S : Finset (Fin p)} (h : O ⊆ S) : {j : S // (j : Fin p) ∈ O} ≃ O where
  toFun j := ⟨j.1.1, j.2⟩
  invFun j := ⟨⟨j.1, h j.2⟩, j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `{j ∈ S ∪ A : j ∉ S} ≃ A` for `A` disjoint from `S`. -/
def compEqv {S A : Finset (Fin p)} (hA : Disjoint S A) :
    {j : (S ∪ A : Finset (Fin p)) // (j : Fin p) ∉ S} ≃ A where
  toFun j := ⟨j.1.1, (Finset.mem_union.mp j.1.2).resolve_left j.2⟩
  invFun j := ⟨⟨j.1, Finset.mem_union_right _ j.2⟩, Finset.disjoint_right.mp hA j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma sqNorm_sub_index {O S : Finset (Fin p)} (h : O ⊆ S) (w : O → ℝ) :
    sqNorm (fun j : {j : S // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩) = sqNorm w :=
  Fintype.sum_equiv (subEqv h) _ _ fun _ ↦ rfl

end Index

/-! ### The omission curvature -/

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- The omission curvature `{({∇²E₀[J_{S₀∪A}](β⋆, 0_A)}⁻¹)_{OO}}⁻¹` of the pair `(O, A)`: the Schur
complement of the retained block `(S₀ \ O) ∪ A`. -/
noncomputable def omissionCurv (O A : Finset (Fin p)) :
    Matrix {j : (θ.supp ∪ A : Finset (Fin p)) // (j : Fin p) ∈ O}
      {j : (θ.supp ∪ A : Finset (Fin p)) // (j : Fin p) ∈ O} ℝ :=
  omitCurv (fun j : (θ.supp ∪ A : Finset (Fin p)) ↦ (j : Fin p) ∈ O)
    (s.popHess θ (θ.supp ∪ A) (pad _ (s.betaStar θ)))

/-- The curvature `{({∇²E₀[J_{S₀}](β⋆)}⁻¹)_{OO}}⁻¹` of Section 3 (the case `A = ∅`, on `S₀`). -/
noncomputable def omissionCurv₀ (O : Finset (Fin p)) :
    Matrix {j : θ.supp // (j : Fin p) ∈ O} {j : θ.supp // (j : Fin p) ∈ O} ℝ :=
  omitCurv (fun j : θ.supp ↦ (j : Fin p) ∈ O) (s.popHess θ θ.supp (s.betaStar θ))

/-- `β⋆_O`, the omitted coordinates of `β⋆`. -/
noncomputable def betaStarO (O : Finset (Fin p)) : {j : θ.supp // (j : Fin p) ∈ O} → ℝ :=
  fun j ↦ s.betaStar θ j.1

/-- The per-omission gap `Δ_O = n β⋆_Oᵀ{({∇²E₀[J_{S₀}](β⋆)}⁻¹)_{OO}}⁻¹β⋆_O/(2|O|)` (Section 3). -/
noncomputable def DeltaO (O : Finset (Fin p)) : ℝ :=
  n * (s.betaStarO θ O ⬝ᵥ (s.omissionCurv₀ θ O *ᵥ s.betaStarO θ O)) / (2 * O.card)

/-- `ξ_A = α²‖G_{S₀,A}‖_op + 2αω(B + r)‖(L_j)_{j∈A}‖/√n` of `appC:cor:omission`. -/
noncomputable def xiA (B r : ℝ) (A : Finset (Fin p)) : ℝ :=
  s.α ^ 2 * opNormRect (θ.Gblk s θ.supp A)
    + 2 * s.α * s.ω * (B + r) * √(∑ j ∈ A, s.scoreBias θ j ^ 2) / √(n : ℝ)

lemma vecMulVec_mulVec' {ι κ : Type*} [Fintype κ] (x : ι → ℝ) (y z : κ → ℝ) :
    vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  funext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The bound `‖{∇²E₀[J_{S₀∪A}](β⋆, 0_A)}_{S₀A}‖_op ≤ ξ_A` of the proof of `appC:cor:omission`.

Status: proved. -/
theorem cross_block_le (hn : 0 < n) {sbar : ℕ} {B κ δ ε₀ r : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hr : s.RadiusCond B r) (hε : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r)
    {A : Finset (Fin p)} (hA : Disjoint θ.supp A)
    (hUA : θ.supp ∪ A ∈ θ.calU sbar) :
    opNormRect (blk₁₂ (fun j : (θ.supp ∪ A : Finset (Fin p)) ↦ (j : Fin p) ∈ θ.supp)
      (s.popHess θ (θ.supp ∪ A) (pad _ (s.betaStar θ)))) ≤ s.xiA θ B r A := by
  obtain ⟨⟨-, -, hdist, hDr⟩, -, -⟩ := s.identification θ hn hB hκ hδ0 hδ hD1 hr hε hD2
  obtain ⟨-, -, -, hAS, -⟩ := s.identities_d θ hn hB hκ hδ0 hδ hD1 hr hε hD2 A hUA
  have hU : θ.supp ⊆ θ.supp ∪ A := Finset.subset_union_left
  set U := θ.supp ∪ A
  set HU := s.popHess θ U (pad U (s.betaStar θ))
  set eS := subEqv hU
  set eA := compEqv hA
  set v := s.v (s.betaStar θ)
  set bS : {j : U // (j : Fin p) ∈ θ.supp} → ℝ := fun i ↦ s.betaStar θ (eS i)
  set Lk : {j : U // (j : Fin p) ∉ θ.supp} → ℝ := fun k ↦ s.scoreBias θ k
  have hsym := s.popHess_transpose θ U (pad U (s.betaStar θ))
  have hM : blk₁₂ (fun j : U ↦ (j : Fin p) ∈ θ.supp) HU =
      (s.α ^ 2 / v) • (θ.Gblk s θ.supp A).submatrix eS eA
        - (2 * s.α * s.ω / (√(n : ℝ) * v ^ 2)) • vecMulVec bS Lk := by
    ext i k
    have e1 : HU i k = HU k i := congrFun (congrFun hsym k) i
    have e2 := hAS k.1 i.1 k.2 i.2
    have e3 : θ.G s k i = θ.G s i k := congrFun (congrFun (θ.G_transpose s) i) k
    simp only [blk₁₂, submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul]
    rw [e1, e2, e3]
    simp only [Truth.Gblk, submatrix_apply, bS, Lk, eS, eA, subEqv, compEqv, Equiv.coe_fn_mk]
    ring
  have hv1 : 1 ≤ v := s.one_le_v _
  have hα := s.α_pos
  have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  have hr0 : 0 < r := hr.1
  -- `‖β⋆‖ ≤ B + r`
  have hbs : √(sqNorm (s.betaStar θ)) ≤ B + r := by
    have h1 := sqrt_sqNorm_add_le (s.betaStar θ - restr θ.supp θ.β0) (restr θ.supp θ.β0)
    rw [sub_add_cancel, sqNorm_restr (θ.β0_zero_off (subset_refl _))] at h1
    linarith
  have hnS : ∀ x : {j : U // (j : Fin p) ∈ θ.supp} → ℝ, sqNorm (x ∘ eS.symm) = sqNorm x :=
    fun x ↦ Fintype.sum_equiv eS.symm _ _ fun _ ↦ rfl
  have hnA : ∀ y : {j : U // (j : Fin p) ∉ θ.supp} → ℝ, sqNorm (y ∘ eA.symm) = sqNorm y :=
    fun y ↦ Fintype.sum_equiv eA.symm _ _ fun _ ↦ rfl
  have hbS : sqNorm bS = sqNorm (s.betaStar θ) := Fintype.sum_equiv eS _ _ fun _ ↦ rfl
  have hLk : sqNorm Lk = ∑ j ∈ A, s.scoreBias θ j ^ 2 := by
    rw [← Finset.sum_coe_sort A]
    exact Fintype.sum_equiv eA _ _ fun _ ↦ rfl
  set opG := opNormRect (θ.Gblk s θ.supp A)
  set LA := √(∑ j ∈ A, s.scoreBias θ j ^ 2)
  have hopG : 0 ≤ opG := opNormRect_nonneg _
  have hLA : 0 ≤ LA := Real.sqrt_nonneg _
  have hξ0 : 0 ≤ s.xiA θ B r A := by unfold Scales.xiA; positivity
  refine opNormRect_le _ hξ0 fun x y hx hy ↦ ?_
  have hG : x ⬝ᵥ ((θ.Gblk s θ.supp A).submatrix eS eA *ᵥ y) =
      (x ∘ eS.symm) ⬝ᵥ (θ.Gblk s θ.supp A *ᵥ (y ∘ eA.symm)) := by
    rw [submatrix_mulVec_equiv]
    exact Fintype.sum_equiv eS _ _ fun _ ↦ by simp
  have h1 := abs_dot_le_opNormRect (θ.Gblk s θ.supp A) (x ∘ eS.symm) (y ∘ eA.symm)
  rw [hnS, hnA, hx, hy, Real.sqrt_one, mul_one, mul_one, ← hG] at h1
  have h2 := abs_dot_le x bS
  rw [hx, hbS, Real.sqrt_one, one_mul] at h2
  have h3 := abs_dot_le Lk y
  rw [hy, hLk, Real.sqrt_one, mul_one] at h3
  rw [hM, sub_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec', dotProduct_sub,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  set c1 := s.α ^ 2 / v
  set c2 := 2 * s.α * s.ω / (√(n : ℝ) * v ^ 2)
  have hc1 : c1 ≤ s.α ^ 2 := div_le_self (by positivity) hv1
  have hc2 : c2 ≤ 2 * s.α * s.ω / √(n : ℝ) := by
    apply div_le_div_of_nonneg_left (by positivity) hsn
    exact le_mul_of_one_le_right hsn.le (by nlinarith)
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  have k1 : |c1 * (x ⬝ᵥ ((θ.Gblk s θ.supp A).submatrix eS eA *ᵥ y))| ≤ s.α ^ 2 * opG := by
    rw [abs_mul, abs_of_nonneg hc10]
    exact mul_le_mul hc1 h1 (abs_nonneg _) (by positivity)
  have k2 : |c2 * ((Lk ⬝ᵥ y) * (x ⬝ᵥ bS))| ≤
      2 * s.α * s.ω * (B + r) * LA / √(n : ℝ) := by
    rw [abs_mul, abs_of_nonneg hc20, abs_mul]
    have hp : |Lk ⬝ᵥ y| * |x ⬝ᵥ bS| ≤ LA * (B + r) :=
      mul_le_mul h3 (h2.trans hbs) (abs_nonneg _) hLA
    calc c2 * (|Lk ⬝ᵥ y| * |x ⬝ᵥ bS|) ≤ (2 * s.α * s.ω / √(n : ℝ)) * (LA * (B + r)) :=
          mul_le_mul hc2 hp (by positivity) (by positivity)
      _ = 2 * s.α * s.ω * (B + r) * LA / √(n : ℝ) := by ring
  unfold Scales.xiA
  calc |c1 * (x ⬝ᵥ ((θ.Gblk s θ.supp A).submatrix eS eA *ᵥ y)) - c2 * ((Lk ⬝ᵥ y) * (x ⬝ᵥ bS))|
      ≤ |c1 * (x ⬝ᵥ ((θ.Gblk s θ.supp A).submatrix eS eA *ᵥ y))|
        + |c2 * ((Lk ⬝ᵥ y) * (x ⬝ᵥ bS))| := abs_sub _ _
    _ ≤ _ := add_le_add k1 k2

/-- Corollary `appC:cor:omission` (Bounds on the omission curvature), at a fixed `n ≥ 1`. Let
`∅ ≠ O ⊆ S₀`, `A ⊆ S₀ᶜ` with `|S₀| - |O| + |A| ≤ s̄`, and write `S_A` for the omission curvature
of `(O, A)` (`omissionCurv`) and `S_∅` for that of Section 3 (`omissionCurv₀`). On every
`w ∈ ℝ^O` (read on `O ⊆ S₀ ∪ A` and on `O ⊆ S₀`):
`λ_D‖w‖² ≤ wᵀS_Aw ≤ wᵀS_∅w ≤ (λ_+ - 1)‖w‖²`; `λ_D ≤ 1/({∇²E₀[J_{S₀}](β⋆)}⁻¹)_{jj} ≤ λ_+ - 1`;
`‖{∇²E₀[J_{S₀∪A}](β⋆, 0_A)}_{S₀A}‖_op ≤ ξ_A`; `wᵀS_Aw ≥ (1 + (λ_+ - 1)ξ_A²/λ_D³)⁻¹ wᵀS_∅w`;
and `Δ_O ≥ ½λ_D n‖β⋆_O‖²/|O|`.

Status: proved. -/
theorem omission (hn : 0 < n) {sbar : ℕ} {B κ δ ε₀ r : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hr : s.RadiusCond B r) (hε : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r)
    {O A : Finset (Fin p)} (hO : O.Nonempty)
    (hOS : O ⊆ θ.supp) (hA : Disjoint θ.supp A) (hcard : θ.supp.card - O.card + A.card ≤ sbar) :
    (∀ w : O → ℝ,
      s.lamD θ B κ δ r * sqNorm w ≤
        (fun j : {j : (θ.supp ∪ A : Finset (Fin p)) // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩) ⬝ᵥ
          (s.omissionCurv θ O A *ᵥ
            fun j : {j : (θ.supp ∪ A : Finset (Fin p)) // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩) ∧
      (fun j : {j : (θ.supp ∪ A : Finset (Fin p)) // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩) ⬝ᵥ
          (s.omissionCurv θ O A *ᵥ
            fun j : {j : (θ.supp ∪ A : Finset (Fin p)) // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩) ≤
        (fun j : {j : θ.supp // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩) ⬝ᵥ
          (s.omissionCurv₀ θ O *ᵥ fun j : {j : θ.supp // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩) ∧
      (fun j : {j : θ.supp // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩) ⬝ᵥ
          (s.omissionCurv₀ θ O *ᵥ fun j : {j : θ.supp // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩) ≤
        (s.lamPlus B κ - 1) * sqNorm w) ∧
    (∀ j : θ.supp, s.lamD θ B κ δ r ≤ 1 / (s.popHess θ θ.supp (s.betaStar θ))⁻¹ j j ∧
      1 / (s.popHess θ θ.supp (s.betaStar θ))⁻¹ j j ≤ s.lamPlus B κ - 1) ∧
    opNormRect (blk₁₂ (fun j : (θ.supp ∪ A : Finset (Fin p)) ↦ (j : Fin p) ∈ θ.supp)
      (s.popHess θ (θ.supp ∪ A) (pad _ (s.betaStar θ)))) ≤ s.xiA θ B r A ∧
    (∀ w : O → ℝ,
      (1 + (s.lamPlus B κ - 1) * s.xiA θ B r A ^ 2 / s.lamD θ B κ δ r ^ 3)⁻¹ *
          ((fun j : {j : θ.supp // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩) ⬝ᵥ
            (s.omissionCurv₀ θ O *ᵥ fun j : {j : θ.supp // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩)) ≤
        (fun j : {j : (θ.supp ∪ A : Finset (Fin p)) // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩) ⬝ᵥ
          (s.omissionCurv θ O A *ᵥ
            fun j : {j : (θ.supp ∪ A : Finset (Fin p)) // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩)) ∧
    s.lamD θ B κ δ r * n * sqNorm (s.betaStarO θ O) / (2 * O.card) ≤ s.DeltaO θ O := by
  have hU : θ.supp ⊆ θ.supp ∪ A := Finset.subset_union_left
  have hOU : O ⊆ θ.supp ∪ A := hOS.trans hU
  have hUA : θ.supp ∪ A ∈ θ.calU sbar := by
    refine Truth.mem_calU.mpr ⟨hU, ?_⟩
    rw [Finset.union_sdiff_left]
    exact (Finset.card_le_card Finset.sdiff_subset).trans (by omega)
  have hS : θ.supp ∈ θ.calU sbar := Truth.mem_calU.mpr ⟨subset_refl _, by simp⟩
  set U := θ.supp ∪ A
  set HU := s.popHess θ U (pad U (s.betaStar θ))
  set H0 := s.popHess θ θ.supp (s.betaStar θ)
  set lam := s.lamD θ B κ δ r
  set lamBar := s.lamPlus B κ - 1
  have hlam : 0 < lam := by
    have := hD2.2.1
    have ha : 0 < s.α * s.τx ^ 2 := mul_pos s.α_pos (pow_pos s.τx_pos 2)
    have hω := s.ω_pos
    exact lt_of_lt_of_le (by positivity) this
  have hHU : HUᵀ = HU := s.popHess_transpose θ U _
  have hH0 : H0ᵀ = H0 := s.popHess_transpose θ θ.supp _
  have hbU := s.hess_pad_bounds θ hn hB hκ hδ0 hδ hD1 hr hε hD2 hUA
  have hb0 := (s.identities_c θ hn hB hκ hδ0 hδ hD1 hr hε hD2).2
  have hposU : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (HU *ᵥ x) := fun x ↦ (hbU x).1
  have hupU : ∀ x, x ⬝ᵥ (HU *ᵥ x) ≤ lamBar * sqNorm x := fun x ↦ (hbU x).2
  have hpos0 : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H0 *ᵥ x) := fun x ↦ (hb0 x).1
  have hup0 : ∀ x, x ⬝ᵥ (H0 *ᵥ x) ≤ lamBar * sqNorm x := fun x ↦ (hb0 x).2
  have hll : lam ≤ lamBar := by
    obtain ⟨j, hj⟩ := hO
    have h1 := hb0 (Pi.single ⟨j, hOS hj⟩ 1)
    rw [sqNorm_single] at h1
    linarith [h1.1, h1.2]
  -- the `S₀S₀` block of `H_U` is `H₀`, relabelled
  set T : U → Prop := fun j ↦ (j : Fin p) ∈ θ.supp
  set e : θ.supp ≃ {j : U // T j} := (subEqv hU).symm
  have hsub : (blk₁₁ T HU).submatrix e e = H0 := by
    ext i j
    exact s.hess_pad_supp θ hn hU _ _ i.2 j.2
  have hHT : (blk₁₁ T HU)ᵀ = blk₁₁ T HU := blk₁₁_transpose T hHU
  have hposT := blk₁₁_pos T hposU
  have hre : ∀ w : O → ℝ,
      (fun j : {j : θ.supp // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩) ⬝ᵥ
          (s.omissionCurv₀ θ O *ᵥ fun j : {j : θ.supp // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩) =
        (fun j : {j : {j : U // T j} // (j.1 : Fin p) ∈ O} ↦ w ⟨j.1.1.1, j.2⟩) ⬝ᵥ
          (omitCurv (fun j : {j : U // T j} ↦ (j.1 : Fin p) ∈ O) (blk₁₁ T HU) *ᵥ
            fun j : {j : {j : U // T j} // (j.1 : Fin p) ∈ O} ↦ w ⟨j.1.1.1, j.2⟩) := by
    intro w
    rw [← omitCurv_reindex (fun j : {j : U // T j} ↦ (j.1 : Fin p) ∈ O) e hHT hlam hposT, hsub]
    rfl
  have hS0nn : ∀ w : O → ℝ, 0 ≤ (fun j : {j : θ.supp // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩) ⬝ᵥ
      (s.omissionCurv₀ θ O *ᵥ fun j : {j : θ.supp // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩) :=
    fun w ↦ le_trans (mul_nonneg hlam.le (sqNorm_nonneg _))
      (omitCurv_bounds _ hH0 hlam hpos0 hup0 _).1
  have hcross := s.cross_block_le θ hn hB hκ hδ0 hδ hD1 hr hε hD2 hA hUA
  refine ⟨fun w ↦ ⟨?_, ?_, ?_⟩, fun j ↦ inv_diag_bounds hH0 hlam hpos0 hup0 j, hcross,
    fun w ↦ ?_, ?_⟩
  · have := (omitCurv_bounds (fun j : U ↦ (j : Fin p) ∈ O) hHU hlam hposU hupU
      (fun j : {j : U // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩)).1
    rwa [sqNorm_sub_index hOU] at this
  · rw [hre]
    exact (omitCurv_sub (fun j : U ↦ (j : Fin p) ∈ O) T (fun j hj ↦ hOS hj) hHU hlam hposU hll
      _).1
  · have := omitCurv_bounds (fun j : θ.supp ↦ (j : Fin p) ∈ O) hH0 hlam hpos0 hup0
      (fun j : {j : θ.supp // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩)
    rw [sqNorm_sub_index hOS] at this
    exact this.2.1.trans this.2.2
  · have hd := (omitCurv_sub (fun j : U ↦ (j : Fin p) ∈ O) T (fun j hj ↦ hOS hj) hHU hlam hposU
      hll (fun j : {j : U // (j : Fin p) ∈ O} ↦ w ⟨j.1.1, j.2⟩)).2
    rw [← hre] at hd
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (hS0nn w)) hd
    have hlb : 0 < lamBar := hlam.trans_le hll
    have hop0 := opNormRect_nonneg (blk₁₂ T HU)
    refine inv_anti₀ (by positivity) ?_
    have : opNormRect (blk₁₂ T HU) ^ 2 ≤ s.xiA θ B r A ^ 2 := pow_le_pow_left₀ hop0 hcross 2
    have : lamBar * opNormRect (blk₁₂ T HU) ^ 2 / lam ^ 3 ≤
        lamBar * s.xiA θ B r A ^ 2 / lam ^ 3 := by gcongr
    linarith
  · have := (omitCurv_bounds (fun j : θ.supp ↦ (j : Fin p) ∈ O) hH0 hlam hpos0 hup0
      (s.betaStarO θ O)).1
    unfold Scales.DeltaO
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [show lam * n * sqNorm (s.betaStarO θ O) = n * (lam * sqNorm (s.betaStarO θ O)) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hn0) (by positivity)

end Scales

end BayesEIVR
