import BayesEIVR.Linalg
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Determinants, eigenvalue bounds and Schur complements

Block decompositions with respect to a predicate `P` on the index type: the blocks `M₁₁, M₁₂, M₂₁, M₂₂` of `M`
indexed by `{j // P j}` and `{j // ¬P j}`, the Schur complement `M₂₂ - M₂₁ M₁₁⁻¹ M₁₂` of the `11` block, the
determinant identity `det M = det M₁₁ · det(Schur)`, the identity `{(M⁻¹)₂₂}⁻¹ = Schur`, and Loewner bounds on the
Schur complement. Also `μ^d ≤ det M` when `M ⪰ μ I`, `μ ≥ 0`.
-/

open Matrix

namespace BayesEIVR

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma isHermitian_of_transpose {M : Matrix ι ι ℝ} (hM : Mᵀ = M) : M.IsHermitian := by
  simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM

lemma sqNorm_eigenvector {M : Matrix ι ι ℝ} (hA : M.IsHermitian) (i : ι) :
    sqNorm (⇑(hA.eigenvectorBasis i) : ι → ℝ) = 1 := by
  have h1 : ‖hA.eigenvectorBasis i‖ = 1 := (hA.eigenvectorBasis).orthonormal.1 i
  rw [EuclideanSpace.norm_eq] at h1
  have h2 := congrArg (· ^ 2) h1
  simp only [one_pow] at h2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2
  unfold sqNorm
  simpa [Real.norm_eq_abs, sq_abs] using h2

lemma eigenvalue_quad {M : Matrix ι ι ℝ} (hA : M.IsHermitian) (i : ι) :
    (⇑(hA.eigenvectorBasis i) : ι → ℝ) ⬝ᵥ (M *ᵥ ⇑(hA.eigenvectorBasis i)) = hA.eigenvalues i := by
  rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, ← sqNorm_eq_dot, sqNorm_eigenvector,
    smul_eq_mul, mul_one]

/-- If `M ⪰ μ I` then every eigenvalue is at least `μ`. -/
lemma le_eigenvalue {M : Matrix ι ι ℝ} (hA : M.IsHermitian) {μ : ℝ}
    (h : ∀ x : ι → ℝ, μ * sqNorm x ≤ x ⬝ᵥ (M *ᵥ x)) (i : ι) : μ ≤ hA.eigenvalues i := by
  have := h ⇑(hA.eigenvectorBasis i)
  rwa [sqNorm_eigenvector, mul_one, eigenvalue_quad] at this

/-- If `M ⪯ μ I` then every eigenvalue is at most `μ`. -/
lemma eigenvalue_le {M : Matrix ι ι ℝ} (hA : M.IsHermitian) {μ : ℝ}
    (h : ∀ x : ι → ℝ, x ⬝ᵥ (M *ᵥ x) ≤ μ * sqNorm x) (i : ι) : hA.eigenvalues i ≤ μ := by
  have := h ⇑(hA.eigenvectorBasis i)
  rwa [sqNorm_eigenvector, mul_one, eigenvalue_quad] at this

/-- `μ^d ≤ det M` when `M ⪰ μ I` with `μ ≥ 0`. -/
theorem pow_le_det {M : Matrix ι ι ℝ} (hM : Mᵀ = M) {μ : ℝ} (hμ : 0 ≤ μ)
    (h : ∀ x : ι → ℝ, μ * sqNorm x ≤ x ⬝ᵥ (M *ᵥ x)) : μ ^ Fintype.card ι ≤ M.det := by
  have hA := isHermitian_of_transpose hM
  rw [hA.det_eq_prod_eigenvalues, ← Finset.card_univ, ← Finset.prod_const]
  simp only [RCLike.ofReal_real_eq_id, id]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ hμ) fun i _ ↦ le_eigenvalue hA h i

/-- `det M ≤ μ^d` when `0 ⪯ M ⪯ μ I`. -/
theorem det_le_pow {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (hpsd : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x))
    {μ : ℝ} (h : ∀ x : ι → ℝ, x ⬝ᵥ (M *ᵥ x) ≤ μ * sqNorm x) : M.det ≤ μ ^ Fintype.card ι := by
  have hA := isHermitian_of_transpose hM
  rw [hA.det_eq_prod_eigenvalues, ← Finset.card_univ, ← Finset.prod_const]
  simp only [RCLike.ofReal_real_eq_id, id]
  exact Finset.prod_le_prod₀ (fun i _ ↦ le_eigenvalue hA (μ := 0) (by simpa using hpsd) i)
    fun i _ ↦ eigenvalue_le hA h i

/-- `0 < det M` for a symmetric `M ⪰ μ I`, `μ > 0`. -/
theorem det_pos_of_quad {M : Matrix ι ι ℝ} (hM : Mᵀ = M) {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ x : ι → ℝ, μ * sqNorm x ≤ x ⬝ᵥ (M *ᵥ x)) : 0 < M.det :=
  lt_of_lt_of_le (pow_pos hμ _) (pow_le_det hM hμ.le h)

section Blocks

variable (P : ι → Prop) [DecidablePred P]

/-- The four blocks of `M` with respect to `P`. -/
def blk₁₁ (M : Matrix ι ι ℝ) : Matrix {j // P j} {j // P j} ℝ := M.submatrix Subtype.val Subtype.val
def blk₁₂ (M : Matrix ι ι ℝ) : Matrix {j // P j} {j // ¬P j} ℝ := M.submatrix Subtype.val Subtype.val
def blk₂₁ (M : Matrix ι ι ℝ) : Matrix {j // ¬P j} {j // P j} ℝ := M.submatrix Subtype.val Subtype.val
def blk₂₂ (M : Matrix ι ι ℝ) : Matrix {j // ¬P j} {j // ¬P j} ℝ :=
  M.submatrix Subtype.val Subtype.val

/-- The Schur complement `M₂₂ - M₂₁ M₁₁⁻¹ M₁₂` of the `11` block. -/
noncomputable def schur (M : Matrix ι ι ℝ) : Matrix {j // ¬P j} {j // ¬P j} ℝ :=
  blk₂₂ P M - blk₂₁ P M * (blk₁₁ P M)⁻¹ * blk₁₂ P M

lemma reindex_eq_fromBlocks (M : Matrix ι ι ℝ) :
    reindex (Equiv.sumCompl P).symm (Equiv.sumCompl P).symm M =
      fromBlocks (blk₁₁ P M) (blk₁₂ P M) (blk₂₁ P M) (blk₂₂ P M) := by
  ext (a | a) (b | b) <;> rfl

/-- `det M = det M₁₁ · det(M₂₂ - M₂₁ M₁₁⁻¹ M₁₂)`. -/
theorem det_eq_mul_det_schur (M : Matrix ι ι ℝ) (h₁₁ : IsUnit (blk₁₁ P M).det) :
    M.det = (blk₁₁ P M).det * (schur P M).det := by
  let _ := invertibleOfIsUnitDet _ h₁₁
  rw [← det_reindex_self (Equiv.sumCompl P).symm M, reindex_eq_fromBlocks, det_fromBlocks₁₁,
    invOf_eq_nonsing_inv]
  rfl

/-- `{(M⁻¹)₂₂}⁻¹ = M₂₂ - M₂₁ M₁₁⁻¹ M₁₂`, that is `(M⁻¹)₂₂ = Schur⁻¹`. -/
theorem blk₂₂_inv (M : Matrix ι ι ℝ) (hM : IsUnit M.det) (h₁₁ : IsUnit (blk₁₁ P M).det) :
    blk₂₂ P M⁻¹ = (schur P M)⁻¹ := by
  have hMM : M * M⁻¹ = 1 := mul_nonsing_inv M hM
  -- block equations from `M M⁻¹ = 1`
  have e12 : blk₁₁ P M * blk₁₂ P M⁻¹ + blk₁₂ P M * blk₂₂ P M⁻¹ = 0 := by
    ext i k
    have := congrFun (congrFun hMM i.1) k.1
    rw [Matrix.one_apply_ne (fun (h : i.1 = k.1) ↦ k.2 (h ▸ i.2)), Matrix.mul_apply,
      ← Fintype.sum_subtype_add_sum_subtype P] at this
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, blk₁₁, blk₁₂, blk₂₂,
      submatrix_apply]
    exact this
  have e22 : blk₂₁ P M * blk₁₂ P M⁻¹ + blk₂₂ P M * blk₂₂ P M⁻¹ = 1 := by
    ext i k
    have := congrFun (congrFun hMM i.1) k.1
    rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype P] at this
    simp only [Matrix.add_apply, Matrix.mul_apply, blk₂₁, blk₁₂, blk₂₂, submatrix_apply]
    rw [this]
    by_cases hik : i = k
    · subst hik; simp
    · rw [Matrix.one_apply_ne hik, Matrix.one_apply_ne (fun h ↦ hik (Subtype.ext h))]
  have hinv12 : blk₁₂ P M⁻¹ = -((blk₁₁ P M)⁻¹ * blk₁₂ P M * blk₂₂ P M⁻¹) := by
    have := congrArg (fun X ↦ (blk₁₁ P M)⁻¹ * X) e12
    simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc,
      nonsing_inv_mul _ h₁₁, Matrix.one_mul] at this
    rw [eq_neg_iff_add_eq_zero, this]
  symm
  apply inv_eq_right_inv
  rw [hinv12] at e22
  unfold schur
  rw [Matrix.sub_mul, ← e22]
  simp only [Matrix.mul_neg, Matrix.mul_assoc]
  abel

/-- Reassemble a vector from its two blocks. -/
def joinP (y : {j // P j} → ℝ) (z : {j // ¬P j} → ℝ) : ι → ℝ :=
  fun j ↦ if h : P j then y ⟨j, h⟩ else z ⟨j, h⟩

lemma sqNorm_joinP (y : {j // P j} → ℝ) (z : {j // ¬P j} → ℝ) :
    sqNorm (joinP P y z) = sqNorm y + sqNorm z := by
  unfold sqNorm
  rw [← Fintype.sum_subtype_add_sum_subtype P]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [joinP, j.2]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [joinP, j.2]

lemma mulVec_joinP_fst (M : Matrix ι ι ℝ) (y : {j // P j} → ℝ) (z : {j // ¬P j} → ℝ)
    (i : {j // P j}) :
    (M *ᵥ joinP P y z) i = (blk₁₁ P M *ᵥ y) i + (blk₁₂ P M *ᵥ z) i := by
  simp only [mulVec, dotProduct, blk₁₁, blk₁₂, submatrix_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype P]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [joinP, j.2]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [joinP, j.2]

lemma mulVec_joinP_snd (M : Matrix ι ι ℝ) (y : {j // P j} → ℝ) (z : {j // ¬P j} → ℝ)
    (i : {j // ¬P j}) :
    (M *ᵥ joinP P y z) i = (blk₂₁ P M *ᵥ y) i + (blk₂₂ P M *ᵥ z) i := by
  simp only [mulVec, dotProduct, blk₂₁, blk₂₂, submatrix_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype P]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [joinP, j.2]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [joinP, j.2]

lemma quad_joinP (M : Matrix ι ι ℝ) (y : {j // P j} → ℝ) (z : {j // ¬P j} → ℝ) :
    joinP P y z ⬝ᵥ (M *ᵥ joinP P y z) =
      y ⬝ᵥ (blk₁₁ P M *ᵥ y) + y ⬝ᵥ (blk₁₂ P M *ᵥ z) + z ⬝ᵥ (blk₂₁ P M *ᵥ y)
        + z ⬝ᵥ (blk₂₂ P M *ᵥ z) := by
  conv_lhs => rw [dotProduct, ← Fintype.sum_subtype_add_sum_subtype P]
  have h1 : ∑ i : {j // P j}, joinP P y z i * (M *ᵥ joinP P y z) i =
      y ⬝ᵥ (blk₁₁ P M *ᵥ y) + y ⬝ᵥ (blk₁₂ P M *ᵥ z) := by
    rw [← dotProduct_add, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mulVec_joinP_fst]; simp [joinP, i.2]
  have h2 : ∑ i : {j // ¬P j}, joinP P y z i * (M *ᵥ joinP P y z) i =
      z ⬝ᵥ (blk₂₁ P M *ᵥ y) + z ⬝ᵥ (blk₂₂ P M *ᵥ z) := by
    rw [← dotProduct_add, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mulVec_joinP_snd]; simp [joinP, i.2]
  rw [h1, h2]; ring

lemma blk₂₁_eq_transpose {M : Matrix ι ι ℝ} (hM : Mᵀ = M) : blk₂₁ P M = (blk₁₂ P M)ᵀ := by
  ext i j
  simp only [blk₂₁, blk₁₂, submatrix_apply, transpose_apply]
  exact (congrFun (congrFun hM _) _).symm

lemma blk₁₁_transpose {M : Matrix ι ι ℝ} (hM : Mᵀ = M) : (blk₁₁ P M)ᵀ = blk₁₁ P M := by
  ext i j
  simp only [blk₁₁, submatrix_apply, transpose_apply]
  exact congrFun (congrFun hM _) _

lemma blk₂₂_transpose {M : Matrix ι ι ℝ} (hM : Mᵀ = M) : (blk₂₂ P M)ᵀ = blk₂₂ P M := by
  ext i j
  simp only [blk₂₂, submatrix_apply, transpose_apply]
  exact congrFun (congrFun hM _) _

/-- The Schur complement as a minimum: with `y = -M₁₁⁻¹ M₁₂ z`, `(y, z)ᵀ M (y, z) = zᵀ (Schur) z`. -/
theorem quad_schur {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (h₁₁ : IsUnit (blk₁₁ P M).det)
    (z : {j // ¬P j} → ℝ) :
    joinP P (-((blk₁₁ P M)⁻¹ *ᵥ (blk₁₂ P M *ᵥ z))) z ⬝ᵥ
        (M *ᵥ joinP P (-((blk₁₁ P M)⁻¹ *ᵥ (blk₁₂ P M *ᵥ z))) z) =
      z ⬝ᵥ (schur P M *ᵥ z) := by
  set A := blk₁₁ P M
  set B := blk₁₂ P M
  set w := B *ᵥ z
  set y := -(A⁻¹ *ᵥ w)
  have hAy : A *ᵥ y = -w := by
    simp [y, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ h₁₁]
  have h21 : ∀ u : {j // P j} → ℝ, z ⬝ᵥ (blk₂₁ P M *ᵥ u) = u ⬝ᵥ w := by
    intro u
    rw [blk₂₁_eq_transpose P hM, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hAinv : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, blk₁₁_transpose P hM]
  have hyw : y ⬝ᵥ w = -(w ⬝ᵥ (A⁻¹ *ᵥ w)) := by
    simp only [y, neg_dotProduct, dotProduct_comm (A⁻¹ *ᵥ w) w]
  rw [quad_joinP, hAy, h21, dotProduct_neg]
  have hs : z ⬝ᵥ (schur P M *ᵥ z) = z ⬝ᵥ (blk₂₂ P M *ᵥ z) - w ⬝ᵥ (A⁻¹ *ᵥ w) := by
    simp only [schur, sub_mulVec, dotProduct_sub, ← mulVec_mulVec]
    congr 1
    rw [blk₂₁_eq_transpose P hM, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [hs, hyw]
  ring

/-- Lower Loewner bound: if `M ⪰ μ I` with `μ ≥ 0`, the Schur complement is `⪰ μ I`. -/
theorem schur_ge {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (h₁₁ : IsUnit (blk₁₁ P M).det) {μ : ℝ}
    (hμ : 0 ≤ μ) (h : ∀ x : ι → ℝ, μ * sqNorm x ≤ x ⬝ᵥ (M *ᵥ x)) (z : {j // ¬P j} → ℝ) :
    μ * sqNorm z ≤ z ⬝ᵥ (schur P M *ᵥ z) := by
  rw [← quad_schur P hM h₁₁ z]
  refine le_trans ?_ (h _)
  rw [sqNorm_joinP]
  nlinarith [sqNorm_nonneg (-((blk₁₁ P M)⁻¹ *ᵥ (blk₁₂ P M *ᵥ z)))]

/-- Upper Loewner bound: if `M₁₁ ⪰ 0` (and invertible), the Schur complement is `⪯ M₂₂`. -/
theorem schur_le {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (h₁₁ : IsUnit (blk₁₁ P M).det)
    (hpsd : ∀ u : {j // P j} → ℝ, 0 ≤ u ⬝ᵥ (blk₁₁ P M *ᵥ u)) (z : {j // ¬P j} → ℝ) :
    z ⬝ᵥ (schur P M *ᵥ z) ≤ z ⬝ᵥ (blk₂₂ P M *ᵥ z) := by
  set A := blk₁₁ P M
  set w := blk₁₂ P M *ᵥ z
  have hs : z ⬝ᵥ (schur P M *ᵥ z) = z ⬝ᵥ (blk₂₂ P M *ᵥ z) - w ⬝ᵥ (A⁻¹ *ᵥ w) := by
    simp only [schur, sub_mulVec, dotProduct_sub, ← mulVec_mulVec]
    congr 1
    rw [blk₂₁_eq_transpose P hM, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hw : 0 ≤ w ⬝ᵥ (A⁻¹ *ᵥ w) := by
    set u := A⁻¹ *ᵥ w
    have hAu : A *ᵥ u = w := by simp [u, mulVec_mulVec, mul_nonsing_inv _ h₁₁]
    have := hpsd u
    rwa [hAu, dotProduct_comm] at this
  linarith

lemma schur_transpose {M : Matrix ι ι ℝ} (hM : Mᵀ = M) : (schur P M)ᵀ = schur P M := by
  simp only [schur, transpose_sub, transpose_mul, blk₂₂_transpose P hM, transpose_nonsing_inv,
    blk₁₁_transpose P hM, blk₂₁_eq_transpose P hM, transpose_transpose, Matrix.mul_assoc]

end Blocks

end BayesEIVR
