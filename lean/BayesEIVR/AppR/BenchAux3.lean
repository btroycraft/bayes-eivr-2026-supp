import BayesEIVR.AppR.BenchAux1
import BayesEIVR.AppB.Nets
import BayesEIVR.AppD.SuperAux4
import BayesEIVR.Conditions

/-!
# The regression benchmark: projections, matrix concentration, and the event `𝓔_K`

Paper: Appendix R (`app:regression`), Subsection `appR:sec:proof` (construction and probability
bound of the regularity event `𝓔_K`, and display `appR:eq:Q0`).

This file builds the deterministic and probabilistic foundations of the proof of Proposition
`appR:prop:bench`:
- `R1At`: the per-`n` deterministic condition R1 on `(X_{0,S₀}, β₀)`.
- `projMat X S = X_S (X_Sᵀ X_S)⁻¹ X_Sᵀ` and its algebraic identities whenever `X_Sᵀ X_S ≻ 0`.
- Spectral orthonormal bases `U₀` (spanning `col(X_{0,S₀})`) and `U` (spanning `col(X_{0,S₀})ᗮ`),
  and the display `appR:eq:Q0` for `Q_{S₀}`.
- Self-contained proofs of the sparse Wishart deviation bound (replacing `appI:lem:wish`, via a
  `¼`-net and `chiSq_two_sided`) and the rectangular Gaussian operator-norm bound (replacing
  `appG:lem:norms`(b), via a `½`-net and `chiSq_upper_tail`).
- The regularity event `regEvent` (`𝓔_K`) and its probability bound
  `P(𝓔_Kᶜ) ≤ 8 / (e (p - |S₀|)) + e^{-n/10}` (`regEvent_compl_le`).

Departures from the paper:
- Clause (ii) uses the `½`-net constant `η_k² = 36 τ_x² σ² (|S₀| + (k + 1) log(e(p - |S₀|)))`
  in place of `12 τ_x² σ² (|S₀| + (2k + 1) log(e(p - |S₀|)))` (both of the same order; this avoids
  Gordon's theorem and Gaussian concentration).
- Clause (iii) is written via the explicit quadratic form
  `(X_Aᵀ (I - P_{S₀}) ε)ᵀ M_A⁻¹ (X_Aᵀ (I - P_{S₀}) ε)` on `{det M_A > 0}`, which agrees with
  `‖(P_{S₀ ∪ A} - P_{S₀}) ε‖²` whenever `M_A ≻ 0` (in particular on clause (i) when `δ_k < 1`)
  and is directly measurable for Tonelli's theorem.
-/

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped NNReal

namespace BayesEIVR.Regression

/-! ### Condition R1 at fixed `n` and explicit orthogonal projections -/

/-- Per-`n` deterministic part of condition R1 (`appR:sec:setting`):
`n C_R⁻¹ I ⪯ X_{0,S₀}ᵀ X_{0,S₀} ⪯ n C_R I` and `‖β₀‖ ≤ B`.
The distributional part of R1 (inactive columns i.i.d. `N_n(0, τ_x² σ² I_n)`, independent of `ε`)
is built into `regX` under `noiseLaw`. -/
def R1At (B CR : ℝ) {n p : ℕ} (θ : Truth n p) : Prop :=
  (∀ v : θ.supp → ℝ,
    (n : ℝ) * CR⁻¹ * sqNorm v ≤ v ⬝ᵥ (((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp) *ᵥ v) ∧
    v ⬝ᵥ (((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp) *ᵥ v) ≤ (n : ℝ) * CR * sqNorm v) ∧
  Real.sqrt (sqNorm θ.β0) ≤ B

lemma R1At_gram_posDef {B CR : ℝ} (hCR : 0 < CR) {n p : ℕ} (hn : 0 < n) {θ : Truth n p}
    (hR1 : R1At B CR θ) : ((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp).PosDef := by
  have hsym : ((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp)ᵀ =
      (Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp := by simp [transpose_mul]
  refine (posDef_iff_quad hsym).mpr fun v hv ↦ ?_
  have h1 := (hR1.1 v).1
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : 0 < sqNorm v := sqNorm_pos hv
  have hpos : 0 < (n : ℝ) * CR⁻¹ * sqNorm v := by positivity
  linarith

/-- Explicit orthogonal projection `P_S = X_S (X_Sᵀ X_S)⁻¹ X_Sᵀ` (valid whenever `X_Sᵀ X_S ≻ 0`). -/
noncomputable def projMat {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Xcol X S * ((Xcol X S)ᵀ * Xcol X S)⁻¹ * (Xcol X S)ᵀ

/-- Projected Gram matrix `M_A = X_Aᵀ (I - P_{S₀}) X_A` (`appR:sec:proof`). -/
noncomputable def Mmat {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S0 A : Finset (Fin p)) : Matrix A A ℝ :=
  (Xcol X A)ᵀ * (1 - projMat X S0) * Xcol X A

section Projections

variable {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)

lemma projMat_symm {S : Finset (Fin p)} :
    (projMat X S)ᵀ = projMat X S := by
  have hGT : ((Xcol X S)ᵀ * Xcol X S)ᵀ = (Xcol X S)ᵀ * Xcol X S := by simp [transpose_mul]
  simp only [projMat, transpose_mul, transpose_transpose, transpose_nonsing_inv, hGT,
    Matrix.mul_assoc]

lemma projMat_mul_Xcol {S : Finset (Fin p)} (hS : ((Xcol X S)ᵀ * Xcol X S).PosDef) :
    projMat X S * Xcol X S = Xcol X S := by
  have hu := isUnit_det_of_posDef hS
  calc projMat X S * Xcol X S
      = Xcol X S * (((Xcol X S)ᵀ * Xcol X S)⁻¹ * ((Xcol X S)ᵀ * Xcol X S)) := by
        simp only [projMat, Matrix.mul_assoc]
    _ = Xcol X S := by rw [nonsing_inv_mul _ hu, Matrix.mul_one]

lemma projMat_idem {S : Finset (Fin p)} (hS : ((Xcol X S)ᵀ * Xcol X S).PosDef) :
    projMat X S * projMat X S = projMat X S := by
  calc projMat X S * projMat X S
      = (projMat X S * Xcol X S) * ((Xcol X S)ᵀ * Xcol X S)⁻¹ * (Xcol X S)ᵀ := by
        simp only [projMat, Matrix.mul_assoc]
    _ = projMat X S := by rw [projMat_mul_Xcol X hS]; rfl

lemma compl_projMat_symm {S : Finset (Fin p)} :
    (1 - projMat X S)ᵀ = 1 - projMat X S := by
  rw [transpose_sub, transpose_one, projMat_symm X]

lemma compl_projMat_idem {S : Finset (Fin p)} (hS : ((Xcol X S)ᵀ * Xcol X S).PosDef) :
    (1 - projMat X S) * (1 - projMat X S) = 1 - projMat X S := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, projMat_idem X hS]
  abel

lemma projMat_mul_compl {S : Finset (Fin p)} (hS : ((Xcol X S)ᵀ * Xcol X S).PosDef) :
    projMat X S * (1 - projMat X S) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, projMat_idem X hS, sub_self]

lemma compl_mul_projMat {S : Finset (Fin p)} (hS : ((Xcol X S)ᵀ * Xcol X S).PosDef) :
    (1 - projMat X S) * projMat X S = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, projMat_idem X hS, sub_self]

lemma compl_projMat_mul_Xcol {S : Finset (Fin p)} (hS : ((Xcol X S)ᵀ * Xcol X S).PosDef) :
    (1 - projMat X S) * Xcol X S = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, projMat_mul_Xcol X hS, sub_self]

lemma projMat_pythagoras {S : Finset (Fin p)} (hS : ((Xcol X S)ᵀ * Xcol X S).PosDef)
    (v : Fin n → ℝ) :
    sqNorm v = sqNorm (projMat X S *ᵥ v) + sqNorm ((1 - projMat X S) *ᵥ v) := by
  have hsum : projMat X S *ᵥ v + (1 - projMat X S) *ᵥ v = v := by
    rw [← add_mulVec, add_sub_cancel, one_mulVec]
  have horth : (projMat X S *ᵥ v) ⬝ᵥ ((1 - projMat X S) *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, compl_projMat_symm X, mulVec_mulVec,
      compl_mul_projMat X hS, zero_mulVec, zero_dotProduct]
  conv_lhs => rw [← hsum]
  have h := sqNorm_add_smul (projMat X S *ᵥ v) ((1 - projMat X S) *ᵥ v) 1
  rw [one_smul, mul_one, one_pow, one_mul, horth, mul_zero, add_zero] at h
  exact h

lemma sqNorm_projMat_le {S : Finset (Fin p)} (hS : ((Xcol X S)ᵀ * Xcol X S).PosDef)
    (v : Fin n → ℝ) : sqNorm (projMat X S *ᵥ v) ≤ sqNorm v := by
  have := projMat_pythagoras X hS v
  linarith [sqNorm_nonneg ((1 - projMat X S) *ᵥ v)]

lemma sqNorm_compl_projMat_le {S : Finset (Fin p)} (hS : ((Xcol X S)ᵀ * Xcol X S).PosDef)
    (v : Fin n → ℝ) : sqNorm ((1 - projMat X S) *ᵥ v) ≤ sqNorm v := by
  have := projMat_pythagoras X hS v
  linarith [sqNorm_nonneg (projMat X S *ᵥ v)]

lemma sqNorm_compl_projMat_le_resid {S : Finset (Fin p)} (hS : ((Xcol X S)ᵀ * Xcol X S).PosDef)
    (Y : Fin n → ℝ) (b : S → ℝ) :
    sqNorm ((1 - projMat X S) *ᵥ Y) ≤ sqNorm (Y - Xcol X S *ᵥ b) := by
  have h1 : (1 - projMat X S) *ᵥ (Y - Xcol X S *ᵥ b) = (1 - projMat X S) *ᵥ Y := by
    rw [mulVec_sub, mulVec_mulVec, compl_projMat_mul_Xcol X hS, zero_mulVec, sub_zero]
  rw [← h1]
  exact sqNorm_compl_projMat_le X hS (Y - Xcol X S *ᵥ b)

lemma sqNorm_compl_projMat_le_Qmat (s : Scales) {S : Finset (Fin p)}
    (hS : ((Xcol X S)ᵀ * Xcol X S).PosDef) (Y : Fin n → ℝ) :
    sqNorm ((1 - projMat X S) *ᵥ Y) ≤ Y ⬝ᵥ (Qmat s X S *ᵥ Y) := by
  obtain ⟨⟨b, hb⟩, _⟩ := ridge_isLeast s Y X S
  rw [← hb]
  have h1 := sqNorm_compl_projMat_le_resid X hS Y b
  have h2 : 0 ≤ sqNorm b / s.τβ ^ 2 := div_nonneg (sqNorm_nonneg b) (sq_nonneg s.τβ)
  linarith

lemma projMat_nested_Xcol {S T : Finset (Fin p)} (hST : S ⊆ T)
    (hT : ((Xcol X T)ᵀ * Xcol X T).PosDef) :
    projMat X T * Xcol X S = Xcol X S := by
  ext i j
  have hj : (j : Fin p) ∈ T := hST j.2
  have h := congrFun (congrFun (projMat_mul_Xcol X hT) i) ⟨j.1, hj⟩
  simpa [Matrix.mul_apply, Xcol] using h

lemma projMat_nested_mul_left {S T : Finset (Fin p)} (hST : S ⊆ T)
    (hT : ((Xcol X T)ᵀ * Xcol X T).PosDef) :
    projMat X T * projMat X S = projMat X S := by
  calc projMat X T * projMat X S
      = (projMat X T * Xcol X S) * ((Xcol X S)ᵀ * Xcol X S)⁻¹ * (Xcol X S)ᵀ := by
        simp only [projMat, Matrix.mul_assoc]
    _ = projMat X S := by rw [projMat_nested_Xcol X hST hT]; rfl

lemma projMat_nested_mul_right {S T : Finset (Fin p)} (hST : S ⊆ T)
    (hT : ((Xcol X T)ᵀ * Xcol X T).PosDef) :
    projMat X S * projMat X T = projMat X S := by
  have h := congrArg Matrix.transpose (projMat_nested_mul_left X hST hT)
  rwa [transpose_mul, projMat_symm X, projMat_symm X] at h

lemma projMat_nested_pythagoras {S T : Finset (Fin p)} (hST : S ⊆ T)
    (hT : ((Xcol X T)ᵀ * Xcol X T).PosDef) (v : Fin n → ℝ) :
    sqNorm ((1 - projMat X S) *ᵥ v) =
      sqNorm ((1 - projMat X T) *ᵥ v) + sqNorm ((projMat X T - projMat X S) *ᵥ v) := by
  have hsum : (1 - projMat X T) *ᵥ v + (projMat X T - projMat X S) *ᵥ v =
      (1 - projMat X S) *ᵥ v := by
    rw [← add_mulVec]; congr 1; abel
  have horth : ((1 - projMat X T) *ᵥ v) ⬝ᵥ ((projMat X T - projMat X S) *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_sub, projMat_symm X, projMat_symm X,
      mulVec_mulVec]
    have h0 : (projMat X T - projMat X S) * (1 - projMat X T) = 0 := by
      rw [Matrix.sub_mul, projMat_mul_compl X hT, Matrix.mul_sub, Matrix.mul_one,
        projMat_nested_mul_right X hST hT, sub_self, sub_zero]
    rw [h0, zero_mulVec, zero_dotProduct]
  conv_lhs => rw [← hsum]
  have h := sqNorm_add_smul ((1 - projMat X T) *ᵥ v) ((projMat X T - projMat X S) *ᵥ v) 1
  rw [one_smul, mul_one, one_pow, one_mul, horth, mul_zero, add_zero] at h
  exact h

lemma Mmat_symm {S0 A : Finset (Fin p)} :
    (Mmat X S0 A)ᵀ = Mmat X S0 A := by
  simp only [Mmat, transpose_mul, transpose_transpose, compl_projMat_symm X, Matrix.mul_assoc]

lemma Mmat_quad {S0 A : Finset (Fin p)} (hS0 : ((Xcol X S0)ᵀ * Xcol X S0).PosDef) (v : A → ℝ) :
    v ⬝ᵥ (Mmat X S0 A *ᵥ v) = sqNorm ((1 - projMat X S0) *ᵥ (Xcol X A *ᵥ v)) := by
  have h1 : (1 - projMat X S0)ᵀ * (1 - projMat X S0) = 1 - projMat X S0 := by
    rw [compl_projMat_symm X, compl_projMat_idem X hS0]
  have h2 : Mmat X S0 A = ((1 - projMat X S0) * Xcol X A)ᵀ * ((1 - projMat X S0) * Xcol X A) := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - projMat X S0)ᵀ, h1]
    simp only [Mmat, Matrix.mul_assoc]
  rw [h2, dot_mulVec_transpose, ← mulVec_mulVec]

/-- Difference of projections for `S₀ ∪ A`:
`P_{S₀ ∪ A} - P_{S₀} = (I - P_{S₀}) X_A M_A⁻¹ X_Aᵀ (I - P_{S₀})`. -/
lemma projMat_union_sub {S0 A : Finset (Fin p)} (hS0 : ((Xcol X S0)ᵀ * Xcol X S0).PosDef)
    (hMA : (Mmat X S0 A).PosDef) (hU : ((Xcol X (S0 ∪ A))ᵀ * Xcol X (S0 ∪ A)).PosDef) :
    projMat X (S0 ∪ A) - projMat X S0 =
      (1 - projMat X S0) * Xcol X A * (Mmat X S0 A)⁻¹ * (Xcol X A)ᵀ * (1 - projMat X S0) := by
  set P0 := projMat X S0
  set PU := projMat X (S0 ∪ A)
  set Q := (1 - P0) * Xcol X A * (Mmat X S0 A)⁻¹ * (Xcol X A)ᵀ * (1 - P0)
  have huM := isUnit_det_of_posDef hMA
  have h1mP0T : (1 - P0)ᵀ = 1 - P0 := compl_projMat_symm X
  have hQT : Qᵀ = Q := by
    have hMT : (Mmat X S0 A)ᵀ = Mmat X S0 A := Mmat_symm X
    simp only [Q, transpose_mul, transpose_transpose, transpose_nonsing_inv, hMT, h1mP0T,
      Matrix.mul_assoc]
  have hQ_X0 : Q * Xcol X S0 = 0 := by
    have h1 : (1 - P0) * Xcol X S0 = 0 := compl_projMat_mul_Xcol X hS0
    simp only [Q, Matrix.mul_assoc, h1, Matrix.mul_zero]
  have hQ_XA : Q * Xcol X A = (1 - P0) * Xcol X A := by
    have h1 : ((Xcol X A)ᵀ * (1 - P0)) * Xcol X A = Mmat X S0 A := rfl
    calc Q * Xcol X A
        = (1 - P0) * Xcol X A * ((Mmat X S0 A)⁻¹ * (((Xcol X A)ᵀ * (1 - P0)) * Xcol X A)) := by
          simp only [Q, Matrix.mul_assoc]
      _ = (1 - P0) * Xcol X A * ((Mmat X S0 A)⁻¹ * Mmat X S0 A) := by rw [h1]
      _ = (1 - P0) * Xcol X A := by rw [nonsing_inv_mul _ huM, Matrix.mul_one]
  -- Show `(P0 + Q) * X_{S0 ∪ A} = X_{S0 ∪ A}`
  have hPQ_XU : (P0 + Q) * Xcol X (S0 ∪ A) = Xcol X (S0 ∪ A) := by
    ext i j
    rcases Finset.mem_union.mp j.2 with hj | hj
    · have h1 := congrFun (congrFun (projMat_mul_Xcol X hS0) i) ⟨j.1, hj⟩
      have h2 := congrFun (congrFun hQ_X0 i) ⟨j.1, hj⟩
      simp only [Matrix.add_mul, Matrix.add_apply]
      have ha : (P0 * Xcol X (S0 ∪ A)) i j = (P0 * Xcol X S0) i ⟨j.1, hj⟩ := rfl
      have hb : (Q * Xcol X (S0 ∪ A)) i j = (Q * Xcol X S0) i ⟨j.1, hj⟩ := rfl
      rw [ha, hb, h1, h2, Matrix.zero_apply, add_zero]; rfl
    · have h2 := congrFun (congrFun hQ_XA i) ⟨j.1, hj⟩
      simp only [Matrix.add_mul, Matrix.add_apply]
      have ha : (P0 * Xcol X (S0 ∪ A)) i j = (P0 * Xcol X A) i ⟨j.1, hj⟩ := rfl
      have hb : (Q * Xcol X (S0 ∪ A)) i j = (Q * Xcol X A) i ⟨j.1, hj⟩ := rfl
      rw [ha, hb, h2]
      have hm : P0 * Xcol X A + (1 - P0) * Xcol X A = Xcol X A := by
        rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
      have hc := congrFun (congrFun hm i) ⟨j.1, hj⟩
      simpa [Matrix.add_apply, Xcol] using hc
  -- Therefore `(P0 + Q) * PU = PU`
  have h1 : (P0 + Q) * PU = PU := by
    calc (P0 + Q) * PU
        = ((P0 + Q) * Xcol X (S0 ∪ A)) * ((Xcol X (S0 ∪ A))ᵀ * Xcol X (S0 ∪ A))⁻¹ *
            (Xcol X (S0 ∪ A))ᵀ := by simp only [PU, projMat, Matrix.mul_assoc]
      _ = PU := by rw [hPQ_XU]; rfl
  -- And `PU * (P0 + Q) = P0 + Q`
  have h2 : PU * (P0 + Q) = P0 + Q := by
    have hPU_P0 : PU * P0 = P0 := projMat_nested_mul_left X Finset.subset_union_left hU
    have hPU_XA : PU * Xcol X A = Xcol X A :=
      projMat_nested_Xcol X Finset.subset_union_right hU
    have hPU_Q : PU * Q = Q := by
      have hsub : PU * ((1 - P0) * Xcol X A) = (1 - P0) * Xcol X A := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hPU_XA, ← Matrix.mul_assoc, hPU_P0]
      calc PU * Q
          = (PU * ((1 - P0) * Xcol X A)) * (Mmat X S0 A)⁻¹ * (Xcol X A)ᵀ * (1 - P0) := by
            simp only [Q, Matrix.mul_assoc]
        _ = Q := by rw [hsub]
    rw [Matrix.mul_add, hPU_P0, hPU_Q]
  -- Symmetry equates `(P0 + Q) * PU` and `PU * (P0 + Q)`
  have hsym : PU * (P0 + Q) = (P0 + Q) * PU := by
    have h3 := congrArg Matrix.transpose h1
    rw [transpose_mul, transpose_add, projMat_symm X, hQT, projMat_symm X] at h3
    rw [h3, h1]
  have hPU_eq : PU = P0 + Q := by rw [← h1, ← hsym, h2]
  rw [hPU_eq]; abel

end Projections

/-! ### Spectral bases `U₀`, `U`, and display `appR:eq:Q0` -/

section SpectralBases

/-- Orthonormal basis `U₀ ∈ ℝ^{n × |S₀|}` for `col(X_{0,S₀})` and `U ∈ ℝ^{n × (n - |S₀|)}`
for `col(X_{0,S₀})ᗮ`, together with the diagonal representation of `Q_{S₀}` (`appR:eq:Q0`). -/
lemma exists_orth_bases {n p : ℕ} (X0 : Matrix (Fin n) (Fin p) ℝ) (S0 : Finset (Fin p))
    (hG0 : ((Xcol X0 S0)ᵀ * Xcol X0 S0).PosDef) :
    ∃ (U0 : Matrix (Fin n) S0 ℝ) (U : Matrix (Fin n) (Fin (n - S0.card)) ℝ)
      (V : Matrix S0 S0 ℝ) (ev : S0 → ℝ),
      (∀ i, 0 < ev i) ∧
      Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      (Xcol X0 S0)ᵀ * Xcol X0 S0 = V * diagonal ev * Vᵀ ∧
      U0 = Xcol X0 S0 * V * diagonal (fun i ↦ (Real.sqrt (ev i))⁻¹) ∧
      U0ᵀ * U0 = 1 ∧ U0 * U0ᵀ = projMat X0 S0 ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 - projMat X0 S0 ∧ U0ᵀ * U = 0 := by
  set G0 := (Xcol X0 S0)ᵀ * Xcol X0 S0
  set V : Matrix S0 S0 ℝ := (hG0.1.eigenvectorUnitary : Matrix S0 S0 ℝ)
  set ev := hG0.1.eigenvalues
  have hev : ∀ i, 0 < ev i := hG0.eigenvalues_pos
  have hspecG : G0 = V * diagonal ev * Vᵀ := by
    have h := hG0.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [Matrix.star_eq_conjTranspose] using h
  have hV1 : Vᵀ * V = 1 := by
    have h := Unitary.coe_star_mul_self hG0.1.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using h
  have hV2 : V * Vᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hG0.1.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using h
  set Dinv : Matrix S0 S0 ℝ := diagonal (fun i ↦ (Real.sqrt (ev i))⁻¹)
  set U0 : Matrix (Fin n) S0 ℝ := Xcol X0 S0 * V * Dinv
  have hU0_orth : U0ᵀ * U0 = 1 := by
    have h1 : Dinvᵀ = Dinv := diagonal_transpose _
    calc U0ᵀ * U0
        = Dinv * (Vᵀ * G0 * V) * Dinv := by
          simp only [U0, G0, transpose_mul, h1, Matrix.mul_assoc]
      _ = Dinv * diagonal ev * Dinv := by
          rw [hspecG]
          have : Vᵀ * (V * diagonal ev * Vᵀ) * V = diagonal ev := by
            calc Vᵀ * (V * diagonal ev * Vᵀ) * V
                = (Vᵀ * V) * diagonal ev * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
              _ = diagonal ev := by rw [hV1, Matrix.one_mul, Matrix.mul_one]
          rw [this]
      _ = 1 := by
          simp only [Dinv, diagonal_mul_diagonal]
          rw [← diagonal_one]
          congr 1; ext i
          have hi := hev i
          have hsq : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i := Real.mul_self_sqrt hi.le
          have hs : 0 < Real.sqrt (ev i) := Real.sqrt_pos.mpr hi
          field_simp; linarith
  have hG0inv : G0⁻¹ = V * diagonal (fun i ↦ (ev i)⁻¹) * Vᵀ := by
    apply inv_eq_right_inv
    calc G0 * (V * diagonal (fun i ↦ (ev i)⁻¹) * Vᵀ)
        = V * diagonal ev * (Vᵀ * V) * diagonal (fun i ↦ (ev i)⁻¹) * Vᵀ := by
          rw [hspecG]; simp only [Matrix.mul_assoc]
      _ = V * (diagonal ev * diagonal (fun i ↦ (ev i)⁻¹)) * Vᵀ := by
          rw [hV1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * 1 * Vᵀ := by
          congr 2; rw [diagonal_mul_diagonal, ← diagonal_one]
          congr 1; ext i; exact mul_inv_cancel₀ (hev i).ne'
      _ = 1 := by rw [Matrix.mul_one, hV2]
  have hU0_proj : U0 * U0ᵀ = projMat X0 S0 := by
    have hD2 : Dinv * Dinv = diagonal (fun i ↦ (ev i)⁻¹) := by
      simp only [Dinv, diagonal_mul_diagonal]
      congr 1; ext i
      rw [← mul_inv, Real.mul_self_sqrt (hev i).le]
    have h1 : Dinvᵀ = Dinv := diagonal_transpose _
    calc U0 * U0ᵀ
        = Xcol X0 S0 * (V * (Dinv * Dinv) * Vᵀ) * (Xcol X0 S0)ᵀ := by
          simp only [U0, transpose_mul, h1, Matrix.mul_assoc]
      _ = Xcol X0 S0 * G0⁻¹ * (Xcol X0 S0)ᵀ := by rw [hD2, ← hG0inv]
      _ = projMat X0 S0 := rfl
  -- Now construct `U` from the zero eigenspace of `P0 = projMat X0 S0`
  set P0 := projMat X0 S0
  have hP0T : P0ᵀ = P0 := projMat_symm X0
  have hP0H : P0.IsHermitian := isHermitian_of_transpose hP0T
  set W : Matrix (Fin n) (Fin n) ℝ := (hP0H.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set μ := hP0H.eigenvalues
  have hW1 : Wᵀ * W = 1 := by
    have h := Unitary.coe_star_mul_self hP0H.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using h
  have hW2 : W * Wᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hP0H.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using h
  have hspecP : P0 = W * diagonal μ * Wᵀ := by
    have h := hP0H.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [Matrix.star_eq_conjTranspose] using h
  -- Every eigenvalue `μ i` is 0 or 1
  have hμ01 : ∀ i : Fin n, μ i = 0 ∨ μ i = 1 := by
    intro i
    have hv := hP0H.mulVec_eigenvectorBasis i
    set v : Fin n → ℝ := ⇑(hP0H.eigenvectorBasis i)
    have h1 : μ i = v ⬝ᵥ (P0 *ᵥ v) := (eigenvalue_quad hP0H i).symm
    have h2 : v ⬝ᵥ (P0 *ᵥ v) = sqNorm (P0 *ᵥ v) := by
      symm
      rw [sqNorm_eq_dot, dotProduct_mulVec, ← mulVec_transpose, hP0T, mulVec_mulVec,
        projMat_idem X0 hG0, dotProduct_comm]
    have h3 : sqNorm (P0 *ᵥ v) = μ i ^ 2 := by
      rw [hv, sqNorm_smul, sqNorm_eigenvector hP0H i, mul_one]
    have h4 : μ i * (μ i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h4 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  -- Trace gives `|{i | μ i = 1}| = |S0|`, hence `|{i | μ i = 0}| = n - |S0|`
  set Z : Finset (Fin n) := Finset.univ.filter fun i ↦ μ i = 0
  set O : Finset (Fin n) := Finset.univ.filter fun i ↦ μ i = 1
  have htr1 : P0.trace = ∑ i : Fin n, μ i := by
    rw [hspecP, trace_mul_comm, ← Matrix.mul_assoc, hW1, Matrix.one_mul, trace_diagonal]
  have htr2 : P0.trace = S0.card := by
    rw [← hU0_proj, trace_mul_comm, hU0_orth, trace_one, Fintype.card_coe]
  have hsumO : (∑ i : Fin n, μ i) = (O.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ μ i = 1) μ]
    have h1 : ∑ i ∈ O, μ i = (O.card : ℝ) := by
      calc ∑ i ∈ O, μ i = ∑ _i ∈ O, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
        _ = O.card := by simp
    have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ μ i = 1), μ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rcases hμ01 i with h | h
        · exact h
        · exact absurd h (Finset.mem_filter.mp hi).2
    rw [h1, h2, add_zero]
  have hOcard : O.card = S0.card := by
    have : (O.card : ℝ) = (S0.card : ℝ) := by linarith
    exact_mod_cast this
  have hZeq : Z = Oᶜ := by
    ext i
    simp only [Z, O, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    rcases hμ01 i with h | h
    · simp [h]
    · simp [h]
  have hZcard : Z.card = n - S0.card := by
    rw [hZeq, Finset.card_compl, Fintype.card_fin, hOcard]
  -- Reindex columns of `W` in `Z` via `Fin (n - S0.card) ≃ Z`
  let eZ : Fin (n - S0.card) ≃ Z := (Fin.castOrderIso hZcard.symm).toEquiv.trans Z.equivFin.symm
  let U : Matrix (Fin n) (Fin (n - S0.card)) ℝ := fun r k ↦ W r (eZ k).1
  have hU_orth : Uᵀ * U = 1 := by
    ext k l
    simp only [Matrix.mul_apply, transpose_apply]
    have h := congrFun (congrFun hW1 (eZ k).1) (eZ l).1
    simp only [Matrix.mul_apply, transpose_apply] at h
    change ∑ x, W x (eZ k).1 * W x (eZ l).1 = _
    rw [h]
    by_cases hkl : k = l
    · subst hkl; simp
    · have hne : (eZ k).1 ≠ (eZ l).1 := fun heq ↦ hkl (eZ.injective (Subtype.ext heq))
      simp [hkl, hne]
  have hU_proj : U * Uᵀ = 1 - P0 := by
    have h1mP : 1 - P0 = W * diagonal (fun i ↦ 1 - μ i) * Wᵀ := by
      calc 1 - P0 = W * 1 * Wᵀ - W * diagonal μ * Wᵀ := by rw [Matrix.mul_one, hW2, hspecP]
        _ = W * (1 - diagonal μ) * Wᵀ := by rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = W * diagonal (fun i ↦ 1 - μ i) * Wᵀ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
    rw [h1mP]
    ext r c
    simp only [Matrix.mul_apply, transpose_apply, diagonal_apply]
    have hsum1 : ∑ x : Fin n, (∑ y : Fin n, W r y * (if y = x then 1 - μ y else 0)) * W c x =
        ∑ x : Fin n, (1 - μ x) * (W r x * W c x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [hsum1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ μ i = 0)]
    have hnotZ : ∑ x ∈ Finset.univ.filter (fun i ↦ ¬ μ i = 0), (1 - μ x) * (W r x * W c x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rcases hμ01 x with h | h
        · exact absurd h (Finset.mem_filter.mp hx).2
        · simp [h]
    rw [hnotZ, add_zero]
    have hZsum : ∑ x ∈ Z, (1 - μ x) * (W r x * W c x) = ∑ x : Z, W r x.1 * W c x.1 := by
      rw [← Finset.sum_coe_sort Z]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx : μ x.1 = 0 := (Finset.mem_filter.mp x.2).2
      simp [hx]
    rw [hZsum]
    exact eZ.sum_comp (fun x : Z ↦ W r x.1 * W c x.1)
  have hU0U : U0ᵀ * U = 0 := by
    have h1 : (U0ᵀ * U) * (U0ᵀ * U)ᵀ = 0 := by
      calc (U0ᵀ * U) * (U0ᵀ * U)ᵀ
          = U0ᵀ * (U * Uᵀ) * U0 := by
            simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
        _ = U0ᵀ * (1 - P0) * U0 := by rw [hU_proj]
        _ = U0ᵀ * U0 - (U0ᵀ * U0) * (U0ᵀ * U0) := by
          rw [← hU0_proj, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hU0_orth, Matrix.mul_one, sub_self]
    ext i k
    have hdiag := congrFun (congrFun h1 i) i
    simp only [Matrix.mul_apply, transpose_apply, Matrix.zero_apply] at hdiag
    have hsq0 : ∑ l, ((U0ᵀ * U) i l) ^ 2 = 0 := by
      simp only [sq, Matrix.mul_apply, transpose_apply]
      exact hdiag
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ sq_nonneg _)).mp hsq0 k
      (Finset.mem_univ k)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hterm
  exact ⟨U0, U, V, ev, hev, hV1, hV2, hspecG, rfl, hU0_orth, hU0_proj, hU_orth, hU_proj, hU0U⟩

/-- Display `appR:eq:Q0`: exact decomposition and Loewner / norm bounds for `Q_{S₀}` under R1.

Status: proved. -/
theorem eq_Q0 (s : Scales) {B CR : ℝ} (hCR : 0 < CR) {n p : ℕ} (hn : 0 < n)
    {θ : Truth n p} (hR1 : R1At B CR θ) :
    let P0 := projMat θ.X0 θ.supp
    let Q0 := Qmat s θ.X0 θ.supp
    Q0 = (1 - P0) + P0 * Q0 * P0 ∧
    (∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ ((P0 * Q0 * P0) *ᵥ v) ∧
      v ⬝ᵥ ((P0 * Q0 * P0) *ᵥ v) ≤ (1 + s.τβ ^ 2 * n / CR)⁻¹ * sqNorm (P0 *ᵥ v)) ∧
    (∀ v : Fin n → ℝ,
      sqNorm ((P0 * Q0 * P0) *ᵥ v) ≤ (1 + s.τβ ^ 2 * n / CR)⁻¹ ^ 2 * sqNorm (P0 *ᵥ v)) ∧
    (∀ b : θ.supp → ℝ,
      sqNorm ((Q0 * Xcol θ.X0 θ.supp) *ᵥ b) ≤ (CR / n) / s.τβ ^ 4 * sqNorm b) := by
  intro P0 Q0
  have hG0 := R1At_gram_posDef hCR hn hR1
  obtain ⟨U0, U, V, ev, hev, hV1, hV2, hspecG, hU0def, hU0_orth, hU0_proj, _, _, _⟩ :=
    exists_orth_bases θ.X0 θ.supp hG0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hτ : 0 < s.τβ ^ 2 := sq_pos_of_pos s.τβ_pos
  -- Eigenvalues satisfy `n / C_R ≤ ev i`
  have hev_ge : ∀ i : θ.supp, (n : ℝ) / CR ≤ ev i := by
    intro i
    set v : θ.supp → ℝ := fun j ↦ V j i
    have hv1 : sqNorm v = 1 := by
      have h := congrFun (congrFun hV1 i) i
      simpa [Matrix.mul_apply, transpose_apply, sqNorm, sq, v] using h
    have hGv : v ⬝ᵥ (((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp) *ᵥ v) = ev i := by
      have hVtV : Vᵀ *ᵥ v = Pi.single i 1 := by
        ext k
        have h := congrFun (congrFun hV1 k) i
        simpa [Matrix.mul_apply, mulVec, dotProduct, transpose_apply, v, Pi.single_apply,
          Matrix.one_apply, eq_comm] using h
      rw [hspecG, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        ← mulVec_transpose, hVtV]
      simp [dotProduct, mulVec_diagonal, Pi.single_apply]
    have h1 := (hR1.1 v).1
    rw [hv1, mul_one, hGv, ← div_eq_mul_inv] at h1
    exact h1
  -- Show `X_{S0} X_{S0}ᵀ = U0 * diag(ev) * U0ᵀ`
  have hXX : Xcol θ.X0 θ.supp * (Xcol θ.X0 θ.supp)ᵀ = U0 * diagonal ev * U0ᵀ := by
    set Dinv : Matrix θ.supp θ.supp ℝ := diagonal (fun i ↦ (Real.sqrt (ev i))⁻¹)
    have hD : Dinv * diagonal ev * Dinv = 1 := by
      simp only [Dinv, diagonal_mul_diagonal]
      rw [← diagonal_one]; congr 1; ext i
      have hi := hev i
      have hsq := Real.mul_self_sqrt hi.le
      have hs := Real.sqrt_pos.mpr hi
      field_simp; linarith
    have h1 : Dinvᵀ = Dinv := diagonal_transpose _
    symm
    calc U0 * diagonal ev * U0ᵀ
        = Xcol θ.X0 θ.supp * (V * (Dinv * diagonal ev * Dinv) * Vᵀ) * (Xcol θ.X0 θ.supp)ᵀ := by
          simp only [hU0def, transpose_mul, h1, Matrix.mul_assoc]
      _ = Xcol θ.X0 θ.supp * (V * Vᵀ) * (Xcol θ.X0 θ.supp)ᵀ := by rw [hD, Matrix.mul_one]
      _ = Xcol θ.X0 θ.supp * (Xcol θ.X0 θ.supp)ᵀ := by rw [hV2, Matrix.mul_one]
  -- Explicit formula for `Q0`
  set d : θ.supp → ℝ := fun i ↦ (1 + s.τβ ^ 2 * ev i)⁻¹
  have hQ0_eq : Q0 = (1 - P0) + U0 * diagonal d * U0ᵀ := by
    have hP0U0 : (1 - P0) * U0 = 0 := by
      change (1 - projMat θ.X0 θ.supp) * U0 = 0
      rw [← hU0_proj, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU0_orth, Matrix.mul_one,
        sub_self]
    have hU0P0 : U0ᵀ * (1 - P0) = 0 := by
      have h := congrArg Matrix.transpose hP0U0
      rwa [transpose_mul, compl_projMat_symm θ.X0, transpose_zero] at h
    apply inv_eq_right_inv
    rw [hXX, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul]
    have hzero : U0 * diagonal ev * U0ᵀ * (1 - P0) = 0 := by
      simp only [Matrix.mul_assoc, hU0P0, Matrix.mul_zero]
    have hprod : U0 * diagonal ev * U0ᵀ * (U0 * diagonal d * U0ᵀ) =
        U0 * diagonal (fun i ↦ ev i * d i) * U0ᵀ := by
      calc U0 * diagonal ev * U0ᵀ * (U0 * diagonal d * U0ᵀ)
          = U0 * diagonal ev * (U0ᵀ * U0) * diagonal d * U0ᵀ := by simp only [Matrix.mul_assoc]
        _ = U0 * (diagonal ev * diagonal d) * U0ᵀ := by
          rw [hU0_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U0 * diagonal (fun i ↦ ev i * d i) * U0ᵀ := by rw [diagonal_mul_diagonal]
    rw [hzero, smul_zero, zero_add, hprod]
    have hcomb : U0 * diagonal d * U0ᵀ + s.τβ ^ 2 • (U0 * diagonal (fun i ↦ ev i * d i) * U0ᵀ) =
        P0 := by
      change U0 * diagonal d * U0ᵀ + _ = projMat θ.X0 θ.supp
      rw [← hU0_proj, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
      have hdiag : diagonal d + s.τβ ^ 2 • diagonal (fun i ↦ ev i * d i) = 1 := by
        rw [← diagonal_one]; ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, d]
          have hpos : 0 < 1 + s.τβ ^ 2 * ev i := by have := hev i; positivity
          field_simp
        · simp [hij]
      rw [hdiag, Matrix.mul_one]
    calc 1 - P0 + U0 * diagonal d * U0ᵀ +
          s.τβ ^ 2 • (U0 * diagonal (fun i ↦ ev i * d i) * U0ᵀ)
        = (1 - P0) + (U0 * diagonal d * U0ᵀ +
            s.τβ ^ 2 • (U0 * diagonal (fun i ↦ ev i * d i) * U0ᵀ)) := by abel
      _ = (1 - P0) + P0 := by rw [hcomb]
      _ = 1 := sub_add_cancel 1 P0
  have hP0Q0P0 : P0 * Q0 * P0 = U0 * diagonal d * U0ᵀ := by
    have h1 : P0 * (1 - P0) = 0 := projMat_mul_compl θ.X0 hG0
    have h2 : P0 * U0 = U0 := by
      change projMat θ.X0 θ.supp * U0 = U0
      rw [← hU0_proj, Matrix.mul_assoc, hU0_orth, Matrix.mul_one]
    have h3 : U0ᵀ * P0 = U0ᵀ := by
      have h := congrArg Matrix.transpose h2
      rwa [transpose_mul, projMat_symm θ.X0] at h
    rw [hQ0_eq, Matrix.mul_add, h1, zero_add]
    calc P0 * (U0 * diagonal d * U0ᵀ) * P0
        = (P0 * U0) * diagonal d * (U0ᵀ * P0) := by simp only [Matrix.mul_assoc]
      _ = U0 * diagonal d * U0ᵀ := by rw [h2, h3]
  have hd_pos : ∀ i, 0 < d i := fun i ↦ inv_pos.mpr (by have := hev i; positivity)
  have hd_le : ∀ i, d i ≤ (1 + s.τβ ^ 2 * n / CR)⁻¹ := fun i ↦ by
    refine inv_anti₀ (by positivity) ?_
    have hi := hev_ge i
    have : s.τβ ^ 2 * (n / CR) ≤ s.τβ ^ 2 * ev i := mul_le_mul_of_nonneg_left hi hτ.le
    linarith [show s.τβ ^ 2 * n / CR = s.τβ ^ 2 * (n / CR) by ring]
  have hU0_norm : ∀ v : Fin n → ℝ, sqNorm (U0ᵀ *ᵥ v) = sqNorm (P0 *ᵥ v) := fun v ↦ by
    rw [sqNorm_eq_dot, sqNorm_eq_dot, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
      mulVec_mulVec, hU0_proj, dotProduct_mulVec, ← mulVec_transpose, projMat_symm θ.X0,
      mulVec_mulVec, projMat_idem θ.X0 hG0]
  refine ⟨by rw [hP0Q0P0]; exact hQ0_eq, ?_, ?_, ?_⟩
  · intro v
    have hq : v ⬝ᵥ ((P0 * Q0 * P0) *ᵥ v) = ∑ i, d i * (U0ᵀ *ᵥ v) i ^ 2 := by
      rw [hP0Q0P0, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        ← mulVec_mulVec]
      simp only [dotProduct, mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hq, ← hU0_norm v]
    refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd_pos i).le (sq_nonneg _), ?_⟩
    calc ∑ i, d i * (U0ᵀ *ᵥ v) i ^ 2
        ≤ ∑ i, (1 + s.τβ ^ 2 * n / CR)⁻¹ * (U0ᵀ *ᵥ v) i ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hd_le i) (sq_nonneg _)
      _ = (1 + s.τβ ^ 2 * n / CR)⁻¹ * sqNorm (U0ᵀ *ᵥ v) := by rw [← Finset.mul_sum]; rfl
  · intro v
    have hsq : sqNorm ((P0 * Q0 * P0) *ᵥ v) = ∑ i, d i ^ 2 * (U0ᵀ *ᵥ v) i ^ 2 := by
      have h1 : (P0 * Q0 * P0) *ᵥ v = U0 *ᵥ (diagonal d *ᵥ (U0ᵀ *ᵥ v)) := by
        rw [hP0Q0P0, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      rw [h1, ← dot_mulVec_transpose, hU0_orth, one_mulVec, ← sqNorm_eq_dot]
      simp only [sqNorm, mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hsq, ← hU0_norm v]
    calc ∑ i, d i ^ 2 * (U0ᵀ *ᵥ v) i ^ 2
        ≤ ∑ i, (1 + s.τβ ^ 2 * n / CR)⁻¹ ^ 2 * (U0ᵀ *ᵥ v) i ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (hd_pos i).le (hd_le i) 2) (sq_nonneg _)
      _ = (1 + s.τβ ^ 2 * n / CR)⁻¹ ^ 2 * sqNorm (U0ᵀ *ᵥ v) := by rw [← Finset.mul_sum]; rfl
  · intro b
    -- `Q0 * X_{S0} = U0 * diag(d * √ev) * Vᵀ`
    have hQX : Q0 * Xcol θ.X0 θ.supp =
        U0 * diagonal (fun i ↦ d i * Real.sqrt (ev i)) * Vᵀ := by
      have hX_eq : Xcol θ.X0 θ.supp = U0 * diagonal (fun i ↦ Real.sqrt (ev i)) * Vᵀ := by
        simp only [hU0def, Matrix.mul_assoc]
        have hD : diagonal (fun i ↦ (Real.sqrt (ev i))⁻¹) *
            diagonal (fun i ↦ Real.sqrt (ev i)) = 1 := by
          rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
          exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hev i)).ne'
        rw [← Matrix.mul_assoc (diagonal _), hD, Matrix.one_mul, hV2, Matrix.mul_one]
      have h1 : (1 - P0) * Xcol θ.X0 θ.supp = 0 := compl_projMat_mul_Xcol θ.X0 hG0
      rw [hQ0_eq, Matrix.add_mul, h1, zero_add, hX_eq]
      calc U0 * diagonal d * U0ᵀ * (U0 * diagonal (fun i ↦ Real.sqrt (ev i)) * Vᵀ)
          = U0 * diagonal d * (U0ᵀ * U0) * diagonal (fun i ↦ Real.sqrt (ev i)) * Vᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U0 * (diagonal d * diagonal (fun i ↦ Real.sqrt (ev i))) * Vᵀ := by
            rw [hU0_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U0 * diagonal (fun i ↦ d i * Real.sqrt (ev i)) * Vᵀ := by rw [diagonal_mul_diagonal]
    have hsq : sqNorm ((Q0 * Xcol θ.X0 θ.supp) *ᵥ b) =
        ∑ i, (d i * Real.sqrt (ev i)) ^ 2 * (Vᵀ *ᵥ b) i ^ 2 := by
      rw [hQX, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← dot_mulVec_transpose,
        hU0_orth, one_mulVec, ← sqNorm_eq_dot]
      simp only [sqNorm, mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hVb : sqNorm (Vᵀ *ᵥ b) = sqNorm b := by
      rw [← dot_mulVec_transpose, transpose_transpose, hV2, one_mulVec, ← sqNorm_eq_dot]
    have hbd : ∀ i, (d i * Real.sqrt (ev i)) ^ 2 ≤ (CR / n) / s.τβ ^ 4 := fun i ↦ by
      have hi := hev i
      have hge := hev_ge i
      rw [mul_pow, Real.sq_sqrt hi.le]
      have h1 : s.τβ ^ 2 * ev i ≤ 1 + s.τβ ^ 2 * ev i := by linarith
      have h2 : d i ≤ (s.τβ ^ 2 * ev i)⁻¹ := inv_anti₀ (mul_pos hτ hi) h1
      have h3 : d i ^ 2 ≤ (s.τβ ^ 2 * ev i)⁻¹ ^ 2 := pow_le_pow_left₀ (hd_pos i).le h2 2
      calc d i ^ 2 * ev i
          ≤ (s.τβ ^ 2 * ev i)⁻¹ ^ 2 * ev i := mul_le_mul_of_nonneg_right h3 hi.le
        _ = (s.τβ ^ 4 * ev i)⁻¹ := by field_simp
        _ ≤ (s.τβ ^ 4 * (n / CR))⁻¹ := inv_anti₀
            (mul_pos (pow_pos s.τβ_pos 4) (div_pos hn' hCR))
            (mul_le_mul_of_nonneg_left hge (by positivity))
        _ = (CR / n) / s.τβ ^ 4 := by field_simp
    rw [hsq, ← hVb]
    calc ∑ i, (d i * Real.sqrt (ev i)) ^ 2 * (Vᵀ *ᵥ b) i ^ 2
        ≤ ∑ i, ((CR / n) / s.τβ ^ 4) * (Vᵀ *ᵥ b) i ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hbd i) (sq_nonneg _)
      _ = (CR / n) / s.τβ ^ 4 * sqNorm (Vᵀ *ᵥ b) := by rw [← Finset.mul_sum]; rfl

end SpectralBases

/-! ### Gaussian matrix concentration (Wishart, rectangular operator norm, projection) -/

section Concentration

open Complex

/-- Linear transformation of `ε ∼ N_n(0, I_n)` by a matrix with orthonormal rows is
`N_m(0, I_m)`. -/
lemma orth_eps_map {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (hW : W * Wᵀ = 1) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (fun ε ↦ W *ᵥ ε) =
      Measure.pi fun _ : Fin m ↦ gaussianReal 0 1 := by
  have hm : Measurable fun ε : Fin n → ℝ ↦ W *ᵥ ε :=
    measurable_pi_iff.2 fun i ↦ by
      simp only [mulVec, dotProduct]; fun_prop
  have hrow : ∀ i i', ∑ k, W i k * W i' k = if i = i' then 1 else 0 := fun i i' ↦ by
    have h := congrFun (congrFun hW i) i'
    simpa [Matrix.mul_apply, transpose_apply, Matrix.one_apply] using h
  rw [← charFun_eq_pi_iff]
  intro t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    integral_map hm.aemeasurable (by fun_prop)]
  have h : ∀ ε : Fin n → ℝ,
      cexp ((inner ℝ (WithLp.toLp 2 (W *ᵥ ε)) t : ℝ) * I) =
      cexp ((∑ k, (∑ i, t i * W i k) * ε k : ℝ) * I) := by
    intro ε; congr 2
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]; congr 1
    simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [h, integral_cexp_pi]
  have hs := sum_sq_comb (fun i k ↦ W i k) hrow (fun i ↦ t i)
  rw [hs, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_div, Complex.exp_sum]
  congr 1; ext i
  rw [charFun_gaussianReal]; push_cast; congr 1; ring

/-- `‖M‖_op` of a rectangular matrix `M` is at most `2 max_{u ∈ 𝒩} ‖M u‖` for a `½`-net `𝒩`. -/
lemma opNormRect_le_two_mul_sup' {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) {N : Finset (κ → ℝ)} (hnet : IsNet (1 / 2) N) (hN : N.Nonempty) :
    opNormRect M ≤ 2 * N.sup' hN (fun u ↦ Real.sqrt (sqNorm (M *ᵥ u))) := by
  set m := N.sup' hN (fun u ↦ Real.sqrt (sqNorm (M *ᵥ u)))
  have hm0 : 0 ≤ m :=
    (Real.sqrt_nonneg _).trans (Finset.le_sup' (fun u ↦ Real.sqrt (sqNorm (M *ᵥ u))) hN.choose_spec)
  have hMv_le : ∀ v : κ → ℝ, Real.sqrt (sqNorm (M *ᵥ v)) ≤ opNormRect M * Real.sqrt (sqNorm v) := by
    intro v
    by_cases hv : sqNorm (M *ᵥ v) = 0
    · rw [hv, Real.sqrt_zero]; exact mul_nonneg (opNormRect_nonneg M) (Real.sqrt_nonneg _)
    have hpos : 0 < Real.sqrt (sqNorm (M *ᵥ v)) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm hv))
    have h1 := abs_dot_le_opNormRect M (M *ᵥ v) v
    rw [← sqNorm_eq_dot, abs_of_nonneg (sqNorm_nonneg _)] at h1
    have hsq : Real.sqrt (sqNorm (M *ᵥ v)) * Real.sqrt (sqNorm (M *ᵥ v)) = sqNorm (M *ᵥ v) :=
      Real.mul_self_sqrt (sqNorm_nonneg _)
    have h2 : Real.sqrt (sqNorm (M *ᵥ v)) * Real.sqrt (sqNorm (M *ᵥ v)) ≤
        Real.sqrt (sqNorm (M *ᵥ v)) * (opNormRect M * Real.sqrt (sqNorm v)) := by
      rw [hsq]; linarith
    exact le_of_mul_le_mul_left h2 hpos
  have hK : opNormRect M ≤ m + opNormRect M / 2 := by
    refine opNormRect_le M (by linarith [opNormRect_nonneg M]) fun x y hx hy ↦ ?_
    obtain ⟨u, hu, hyu⟩ := hnet.2 y hy
    have hdist : Real.sqrt (sqNorm (y - u)) ≤ 1 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt hyu
    have h1 : |x ⬝ᵥ (M *ᵥ y)| ≤ Real.sqrt (sqNorm (M *ᵥ y)) := by
      have := abs_dot_le x (M *ᵥ y); rwa [hx, Real.sqrt_one, one_mul] at this
    have h2 : Real.sqrt (sqNorm (M *ᵥ y)) ≤
        Real.sqrt (sqNorm (M *ᵥ u)) + Real.sqrt (sqNorm (M *ᵥ (y - u))) := by
      have heq : M *ᵥ y = M *ᵥ u + M *ᵥ (y - u) := by
        rw [← mulVec_add, add_sub_cancel]
      rw [heq]; exact sqrt_sqNorm_add_le _ _
    have h3 : Real.sqrt (sqNorm (M *ᵥ u)) ≤ m :=
      Finset.le_sup' (fun u ↦ Real.sqrt (sqNorm (M *ᵥ u))) hu
    have h4 : Real.sqrt (sqNorm (M *ᵥ (y - u))) ≤ opNormRect M / 2 := by
      calc Real.sqrt (sqNorm (M *ᵥ (y - u)))
          ≤ opNormRect M * Real.sqrt (sqNorm (y - u)) := hMv_le (y - u)
        _ ≤ opNormRect M * (1 / 2) := mul_le_mul_of_nonneg_left hdist (opNormRect_nonneg M)
        _ = opNormRect M / 2 := by ring
    linarith
  linarith

/-- For `W : Matrix (Fin m) (Fin n) ℝ` with `W * Wᵀ = 1`, `A : Finset (Fin p)`, and unit
`u : A → ℝ`, the vector `W *ᵥ (E_A *ᵥ u)` under `noiseLaw n p` has law `N_m(0, I_m)`. -/
lemma noiseLaw_orth_mat_vec {m n p : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (hW : W * Wᵀ = 1)
    (A : Finset (Fin p)) {u : A → ℝ} (hu : sqNorm u = 1) :
    (noiseLaw n p).map (fun ω r ↦ ∑ i : Fin n, W r i * ∑ j : A, ω.2 i j * u j) =
      Measure.pi fun _ : Fin m ↦ gaussianReal 0 1 := by
  let coeff : Fin m → NIdx n p → ℝ := fun r k ↦ match k with
    | .inl _ => 0
    | .inr q => if h : q.2 ∈ A then W r q.1 * u ⟨q.2, h⟩ else 0
  have horth : ∀ r r', ∑ k, coeff r k * coeff r' k = if r = r' then 1 else 0 := by
    intro r r'
    simp only [coeff, Fintype.sum_sum_type, Fintype.sum_prod_type, mul_zero,
      Finset.sum_const_zero, zero_add]
    have hinner : ∀ i : Fin n,
        ∑ j : Fin p, (if h : j ∈ A then W r i * u ⟨j, h⟩ else 0) *
          (if h : j ∈ A then W r' i * u ⟨j, h⟩ else 0) = W r i * W r' i := fun i ↦ by
      calc ∑ j : Fin p, (if h : j ∈ A then W r i * u ⟨j, h⟩ else 0) *
              (if h : j ∈ A then W r' i * u ⟨j, h⟩ else 0)
          = ∑ j ∈ A, (if h : j ∈ A then W r i * u ⟨j, h⟩ else 0) *
              (if h : j ∈ A then W r' i * u ⟨j, h⟩ else 0) := by
            refine (Finset.sum_subset (Finset.subset_univ A) ?_).symm
            intro j _ hj; simp [hj]
        _ = ∑ j : A, (W r i * u j) * (W r' i * u j) := by
            rw [← Finset.sum_coe_sort A]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [j.2]
        _ = W r i * W r' i * sqNorm u := by
            unfold sqNorm; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = W r i * W r' i := by rw [hu, mul_one]
    simp_rw [hinner]
    have h := congrFun (congrFun hW r) r'
    simpa [Matrix.mul_apply, transpose_apply, Matrix.one_apply] using h
  have hfun : (fun (ω : Noise n p) (r : Fin m) ↦ ∑ i : Fin n, W r i * ∑ j : A, ω.2 i j * u j) =
      fun ω r ↦ ∑ k, coeff r k * noiseCoord k ω := by
    ext ω r
    simp only [coeff, Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul,
      Finset.sum_const_zero, zero_add, noiseCoord]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    calc ∑ j : A, W r i * (ω.2 i j * u j)
        = ∑ j ∈ A, (if h : j ∈ A then W r i * u ⟨j, h⟩ else 0) * ω.2 i j := by
          rw [← Finset.sum_coe_sort A]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [j.2]; ring
      _ = ∑ j : Fin p, (if h : j ∈ A then W r i * u ⟨j, h⟩ else 0) * ω.2 i j := by
          refine Finset.sum_subset (Finset.subset_univ A) ?_
          intro j _ hj; simp [hj]
  rw [hfun]
  exact leakMapOrth coeff horth

/-- `Nat.choose P k ≤ P ^ k`. -/
lemma choose_le_pow_real (P k : ℕ) : (Nat.choose P k : ℝ) ≤ (P : ℝ) ^ k := by
  have h1 : Nat.choose P k ≤ P ^ k := by
    have hmul : k.factorial * P.choose k ≤ P ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow P k
    exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)) hmul
  exact_mod_cast h1

/-- Telescoping bound `∑_{k=1}^K (k + 1)⁻² ≤ 1`. -/
lemma sum_inv_succ_sq_le_one (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ((k + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤ 1 := by
  induction K with
  | zero => simp
  | succ m ih =>
    have htel : ∀ M : ℕ, ∑ k ∈ Finset.Icc 1 M, (((k : ℝ))⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) =
        1 - ((M + 1 : ℕ) : ℝ)⁻¹ := by
      intro M
      induction M with
      | zero => simp
      | succ r ihr =>
        rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), ihr]
        push_cast; ring
    calc ∑ k ∈ Finset.Icc 1 (m + 1), ((k + 1 : ℕ) : ℝ)⁻¹ ^ 2
        ≤ ∑ k ∈ Finset.Icc 1 (m + 1), (((k : ℝ))⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
          have hks : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
          have hdiff : ((k : ℝ))⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ =
              ((k : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ := by
            push_cast; field_simp; ring
          rw [hdiff, sq, ← mul_inv]
          refine inv_anti₀ (mul_pos hk' hks) ?_
          push_cast; nlinarith
      _ = 1 - ((m + 1 + 1 : ℕ) : ℝ)⁻¹ := htel (m + 1)
      _ ≤ 1 := by linarith [inv_nonneg.mpr (Nat.cast_nonneg (m + 1 + 1) : (0 : ℝ) ≤ _)]

/-- A symmetric positive semidefinite matrix with positive determinant is positive definite. -/
lemma posDef_of_psd_det_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hMT : Mᵀ = M) (hpsd : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v)) (hdet : 0 < M.det) : M.PosDef := by
  have hH : M.IsHermitian := isHermitian_of_transpose hMT
  rw [hH.posDef_iff_eigenvalues_pos]
  intro i
  have hnn : ∀ j, 0 ≤ hH.eigenvalues j := fun j ↦ by
    have := hpsd ⇑(hH.eigenvectorBasis j)
    rwa [eigenvalue_quad hH j] at this
  by_contra hle
  push Not at hle
  have h0 : hH.eigenvalues i = 0 := le_antisymm hle (hnn i)
  have hdet0 : M.det = 0 := by
    rw [hH.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
  linarith

/-- Symmetric factorization `M⁻¹ = L Lᵀ`, `Lᵀ M L = 1` for `M.PosDef`. -/
lemma exists_inv_factor {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) :
    ∃ L : Matrix ι ι ℝ, Lᵀ * M * L = 1 ∧ L * Lᵀ = M⁻¹ := by
  set U : Matrix ι ι ℝ := (hM.1.eigenvectorUnitary : Matrix ι ι ℝ)
  set ev := hM.1.eigenvalues
  have hev : ∀ i, 0 < ev i := hM.eigenvalues_pos
  have hspec : M = U * diagonal ev * Uᵀ := by
    have h := hM.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [Matrix.star_eq_conjTranspose] using h
  have hU1 : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using h
  set D : Matrix ι ι ℝ := diagonal (fun i ↦ (Real.sqrt (ev i))⁻¹)
  refine ⟨U * D, ?_, ?_⟩
  · have hDT : Dᵀ = D := diagonal_transpose _
    calc (U * D)ᵀ * M * (U * D)
        = D * (Uᵀ * U) * diagonal ev * (Uᵀ * U) * D := by
          rw [hspec, transpose_mul, hDT]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hU1, Matrix.mul_one, Matrix.mul_one]
          simp only [D, diagonal_mul_diagonal]
          rw [← diagonal_one]; congr 1; ext i
          have hi := hev i
          have hsq := Real.mul_self_sqrt hi.le
          have hs := Real.sqrt_pos.mpr hi
          field_simp; linarith
  · symm; apply inv_eq_right_inv
    have h1 : (U * D)ᵀ * (M * (U * D)) = 1 := by
      have hDT : Dᵀ = D := diagonal_transpose _
      calc (U * D)ᵀ * (M * (U * D))
          = D * (Uᵀ * U) * diagonal ev * (Uᵀ * U) * D := by
            rw [hspec, transpose_mul, hDT]; simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [hU1, Matrix.mul_one, Matrix.mul_one]
            simp only [D, diagonal_mul_diagonal]
            rw [← diagonal_one]; congr 1; ext i
            have hi := hev i
            have hsq := Real.mul_self_sqrt hi.le
            have hs := Real.sqrt_pos.mpr hi
            field_simp; linarith
    have h2 : (M * (U * D)) * (U * D)ᵀ = 1 := mul_eq_one_comm.mp h1
    rwa [Matrix.mul_assoc] at h2

end Concentration

/-! ### Parameters and definition of the regularity event `𝓔_K` -/

section RegEvent

/-- Level `y_k = 6 k log(e P)` of `appR:sec:proof`. -/
noncomputable def yLevel (P k : ℕ) : ℝ :=
  6 * k * Real.log (Real.exp 1 * P)

/-- Wishart tolerance `δ_k = 4 ((y_k / m)^{1/2} + y_k / m)` of `appR:sec:proof`. -/
noncomputable def deltaK (m P k : ℕ) : ℝ :=
  4 * (Real.sqrt (yLevel P k / m) + yLevel P k / m)

/-- Cross-projection norm squared bound `η_k² = 36 τ_x² σ² (s₀ + (k + 1) log(e P))`
(replacing the paper's constant `12` with `36` from the `½`-net argument). -/
noncomputable def etaSq (s : Scales) (s0 P k : ℕ) : ℝ :=
  36 * s.τx ^ 2 * s.σ ^ 2 * (s0 + (k + 1) * Real.log (Real.exp 1 * P))

/-- Projection-noise level `t_k = (k + 1) log(e P) + 2 log(k + 1)` of `appR:sec:proof`. -/
noncomputable def tLevel (P k : ℕ) : ℝ :=
  (k + 1) * Real.log (Real.exp 1 * P) + 2 * Real.log (k + 1 : ℕ)

/-- Residual-norm tolerance `ε₁ = 2 (log(e P) / m)^{1/2} + 2 log(e P) / m` of `appR:sec:proof`. -/
noncomputable def epsOne (m P : ℕ) : ℝ :=
  2 * Real.sqrt (Real.log (Real.exp 1 * P) / m) + 2 * Real.log (Real.exp 1 * P) / m

/-- The OLS noise vector `ξ = (X_{0,S₀}ᵀ X_{0,S₀})⁻¹ X_{0,S₀}ᵀ ε` (`appR:sec:proof`). -/
noncomputable def xiVec {n p : ℕ} (θ : Truth n p) (ε : Fin n → ℝ) : θ.supp → ℝ :=
  ((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp)⁻¹ *ᵥ ((Xcol θ.X0 θ.supp)ᵀ *ᵥ ε)

/-- The regularity event `𝓔_K` of `appR:sec:proof`. -/
noncomputable def regEvent (s : Scales) (CR : ℝ) {n p : ℕ} (θ : Truth n p) (K : ℕ) :
    Set (Noise n p) :=
  let P := p - θ.supp.card
  let m := n - θ.supp.card
  {ω |
    (∀ A : Finset (Fin p), Disjoint A θ.supp → 1 ≤ A.card → A.card ≤ K →
      opNormSym ((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat (regX s θ ω) θ.supp A - 1) ≤
        deltaK m P A.card ∧
      opNormRect (projMat θ.X0 θ.supp * Xcol (regX s θ ω) A) ^ 2 ≤
        etaSq s θ.supp.card P A.card ∧
      (0 < (Mmat (regX s θ ω) θ.supp A).det →
        let v := (Xcol (regX s θ ω) A)ᵀ *ᵥ ((1 - projMat θ.X0 θ.supp) *ᵥ ω.1)
        v ⬝ᵥ ((Mmat (regX s θ ω) θ.supp A)⁻¹ *ᵥ v) ≤
          2 * A.card + 3 * tLevel P A.card)) ∧
    |sqNorm ((1 - projMat θ.X0 θ.supp) *ᵥ ω.1) / m - 1| ≤ epsOne m P ∧
    sqNorm (projMat θ.X0 θ.supp *ᵥ ω.1) ≤
      2 * θ.supp.card + 3 * Real.log (Real.exp 1 * P) ∧
    sqNorm ω.1 ≤ 2 * n ∧
    ∀ j : θ.supp, |xiVec θ ω.1 j| ≤
      Real.sqrt (2 * CR * (Real.log θ.supp.card + Real.log (Real.exp 1 * P)) / n)}

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have := Real.exp_one_lt_d9; linarith

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have := Real.exp_one_gt_d9; linarith

private lemma nat_succ_le_exp (k : ℕ) : ((k + 1 : ℕ) : ℝ) ≤ Real.exp k := by
  have := Real.add_one_le_exp (k : ℝ)
  push_cast; linarith

private lemma log_eP_pos {P : ℕ} (hP : 3 ≤ P) : 0 < Real.log (Real.exp 1 * P) := by
  have h1 : (1 : ℝ) < Real.exp 1 * P := by
    have hP' : (3 : ℝ) ≤ P := by exact_mod_cast hP
    nlinarith [two_le_exp_one]
  exact Real.log_pos h1

/-- Elementary level inequality for clause (i):
`2 (e P) (k + 1)² 9^k P^k ≤ exp(y_k)` for `P ≥ 3` and `k ≥ 1`. -/
private lemma wishart_level_ineq {P k : ℕ} (hP : 3 ≤ P) (hk : 1 ≤ k) :
    2 * (Real.exp 1 * P) * ((k + 1 : ℕ) : ℝ) ^ 2 * 9 ^ k * (P : ℝ) ^ k ≤
      Real.exp (yLevel P k) := by
  have hP' : (3 : ℝ) ≤ P := by exact_mod_cast hP
  have he2 : (2 : ℝ) ≤ Real.exp 1 := two_le_exp_one
  have he3 : Real.exp 1 ≤ 3 := exp_one_le_three
  have heP1 : (1 : ℝ) ≤ Real.exp 1 * P := by nlinarith
  have heP_ge6 : (6 : ℝ) ≤ Real.exp 1 * P := by nlinarith
  have hA : 2 * (Real.exp 1 * P) ≤ (Real.exp 1 * P) ^ (2 * k) := by
    calc 2 * (Real.exp 1 * P)
        ≤ (Real.exp 1 * P) * (Real.exp 1 * P) := by nlinarith
      _ = (Real.exp 1 * P) ^ 2 := by ring
      _ ≤ (Real.exp 1 * P) ^ (2 * k) := pow_le_pow_right₀ heP1 (by omega)
  have hB : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (Real.exp 1 * P) ^ k := by
    have h1 : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (Real.exp 1 ^ 2) ^ k := by
      have hexpk : Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
      calc ((k + 1 : ℕ) : ℝ) ^ 2
          ≤ Real.exp (k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (nat_succ_le_exp k) 2
        _ = (Real.exp 1 ^ k) ^ 2 := by rw [hexpk]
        _ = (Real.exp 1 ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ k)
    nlinarith
  have hC : (9 : ℝ) ^ k ≤ (Real.exp 1 * P) ^ (2 * k) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by nlinarith) k
  have hD : (P : ℝ) ^ k ≤ (Real.exp 1 * P) ^ k :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) k
  have hexp : Real.exp (yLevel P k) = (Real.exp 1 * P) ^ (6 * k) := by
    unfold yLevel
    rw [show 6 * (k : ℝ) * Real.log (Real.exp 1 * P) =
      ((6 * k : ℕ) : ℝ) * Real.log (Real.exp 1 * P) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [hexp]
  have heq : (Real.exp 1 * P) ^ (2 * k) * (Real.exp 1 * P) ^ k *
      (Real.exp 1 * P) ^ (2 * k) * (Real.exp 1 * P) ^ k = (Real.exp 1 * P) ^ (6 * k) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  rw [← heq]
  have h1 : 2 * (Real.exp 1 * P) * ((k + 1 : ℕ) : ℝ) ^ 2 ≤
      (Real.exp 1 * P) ^ (2 * k) * (Real.exp 1 * P) ^ k :=
    mul_le_mul hA hB (by positivity) (by positivity)
  have h2 : 2 * (Real.exp 1 * P) * ((k + 1 : ℕ) : ℝ) ^ 2 * 9 ^ k ≤
      (Real.exp 1 * P) ^ (2 * k) * (Real.exp 1 * P) ^ k * (Real.exp 1 * P) ^ (2 * k) :=
    mul_le_mul h1 hC (by positivity) (by positivity)
  exact mul_le_mul h2 hD (by positivity) (by positivity)

/-- Elementary level inequality for clause (ii):
`(e P) (k + 1)² 5^k P^k ≤ exp((3 k + 1) log(e P))` for `P ≥ 3` and `k ≥ 1`. -/
private lemma rect_level_ineq {P k : ℕ} (hP : 3 ≤ P) :
    (Real.exp 1 * P) * ((k + 1 : ℕ) : ℝ) ^ 2 * 5 ^ k * (P : ℝ) ^ k ≤
      Real.exp ((3 * k + 1 : ℕ) * Real.log (Real.exp 1 * P)) := by
  have hP' : (3 : ℝ) ≤ P := by exact_mod_cast hP
  have he2 : (2 : ℝ) ≤ Real.exp 1 := two_le_exp_one
  have he3 : Real.exp 1 ≤ 3 := exp_one_le_three
  have hB : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (Real.exp 1 * P) ^ k := by
    have h1 : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (Real.exp 1 ^ 2) ^ k := by
      have hexpk : Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
      calc ((k + 1 : ℕ) : ℝ) ^ 2
          ≤ Real.exp (k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (nat_succ_le_exp k) 2
        _ = (Real.exp 1 ^ k) ^ 2 := by rw [hexpk]
        _ = (Real.exp 1 ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ k)
    nlinarith
  have hC : (5 : ℝ) ^ k ≤ (Real.exp 1 * P) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by nlinarith) k
  have hD : (P : ℝ) ^ k ≤ (Real.exp 1 * P) ^ k :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) k
  rw [Real.exp_nat_mul, Real.exp_log (by nlinarith)]
  have heq : (Real.exp 1 * P) * (Real.exp 1 * P) ^ k * (Real.exp 1 * P) ^ k *
      (Real.exp 1 * P) ^ k = (Real.exp 1 * P) ^ (3 * k + 1) := by
    calc (Real.exp 1 * P) * (Real.exp 1 * P) ^ k * (Real.exp 1 * P) ^ k * (Real.exp 1 * P) ^ k
        = (Real.exp 1 * P) ^ 1 * (Real.exp 1 * P) ^ k * (Real.exp 1 * P) ^ k *
            (Real.exp 1 * P) ^ k := by rw [pow_one]
      _ = (Real.exp 1 * P) ^ (1 + k + k + k) := by rw [← pow_add, ← pow_add, ← pow_add]
      _ = (Real.exp 1 * P) ^ (3 * k + 1) := by congr 1; omega
  rw [← heq]
  have h1 : (Real.exp 1 * P) * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (Real.exp 1 * P) * (Real.exp 1 * P) ^ k :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have h2 : (Real.exp 1 * P) * ((k + 1 : ℕ) : ℝ) ^ 2 * 5 ^ k ≤
      (Real.exp 1 * P) * (Real.exp 1 * P) ^ k * (Real.exp 1 * P) ^ k :=
    mul_le_mul h1 hC (by positivity) (by positivity)
  exact mul_le_mul h2 hD (by positivity) (by positivity)

/-- Clause (i) failure bound for a fixed size `k ≥ 1`: sparse Wishart deviation on
`M_A = (Uᵀ X_A)ᵀ (Uᵀ X_A)` using a `¼`-net and `chiSq_two_sided`. -/
lemma bad_clause1_k (s : Scales) {B CR : ℝ} (hCR : 0 < CR) {n p : ℕ} {θ : Truth n p}
    (hR1 : R1At B CR θ) (hsn : θ.supp.card < n) (hP3 : 3 ≤ p - θ.supp.card)
    {k : ℕ} (hk : 1 ≤ k) :
    let P := p - θ.supp.card
    let m := n - θ.supp.card
    noiseLaw n p {ω | ∃ A : Finset (Fin p), Disjoint A θ.supp ∧ A.card = k ∧
      deltaK m P k < opNormSym ((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat (regX s θ ω) θ.supp A - 1)} ≤
      ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹ ^ 2 / (Real.exp 1 * P)) := by
  intro P m
  have hn : 0 < n := by omega
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hG0 := R1At_gram_posDef hCR hn hR1
  obtain ⟨U0, U, _, _, _, _, _, _, _, _, _, hU_orth, hU_proj, _⟩ :=
    exists_orth_bases θ.X0 θ.supp hG0
  have hσ := s.σ_pos
  have hτx := s.τx_pos
  have hy : 0 < yLevel P k := by
    unfold yLevel
    have := log_eP_pos hP3
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    positivity
  -- Set of all `A ⊆ S0ᶜ` of size `k`
  set 𝒜 : Finset (Finset (Fin p)) := (θ.suppᶜ).powersetCard k
  have h𝒜_card : 𝒜.card = Nat.choose P k := by
    rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
  have hsub_union :
      {ω : Noise n p | ∃ A : Finset (Fin p), Disjoint A θ.supp ∧ A.card = k ∧
        deltaK m P k < opNormSym ((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat (regX s θ ω) θ.supp A - 1)} ⊆
      ⋃ A ∈ 𝒜, {ω | deltaK m P k <
        opNormSym ((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat (regX s θ ω) θ.supp A - 1)} := by
    rintro ω ⟨A, hdisj, hcard, hgt⟩
    refine Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨?_, hgt⟩⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_compl_iff_disjoint_left.mpr hdisj.symm, hcard⟩
  -- For each `A ∈ 𝒜`, bound via a `¼`-net of `ℝ^A`
  have hA_bound : ∀ A ∈ 𝒜,
      noiseLaw n p {ω | deltaK m P k <
        opNormSym ((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat (regX s θ ω) θ.supp A - 1)} ≤
      ENNReal.ofReal (9 ^ k * (2 * Real.exp (-yLevel P k))) := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    have hdisj : Disjoint A θ.supp := (Finset.subset_compl_iff_disjoint_left.mp hA.1).symm
    have hcard : A.card = k := hA.2
    have hAne : Nonempty A := by
      have : A.Nonempty := Finset.card_pos.mp (by omega)
      exact this.to_subtype
    obtain ⟨N, hnet, hNcard⟩ := exists_net (ι := A) (δ := 1 / 4) (by norm_num)
    have hNne : N.Nonempty := hnet.nonempty
    have hN9 : (N.card : ℝ) ≤ 9 ^ k := by
      rw [Fintype.card_coe, hcard] at hNcard
      have h9 : (1 : ℝ) + 2 / (1 / 4) = 9 := by norm_num
      rwa [h9] at hNcard
    -- On the bad set for `A`, some net point `u ∈ N` has `|uᵀ M_norm u| > 2√(y/m) + 2y/m`
    have hsubN : {ω : Noise n p | deltaK m P k <
        opNormSym ((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat (regX s θ ω) θ.supp A - 1)} ⊆
        ⋃ u ∈ N, {ω | 2 * Real.sqrt (yLevel P k / m) + 2 * yLevel P k / m <
          |u ⬝ᵥ (((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat (regX s θ ω) θ.supp A - 1) *ᵥ u)|} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω
      set M := (s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat (regX s θ ω) θ.supp A - 1
      have hMT : Mᵀ = M := by
        simp only [M, transpose_sub, transpose_smul, transpose_one, Mmat_symm]
      have hnetbd := opNormSym_le_two_mul_sup' hMT hnet hNne
      have hsup : 2 * Real.sqrt (yLevel P k / m) + 2 * yLevel P k / m <
          N.sup' hNne (fun u ↦ |u ⬝ᵥ (M *ᵥ u)|) := by
        unfold deltaK at hω
        have heq : 2 * Real.sqrt (yLevel P k / m) + 2 * yLevel P k / m =
            2 * (Real.sqrt (yLevel P k / m) + yLevel P k / m) := by ring
        linarith
      obtain ⟨u, hu, hgt⟩ := (Finset.lt_sup'_iff hNne).mp hsup
      exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, hgt⟩⟩
    -- For each `u ∈ N`, `uᵀ M_norm u = ‖Uᵀ E_A u‖² / m - 1`
    have hu_bound : ∀ u ∈ N,
        noiseLaw n p {ω | 2 * Real.sqrt (yLevel P k / m) + 2 * yLevel P k / m <
          |u ⬝ᵥ (((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat (regX s θ ω) θ.supp A - 1) *ᵥ u)|} ≤
        ENNReal.ofReal (2 * Real.exp (-yLevel P k)) := by
      intro u hu
      have hu1 : sqNorm u = 1 := hnet.1 u hu
      let f : Noise n p → Fin m → ℝ :=
        fun ω r ↦ ∑ i : Fin n, Uᵀ r i * ∑ j : A, ω.2 i j * u j
      have hmap : (noiseLaw n p).map f = Measure.pi fun _ : Fin m ↦ gaussianReal 0 1 := by
        refine noiseLaw_orth_mat_vec Uᵀ ?_ A hu1
        rw [transpose_transpose]; exact hU_orth
      have hquad : ∀ ω : Noise n p,
          u ⬝ᵥ (((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat (regX s θ ω) θ.supp A - 1) *ᵥ u) =
            sqNorm (f ω) / m - 1 := by
        intro ω
        have hP : projMat (regX s θ ω) θ.supp = projMat θ.X0 θ.supp := by
          simp [projMat, Xcol_regX_supp]
        have hS0 : ((Xcol (regX s θ ω) θ.supp)ᵀ * Xcol (regX s θ ω) θ.supp).PosDef := by
          rwa [Xcol_regX_supp]
        have hMA : u ⬝ᵥ (Mmat (regX s θ ω) θ.supp A *ᵥ u) =
            s.τx ^ 2 * s.σ ^ 2 * sqNorm (f ω) := by
          rw [Mmat_quad _ hS0, hP]
          set z := Xcol (regX s θ ω) A *ᵥ u
          have h1 : sqNorm ((1 - projMat θ.X0 θ.supp) *ᵥ z) = sqNorm (Uᵀ *ᵥ z) := by
            rw [sqNorm_eq_dot, dotProduct_mulVec, ← mulVec_transpose, compl_projMat_symm θ.X0,
              mulVec_mulVec, compl_projMat_idem θ.X0 hG0, ← hU_proj, ← mulVec_mulVec,
              dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, sqNorm_eq_dot]
          rw [h1]
          have h2 : Uᵀ *ᵥ z = (s.τx * s.σ) • f ω := by
            ext r
            simp only [z, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, f,
              Xcol_regX_disjoint s θ ω hdisj]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [h2, sqNorm_smul]; ring
        simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, ← sqNorm_eq_dot, hu1, hMA]
        field_simp
      have hfm : Measurable f :=
        measurable_pi_iff.2 fun r ↦ by dsimp only [f]; fun_prop
      set Bset : Set (Fin m → ℝ) :=
        {z | 2 * Real.sqrt (yLevel P k / m) + 2 * yLevel P k / m < |sqNorm z / m - 1|}
      have hpre : {ω : Noise n p | 2 * Real.sqrt (yLevel P k / m) + 2 * yLevel P k / m <
          |u ⬝ᵥ (((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat (regX s θ ω) θ.supp A - 1) *ᵥ u)|} =
          f ⁻¹' Bset := by
        ext ω; simp only [Bset, mem_preimage, mem_ofPred_eq, hquad ω]
      calc noiseLaw n p _
          = noiseLaw n p (f ⁻¹' Bset) := by rw [hpre]
        _ ≤ ((noiseLaw n p).map f) Bset := Measure.le_map_apply hfm.aemeasurable Bset
        _ = (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) Bset := by rw [hmap]
        _ = ENNReal.ofReal ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) Bset).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (2 * Real.exp (-yLevel P k)) :=
            ENNReal.ofReal_le_ofReal (chiSq_two_sided hm hy)
    calc noiseLaw n p {ω | deltaK m P k <
            opNormSym ((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat (regX s θ ω) θ.supp A - 1)}
        ≤ noiseLaw n p (⋃ u ∈ N, {ω | 2 * Real.sqrt (yLevel P k / m) + 2 * yLevel P k / m <
            |u ⬝ᵥ (((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat (regX s θ ω) θ.supp A - 1) *ᵥ u)|}) :=
          measure_mono hsubN
      _ ≤ ∑ u ∈ N, noiseLaw n p {ω | 2 * Real.sqrt (yLevel P k / m) + 2 * yLevel P k / m <
            |u ⬝ᵥ (((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat (regX s θ ω) θ.supp A - 1) *ᵥ u)|} :=
          measure_biUnion_finset_le N _
      _ ≤ ∑ _u ∈ N, ENNReal.ofReal (2 * Real.exp (-yLevel P k)) := Finset.sum_le_sum hu_bound
      _ = ENNReal.ofReal ((N.card : ℝ) * (2 * Real.exp (-yLevel P k))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (9 ^ k * (2 * Real.exp (-yLevel P k))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hN9 (by positivity))
  -- Union bound over `A ∈ 𝒜`
  calc noiseLaw n p _
      ≤ noiseLaw n p (⋃ A ∈ 𝒜, {ω | deltaK m P k <
          opNormSym ((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat (regX s θ ω) θ.supp A - 1)}) :=
        measure_mono hsub_union
    _ ≤ ∑ A ∈ 𝒜, noiseLaw n p {ω | deltaK m P k <
          opNormSym ((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat (regX s θ ω) θ.supp A - 1)} :=
        measure_biUnion_finset_le 𝒜 _
    _ ≤ ∑ _A ∈ 𝒜, ENNReal.ofReal (9 ^ k * (2 * Real.exp (-yLevel P k))) :=
        Finset.sum_le_sum hA_bound
    _ = ENNReal.ofReal ((𝒜.card : ℝ) * (9 ^ k * (2 * Real.exp (-yLevel P k)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹ ^ 2 / (Real.exp 1 * P)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [h𝒜_card]
        have hch := choose_le_pow_real P k
        have hlev := wishart_level_ineq hP3 hk
        have hP0 : (0 : ℝ) < P := by positivity
        have h1 : (Nat.choose P k : ℝ) * (9 ^ k * (2 * Real.exp (-yLevel P k))) ≤
            (P : ℝ) ^ k * (9 ^ k * (2 * Real.exp (-yLevel P k))) :=
          mul_le_mul_of_nonneg_right hch (by positivity)
        refine h1.trans ?_
        rw [Real.exp_neg, ← div_eq_mul_inv]
        have hpos1 : 0 < Real.exp (yLevel P k) := Real.exp_pos _
        have hpos2 : 0 < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
        have hpos3 : 0 < Real.exp 1 * P := by positivity
        rw [show ((k + 1 : ℕ) : ℝ)⁻¹ ^ 2 / (Real.exp 1 * P) =
          1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Real.exp 1 * P)) by rw [inv_pow]; field_simp]
        rw [show (P : ℝ) ^ k * (9 ^ k * (2 / Real.exp (yLevel P k))) =
          (2 * 9 ^ k * (P : ℝ) ^ k) / Real.exp (yLevel P k) by ring]
        rw [div_le_div_iff₀ hpos1 (mul_pos hpos2 hpos3)]
        linarith

/-- Clause (ii) failure bound for a fixed size `k ≥ 1`: rectangular Gaussian operator norm
bound on `P_{S₀} X_{0,A}` using a `½`-net and `chiSq_upper_tail`. -/
lemma bad_clause2_k (s : Scales) {B CR : ℝ} (hCR : 0 < CR) {n p : ℕ} {θ : Truth n p}
    (hR1 : R1At B CR θ) (hs0 : 1 ≤ θ.supp.card) (hsn : θ.supp.card < n)
    (hP3 : 3 ≤ p - θ.supp.card) {k : ℕ} (hk : 1 ≤ k) :
    let P := p - θ.supp.card
    noiseLaw n p {ω | ∃ A : Finset (Fin p), Disjoint A θ.supp ∧ A.card = k ∧
      etaSq s θ.supp.card P k < opNormRect (projMat θ.X0 θ.supp * Xcol (regX s θ ω) A) ^ 2} ≤
      ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹ ^ 2 / (Real.exp 1 * P)) := by
  intro P
  have hn : 0 < n := by omega
  have hG0 := R1At_gram_posDef hCR hn hR1
  obtain ⟨U0, _, _, _, _, _, _, _, _, hU0_orth, hU0_proj, _, _, _⟩ :=
    exists_orth_bases θ.X0 θ.supp hG0
  have hσ := s.σ_pos
  have hτx := s.τx_pos
  set s0 := θ.supp.card
  set e0 : θ.supp ≃ Fin s0 := θ.supp.equivFin
  -- Reindex `U0ᵀ` to `Fin s0 × Fin n`
  set W0 : Matrix (Fin s0) (Fin n) ℝ := fun r i ↦ U0 i (e0.symm r)
  have hW0 : W0 * W0ᵀ = 1 := by
    ext r r'
    have h := congrFun (congrFun hU0_orth (e0.symm r)) (e0.symm r')
    simp only [Matrix.mul_apply, transpose_apply] at h ⊢
    change ∑ i, U0 i (e0.symm r) * U0 i (e0.symm r') = _
    rw [h]
    by_cases hrr : r = r'
    · subst hrr; simp
    · have hne : e0.symm r ≠ e0.symm r' := fun heq ↦ hrr (e0.symm.injective heq)
      simp [hrr, hne]
  set t := ((3 * k + 1 : ℕ) : ℝ) * Real.log (Real.exp 1 * P)
  have ht : 0 < t := mul_pos (Nat.cast_pos.mpr (by omega)) (log_eP_pos hP3)
  set 𝒜 : Finset (Finset (Fin p)) := (θ.suppᶜ).powersetCard k
  have h𝒜_card : 𝒜.card = Nat.choose P k := by
    rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
  have hsub_union :
      {ω : Noise n p | ∃ A : Finset (Fin p), Disjoint A θ.supp ∧ A.card = k ∧
        etaSq s s0 P k < opNormRect (projMat θ.X0 θ.supp * Xcol (regX s θ ω) A) ^ 2} ⊆
      ⋃ A ∈ 𝒜, {ω | etaSq s s0 P k <
        opNormRect (projMat θ.X0 θ.supp * Xcol (regX s θ ω) A) ^ 2} := by
    rintro ω ⟨A, hdisj, hcard, hgt⟩
    refine Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨?_, hgt⟩⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_compl_iff_disjoint_left.mpr hdisj.symm, hcard⟩
  have hA_bound : ∀ A ∈ 𝒜,
      noiseLaw n p {ω | etaSq s s0 P k <
        opNormRect (projMat θ.X0 θ.supp * Xcol (regX s θ ω) A) ^ 2} ≤
      ENNReal.ofReal (5 ^ k * Real.exp (-t)) := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    have hdisj : Disjoint A θ.supp := (Finset.subset_compl_iff_disjoint_left.mp hA.1).symm
    have hcard : A.card = k := hA.2
    have hAne : Nonempty A := (Finset.card_pos.mp (by omega)).to_subtype
    obtain ⟨N, hnet, hNcard⟩ := exists_net (ι := A) (δ := 1 / 2) (by norm_num)
    have hNne : N.Nonempty := hnet.nonempty
    have hN5 : (N.card : ℝ) ≤ 5 ^ k := by
      rw [Fintype.card_coe, hcard] at hNcard
      have h5 : (1 : ℝ) + 2 / (1 / 2) = 5 := by norm_num
      rwa [h5] at hNcard
    -- `4 * (2 s0 + 3 t) ≤ 36 (s0 + (k + 1) log(e P))`
    have hconst : 4 * (2 * (s0 : ℝ) + 3 * t) ≤
        36 * ((s0 : ℝ) + (k + 1) * Real.log (Real.exp 1 * P)) := by
      have hlog := (log_eP_pos hP3).le
      simp only [t]; push_cast; nlinarith
    have hsubN : {ω : Noise n p | etaSq s s0 P k <
        opNormRect (projMat θ.X0 θ.supp * Xcol (regX s θ ω) A) ^ 2} ⊆
        ⋃ u ∈ N, {ω | 2 * (s0 : ℝ) + 3 * t <
          sqNorm (fun r : Fin s0 ↦ ∑ i : Fin n, W0 r i * ∑ j : A, ω.2 i j * u j)} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω
      set M := projMat θ.X0 θ.supp * Xcol (regX s θ ω) A
      have hnetbd := opNormRect_le_two_mul_sup' M hnet hNne
      have hMnn : 0 ≤ opNormRect M := opNormRect_nonneg M
      have hsup_sq : etaSq s s0 P k / 4 <
          (N.sup' hNne (fun u ↦ Real.sqrt (sqNorm (M *ᵥ u)))) ^ 2 := by
        have hsq := pow_le_pow_left₀ hMnn hnetbd 2
        nlinarith
      -- Pull out a witness `u ∈ N` maximizing `√(sqNorm (M *ᵥ u))`
      obtain ⟨u, hu, hu_eq⟩ := Finset.exists_mem_eq_sup' hNne (fun u ↦ Real.sqrt (sqNorm (M *ᵥ u)))
      rw [hu_eq, Real.sq_sqrt (sqNorm_nonneg _)] at hsup_sq
      refine Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, ?_⟩⟩
      -- Show `sqNorm (M *ᵥ u) = τ_x² σ² * sqNorm (W0 * E_A * u)`
      have hMu : sqNorm (M *ᵥ u) = s.τx ^ 2 * s.σ ^ 2 *
          sqNorm (fun r : Fin s0 ↦ ∑ i : Fin n, W0 r i * ∑ j : A, ω.2 i j * u j) := by
        set z := Xcol (regX s θ ω) A *ᵥ u
        have h1 : sqNorm (M *ᵥ u) = sqNorm (U0ᵀ *ᵥ z) := by
          simp only [M, ← mulVec_mulVec]
          rw [sqNorm_eq_dot, dotProduct_mulVec, ← mulVec_transpose, projMat_symm θ.X0,
            mulVec_mulVec, projMat_idem θ.X0 hG0, ← hU0_proj, ← mulVec_mulVec,
            dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, sqNorm_eq_dot]
        rw [h1]
        have h2 : sqNorm (U0ᵀ *ᵥ z) = sqNorm (W0 *ᵥ z) := by
          unfold sqNorm
          rw [← e0.symm.sum_comp (fun j : θ.supp ↦ ((U0ᵀ *ᵥ z) j) ^ 2)]
          rfl
        rw [h2]
        have h3 : W0 *ᵥ z =
            (s.τx * s.σ) • (fun r : Fin s0 ↦ ∑ i : Fin n, W0 r i * ∑ j : A, ω.2 i j * u j) := by
          ext r
          simp only [z, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
            Xcol_regX_disjoint s θ ω hdisj]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h3, sqNorm_smul]; ring
      rw [hMu] at hsup_sq
      simp only [mem_ofPred_eq]
      have hts : 0 < s.τx ^ 2 * s.σ ^ 2 := by positivity
      have h4 : etaSq s s0 P k / 4 ≥ s.τx ^ 2 * s.σ ^ 2 * (2 * (s0 : ℝ) + 3 * t) := by
        unfold etaSq; nlinarith
      nlinarith
    have hu_bound : ∀ u ∈ N,
        noiseLaw n p {ω | 2 * (s0 : ℝ) + 3 * t <
          sqNorm (fun r : Fin s0 ↦ ∑ i : Fin n, W0 r i * ∑ j : A, ω.2 i j * u j)} ≤
        ENNReal.ofReal (Real.exp (-t)) := by
      intro u hu
      let f : Noise n p → Fin s0 → ℝ :=
        fun ω r ↦ ∑ i : Fin n, W0 r i * ∑ j : A, ω.2 i j * u j
      have hmap : (noiseLaw n p).map f = Measure.pi fun _ : Fin s0 ↦ gaussianReal 0 1 :=
        noiseLaw_orth_mat_vec W0 hW0 A (hnet.1 u hu)
      have hfm : Measurable f :=
        measurable_pi_iff.2 fun r ↦ by dsimp only [f]; fun_prop
      set Bset : Set (Fin s0 → ℝ) := {z | 2 * Real.sqrt (s0 * t) + 2 * t < sqNorm z - s0}
      have hsubB : {ω : Noise n p | 2 * (s0 : ℝ) + 3 * t < sqNorm (f ω)} ⊆ f ⁻¹' Bset := by
        intro ω hω
        simp only [mem_ofPred_eq, mem_preimage, Bset] at hω ⊢
        have hamgm : 2 * Real.sqrt (s0 * t) ≤ s0 + t := by
          have h1 : 0 ≤ (Real.sqrt s0 - Real.sqrt t) ^ 2 := sq_nonneg _
          rw [sub_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt ht.le, mul_assoc,
            ← Real.sqrt_mul (Nat.cast_nonneg _)] at h1
          linarith
        linarith
      calc noiseLaw n p {ω | 2 * (s0 : ℝ) + 3 * t < sqNorm (f ω)}
          ≤ noiseLaw n p (f ⁻¹' Bset) := measure_mono hsubB
        _ ≤ ((noiseLaw n p).map f) Bset := Measure.le_map_apply hfm.aemeasurable Bset
        _ = (Measure.pi fun _ : Fin s0 ↦ gaussianReal 0 1) Bset := by rw [hmap]
        _ = ENNReal.ofReal ((Measure.pi fun _ : Fin s0 ↦ gaussianReal 0 1) Bset).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (Real.exp (-t)) :=
            ENNReal.ofReal_le_ofReal (chiSq_upper_tail (by omega) ht)
    calc noiseLaw n p {ω | etaSq s s0 P k <
            opNormRect (projMat θ.X0 θ.supp * Xcol (regX s θ ω) A) ^ 2}
        ≤ noiseLaw n p (⋃ u ∈ N, {ω | 2 * (s0 : ℝ) + 3 * t <
            sqNorm (fun r : Fin s0 ↦ ∑ i : Fin n, W0 r i * ∑ j : A, ω.2 i j * u j)}) :=
          measure_mono hsubN
      _ ≤ ∑ u ∈ N, noiseLaw n p {ω | 2 * (s0 : ℝ) + 3 * t <
            sqNorm (fun r : Fin s0 ↦ ∑ i : Fin n, W0 r i * ∑ j : A, ω.2 i j * u j)} :=
          measure_biUnion_finset_le N _
      _ ≤ ∑ _u ∈ N, ENNReal.ofReal (Real.exp (-t)) := Finset.sum_le_sum hu_bound
      _ = ENNReal.ofReal ((N.card : ℝ) * Real.exp (-t)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (5 ^ k * Real.exp (-t)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hN5 (by positivity))
  calc noiseLaw n p _
      ≤ noiseLaw n p (⋃ A ∈ 𝒜, {ω | etaSq s s0 P k <
          opNormRect (projMat θ.X0 θ.supp * Xcol (regX s θ ω) A) ^ 2}) :=
        measure_mono hsub_union
    _ ≤ ∑ A ∈ 𝒜, noiseLaw n p {ω | etaSq s s0 P k <
          opNormRect (projMat θ.X0 θ.supp * Xcol (regX s θ ω) A) ^ 2} :=
        measure_biUnion_finset_le 𝒜 _
    _ ≤ ∑ _A ∈ 𝒜, ENNReal.ofReal (5 ^ k * Real.exp (-t)) := Finset.sum_le_sum hA_bound
    _ = ENNReal.ofReal ((𝒜.card : ℝ) * (5 ^ k * Real.exp (-t))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹ ^ 2 / (Real.exp 1 * P)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [h𝒜_card]
        have hch := choose_le_pow_real P k
        have hlev := rect_level_ineq (k := k) hP3
        have h1 : (Nat.choose P k : ℝ) * (5 ^ k * Real.exp (-t)) ≤
            (P : ℝ) ^ k * (5 ^ k * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_right hch (by positivity)
        refine h1.trans ?_
        rw [Real.exp_neg, ← div_eq_mul_inv]
        have hpos1 : 0 < Real.exp t := Real.exp_pos _
        have hpos2 : 0 < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
        have hpos3 : 0 < Real.exp 1 * P := by positivity
        rw [show ((k + 1 : ℕ) : ℝ)⁻¹ ^ 2 / (Real.exp 1 * P) =
          1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Real.exp 1 * P)) by rw [inv_pow]; field_simp]
        rw [show (P : ℝ) ^ k * (5 ^ k / Real.exp t) = (5 ^ k * (P : ℝ) ^ k) / Real.exp t by ring]
        rw [div_le_div_iff₀ hpos1 (mul_pos hpos2 hpos3)]
        have hlev' : (Real.exp 1 * P) * ((k + 1 : ℕ) : ℝ) ^ 2 * 5 ^ k * (P : ℝ) ^ k ≤
            Real.exp t := by simpa [t] using hlev
        linarith

/-- Clause (iii) failure bound for a fixed size `k ≥ 1`, via Tonelli's theorem on `ε ⊥ E`. -/
lemma bad_clause3_k (s : Scales) {B CR : ℝ} (hCR : 0 < CR) {n p : ℕ} {θ : Truth n p}
    (hR1 : R1At B CR θ) (hsn : θ.supp.card < n) (hP3 : 3 ≤ p - θ.supp.card)
    {k : ℕ} (hk : 1 ≤ k) :
    let P := p - θ.supp.card
    noiseLaw n p {ω | ∃ A : Finset (Fin p), Disjoint A θ.supp ∧ A.card = k ∧
      0 < (Mmat (regX s θ ω) θ.supp A).det ∧
      let v := (Xcol (regX s θ ω) A)ᵀ *ᵥ ((1 - projMat θ.X0 θ.supp) *ᵥ ω.1)
      2 * k + 3 * tLevel P k < v ⬝ᵥ ((Mmat (regX s θ ω) θ.supp A)⁻¹ *ᵥ v)} ≤
      ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹ ^ 2 / (Real.exp 1 * P)) := by
  intro P
  have hn : 0 < n := by omega
  have hG0 := R1At_gram_posDef hCR hn hR1
  have ht : 0 < tLevel P k := by
    unfold tLevel
    have h1 := log_eP_pos hP3
    have h2 : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 1))
    positivity
  set 𝒜 : Finset (Finset (Fin p)) := (θ.suppᶜ).powersetCard k
  have h𝒜_card : 𝒜.card = Nat.choose P k := by
    rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
  have hsub_union :
      {ω : Noise n p | ∃ A : Finset (Fin p), Disjoint A θ.supp ∧ A.card = k ∧
        0 < (Mmat (regX s θ ω) θ.supp A).det ∧
        let v := (Xcol (regX s θ ω) A)ᵀ *ᵥ ((1 - projMat θ.X0 θ.supp) *ᵥ ω.1)
        2 * k + 3 * tLevel P k < v ⬝ᵥ ((Mmat (regX s θ ω) θ.supp A)⁻¹ *ᵥ v)} ⊆
      ⋃ A ∈ 𝒜, {ω | 0 < (Mmat (regX s θ ω) θ.supp A).det ∧
        let v := (Xcol (regX s θ ω) A)ᵀ *ᵥ ((1 - projMat θ.X0 θ.supp) *ᵥ ω.1)
        2 * k + 3 * tLevel P k < v ⬝ᵥ ((Mmat (regX s θ ω) θ.supp A)⁻¹ *ᵥ v)} := by
    rintro ω ⟨A, hdisj, hcard, hdet, hgt⟩
    refine Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨?_, hdet, hgt⟩⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_compl_iff_disjoint_left.mpr hdisj.symm, hcard⟩
  have hA_bound : ∀ A ∈ 𝒜,
      noiseLaw n p {ω | 0 < (Mmat (regX s θ ω) θ.supp A).det ∧
        let v := (Xcol (regX s θ ω) A)ᵀ *ᵥ ((1 - projMat θ.X0 θ.supp) *ᵥ ω.1)
        2 * k + 3 * tLevel P k < v ⬝ᵥ ((Mmat (regX s θ ω) θ.supp A)⁻¹ *ᵥ v)} ≤
      ENNReal.ofReal (Real.exp (-tLevel P k)) := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    have hdisj : Disjoint A θ.supp := (Finset.subset_compl_iff_disjoint_left.mp hA.1).symm
    have hcard : A.card = k := hA.2
    -- Note that `M_A` depends only on `E = ω.2`
    let XA_of : (Fin n → Fin p → ℝ) → Matrix (Fin n) A ℝ :=
      fun E i j ↦ s.τx * s.σ * E i j
    let M_of : (Fin n → Fin p → ℝ) → Matrix A A ℝ :=
      fun E ↦ (XA_of E)ᵀ * (1 - projMat θ.X0 θ.supp) * XA_of E
    have hM_eq : ∀ ω : Noise n p, Mmat (regX s θ ω) θ.supp A = M_of ω.2 := fun ω ↦ by
      have hP : projMat (regX s θ ω) θ.supp = projMat θ.X0 θ.supp := by
        simp [projMat, Xcol_regX_supp]
      simp [Mmat, hP, Xcol_regX_disjoint s θ ω hdisj, M_of, XA_of]
    have hX_eq : ∀ ω : Noise n p, Xcol (regX s θ ω) A = XA_of ω.2 := fun ω ↦
      Xcol_regX_disjoint s θ ω hdisj
    -- Measurability of the event
    have hXA_meas : ∀ i j, Measurable fun E : Fin n → Fin p → ℝ ↦ XA_of E i j := fun i j ↦ by
      dsimp only [XA_of]; fun_prop
    have hM_meas : ∀ a b : A, Measurable fun E : Fin n → Fin p → ℝ ↦ M_of E a b := fun a b ↦ by
      simp only [M_of, Matrix.mul_apply, transpose_apply]
      fun_prop
    have hdet_meas : Measurable fun E : Fin n → Fin p → ℝ ↦ (M_of E).det := by
      simp only [Matrix.det_apply]
      refine Finset.measurable_sum _ fun σ _ ↦ ?_
      refine Measurable.const_smul ?_ _
      exact Finset.measurable_prod _ fun a _ ↦ hM_meas (σ a) a
    have hadj_meas : ∀ a b : A, Measurable fun E : Fin n → Fin p → ℝ ↦ (M_of E).adjugate a b := by
      intro a b
      simp only [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_smul ?_ _
      refine Finset.measurable_prod _ fun c _ ↦ ?_
      by_cases hcb : σ c = b
      · simp only [Matrix.updateRow_apply, hcb, ite_true]; exact measurable_const
      · simp only [Matrix.updateRow_apply, hcb, ite_false]; exact hM_meas (σ c) c
    have hMinv_meas : ∀ a b : A, Measurable fun E : Fin n → Fin p → ℝ ↦ (M_of E)⁻¹ a b := by
      intro a b
      simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
      exact (hdet_meas.inv).mul (hadj_meas a b)
    set Tset : Set (Noise n p) :=
      {ω | 0 < (M_of ω.2).det ∧
        let v := (XA_of ω.2)ᵀ *ᵥ ((1 - projMat θ.X0 θ.supp) *ᵥ ω.1)
        2 * k + 3 * tLevel P k < v ⬝ᵥ ((M_of ω.2)⁻¹ *ᵥ v)}
    have hTeq : {ω : Noise n p | 0 < (Mmat (regX s θ ω) θ.supp A).det ∧
        let v := (Xcol (regX s θ ω) A)ᵀ *ᵥ ((1 - projMat θ.X0 θ.supp) *ᵥ ω.1)
        2 * k + 3 * tLevel P k < v ⬝ᵥ ((Mmat (regX s θ ω) θ.supp A)⁻¹ *ᵥ v)} = Tset := by
      ext ω; simp only [Tset, hM_eq, hX_eq]
    have hTmeas : MeasurableSet Tset := by
      have hdetS : MeasurableSet {ω : Noise n p | 0 < (M_of ω.2).det} :=
        measurableSet_lt measurable_const (hdet_meas.comp measurable_snd)
      have hv_meas : ∀ a : A, Measurable fun ω : Noise n p ↦
          ((XA_of ω.2)ᵀ *ᵥ ((1 - projMat θ.X0 θ.supp) *ᵥ ω.1)) a := fun a ↦ by
        simp only [mulVec, dotProduct, transpose_apply]
        have h1 : ∀ i, Measurable fun ω : Noise n p ↦ XA_of ω.2 i a := fun i ↦
          (hXA_meas i a).comp measurable_snd
        fun_prop
      have hq_meas : Measurable fun ω : Noise n p ↦
          let v := (XA_of ω.2)ᵀ *ᵥ ((1 - projMat θ.X0 θ.supp) *ᵥ ω.1)
          v ⬝ᵥ ((M_of ω.2)⁻¹ *ᵥ v) := by
        simp only [dotProduct, mulVec]
        refine Finset.measurable_sum _ fun a _ ↦ (hv_meas a).mul ?_
        exact Finset.measurable_sum _ fun b _ ↦
          ((hMinv_meas a b).comp measurable_snd).mul (hv_meas b)
      have hqS : MeasurableSet {ω : Noise n p |
          let v := (XA_of ω.2)ᵀ *ᵥ ((1 - projMat θ.X0 θ.supp) *ᵥ ω.1)
          2 * k + 3 * tLevel P k < v ⬝ᵥ ((M_of ω.2)⁻¹ *ᵥ v)} :=
        measurableSet_lt measurable_const hq_meas
      exact hdetS.inter hqS
    -- Apply Tonelli (`Measure.prod_apply_symm`) integrating `E = ω.2` outside
    rw [hTeq, noiseLaw, Measure.prod_apply_symm hTmeas]
    have hsec : ∀ E : Fin n → Fin p → ℝ,
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ((fun ε ↦ (ε, E)) ⁻¹' Tset) ≤
          ENNReal.ofReal (Real.exp (-tLevel P k)) := by
      intro E
      by_cases hdet : 0 < (M_of E).det
      · -- `M_of E` is symmetric PSD with positive det, hence `PosDef`
        have hMT : (M_of E)ᵀ = M_of E := by
          simp only [M_of, transpose_mul, transpose_transpose, compl_projMat_symm θ.X0,
            Matrix.mul_assoc]
        have hpsd : ∀ v : A → ℝ, 0 ≤ v ⬝ᵥ (M_of E *ᵥ v) := fun v ↦ by
          have h1 : (1 - projMat θ.X0 θ.supp)ᵀ * (1 - projMat θ.X0 θ.supp) =
              1 - projMat θ.X0 θ.supp := by
            rw [compl_projMat_symm θ.X0, compl_projMat_idem θ.X0 hG0]
          have h2 : M_of E = ((1 - projMat θ.X0 θ.supp) * XA_of E)ᵀ *
              ((1 - projMat θ.X0 θ.supp) * XA_of E) := by
            rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - projMat θ.X0 θ.supp)ᵀ, h1]
            simp only [M_of, Matrix.mul_assoc]
          rw [h2, dot_mulVec_transpose]
          exact sqNorm_nonneg _
        have hMpd : (M_of E).PosDef := posDef_of_psd_det_pos hMT hpsd hdet
        obtain ⟨L, hLM, hLL⟩ := exists_inv_factor hMpd
        let eA : A ≃ Fin k := A.equivFin.trans (Fin.castOrderIso hcard).toEquiv
        set W0 : Matrix A (Fin n) ℝ := Lᵀ * (XA_of E)ᵀ * (1 - projMat θ.X0 θ.supp)
        let W : Matrix (Fin k) (Fin n) ℝ := fun r i ↦ W0 (eA.symm r) i
        have hW : W * Wᵀ = 1 := by
          have hW0 : W0 * W0ᵀ = 1 := by
            have h1 : (1 - projMat θ.X0 θ.supp) * (1 - projMat θ.X0 θ.supp)ᵀ =
                1 - projMat θ.X0 θ.supp := by
              rw [compl_projMat_symm θ.X0, compl_projMat_idem θ.X0 hG0]
            calc W0 * W0ᵀ
                = Lᵀ * (XA_of E)ᵀ * ((1 - projMat θ.X0 θ.supp) * (1 - projMat θ.X0 θ.supp)ᵀ) *
                    XA_of E * L := by
                  simp only [W0, transpose_mul, transpose_transpose, Matrix.mul_assoc]
              _ = Lᵀ * M_of E * L := by rw [h1]; simp only [M_of, Matrix.mul_assoc]
              _ = 1 := hLM
          ext r r'
          have h := congrFun (congrFun hW0 (eA.symm r)) (eA.symm r')
          simp only [Matrix.mul_apply, transpose_apply] at h ⊢
          change ∑ i, W0 (eA.symm r) i * W0 (eA.symm r') i = _
          rw [h]
          by_cases hrr : r = r'
          · subst hrr; simp
          · have hne : eA.symm r ≠ eA.symm r' := fun heq ↦ hrr (eA.symm.injective heq)
            simp [hrr, hne]
        have hquad : ∀ ε : Fin n → ℝ,
            ((XA_of E)ᵀ *ᵥ ((1 - projMat θ.X0 θ.supp) *ᵥ ε)) ⬝ᵥ
              ((M_of E)⁻¹ *ᵥ ((XA_of E)ᵀ *ᵥ ((1 - projMat θ.X0 θ.supp) *ᵥ ε))) =
              sqNorm (W *ᵥ ε) := by
          intro ε
          set v := (XA_of E)ᵀ *ᵥ ((1 - projMat θ.X0 θ.supp) *ᵥ ε)
          have h1 : v ⬝ᵥ ((M_of E)⁻¹ *ᵥ v) = sqNorm (Lᵀ *ᵥ v) := by
            rw [← hLL, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, sqNorm_eq_dot]
          have h2 : Lᵀ *ᵥ v = W0 *ᵥ ε := by
            simp only [v, W0, mulVec_mulVec, Matrix.mul_assoc]
          rw [h1, h2]
          unfold sqNorm
          rw [← eA.symm.sum_comp (fun a : A ↦ ((W0 *ᵥ ε) a) ^ 2)]
          rfl
        have hWm : Measurable fun ε : Fin n → ℝ ↦ W *ᵥ ε :=
          measurable_pi_iff.2 fun r ↦ by
            simp only [mulVec, dotProduct]; fun_prop
        set Bset : Set (Fin k → ℝ) :=
          {z | 2 * Real.sqrt (k * tLevel P k) + 2 * tLevel P k < sqNorm z - k}
        have hsubB : (fun ε ↦ (ε, E)) ⁻¹' Tset ⊆ (fun ε ↦ W *ᵥ ε) ⁻¹' Bset := by
          intro ε hε
          simp only [mem_preimage, Tset, mem_ofPred_eq] at hε
          simp only [mem_preimage, Bset, mem_ofPred_eq]
          rw [hquad ε] at hε
          have hamgm : 2 * Real.sqrt (k * tLevel P k) ≤ k + tLevel P k := by
            have h1 : 0 ≤ (Real.sqrt k - Real.sqrt (tLevel P k)) ^ 2 := sq_nonneg _
            rw [sub_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt ht.le, mul_assoc,
              ← Real.sqrt_mul (Nat.cast_nonneg _)] at h1
            linarith
          linarith
        calc (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ((fun ε ↦ (ε, E)) ⁻¹' Tset)
            ≤ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ((fun ε ↦ W *ᵥ ε) ⁻¹' Bset) :=
              measure_mono hsubB
          _ ≤ ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (fun ε ↦ W *ᵥ ε)) Bset :=
              Measure.le_map_apply hWm.aemeasurable Bset
          _ = (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) Bset := by rw [orth_eps_map W hW]
          _ = ENNReal.ofReal ((Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) Bset).toReal :=
              (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
          _ ≤ ENNReal.ofReal (Real.exp (-tLevel P k)) :=
              ENNReal.ofReal_le_ofReal (chiSq_upper_tail (by omega) ht)
      · have hempty : (fun ε ↦ (ε, E)) ⁻¹' Tset = ∅ := by
          ext ε; simp [Tset, hdet]
        rw [hempty, measure_empty]; exact bot_le
    calc ∫⁻ E, (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ((fun ε ↦ (ε, E)) ⁻¹' Tset)
          ∂(Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1)
        ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-tLevel P k))
          ∂(Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1) := lintegral_mono hsec
      _ = ENNReal.ofReal (Real.exp (-tLevel P k)) := by simp
  calc noiseLaw n p _
      ≤ noiseLaw n p (⋃ A ∈ 𝒜, {ω | 0 < (Mmat (regX s θ ω) θ.supp A).det ∧
          let v := (Xcol (regX s θ ω) A)ᵀ *ᵥ ((1 - projMat θ.X0 θ.supp) *ᵥ ω.1)
          2 * k + 3 * tLevel P k < v ⬝ᵥ ((Mmat (regX s θ ω) θ.supp A)⁻¹ *ᵥ v)}) :=
        measure_mono hsub_union
    _ ≤ ∑ A ∈ 𝒜, noiseLaw n p {ω | 0 < (Mmat (regX s θ ω) θ.supp A).det ∧
          let v := (Xcol (regX s θ ω) A)ᵀ *ᵥ ((1 - projMat θ.X0 θ.supp) *ᵥ ω.1)
          2 * k + 3 * tLevel P k < v ⬝ᵥ ((Mmat (regX s θ ω) θ.supp A)⁻¹ *ᵥ v)} :=
        measure_biUnion_finset_le 𝒜 _
    _ ≤ ∑ _A ∈ 𝒜, ENNReal.ofReal (Real.exp (-tLevel P k)) := Finset.sum_le_sum hA_bound
    _ = ENNReal.ofReal ((𝒜.card : ℝ) * Real.exp (-tLevel P k)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹ ^ 2 / (Real.exp 1 * P)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [h𝒜_card]
        have hch := choose_le_pow_real P k
        have hP' : (0 : ℝ) < P := by positivity
        have heP : (0 : ℝ) < Real.exp 1 * P := by positivity
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hexp : Real.exp (tLevel P k) =
            (Real.exp 1 * P) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
          unfold tLevel
          rw [Real.exp_add, show ((k : ℝ) + 1) * Real.log (Real.exp 1 * P) =
              ((k + 1 : ℕ) : ℝ) * Real.log (Real.exp 1 * P) by push_cast; ring,
            Real.exp_nat_mul, Real.exp_log heP,
            show (2 : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) =
              ((2 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log hk1]
        have h1 : (Nat.choose P k : ℝ) * Real.exp (-tLevel P k) ≤
            (P : ℝ) ^ k * Real.exp (-tLevel P k) :=
          mul_le_mul_of_nonneg_right hch (by positivity)
        refine h1.trans ?_
        rw [Real.exp_neg, hexp, ← div_eq_mul_inv,
          show ((k + 1 : ℕ) : ℝ)⁻¹ ^ 2 / (Real.exp 1 * P) =
            1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Real.exp 1 * P)) by rw [inv_pow]; field_simp,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hP_le : (P : ℝ) ^ k ≤ (Real.exp 1 * P) ^ k :=
          pow_le_pow_left₀ (by positivity) (by nlinarith [two_le_exp_one]) k
        have heq : (Real.exp 1 * P) ^ (k + 1) = (Real.exp 1 * P) ^ k * (Real.exp 1 * P) := by
          rw [pow_succ]
        rw [heq]
        nlinarith [mul_pos (pow_pos hk1 2) heP]

/-- Probability bound for the regularity event `𝓔_K` (`appR:sec:proof`):
`P(𝓔_Kᶜ) ≤ 8 / (e (p - |S₀|)) + e^{-n/10}`.

Status: proved. -/
theorem regEvent_compl_le (s : Scales) {B CR : ℝ} (hCR : 0 < CR) {n p : ℕ} {θ : Truth n p}
    (hR1 : R1At B CR θ) (hs0 : 1 ≤ θ.supp.card) (hsn : θ.supp.card < n)
    (hP3 : 3 ≤ p - θ.supp.card) (K : ℕ) :
    noiseLaw n p (regEvent s CR θ K)ᶜ ≤
      ENNReal.ofReal (8 / (Real.exp 1 * (p - θ.supp.card : ℕ)) + Real.exp (-(n : ℝ) / 10)) := by
  set P := p - θ.supp.card
  set m := n - θ.supp.card
  have hn : 0 < n := by omega
  have hm : 0 < m := by omega
  have hG0 := R1At_gram_posDef hCR hn hR1
  obtain ⟨U0, U, _, _, _, _, _, _, _, hU0_orth, hU0_proj, hU_orth, hU_proj, _⟩ :=
    exists_orth_bases θ.X0 θ.supp hG0
  have hlogP : 0 < Real.log (Real.exp 1 * P) := log_eP_pos hP3
  have heP : (0 : ℝ) < Real.exp 1 * P := by positivity
  -- Decompose `(regEvent)ᶜ` into the 7 bad sets
  set B1 : Set (Noise n p) := ⋃ k ∈ Finset.Icc 1 K,
    {ω | ∃ A : Finset (Fin p), Disjoint A θ.supp ∧ A.card = k ∧
      deltaK m P k < opNormSym ((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat (regX s θ ω) θ.supp A - 1)}
  set B2 : Set (Noise n p) := ⋃ k ∈ Finset.Icc 1 K,
    {ω | ∃ A : Finset (Fin p), Disjoint A θ.supp ∧ A.card = k ∧
      etaSq s θ.supp.card P k < opNormRect (projMat θ.X0 θ.supp * Xcol (regX s θ ω) A) ^ 2}
  set B3 : Set (Noise n p) := ⋃ k ∈ Finset.Icc 1 K,
    {ω | ∃ A : Finset (Fin p), Disjoint A θ.supp ∧ A.card = k ∧
      0 < (Mmat (regX s θ ω) θ.supp A).det ∧
      let v := (Xcol (regX s θ ω) A)ᵀ *ᵥ ((1 - projMat θ.X0 θ.supp) *ᵥ ω.1)
      2 * k + 3 * tLevel P k < v ⬝ᵥ ((Mmat (regX s θ ω) θ.supp A)⁻¹ *ᵥ v)}
  set B4 : Set (Noise n p) :=
    {ω | epsOne m P < |sqNorm ((1 - projMat θ.X0 θ.supp) *ᵥ ω.1) / m - 1|}
  set B5 : Set (Noise n p) :=
    {ω | 2 * θ.supp.card + 3 * Real.log (Real.exp 1 * P) < sqNorm (projMat θ.X0 θ.supp *ᵥ ω.1)}
  set B6 : Set (Noise n p) := {ω | 2 * (n : ℝ) < sqNorm ω.1}
  set B7 : Set (Noise n p) :=
    {ω | ∃ j : θ.supp,
      Real.sqrt (2 * CR * (Real.log θ.supp.card + Real.log (Real.exp 1 * P)) / n) <
        |xiVec θ ω.1 j|}
  have hcover : (regEvent s CR θ K)ᶜ ⊆ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ B7 := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hnot
    apply hω
    refine ⟨fun A hdisj hk1 hkK ↦ ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · exact not_lt.mp fun hgt ↦
        h1 (Set.mem_iUnion.mpr ⟨A.card, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkK⟩,
          A, hdisj, rfl, hgt⟩⟩)
    · exact not_lt.mp fun hgt ↦
        h2 (Set.mem_iUnion.mpr ⟨A.card, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkK⟩,
          A, hdisj, rfl, hgt⟩⟩)
    · intro hdet
      exact not_lt.mp fun hgt ↦
        h3 (Set.mem_iUnion.mpr ⟨A.card, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkK⟩,
          A, hdisj, rfl, hdet, hgt⟩⟩)
    · exact not_lt.mp h4
    · exact not_lt.mp h5
    · exact not_lt.mp h6
    · intro j; exact not_lt.mp fun hgt ↦ h7 ⟨j, hgt⟩
  -- Bound B1, B2, B3 each by `1 / (e P)`
  have hsum_k : ∑ k ∈ Finset.Icc 1 K,
      ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹ ^ 2 / (Real.exp 1 * P)) ≤
      ENNReal.ofReal (1 / (Real.exp 1 * P)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (sum_inv_succ_sq_le_one K) heP.le
  have hB1 : noiseLaw n p B1 ≤ ENNReal.ofReal (1 / (Real.exp 1 * P)) :=
    (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun k hk ↦
        bad_clause1_k s hCR hR1 hsn hP3 (Finset.mem_Icc.mp hk).1).trans hsum_k)
  have hB2 : noiseLaw n p B2 ≤ ENNReal.ofReal (1 / (Real.exp 1 * P)) :=
    (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun k hk ↦
        bad_clause2_k s hCR hR1 hs0 hsn hP3 (Finset.mem_Icc.mp hk).1).trans hsum_k)
  have hB3 : noiseLaw n p B3 ≤ ENNReal.ofReal (1 / (Real.exp 1 * P)) :=
    (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun k hk ↦
        bad_clause3_k s hCR hR1 hsn hP3 (Finset.mem_Icc.mp hk).1).trans hsum_k)
  -- Bound B4 by `2 / (e P)`
  have hB4 : noiseLaw n p B4 ≤ ENNReal.ofReal (2 / (Real.exp 1 * P)) := by
    have hsq : ∀ ε : Fin n → ℝ,
        sqNorm ((1 - projMat θ.X0 θ.supp) *ᵥ ε) = sqNorm (Uᵀ *ᵥ ε) := fun ε ↦ by
      rw [sqNorm_eq_dot, dotProduct_mulVec, ← mulVec_transpose, compl_projMat_symm θ.X0,
        mulVec_mulVec, compl_projMat_idem θ.X0 hG0, ← hU_proj, ← mulVec_mulVec,
        dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, sqNorm_eq_dot]
    let f : Noise n p → Fin m → ℝ := fun ω ↦ Uᵀ *ᵥ ω.1
    have hfm0 : Measurable fun ε : Fin n → ℝ ↦ Uᵀ *ᵥ ε :=
      measurable_pi_iff.2 fun r ↦ by
        simp only [mulVec, dotProduct]; fun_prop
    have hfm : Measurable f := hfm0.comp measurable_fst
    have hmap : (noiseLaw n p).map f = Measure.pi fun _ : Fin m ↦ gaussianReal 0 1 := by
      have h1 : f = (fun ε ↦ Uᵀ *ᵥ ε) ∘ Prod.fst := rfl
      rw [h1, ← Measure.map_map hfm0 measurable_fst,
        noiseLaw, Measure.map_fst_prod, measure_univ, one_smul]
      exact orth_eps_map Uᵀ (by rw [transpose_transpose]; exact hU_orth)
    set S4 : Set (Fin m → ℝ) := {z | epsOne m P < |sqNorm z / m - 1|}
    have hpre : B4 = f ⁻¹' S4 := by ext ω; simp [B4, S4, f, hsq ω.1]
    calc noiseLaw n p B4
        = noiseLaw n p (f ⁻¹' S4) := by rw [hpre]
      _ ≤ ((noiseLaw n p).map f) S4 := Measure.le_map_apply hfm.aemeasurable S4
      _ = (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) S4 := by rw [hmap]
      _ = ENNReal.ofReal ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) S4).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (2 * Real.exp (-Real.log (Real.exp 1 * P))) :=
          ENNReal.ofReal_le_ofReal (chiSq_two_sided hm hlogP)
      _ = ENNReal.ofReal (2 / (Real.exp 1 * P)) := by
          rw [Real.exp_neg, Real.exp_log heP, div_eq_mul_inv]
  -- Bound B5 by `1 / (e P)`
  have hB5 : noiseLaw n p B5 ≤ ENNReal.ofReal (1 / (Real.exp 1 * P)) := by
    set s0 := θ.supp.card
    let e0 : θ.supp ≃ Fin s0 := θ.supp.equivFin
    let W0 : Matrix (Fin s0) (Fin n) ℝ := fun r i ↦ U0 i (e0.symm r)
    have hW0 : W0 * W0ᵀ = 1 := by
      ext r r'
      have h := congrFun (congrFun hU0_orth (e0.symm r)) (e0.symm r')
      simp only [Matrix.mul_apply, transpose_apply] at h ⊢
      change ∑ i, U0 i (e0.symm r) * U0 i (e0.symm r') = _
      rw [h]
      by_cases hrr : r = r'
      · subst hrr; simp
      · have hne : e0.symm r ≠ e0.symm r' := fun heq ↦ hrr (e0.symm.injective heq)
        simp [hrr, hne]
    have hsq : ∀ ε : Fin n → ℝ, sqNorm (projMat θ.X0 θ.supp *ᵥ ε) = sqNorm (W0 *ᵥ ε) := fun ε ↦ by
      have h1 : sqNorm (projMat θ.X0 θ.supp *ᵥ ε) = sqNorm (U0ᵀ *ᵥ ε) := by
        rw [sqNorm_eq_dot, dotProduct_mulVec, ← mulVec_transpose, projMat_symm θ.X0,
          mulVec_mulVec, projMat_idem θ.X0 hG0, ← hU0_proj, ← mulVec_mulVec,
          dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, sqNorm_eq_dot]
      rw [h1]; unfold sqNorm
      rw [← e0.symm.sum_comp (fun j : θ.supp ↦ ((U0ᵀ *ᵥ ε) j) ^ 2)]
      rfl
    let f : Noise n p → Fin s0 → ℝ := fun ω ↦ W0 *ᵥ ω.1
    have hfm0 : Measurable fun ε : Fin n → ℝ ↦ W0 *ᵥ ε :=
      measurable_pi_iff.2 fun r ↦ by
        simp only [mulVec, dotProduct]; fun_prop
    have hfm : Measurable f := hfm0.comp measurable_fst
    have hmap : (noiseLaw n p).map f = Measure.pi fun _ : Fin s0 ↦ gaussianReal 0 1 := by
      have h1 : f = (fun ε ↦ W0 *ᵥ ε) ∘ Prod.fst := rfl
      rw [h1, ← Measure.map_map hfm0 measurable_fst,
        noiseLaw, Measure.map_fst_prod, measure_univ, one_smul]
      exact orth_eps_map W0 hW0
    set S5 : Set (Fin s0 → ℝ) :=
      {z | 2 * Real.sqrt (s0 * Real.log (Real.exp 1 * P)) + 2 * Real.log (Real.exp 1 * P) <
        sqNorm z - s0}
    have hsub5 : B5 ⊆ f ⁻¹' S5 := by
      intro ω hω
      simp only [B5, mem_ofPred_eq, mem_preimage, S5, f] at hω ⊢
      rw [hsq ω.1] at hω
      have hamgm : 2 * Real.sqrt (s0 * Real.log (Real.exp 1 * P)) ≤
          s0 + Real.log (Real.exp 1 * P) := by
        have h1 : 0 ≤ (Real.sqrt s0 - Real.sqrt (Real.log (Real.exp 1 * P))) ^ 2 := sq_nonneg _
        rw [sub_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hlogP.le, mul_assoc,
          ← Real.sqrt_mul (Nat.cast_nonneg _)] at h1
        linarith
      linarith
    calc noiseLaw n p B5
        ≤ noiseLaw n p (f ⁻¹' S5) := measure_mono hsub5
      _ ≤ ((noiseLaw n p).map f) S5 := Measure.le_map_apply hfm.aemeasurable S5
      _ = (Measure.pi fun _ : Fin s0 ↦ gaussianReal 0 1) S5 := by rw [hmap]
      _ = ENNReal.ofReal ((Measure.pi fun _ : Fin s0 ↦ gaussianReal 0 1) S5).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (Real.exp (-Real.log (Real.exp 1 * P))) :=
          ENNReal.ofReal_le_ofReal (chiSq_upper_tail (by omega) hlogP)
      _ = ENNReal.ofReal (1 / (Real.exp 1 * P)) := by
          rw [Real.exp_neg, Real.exp_log heP, one_div]
  -- Bound B6 by `exp(-n/10)`
  have hB6 : noiseLaw n p B6 ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) / 10)) := by
    have hn10 : (0 : ℝ) < (n : ℝ) / 10 := by positivity
    set S6 : Set (Fin n → ℝ) :=
      {z | 2 * Real.sqrt (n * ((n : ℝ) / 10)) + 2 * ((n : ℝ) / 10) < sqNorm z - n}
    have hsub6 : B6 ⊆ Prod.fst ⁻¹' S6 := by
      intro ω hω
      simp only [B6, mem_ofPred_eq, mem_preimage, S6] at hω ⊢
      have hsq : 2 * Real.sqrt (n * ((n : ℝ) / 10)) ≤ 8 / 10 * n := by
        have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have h1 : (2 * Real.sqrt (n * ((n : ℝ) / 10))) ^ 2 ≤ (8 / 10 * n) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
        exact le_of_sq_le_sq h1 (by positivity)
      linarith
    calc noiseLaw n p B6
        ≤ noiseLaw n p (Prod.fst ⁻¹' S6) := measure_mono hsub6
      _ ≤ ((noiseLaw n p).map Prod.fst) S6 := Measure.le_map_apply measurable_fst.aemeasurable S6
      _ = (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) S6 := by
          rw [noiseLaw, Measure.map_fst_prod, measure_univ, one_smul]
      _ = ENNReal.ofReal ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) S6).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) / 10))) :=
          ENNReal.ofReal_le_ofReal (chiSq_upper_tail hn hn10)
      _ = ENNReal.ofReal (Real.exp (-(n : ℝ) / 10)) := by rw [neg_div]
  -- Bound B7 by `1 / (e P)` (using `leakPi_lin_tail` on each `j ∈ S0`)
  have hB7 : noiseLaw n p B7 ≤ ENNReal.ofReal (1 / (Real.exp 1 * P)) := by
    set t7 := Real.log θ.supp.card + Real.log (Real.exp 1 * P)
    have ht7 : 0 < t7 := by
      have h1 : 0 ≤ Real.log (θ.supp.card : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hs0)
      linarith
    have hsub7 : B7 ⊆ ⋃ j : θ.supp,
        {ω | Real.sqrt (2 * CR * t7 / n) < |xiVec θ ω.1 j|} := by
      rintro ω ⟨j, hj⟩; exact Set.mem_iUnion.mpr ⟨j, hj⟩
    have hj_bound : ∀ j : θ.supp,
        noiseLaw n p {ω | Real.sqrt (2 * CR * t7 / n) < |xiVec θ ω.1 j|} ≤
          ENNReal.ofReal (Real.exp (-t7)) := by
      intro j
      set A0 := ((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp)⁻¹ * (Xcol θ.X0 θ.supp)ᵀ
      let w : Fin n → ℝ := fun i ↦ A0 j i
      have hxi : ∀ ε : Fin n → ℝ, xiVec θ ε j = ∑ i, w i * ε i := fun ε ↦ by
        have h1 : xiVec θ ε = A0 *ᵥ ε := by
          simp only [xiVec, A0, mulVec_mulVec]
        rw [h1]; rfl
      -- Bound `∑ i, w i ^ 2 = ((G0)⁻¹)_{jj} ≤ C_R / n`
      have hw_sq : ∑ i, w i ^ 2 ≤ CR / n := by
        have hAA : A0 * A0ᵀ = ((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp)⁻¹ := by
          have hu := isUnit_det_of_posDef hG0
          have hGT : ((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp)ᵀ =
              (Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp := by simp [transpose_mul]
          have hinvT : (((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp)⁻¹)ᵀ =
              ((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp)⁻¹ := by
            rw [transpose_nonsing_inv, hGT]
          calc A0 * A0ᵀ
              = ((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp)⁻¹ *
                  (((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp) *
                    ((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp)⁻¹) := by
                simp only [A0, transpose_mul, transpose_transpose, hinvT, Matrix.mul_assoc]
            _ = ((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp)⁻¹ := by
                rw [mul_nonsing_inv _ hu, Matrix.mul_one]
        have heq : ∑ i, w i ^ 2 = (Pi.single j 1 : θ.supp → ℝ) ⬝ᵥ
            (((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp)⁻¹ *ᵥ Pi.single j 1) := by
          have h1 := congrFun (congrFun hAA j) j
          simp only [Matrix.mul_apply, transpose_apply] at h1
          have h2 : (Pi.single j 1 : θ.supp → ℝ) ⬝ᵥ
              (((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp)⁻¹ *ᵥ Pi.single j 1) =
              ((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp)⁻¹ j j := by
            simp [dotProduct, mulVec, Pi.single_apply]
          rw [h2, ← h1]; refine Finset.sum_congr rfl fun i _ ↦ by simp [w, sq]
        rw [heq]
        have hq := quad_inv_le (μ := (n : ℝ) * CR⁻¹) (by positivity)
          (fun v ↦ (hR1.1 v).1) (isUnit_det_of_posDef hG0) (Pi.single j 1)
        have hsq1 : sqNorm (Pi.single j 1 : θ.supp → ℝ) = 1 := by simp [sqNorm, Pi.single_apply]
        rw [hsq1] at hq
        refine hq.trans_eq ?_
        have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        field_simp
      set S7 : Set (Fin n → ℝ) := {ε | Real.sqrt (2 * (∑ i, w i ^ 2) * t7) < |∑ i, w i * ε i|}
      have hsub : {ω : Noise n p | Real.sqrt (2 * CR * t7 / n) < |xiVec θ ω.1 j|} ⊆
          Prod.fst ⁻¹' S7 := by
        intro ω hω
        simp only [mem_ofPred_eq, mem_preimage, S7] at hω ⊢
        rw [hxi ω.1] at hω
        have hle : Real.sqrt (2 * (∑ i, w i ^ 2) * t7) ≤ Real.sqrt (2 * CR * t7 / n) := by
          refine Real.sqrt_le_sqrt ?_
          have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw_sq ht7.le)
            (by norm_num : (0 : ℝ) ≤ 2)
          linarith [show 2 * (CR / n * t7) = 2 * CR * t7 / n by ring]
        linarith
      calc noiseLaw n p {ω | Real.sqrt (2 * CR * t7 / n) < |xiVec θ ω.1 j|}
          ≤ noiseLaw n p (Prod.fst ⁻¹' S7) := measure_mono hsub
        _ ≤ ((noiseLaw n p).map Prod.fst) S7 := Measure.le_map_apply measurable_fst.aemeasurable S7
        _ = (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) S7 := by
            rw [noiseLaw, Measure.map_fst_prod, measure_univ, one_smul]
        _ ≤ ENNReal.ofReal (Real.exp (-t7)) := leakPi_lin_tail w ht7
    calc noiseLaw n p B7
        ≤ noiseLaw n p (⋃ j : θ.supp, {ω | Real.sqrt (2 * CR * t7 / n) < |xiVec θ ω.1 j|}) :=
          measure_mono hsub7
      _ ≤ ∑ j : θ.supp, noiseLaw n p {ω | Real.sqrt (2 * CR * t7 / n) < |xiVec θ ω.1 j|} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : θ.supp, ENNReal.ofReal (Real.exp (-t7)) :=
          Finset.sum_le_sum fun j _ ↦ hj_bound j
      _ = ENNReal.ofReal ((θ.supp.card : ℝ) * Real.exp (-t7)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ENNReal.ofReal (1 / (Real.exp 1 * P)) := by
          congr 1
          have hs0' : (0 : ℝ) < θ.supp.card := Nat.cast_pos.mpr (by omega)
          simp only [t7, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hs0', Real.exp_log heP]
          field_simp
  -- Combine all 7 bounds (`1 + 1 + 1 + 2 + 1 + 1 = 7 ≤ 8`)
  have hunion_le : noiseLaw n p (regEvent s CR θ K)ᶜ ≤
      noiseLaw n p B1 + noiseLaw n p B2 + noiseLaw n p B3 + noiseLaw n p B4 +
        noiseLaw n p B5 + noiseLaw n p B6 + noiseLaw n p B7 := by
    calc noiseLaw n p (regEvent s CR θ K)ᶜ
        ≤ noiseLaw n p (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ B7) := measure_mono hcover
      _ ≤ noiseLaw n p (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6) + noiseLaw n p B7 := measure_union_le _ _
      _ ≤ noiseLaw n p (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5) + noiseLaw n p B6 + noiseLaw n p B7 := by
          gcongr; exact measure_union_le _ _
      _ ≤ noiseLaw n p (B1 ∪ B2 ∪ B3 ∪ B4) + noiseLaw n p B5 + noiseLaw n p B6 +
            noiseLaw n p B7 := by
          gcongr; exact measure_union_le _ _
      _ ≤ noiseLaw n p (B1 ∪ B2 ∪ B3) + noiseLaw n p B4 + noiseLaw n p B5 + noiseLaw n p B6 +
            noiseLaw n p B7 := by
          gcongr; exact measure_union_le _ _
      _ ≤ noiseLaw n p (B1 ∪ B2) + noiseLaw n p B3 + noiseLaw n p B4 + noiseLaw n p B5 +
            noiseLaw n p B6 + noiseLaw n p B7 := by
          gcongr; exact measure_union_le _ _
      _ ≤ _ := by gcongr; exact measure_union_le _ _
  refine hunion_le.trans ?_
  calc noiseLaw n p B1 + noiseLaw n p B2 + noiseLaw n p B3 + noiseLaw n p B4 +
          noiseLaw n p B5 + noiseLaw n p B6 + noiseLaw n p B7
      ≤ ENNReal.ofReal (1 / (Real.exp 1 * P)) + ENNReal.ofReal (1 / (Real.exp 1 * P)) +
          ENNReal.ofReal (1 / (Real.exp 1 * P)) + ENNReal.ofReal (2 / (Real.exp 1 * P)) +
          ENNReal.ofReal (1 / (Real.exp 1 * P)) + ENNReal.ofReal (Real.exp (-(n : ℝ) / 10)) +
          ENNReal.ofReal (1 / (Real.exp 1 * P)) := by gcongr
    _ = ENNReal.ofReal (7 / (Real.exp 1 * P) + Real.exp (-(n : ℝ) / 10)) := by
        repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (8 / (Real.exp 1 * P) + Real.exp (-(n : ℝ) / 10)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h78 : 7 / (Real.exp 1 * P) ≤ 8 / (Real.exp 1 * P) :=
          div_le_div_of_nonneg_right (by norm_num) heP.le
        linarith

end RegEvent

end BayesEIVR.Regression
