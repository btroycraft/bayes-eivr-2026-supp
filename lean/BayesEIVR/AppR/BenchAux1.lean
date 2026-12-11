import BayesEIVR.AppA.Posterior
import BayesEIVR.Truth

/-!
# The regression benchmark: posterior, Woodbury identity, and Lemma `appR:lem:odds`(a)

Paper: Appendix R (`app:regression`), Subsection `appR:sec:setting`, display `appR:eq:post`, and
Lemma `appR:lem:odds`(a).

We define the ordinary Bayesian linear regression model with known noise scale `σ`, slab prior
`β_S ∣ S ∼ N_{|S|}(0, σ² τ_β² I_{|S|})` and independent Bernoulli(`π_n`) support prior, without
measurement error. Integrating out `β_S` gives the closed-form marginal likelihood `regMarginal_eq`
and posterior `regPosterior_eq` (`appR:eq:post`). The matrix identities (Woodbury and
Weinstein–Aronszajn) yield the ridge-minimization identity and nested posterior odds of Lemma
`appR:lem:odds`(a).

Departures from the paper:
- The fixed scales are passed through `Scales` from `Model.lean` (so `Scales.Λ` is reused
  directly); its field `τz` is unused in Appendix R.
- The nested odds identity `lemma_odds_a_odds` holds for every finite class `𝒞` containing `S`
  and `T` (including the unrestricted class `Finset.univ` and the capped class `capClass`), and
  also when `T = S` (`A = ∅`).
-/

open MeasureTheory Matrix Real

namespace BayesEIVR.Regression

section Definitions

variable {n p : ℕ}

/-- The column submatrix `X_{·, S} ∈ ℝ^{n × |S|}` of a design matrix `X`. -/
def Xcol (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) : Matrix (Fin n) S ℝ :=
  fun i j ↦ X i j

/-- The ridge precision matrix `Q_S = (I_n + τ_β² X_S X_Sᵀ)⁻¹` (`appR:sec:setting`). -/
noncomputable def Qmat (s : Scales) (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 + s.τβ ^ 2 • (Xcol X S * (Xcol X S)ᵀ))⁻¹

/-- Marginal likelihood `p(Y ∣ S, X)` of the regression model (`appR:sec:setting`), obtained by
integrating `β_S ∼ N(0, σ² τ_β² I)` against `Y ∣ β_S, X ∼ N_n(X_S β_S, σ² I_n)`. -/
noncomputable def regMarginal (s : Scales) (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (S : Finset (Fin p)) : ℝ :=
  ∫ b : S → ℝ, (∏ j, gpdf 0 (s.σ ^ 2 * s.τβ ^ 2) (b j)) *
    (∏ i, gpdf ((Xcol X S *ᵥ b) i) (s.σ ^ 2) (Y i))

/-- Unnormalized closed-form posterior weight of `appR:eq:post`:
`{π_n / (1 - π_n)}^{|S|} det(I + τ_β² X_Sᵀ X_S)^{-1/2} exp(-Yᵀ Q_S Y / (2 σ²))`. -/
noncomputable def regWeight (s : Scales) (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (πn : ℝ) (S : Finset (Fin p)) : ℝ :=
  (πn / (1 - πn)) ^ S.card *
    (Real.sqrt (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)).det)⁻¹ *
    Real.exp (-(Y ⬝ᵥ (Qmat s X S *ᵥ Y)) / (2 * s.σ ^ 2))

/-- Support posterior `Π(S ∣ Y, X, 𝒞)` defined by Bayes' formula from the Bernoulli(`π_n`)
support prior and the regression marginal likelihood (`appR:sec:setting`). For `𝒞 = Finset.univ`
this is the unrestricted posterior `Π(S ∣ Y, X)`. -/
noncomputable def regPosterior (s : Scales) (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (πn : ℝ) (𝒞 : Finset (Finset (Fin p))) (S : Finset (Fin p)) : ℝ :=
  if S ∈ 𝒞 then
    Scales.priorS πn S * regMarginal s Y X S /
      ∑ T ∈ 𝒞, Scales.priorS πn T * regMarginal s Y X T
  else 0

/-- Total per-variable penalty `W = Λ + ½ log n` (`appR:sec:setting`). -/
noncomputable def regW (s : Scales) (n : ℕ) (πn : ℝ) : ℝ :=
  s.Λ πn + Real.log n / 2

/-- The benchmark mean `μ = (8 / τ_x²)^{1/2} (p - |S₀|) {log(p - |S₀|)}^{1/2} e^{-W}`
(`appR:sec:setting`). -/
noncomputable def regMu (s : Scales) (n p s0 : ℕ) (πn : ℝ) : ℝ :=
  Real.sqrt (8 / s.τx ^ 2) * ((p : ℝ) - s0) * Real.sqrt (Real.log ((p : ℝ) - s0)) *
    Real.exp (-(regW s n πn))

/-- The observed design under R1 (`appR:sec:setting`): active columns `j ∈ S₀` are deterministic
`θ.X0 · j`, and inactive columns `j ∉ S₀` are `τ_x σ E_{·, j}` (independent `N_n(0, τ_x² σ² I_n)`
under `noiseLaw n p`, independent of `ε`). -/
noncomputable def regX (s : Scales) (θ : Truth n p) (ω : Noise n p) :
    Matrix (Fin n) (Fin p) ℝ :=
  fun i j ↦ if j ∈ θ.supp then θ.X0 i j else s.τx * s.σ * ω.2 i j

/-- The observed response `Y = X₀ β₀ + σ ε` (`appR:sec:setting`). -/
def regY (s : Scales) (θ : Truth n p) (ω : Noise n p) : Fin n → ℝ :=
  fun i ↦ (θ.X0 *ᵥ θ.β0) i + s.σ * ω.1 i

/-- `regY` equals `regX *ᵥ β₀ + σ • ε`, because `β₀` vanishes off `θ.supp`. -/
lemma regY_eq_mulVec (s : Scales) (θ : Truth n p) (ω : Noise n p) :
    regY s θ ω = regX s θ ω *ᵥ θ.β0 + s.σ • ω.1 := by
  ext i
  simp only [regY, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ θ.supp
  · simp [regX, hj]
  · simp [θ.β0_eq_zero_of_not_mem hj]

/-- Active columns of `regX` equal those of the deterministic matrix `θ.X0`. -/
lemma Xcol_regX_supp (s : Scales) (θ : Truth n p) (ω : Noise n p) :
    Xcol (regX s θ ω) θ.supp = Xcol θ.X0 θ.supp := by
  ext i j; simp [Xcol, regX, j.2]

/-- Inactive columns of `regX` (for `A` disjoint from `θ.supp`) are `τ_x σ` times `ω.2`. -/
lemma Xcol_regX_disjoint (s : Scales) (θ : Truth n p) (ω : Noise n p) {A : Finset (Fin p)}
    (hA : Disjoint A θ.supp) :
    Xcol (regX s θ ω) A = fun i (j : A) ↦ s.τx * s.σ * ω.2 i j := by
  ext i j
  have hj : (j : Fin p) ∉ θ.supp := Finset.disjoint_left.mp hA j.2
  simp [Xcol, regX, hj]

end Definitions

/-! ### Linear algebra: Woodbury identity, determinant identities, and `Q_S` -/

section MatrixIdentities

lemma dot_mulVec_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = sqNorm (A *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, sqNorm_eq_dot]

lemma dot_mulVec_mul_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((A * Aᵀ) *ᵥ x) = sqNorm (Aᵀ *ᵥ x) := by
  simpa [transpose_transpose] using dot_mulVec_transpose Aᵀ x

lemma isUnit_det_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : IsUnit M.det :=
  isUnit_iff_ne_zero.mpr hM.det_pos.ne'

lemma posDef_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : M⁻¹.PosDef := by
  have hMT : Mᵀ = M := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.1
  have hu := isUnit_det_of_posDef hM
  have hinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [transpose_nonsing_inv, hMT]
  refine (posDef_iff_quad hinvT).mpr fun x hx ↦ ?_
  set y := M⁻¹ *ᵥ x
  have hMy : M *ᵥ y = x := by simp [y, mulVec_mulVec, mul_nonsing_inv _ hu]
  have hy0 : y ≠ 0 := by intro h; apply hx; rw [← hMy, h, mulVec_zero]
  have h1 := (posDef_iff_quad hMT).mp hM y hy0
  rwa [hMy, dotProduct_comm] at h1

lemma posDef_add_smul_mul_transpose {ι κ : Type*} [Finite ι] [Fintype κ]
    {R : Matrix ι ι ℝ} (hR : R.PosDef) (U : Matrix ι κ ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (R + c • (U * Uᵀ)).PosDef := by
  have := Fintype.ofFinite ι
  have hRT : Rᵀ = R := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hR.1
  have hsym : (R + c • (U * Uᵀ))ᵀ = R + c • (U * Uᵀ) := by
    simp [transpose_add, transpose_smul, transpose_mul, hRT]
  refine (posDef_iff_quad hsym).mpr fun x hx ↦ ?_
  have h1 := (posDef_iff_quad hRT).mp hR x hx
  have h2 : 0 ≤ c * sqNorm (Uᵀ *ᵥ x) := mul_nonneg hc (sqNorm_nonneg _)
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dot_mulVec_mul_transpose]
  linarith

lemma posDef_smul_one_add_quad {ι κ : Type*} [Fintype ι] [Finite κ]
    [DecidableEq κ] {R : Matrix ι ι ℝ} (hR : R.PosDef) (U : Matrix ι κ ℝ) {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix κ κ ℝ) + Uᵀ * R * U).PosDef := by
  have := Fintype.ofFinite κ
  have hRT : Rᵀ = R := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hR.1
  have hsym : (c • (1 : Matrix κ κ ℝ) + Uᵀ * R * U)ᵀ = c • 1 + Uᵀ * R * U := by
    simp [transpose_add, transpose_smul, transpose_mul, hRT, Matrix.mul_assoc]
  refine (posDef_iff_quad hsym).mpr fun x hx ↦ ?_
  have h1 : 0 < c * sqNorm x := mul_pos hc (sqNorm_pos hx)
  have h2 : 0 ≤ (U *ᵥ x) ⬝ᵥ (R *ᵥ (U *ᵥ x)) := by
    by_cases hUx : U *ᵥ x = 0
    · simp [hUx]
    · exact ((posDef_iff_quad hRT).mp hR (U *ᵥ x) hUx).le
  have hq : x ⬝ᵥ ((Uᵀ * R * U) *ᵥ x) = (U *ᵥ x) ⬝ᵥ (R *ᵥ (U *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, transpose_transpose]
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    ← sqNorm_eq_dot, hq]
  linarith

/-- General Woodbury identity for symmetric positive definite `R`, any `U`, and `c > 0`:
`R⁻¹ - (R + c U Uᵀ)⁻¹ = R⁻¹ U (c⁻¹ I + Uᵀ R⁻¹ U)⁻¹ Uᵀ R⁻¹`. -/
theorem woodbury {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {R : Matrix ι ι ℝ} (hR : R.PosDef) (U : Matrix ι κ ℝ) {c : ℝ} (hc : 0 < c) :
    R⁻¹ - (R + c • (U * Uᵀ))⁻¹ =
      R⁻¹ * U * (c⁻¹ • (1 : Matrix κ κ ℝ) + Uᵀ * R⁻¹ * U)⁻¹ * Uᵀ * R⁻¹ := by
  have huR : IsUnit R.det := isUnit_det_of_posDef hR
  have hR' : (R + c • (U * Uᵀ)).PosDef := posDef_add_smul_mul_transpose hR U hc.le
  have huR' : IsUnit (R + c • (U * Uᵀ)).det := isUnit_det_of_posDef hR'
  have hM : (c⁻¹ • (1 : Matrix κ κ ℝ) + Uᵀ * R⁻¹ * U).PosDef :=
    posDef_smul_one_add_quad (posDef_inv hR) U (inv_pos.mpr hc)
  have huM : IsUnit (c⁻¹ • (1 : Matrix κ κ ℝ) + Uᵀ * R⁻¹ * U).det := isUnit_det_of_posDef hM
  set M := c⁻¹ • (1 : Matrix κ κ ℝ) + Uᵀ * R⁻¹ * U
  -- Show `(R + c U Uᵀ) * (R⁻¹ - R⁻¹ U M⁻¹ Uᵀ R⁻¹) = 1`
  have hprod : (R + c • (U * Uᵀ)) * (R⁻¹ - R⁻¹ * U * M⁻¹ * Uᵀ * R⁻¹) = 1 := by
    have hRR : R * R⁻¹ = 1 := mul_nonsing_inv R huR
    have hMM : M * M⁻¹ = 1 := mul_nonsing_inv M huM
    have h1 : R * (R⁻¹ * U * M⁻¹ * Uᵀ * R⁻¹) = U * M⁻¹ * Uᵀ * R⁻¹ := by
      simp only [← Matrix.mul_assoc, hRR, Matrix.one_mul]
    have h2 : (c • (U * Uᵀ)) * (R⁻¹ * U * M⁻¹ * Uᵀ * R⁻¹) =
        c • (U * (Uᵀ * R⁻¹ * U) * M⁻¹ * Uᵀ * R⁻¹) := by
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    have h3 : c • (U * (c⁻¹ • (1 : Matrix κ κ ℝ)) * M⁻¹ * Uᵀ * R⁻¹) = U * M⁻¹ * Uᵀ * R⁻¹ := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
        Matrix.mul_one]
    have h4 : U * M⁻¹ * Uᵀ * R⁻¹ + c • (U * (Uᵀ * R⁻¹ * U) * M⁻¹ * Uᵀ * R⁻¹) =
        c • (U * Uᵀ * R⁻¹) := by
      calc U * M⁻¹ * Uᵀ * R⁻¹ + c • (U * (Uᵀ * R⁻¹ * U) * M⁻¹ * Uᵀ * R⁻¹)
          = c • (U * (c⁻¹ • (1 : Matrix κ κ ℝ)) * M⁻¹ * Uᵀ * R⁻¹) +
              c • (U * (Uᵀ * R⁻¹ * U) * M⁻¹ * Uᵀ * R⁻¹) := by rw [h3]
        _ = c • (U * (c⁻¹ • (1 : Matrix κ κ ℝ) + Uᵀ * R⁻¹ * U) * M⁻¹ * Uᵀ * R⁻¹) := by
              rw [← smul_add]; congr 1
              simp only [Matrix.mul_add, Matrix.add_mul]
        _ = c • (U * (M * M⁻¹) * Uᵀ * R⁻¹) := by
              simp only [M, Matrix.mul_assoc]
        _ = c • (U * Uᵀ * R⁻¹) := by rw [hMM, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, hRR, h1, h2]
    have h5 : (c • (U * Uᵀ)) * R⁻¹ = c • (U * Uᵀ * R⁻¹) := by
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    rw [h5, ← sub_sub, sub_eq_iff_eq_add]
    calc (1 : Matrix ι ι ℝ) + c • (U * Uᵀ * R⁻¹) - U * M⁻¹ * Uᵀ * R⁻¹
        = 1 + (c • (U * Uᵀ * R⁻¹) - U * M⁻¹ * Uᵀ * R⁻¹) := by abel
      _ = 1 + c • (U * (Uᵀ * R⁻¹ * U) * M⁻¹ * Uᵀ * R⁻¹) := by
            congr 1; rw [sub_eq_iff_eq_add]; rw [add_comm]; exact h4.symm
  have hinv : (R + c • (U * Uᵀ))⁻¹ = R⁻¹ - R⁻¹ * U * M⁻¹ * Uᵀ * R⁻¹ := by
    have := congrArg (fun X ↦ (R + c • (U * Uᵀ))⁻¹ * X) hprod
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ huR', Matrix.one_mul, Matrix.mul_one] at this
    exact this.symm
  rw [hinv]; abel

/-- For disjoint `S` and `A`, `X_{S ∪ A} X_{S ∪ A}ᵀ = X_S X_Sᵀ + X_A X_Aᵀ`. -/
lemma Xcol_union_mul_transpose {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {S A : Finset (Fin p)} (hSA : Disjoint S A) :
    Xcol X (S ∪ A) * (Xcol X (S ∪ A))ᵀ = Xcol X S * (Xcol X S)ᵀ + Xcol X A * (Xcol X A)ᵀ := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.add_apply, transpose_apply, Xcol]
  rw [Finset.sum_coe_sort (S ∪ A) (fun j ↦ X i j * X k j),
    Finset.sum_coe_sort S (fun j ↦ X i j * X k j),
    Finset.sum_coe_sort A (fun j ↦ X i j * X k j)]
  exact Finset.sum_union hSA

lemma Qmat_inv_posDef (s : Scales) {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S : Finset (Fin p)) : (1 + s.τβ ^ 2 • (Xcol X S * (Xcol X S)ᵀ)).PosDef :=
  posDef_add_smul_mul_transpose PosDef.one (Xcol X S) (sq_nonneg s.τβ)

lemma Qmat_inv_isUnit (s : Scales) {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S : Finset (Fin p)) : IsUnit (1 + s.τβ ^ 2 • (Xcol X S * (Xcol X S)ᵀ)).det :=
  isUnit_det_of_posDef (Qmat_inv_posDef s X S)

lemma Qmat_posDef (s : Scales) {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S : Finset (Fin p)) : (Qmat s X S).PosDef :=
  posDef_inv (Qmat_inv_posDef s X S)

lemma Qmat_symm (s : Scales) {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S : Finset (Fin p)) : (Qmat s X S)ᵀ = Qmat s X S := by
  simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using (Qmat_posDef s X S).1

/-- `Q_S ⪯ I_n`, i.e., `vᵀ Q_S v ≤ ‖v‖²`. -/
lemma Qmat_quad_le (s : Scales) {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S : Finset (Fin p)) (v : Fin n → ℝ) : v ⬝ᵥ (Qmat s X S *ᵥ v) ≤ sqNorm v := by
  have h1 : ∀ x : Fin n → ℝ,
      1 * sqNorm x ≤ x ⬝ᵥ ((1 + s.τβ ^ 2 • (Xcol X S * (Xcol X S)ᵀ)) *ᵥ x) := by
    intro x
    simp only [one_mul, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, ← sqNorm_eq_dot, dot_mulVec_mul_transpose]
    have : 0 ≤ s.τβ ^ 2 * sqNorm ((Xcol X S)ᵀ *ᵥ x) :=
      mul_nonneg (sq_nonneg _) (sqNorm_nonneg _)
    linarith
  have h := quad_inv_le one_pos h1 (Qmat_inv_isUnit s X S) v
  simpa [Qmat] using h

/-- `Q_S ⪰ 0`, i.e., `0 ≤ vᵀ Q_S v`. -/
lemma Qmat_quad_nonneg (s : Scales) {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S : Finset (Fin p)) (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ (Qmat s X S *ᵥ v) := by
  by_cases hv : v = 0
  · simp [hv]
  · exact ((posDef_iff_quad (Qmat_symm s X S)).mp (Qmat_posDef s X S) v hv).le

/-- Woodbury identity for `Q_S`: `Q_S = I - X_S (τ_β⁻² I + X_Sᵀ X_S)⁻¹ X_Sᵀ`. -/
lemma Qmat_woodbury_self (s : Scales) {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S : Finset (Fin p)) :
    Qmat s X S = 1 - Xcol X S * ((s.τβ ^ 2)⁻¹ • (1 : Matrix S S ℝ) +
      (Xcol X S)ᵀ * Xcol X S)⁻¹ * (Xcol X S)ᵀ := by
  have h := woodbury (PosDef.one (n := Fin n)) (Xcol X S) (sq_pos_of_pos s.τβ_pos)
  simp only [inv_one, Matrix.one_mul, Matrix.mul_one] at h
  change (1 + s.τβ ^ 2 • (Xcol X S * (Xcol X S)ᵀ))⁻¹ = _
  rw [← h]; abel

/-- Nested Woodbury identity (`appR:lem:odds`(a)): for `S ⊆ T` and `A = T \ S`,
`Q_S - Q_T = Q_S X_A (τ_β⁻² I + X_Aᵀ Q_S X_A)⁻¹ X_Aᵀ Q_S`. -/
lemma Qmat_sub (s : Scales) {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {S T : Finset (Fin p)} (hST : S ⊆ T) :
    let A := T \ S
    Qmat s X S - Qmat s X T =
      Qmat s X S * Xcol X A *
        ((s.τβ ^ 2)⁻¹ • (1 : Matrix A A ℝ) +
          (Xcol X A)ᵀ * Qmat s X S * Xcol X A)⁻¹ *
        (Xcol X A)ᵀ * Qmat s X S := by
  intro A
  have hdisj : Disjoint S A := disjoint_sdiff_self_right
  have hunion : S ∪ A = T := Finset.union_sdiff_of_subset hST
  have hX : Xcol X T * (Xcol X T)ᵀ =
      Xcol X S * (Xcol X S)ᵀ + Xcol X A * (Xcol X A)ᵀ := by
    rw [← hunion, Xcol_union_mul_transpose X hdisj]
  have hR := Qmat_inv_posDef s X S
  have h := woodbury hR (Xcol X A) (sq_pos_of_pos s.τβ_pos)
  have hsum : 1 + s.τβ ^ 2 • (Xcol X T * (Xcol X T)ᵀ) =
      (1 + s.τβ ^ 2 • (Xcol X S * (Xcol X S)ᵀ)) +
        s.τβ ^ 2 • (Xcol X A * (Xcol X A)ᵀ) := by
    rw [hX, smul_add, add_assoc]
  unfold Qmat
  rw [hsum]
  exact h

/-- `det(I_n + τ_β² X_S X_Sᵀ) = det(I_S + τ_β² X_Sᵀ X_S)` (`appR:sec:setting`). -/
lemma det_Qmat_inv_eq (s : Scales) {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S : Finset (Fin p)) :
    (1 + s.τβ ^ 2 • (Xcol X S * (Xcol X S)ᵀ)).det =
      (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)).det := by
  have h1 : s.τβ ^ 2 • (Xcol X S * (Xcol X S)ᵀ) = (s.τβ ^ 2 • Xcol X S) * (Xcol X S)ᵀ := by
    rw [Matrix.smul_mul]
  have h2 : s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S) = (Xcol X S)ᵀ * (s.τβ ^ 2 • Xcol X S) := by
    rw [Matrix.mul_smul]
  rw [h1, h2]
  exact Matrix.det_one_add_mul_comm (s.τβ ^ 2 • Xcol X S) (Xcol X S)ᵀ

lemma det_gram_pos (s : Scales) {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S : Finset (Fin p)) :
    0 < (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)).det := by
  rw [← det_Qmat_inv_eq]
  exact (Qmat_inv_posDef s X S).det_pos

/-- Matrix determinant lemma for nested supports (`appR:lem:odds`(a)): for `S ⊆ T` and `A = T \ S`,
`det(I_T + τ_β² X_Tᵀ X_T) = det(I_S + τ_β² X_Sᵀ X_S) · det(I_A + τ_β² X_Aᵀ Q_S X_A)`. -/
lemma det_nested (s : Scales) {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {S T : Finset (Fin p)} (hST : S ⊆ T) :
    (1 + s.τβ ^ 2 • ((Xcol X T)ᵀ * Xcol X T)).det =
      (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)).det *
        (1 + s.τβ ^ 2 • ((Xcol X (T \ S))ᵀ * Qmat s X S * Xcol X (T \ S))).det := by
  rw [← det_Qmat_inv_eq s X T, ← det_Qmat_inv_eq s X S]
  set R := 1 + s.τβ ^ 2 • (Xcol X S * (Xcol X S)ᵀ)
  set A := T \ S
  have hdisj : Disjoint S A := disjoint_sdiff_self_right
  have hunion : S ∪ A = T := Finset.union_sdiff_of_subset hST
  have hX : Xcol X T * (Xcol X T)ᵀ = Xcol X S * (Xcol X S)ᵀ + Xcol X A * (Xcol X A)ᵀ := by
    rw [← hunion, Xcol_union_mul_transpose X hdisj]
  have hRR : R * R⁻¹ = 1 := mul_nonsing_inv R (Qmat_inv_isUnit s X S)
  have hfac : 1 + s.τβ ^ 2 • (Xcol X T * (Xcol X T)ᵀ) =
      R * (1 + s.τβ ^ 2 • (R⁻¹ * Xcol X A * (Xcol X A)ᵀ)) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hRR, Matrix.one_mul, hX, smul_add, add_assoc]
  rw [hfac, det_mul]
  congr 1
  have h1 : s.τβ ^ 2 • (R⁻¹ * Xcol X A * (Xcol X A)ᵀ) =
      (s.τβ ^ 2 • (R⁻¹ * Xcol X A)) * (Xcol X A)ᵀ := by rw [Matrix.smul_mul]
  have h2 : s.τβ ^ 2 • ((Xcol X A)ᵀ * R⁻¹ * Xcol X A) =
      (Xcol X A)ᵀ * (s.τβ ^ 2 • (R⁻¹ * Xcol X A)) := by
    rw [Matrix.mul_smul, Matrix.mul_assoc]
  change (1 + s.τβ ^ 2 • (R⁻¹ * Xcol X A * (Xcol X A)ᵀ)).det =
    (1 + s.τβ ^ 2 • ((Xcol X A)ᵀ * R⁻¹ * Xcol X A)).det
  rw [h1, h2]
  exact Matrix.det_one_add_mul_comm _ _

lemma det_schur_add_pos (s : Scales) {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S A : Finset (Fin p)) :
    0 < (1 + s.τβ ^ 2 • ((Xcol X A)ᵀ * Qmat s X S * Xcol X A)).det := by
  have h1 : (1 : Matrix A A ℝ) + s.τβ ^ 2 • ((Xcol X A)ᵀ * Qmat s X S * Xcol X A) =
      s.τβ ^ 2 • ((s.τβ ^ 2)⁻¹ • (1 : Matrix A A ℝ) + (Xcol X A)ᵀ * Qmat s X S * Xcol X A) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ (sq_pos_of_pos s.τβ_pos).ne', one_smul]
  rw [h1, det_smul]
  have hpd := posDef_smul_one_add_quad (Qmat_posDef s X S) (Xcol X A)
    (inv_pos.mpr (sq_pos_of_pos s.τβ_pos))
  exact mul_pos (pow_pos (sq_pos_of_pos s.τβ_pos) _) hpd.det_pos

end MatrixIdentities

/-! ### Ridge minimization and exact regression posterior (`appR:eq:post`, `appR:lem:odds`(a)) -/

section PosteriorAndOdds

/-- Completing the square for the ridge objective (`appR:lem:odds`(a)):
`‖Y - X_S b‖² + ‖b‖²/τ_β² = (b - b̂)ᵀ M (b - b̂) + Yᵀ Q_S Y`,
where `M = τ_β⁻² I + X_Sᵀ X_S` and `b̂ = M⁻¹ X_Sᵀ Y`. -/
lemma ridge_complete_square (s : Scales) {n p : ℕ} (Y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) (b : S → ℝ) :
    let M := (s.τβ ^ 2)⁻¹ • (1 : Matrix S S ℝ) + (Xcol X S)ᵀ * Xcol X S
    let bhat := M⁻¹ *ᵥ ((Xcol X S)ᵀ *ᵥ Y)
    sqNorm (Y - Xcol X S *ᵥ b) + sqNorm b / s.τβ ^ 2 =
      (b - bhat) ⬝ᵥ (M *ᵥ (b - bhat)) + Y ⬝ᵥ (Qmat s X S *ᵥ Y) := by
  intro M bhat
  have hM : M.PosDef := by
    have h1 := posDef_smul_one_add_quad (PosDef.one (n := Fin n)) (Xcol X S)
      (inv_pos.mpr (sq_pos_of_pos s.τβ_pos))
    simpa [M] using h1
  have hMT : Mᵀ = M := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.1
  have huM : IsUnit M.det := isUnit_det_of_posDef hM
  have hMbhat : M *ᵥ bhat = (Xcol X S)ᵀ *ᵥ Y := by
    simp [bhat, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ huM]
  have hdot1 : Y ⬝ᵥ (Xcol X S *ᵥ b) = b ⬝ᵥ ((Xcol X S)ᵀ *ᵥ Y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hdot2 : bhat ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ ((Xcol X S)ᵀ *ᵥ Y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hMT, hMbhat, dotProduct_comm]
  have hquad_b : b ⬝ᵥ (M *ᵥ b) = sqNorm (Xcol X S *ᵥ b) + sqNorm b / s.τβ ^ 2 := by
    simp only [M, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, ← sqNorm_eq_dot, dot_mulVec_transpose, div_eq_inv_mul]
    ring
  have hquad_bhat : bhat ⬝ᵥ (M *ᵥ bhat) =
      Y ⬝ᵥ ((Xcol X S * M⁻¹ * (Xcol X S)ᵀ) *ᵥ Y) := by
    rw [hMbhat]
    simp only [bhat, Matrix.mul_assoc, ← mulVec_mulVec]
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  have hQY : Y ⬝ᵥ (Qmat s X S *ᵥ Y) =
      sqNorm Y - Y ⬝ᵥ ((Xcol X S * M⁻¹ * (Xcol X S)ᵀ) *ᵥ Y) := by
    rw [Qmat_woodbury_self]
    simp only [sub_mulVec, one_mulVec, dotProduct_sub, ← sqNorm_eq_dot, M]
  rw [sqNorm_sub, hdot1, hQY]
  have hexp : (b - bhat) ⬝ᵥ (M *ᵥ (b - bhat)) =
      b ⬝ᵥ (M *ᵥ b) - 2 * (b ⬝ᵥ ((Xcol X S)ᵀ *ᵥ Y)) + bhat ⬝ᵥ (M *ᵥ bhat) := by
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hMbhat, hdot2]
    ring
  rw [hexp, hquad_b, hquad_bhat]
  ring

/-- Lemma `appR:lem:odds`(a), first claim: for every support `S`,
`Yᵀ Q_S Y = min_b {‖Y - X_S b‖² + ‖b‖² / τ_β²}`.

Status: proved. -/
theorem ridge_isLeast (s : Scales) {n p : ℕ} (Y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) :
    IsLeast (Set.range fun b : S → ℝ ↦ sqNorm (Y - Xcol X S *ᵥ b) + sqNorm b / s.τβ ^ 2)
      (Y ⬝ᵥ (Qmat s X S *ᵥ Y)) := by
  set M := (s.τβ ^ 2)⁻¹ • (1 : Matrix S S ℝ) + (Xcol X S)ᵀ * Xcol X S
  set bhat := M⁻¹ *ᵥ ((Xcol X S)ᵀ *ᵥ Y)
  have hM : M.PosDef := by
    have h1 := posDef_smul_one_add_quad (PosDef.one (n := Fin n)) (Xcol X S)
      (inv_pos.mpr (sq_pos_of_pos s.τβ_pos))
    simpa [M] using h1
  have hMT : Mᵀ = M := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.1
  refine ⟨⟨bhat, ?_⟩, ?_⟩
  · have h := ridge_complete_square s Y X S bhat
    simpa [M, bhat] using h
  · rintro _ ⟨b, rfl⟩
    dsimp only
    rw [ridge_complete_square s Y X S b]
    have hnn : 0 ≤ (b - bhat) ⬝ᵥ (M *ᵥ (b - bhat)) := by
      by_cases h0 : b - bhat = 0
      · simp [h0]
      · exact ((posDef_iff_quad hMT).mp hM (b - bhat) h0).le
    linarith

/-- Corollary of `ridge_isLeast`: `Yᵀ Q_S Y ≤ ‖Y - X_S b‖² + ‖b‖²/τ_β²` for every `b`. -/
lemma Qmat_quad_le_ridge (s : Scales) {n p : ℕ} (Y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) (b : S → ℝ) :
    Y ⬝ᵥ (Qmat s X S *ᵥ Y) ≤ sqNorm (Y - Xcol X S *ᵥ b) + sqNorm b / s.τβ ^ 2 :=
  (ridge_isLeast s Y X S).2 ⟨b, rfl⟩

/-- Exact marginal likelihood of the regression model (`appR:sec:setting`):
`p(Y ∣ S, X) = (2π σ²)^{-n/2} det(I + τ_β² X_Sᵀ X_S)^{-1/2} exp(-Yᵀ Q_S Y / (2 σ²))`.

Status: proved. -/
theorem regMarginal_eq (s : Scales) {n p : ℕ} (Y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) :
    regMarginal s Y X S =
      (Real.sqrt (2 * π * s.σ ^ 2))⁻¹ ^ n *
        (Real.sqrt (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)).det)⁻¹ *
        Real.exp (-(Y ⬝ᵥ (Qmat s X S *ᵥ Y)) / (2 * s.σ ^ 2)) := by
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  set M := (s.τβ ^ 2)⁻¹ • (1 : Matrix S S ℝ) + (Xcol X S)ᵀ * Xcol X S
  set A := (s.σ ^ 2)⁻¹ • M
  set c := (s.σ ^ 2)⁻¹ • ((Xcol X S)ᵀ *ᵥ Y)
  have hM : M.PosDef := by
    have h1 := posDef_smul_one_add_quad (PosDef.one (n := Fin n)) (Xcol X S)
      (inv_pos.mpr (sq_pos_of_pos hτ))
    simpa [M] using h1
  have hA : A.PosDef := hM.smul (inv_pos.mpr (sq_pos_of_pos hσ))
  have hAinv : A⁻¹ = s.σ ^ 2 • M⁻¹ := by
    have huM : IsUnit M.det := isUnit_det_of_posDef hM
    apply inv_eq_right_inv
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (sq_pos_of_pos hσ).ne', one_smul, mul_nonsing_inv M huM]
  have hdetA : A.det = (s.σ ^ 2 * s.τβ ^ 2)⁻¹ ^ S.card *
      (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)).det := by
    have h1 : A = (s.σ ^ 2 * s.τβ ^ 2)⁻¹ • (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)) := by
      simp only [A, M, smul_add, smul_smul]
      congr 1
      · congr 1; field_simp
      · congr 1; field_simp
    rw [h1, det_smul, Fintype.card_coe]
  -- Rewrite the integrand as a constant times `exp(-bᵀ A b / 2 + cᵀ b)`
  have hint : ∀ b : S → ℝ,
      (∏ j, gpdf 0 (s.σ ^ 2 * s.τβ ^ 2) (b j)) *
        (∏ i, gpdf ((Xcol X S *ᵥ b) i) (s.σ ^ 2) (Y i)) =
      ((Real.sqrt (2 * π * (s.σ ^ 2 * s.τβ ^ 2)))⁻¹ ^ S.card *
        (Real.sqrt (2 * π * s.σ ^ 2))⁻¹ ^ n *
        Real.exp (-sqNorm Y / (2 * s.σ ^ 2))) *
      Real.exp (-(b ⬝ᵥ (A *ᵥ b)) / 2 + c ⬝ᵥ b) := by
    intro b
    simp only [gpdf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, Fintype.card_fin, ← Real.exp_sum, sub_zero]
    have h1 : ∑ j : S, -(b j) ^ 2 / (2 * (s.σ ^ 2 * s.τβ ^ 2)) =
        -sqNorm b / (2 * s.σ ^ 2 * s.τβ ^ 2) := by
      simp only [sqNorm, neg_div, Finset.sum_neg_distrib, Finset.sum_div]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ i : Fin n, -(Y i - (Xcol X S *ᵥ b) i) ^ 2 / (2 * s.σ ^ 2) =
        -sqNorm (Y - Xcol X S *ᵥ b) / (2 * s.σ ^ 2) := by
      simp only [sqNorm, Pi.sub_apply, neg_div, Finset.sum_neg_distrib, Finset.sum_div]
    have h3 : b ⬝ᵥ (A *ᵥ b) =
        (sqNorm b / s.τβ ^ 2 + sqNorm (Xcol X S *ᵥ b)) / s.σ ^ 2 := by
      simp only [A, M, smul_mulVec, add_mulVec, one_mulVec, dotProduct_smul, dotProduct_add,
        smul_eq_mul, ← sqNorm_eq_dot, dot_mulVec_transpose]
      field_simp
    have h4 : c ⬝ᵥ b = (Y ⬝ᵥ (Xcol X S *ᵥ b)) / s.σ ^ 2 := by
      simp only [c, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
        dotProduct_comm]
      ring
    rw [h1, h2]
    refine exp_regroup _ _ _ _ _ _ ?_
    rw [sqNorm_sub, h3, h4]
    field_simp; ring
  unfold regMarginal
  rw [integral_congr_ae (ae_of_all _ hint), integral_const_mul,
    integral_exp_quad_add_linear A hA c, Fintype.card_coe, hdetA, hAinv]
  -- Simplify exponent
  have hexp : -sqNorm Y / (2 * s.σ ^ 2) +
      c ⬝ᵥ ((s.σ ^ 2 • M⁻¹) *ᵥ c) / 2 =
      -(Y ⬝ᵥ (Qmat s X S *ᵥ Y)) / (2 * s.σ ^ 2) := by
    have hcMc : c ⬝ᵥ ((s.σ ^ 2 • M⁻¹) *ᵥ c) =
        (Y ⬝ᵥ ((Xcol X S * M⁻¹ * (Xcol X S)ᵀ) *ᵥ Y)) / s.σ ^ 2 := by
      simp only [c, smul_mulVec, dotProduct_smul, smul_eq_mul, mulVec_smul, smul_dotProduct]
      have hdot : ((Xcol X S)ᵀ *ᵥ Y) ⬝ᵥ (M⁻¹ *ᵥ ((Xcol X S)ᵀ *ᵥ Y)) =
          Y ⬝ᵥ ((Xcol X S * M⁻¹ * (Xcol X S)ᵀ) *ᵥ Y) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
          dotProduct_comm, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      rw [hdot]; field_simp
    have hQY : Y ⬝ᵥ (Qmat s X S *ᵥ Y) =
        sqNorm Y - Y ⬝ᵥ ((Xcol X S * M⁻¹ * (Xcol X S)ᵀ) *ᵥ Y) := by
      rw [Qmat_woodbury_self]
      simp only [sub_mulVec, one_mulVec, dotProduct_sub, ← sqNorm_eq_dot, M]
    rw [hcMc, hQY]; field_simp; ring
  -- Simplify prefactor
  have hdet0 : 0 < (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)).det := det_gram_pos s X S
  have hpre : (Real.sqrt (2 * π * (s.σ ^ 2 * s.τβ ^ 2)))⁻¹ ^ S.card *
      (Real.sqrt (2 * π * s.σ ^ 2))⁻¹ ^ n *
      (Real.sqrt (2 * π) ^ S.card /
        Real.sqrt ((s.σ ^ 2 * s.τβ ^ 2)⁻¹ ^ S.card *
          (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)).det)) =
      (Real.sqrt (2 * π * s.σ ^ 2))⁻¹ ^ n *
        (Real.sqrt (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)).det)⁻¹ := by
    set t := Real.sqrt (s.σ ^ 2 * s.τβ ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have h2π : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
    have hsd : 0 < Real.sqrt (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)).det :=
      Real.sqrt_pos.mpr hdet0
    have e1 : Real.sqrt (2 * π * (s.σ ^ 2 * s.τβ ^ 2)) = Real.sqrt (2 * π) * t :=
      Real.sqrt_mul (by positivity) _
    have e2 : Real.sqrt ((s.σ ^ 2 * s.τβ ^ 2)⁻¹ ^ S.card *
        (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)).det) =
        t⁻¹ ^ S.card * Real.sqrt (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)).det := by
      rw [Real.sqrt_mul (pow_nonneg (by positivity) _), sqrt_pow_eq (by positivity), Real.sqrt_inv]
    rw [e1, e2, mul_inv, mul_pow]
    have h1 : (Real.sqrt (2 * π))⁻¹ ^ S.card * Real.sqrt (2 * π) ^ S.card = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ h2π.ne', one_pow]
    have h2 : t⁻¹ ^ S.card ≠ 0 := pow_ne_zero _ (inv_ne_zero ht.ne')
    calc (Real.sqrt (2 * π))⁻¹ ^ S.card * t⁻¹ ^ S.card *
          (Real.sqrt (2 * π * s.σ ^ 2))⁻¹ ^ n *
          (Real.sqrt (2 * π) ^ S.card /
            (t⁻¹ ^ S.card * Real.sqrt (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)).det))
        = ((Real.sqrt (2 * π))⁻¹ ^ S.card * Real.sqrt (2 * π) ^ S.card) *
          (t⁻¹ ^ S.card / t⁻¹ ^ S.card) *
          ((Real.sqrt (2 * π * s.σ ^ 2))⁻¹ ^ n *
            (Real.sqrt (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)).det)⁻¹) := by ring
      _ = _ := by rw [h1, div_self h2, one_mul, one_mul]
  calc _ = ((Real.sqrt (2 * π * (s.σ ^ 2 * s.τβ ^ 2)))⁻¹ ^ S.card *
        (Real.sqrt (2 * π * s.σ ^ 2))⁻¹ ^ n *
        (Real.sqrt (2 * π) ^ S.card /
          Real.sqrt ((s.σ ^ 2 * s.τβ ^ 2)⁻¹ ^ S.card *
            (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)).det))) *
        (Real.exp (-sqNorm Y / (2 * s.σ ^ 2)) *
          Real.exp (c ⬝ᵥ ((s.σ ^ 2 • M⁻¹) *ᵥ c) / 2)) := by ring
    _ = _ := by rw [hpre, ← Real.exp_add, hexp]

lemma regWeight_pos (s : Scales) {n p : ℕ} (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {πn : ℝ} (hπ0 : 0 < πn) (hπ1 : πn < 1) (S : Finset (Fin p)) :
    0 < regWeight s Y X πn S := by
  have h1 : 0 < 1 - πn := by linarith
  have hdet := det_gram_pos s X S
  unfold regWeight
  positivity

/-- Display `appR:eq:post`: for `0 < π_n < 1`, the regression posterior over any finite class `𝒞`
is proportional to `regWeight`:
`Π(S ∣ Y, X, 𝒞) ∝ {π_n/(1-π_n)}^{|S|} det(I + τ_β² X_Sᵀ X_S)^{-1/2} exp(-Yᵀ Q_S Y / (2σ²))`.

Status: proved. -/
theorem regPosterior_eq (s : Scales) {n p : ℕ} (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {πn : ℝ} (hπ0 : 0 < πn) (hπ1 : πn < 1) (𝒞 : Finset (Finset (Fin p))) (S : Finset (Fin p)) :
    regPosterior s Y X πn 𝒞 S =
      if S ∈ 𝒞 then regWeight s Y X πn S / ∑ T ∈ 𝒞, regWeight s Y X πn T else 0 := by
  have hσ := s.σ_pos
  have h1π : 0 < 1 - πn := by linarith
  set K := (1 - πn) ^ p * (Real.sqrt (2 * π * s.σ ^ 2))⁻¹ ^ n
  have hK : 0 < K := by positivity
  have hkey : ∀ T : Finset (Fin p),
      Scales.priorS πn T * regMarginal s Y X T = K * regWeight s Y X πn T :=
    fun T ↦ by
      have hcard : T.card ≤ p := by simpa using Finset.card_le_univ T
      rw [Scales.priorS, regMarginal_eq, regWeight]
      have e1 : (1 - πn) ^ (p - T.card) = (1 - πn) ^ p / (1 - πn) ^ T.card := by
        rw [eq_div_iff (pow_ne_zero _ h1π.ne'), ← pow_add, Nat.sub_add_cancel hcard]
      rw [e1, div_pow]
      simp only [K]
      field_simp
  unfold regPosterior
  split_ifs with hS
  · simp_rw [hkey]
    rw [← Finset.mul_sum, mul_div_mul_left _ _ hK.ne']
  · rfl

lemma regPosterior_nonneg (s : Scales) {n p : ℕ} (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {πn : ℝ} (hπ0 : 0 < πn) (hπ1 : πn < 1) (𝒞 : Finset (Finset (Fin p))) (S : Finset (Fin p)) :
    0 ≤ regPosterior s Y X πn 𝒞 S := by
  rw [regPosterior_eq s Y X hπ0 hπ1]
  split_ifs
  · exact div_nonneg (regWeight_pos s Y X hπ0 hπ1 S).le
      (Finset.sum_nonneg fun T _ ↦ (regWeight_pos s Y X hπ0 hπ1 T).le)
  · exact le_rfl

lemma regPosterior_pos (s : Scales) {n p : ℕ} (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {πn : ℝ} (hπ0 : 0 < πn) (hπ1 : πn < 1) {𝒞 : Finset (Finset (Fin p))} {S : Finset (Fin p)}
    (hS : S ∈ 𝒞) : 0 < regPosterior s Y X πn 𝒞 S := by
  rw [regPosterior_eq s Y X hπ0 hπ1]
  simp only [hS, ite_true]
  exact div_pos (regWeight_pos s Y X hπ0 hπ1 S)
    (Finset.sum_pos (fun T _ ↦ regWeight_pos s Y X hπ0 hπ1 T) ⟨S, hS⟩)

/-- Ratio of posterior probabilities equals ratio of weights for any class `𝒞` containing both. -/
lemma regPosterior_div (s : Scales) {n p : ℕ} (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {πn : ℝ} (hπ0 : 0 < πn) (hπ1 : πn < 1) {𝒞 : Finset (Finset (Fin p))}
    {S T : Finset (Fin p)} (hS : S ∈ 𝒞) (hT : T ∈ 𝒞) :
    regPosterior s Y X πn 𝒞 T / regPosterior s Y X πn 𝒞 S =
      regWeight s Y X πn T / regWeight s Y X πn S := by
  rw [regPosterior_eq s Y X hπ0 hπ1, regPosterior_eq s Y X hπ0 hπ1]
  simp only [hT, hS, ite_true]
  have hsum : 0 < ∑ U ∈ 𝒞, regWeight s Y X πn U :=
    Finset.sum_pos (fun U _ ↦ regWeight_pos s Y X hπ0 hπ1 U) ⟨S, hS⟩
  exact div_div_div_cancel_right₀ hsum.ne' _ _

/-- Lemma `appR:lem:odds`(a), exponent identity: for `S ⊆ T` and `A = T \ S`,
`Yᵀ Q_S X_A (τ_β⁻² I + X_Aᵀ Q_S X_A)⁻¹ X_Aᵀ Q_S Y / (2σ²) = (Yᵀ Q_S Y - Yᵀ Q_T Y) / (2σ²)`.

Status: proved. -/
theorem lemma_odds_a_exponent (s : Scales) {n p : ℕ} (Y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {S T : Finset (Fin p)} (hST : S ⊆ T) :
    let A := T \ S
    Y ⬝ᵥ ((Qmat s X S * Xcol X A *
        ((s.τβ ^ 2)⁻¹ • (1 : Matrix A A ℝ) + (Xcol X A)ᵀ * Qmat s X S * Xcol X A)⁻¹ *
        (Xcol X A)ᵀ * Qmat s X S) *ᵥ Y) / (2 * s.σ ^ 2) =
      (Y ⬝ᵥ (Qmat s X S *ᵥ Y) - Y ⬝ᵥ (Qmat s X T *ᵥ Y)) / (2 * s.σ ^ 2) := by
  intro A
  have hQ := Qmat_sub s X hST
  dsimp only at hQ
  rw [← hQ, sub_mulVec, dotProduct_sub]

/-- Lemma `appR:lem:odds`(a), nested odds identity: for `0 < π_n < 1`, `S ⊆ T` in `𝒞`, and
`A = T \ S`,
`Π(T ∣ Y, X) / Π(S ∣ Y, X) = {π_n/(1-π_n)}^{|A|} det(I + τ_β² X_Aᵀ Q_S X_A)^{-1/2}`
`· exp(Yᵀ Q_S X_A (τ_β⁻² I + X_Aᵀ Q_S X_A)⁻¹ X_Aᵀ Q_S Y / (2σ²))`.

Status: proved. -/
theorem lemma_odds_a_odds (s : Scales) {n p : ℕ} (Y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {πn : ℝ} (hπ0 : 0 < πn) (hπ1 : πn < 1)
    {𝒞 : Finset (Finset (Fin p))} {S T : Finset (Fin p)} (hS : S ∈ 𝒞) (hT : T ∈ 𝒞)
    (hST : S ⊆ T) :
    let A := T \ S
    regPosterior s Y X πn 𝒞 T / regPosterior s Y X πn 𝒞 S =
      (πn / (1 - πn)) ^ A.card *
        (Real.sqrt (1 + s.τβ ^ 2 • ((Xcol X A)ᵀ * Qmat s X S * Xcol X A)).det)⁻¹ *
        Real.exp (Y ⬝ᵥ ((Qmat s X S * Xcol X A *
          ((s.τβ ^ 2)⁻¹ • (1 : Matrix A A ℝ) + (Xcol X A)ᵀ * Qmat s X S * Xcol X A)⁻¹ *
          (Xcol X A)ᵀ * Qmat s X S) *ᵥ Y) / (2 * s.σ ^ 2)) := by
  intro A
  have h1π : 0 < 1 - πn := by linarith
  have hπr : 0 < πn / (1 - πn) := div_pos hπ0 h1π
  have hexp_eq := lemma_odds_a_exponent s Y X hST
  dsimp only at hexp_eq
  rw [regPosterior_div s Y X hπ0 hπ1 hS hT, regWeight, regWeight, hexp_eq]
  have hcard : T.card = S.card + A.card := by
    have hdisj : Disjoint S A := disjoint_sdiff_self_right
    have hu : S ∪ A = T := Finset.union_sdiff_of_subset hST
    rw [← hu, Finset.card_union_of_disjoint hdisj]
  have hdetS : 0 < (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)).det := det_gram_pos s X S
  have hdetT : Real.sqrt (1 + s.τβ ^ 2 • ((Xcol X T)ᵀ * Xcol X T)).det =
      Real.sqrt (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)).det *
        Real.sqrt (1 + s.τβ ^ 2 • ((Xcol X A)ᵀ * Qmat s X S * Xcol X A)).det := by
    rw [det_nested s X hST, Real.sqrt_mul hdetS.le]
  rw [hcard, pow_add, hdetT, mul_inv]
  set pS := (πn / (1 - πn)) ^ S.card
  set pA := (πn / (1 - πn)) ^ A.card
  set dS := (Real.sqrt (1 + s.τβ ^ 2 • ((Xcol X S)ᵀ * Xcol X S)).det)⁻¹
  set dA := (Real.sqrt (1 + s.τβ ^ 2 • ((Xcol X A)ᵀ * Qmat s X S * Xcol X A)).det)⁻¹
  set eS := Real.exp (-(Y ⬝ᵥ (Qmat s X S *ᵥ Y)) / (2 * s.σ ^ 2))
  set eT := Real.exp (-(Y ⬝ᵥ (Qmat s X T *ᵥ Y)) / (2 * s.σ ^ 2))
  have hexp : eT / eS =
      Real.exp ((Y ⬝ᵥ (Qmat s X S *ᵥ Y) - Y ⬝ᵥ (Qmat s X T *ᵥ Y)) / (2 * s.σ ^ 2)) := by
    simp only [eT, eS, ← Real.exp_sub]; congr 1; ring
  have hne1 : pS ≠ 0 := pow_ne_zero _ hπr.ne'
  have hne2 : dS ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hdetS).ne'
  calc pS * pA * (dS * dA) * eT / (pS * dS * eS)
      = (pS / pS) * (dS / dS) * (pA * dA * (eT / eS)) := by ring
    _ = pA * dA * Real.exp ((Y ⬝ᵥ (Qmat s X S *ᵥ Y) - Y ⬝ᵥ (Qmat s X T *ᵥ Y)) / (2 * s.σ ^ 2)) := by
        rw [div_self hne1, div_self hne2, one_mul, one_mul, hexp]

/-- Helpful form of the exponent for `S ⊆ T`:
`(X_Aᵀ Q_S Y)ᵀ (τ_β⁻² I + X_Aᵀ Q_S X_A)⁻¹ (X_Aᵀ Q_S Y)`. -/
lemma quad_score_eq (s : Scales) {n p : ℕ} (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (S A : Finset (Fin p)) :
    Y ⬝ᵥ ((Qmat s X S * Xcol X A *
        ((s.τβ ^ 2)⁻¹ • (1 : Matrix A A ℝ) + (Xcol X A)ᵀ * Qmat s X S * Xcol X A)⁻¹ *
        (Xcol X A)ᵀ * Qmat s X S) *ᵥ Y) =
      ((Xcol X A)ᵀ *ᵥ (Qmat s X S *ᵥ Y)) ⬝ᵥ
        (((s.τβ ^ 2)⁻¹ • (1 : Matrix A A ℝ) + (Xcol X A)ᵀ * Qmat s X S * Xcol X A)⁻¹ *ᵥ
          ((Xcol X A)ᵀ *ᵥ (Qmat s X S *ᵥ Y))) := by
  set B := ((s.τβ ^ 2)⁻¹ • (1 : Matrix A A ℝ) + (Xcol X A)ᵀ * Qmat s X S * Xcol X A)⁻¹
  set v := (Xcol X A)ᵀ *ᵥ (Qmat s X S *ᵥ Y)
  have h1 : (Qmat s X S * Xcol X A * B * (Xcol X A)ᵀ * Qmat s X S) *ᵥ Y =
      Qmat s X S *ᵥ (Xcol X A *ᵥ (B *ᵥ v)) := by
    simp only [v, Matrix.mul_assoc, ← mulVec_mulVec]
  rw [h1, dotProduct_mulVec, ← mulVec_transpose, Qmat_symm, dotProduct_mulVec,
    ← mulVec_transpose]

end PosteriorAndOdds

end BayesEIVR.Regression
