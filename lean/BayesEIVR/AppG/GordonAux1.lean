import BayesEIVR.AppA.Stats
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Stein's lemma and Gaussian interpolation

Reference: Vershynin (2012), *Introduction to the non-asymptotic analysis of random matrices*,
Section 5.3.2; Vershynin (2018), *High-Dimensional Probability*, Section 7.2 (Gaussian
integration by parts and interpolation).

We work with linear images `A *ᵥ ξ` of standard Gaussian vectors `ξ ~ N(0, I_κ)` (`stdGauss κ`,
the product of `gaussianReal 0 1` over a finite index type `κ`), which handles arbitrary
(possibly singular) covariance matrices `Σ = A * Aᵀ` without requiring a Lebesgue density on the
target space.

Main results proved here:
- `stein_oneDim`: one-dimensional Gaussian integration by parts `E[X g(X)] = E[g'(X)]`.
- `stein_stdGauss`, `stein_linear`: multivariate Stein's lemma `E[X_i h(X)] = ∑_j Σ_ij E[∂_j h(X)]`
  for `X = A *ᵥ ξ` with `Σ = A * Aᵀ`.
- `gaussian_interp_continuousOn`, `gaussian_interp_hasDerivAt`: continuity on `[0, 1]` and the
  derivative formula `d/dt E F(√t X + √(1 - t) Y) = (1/2) ∑_{i,j} (Σ^X_ij - Σ^Y_ij) E[∂_ij F]`
  on `(0, 1)`.
- `gaussian_interp_le_of_hess_row_sum_zero`: comparison `E F(Y) ≤ E F(X)` via increment
  differences `sqNorm (A i - A j) - sqNorm (B i - B j)` when the Hessian of `F` has zero row sums.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped Topology

namespace BayesEIVR.Gordon

/-! ### Standard Gaussian product law and basic moments -/

/-- The standard Gaussian product law `N(0, I_ι)` on `ι → ℝ`. -/
noncomputable def stdGauss (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ gaussianReal 0 1

instance stdGauss_isProbabilityMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

section Moments

variable {ι : Type*} [Fintype ι]

lemma memLp_coord_stdGauss (i : ι) : MemLp (fun x : ι → ℝ ↦ x i) 2 (stdGauss ι) := by
  have hg : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
  exact hg.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i)

lemma integrable_coord_stdGauss (i : ι) : Integrable (fun x : ι → ℝ ↦ x i) (stdGauss ι) :=
  (memLp_coord_stdGauss i).integrable (by norm_num)

lemma integrable_abs_coord_stdGauss (i : ι) : Integrable (fun x : ι → ℝ ↦ |x i|) (stdGauss ι) :=
  (integrable_coord_stdGauss i).abs

lemma integrable_sq_coord_stdGauss (i : ι) :
    Integrable (fun x : ι → ℝ ↦ x i ^ 2) (stdGauss ι) := by
  have h := (memLp_coord_stdGauss i).integrable_mul (memLp_coord_stdGauss i)
  exact h.congr (ae_of_all _ fun x ↦ by simp [sq])

lemma integrable_sqNorm_stdGauss : Integrable (sqNorm : (ι → ℝ) → ℝ) (stdGauss ι) :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_sq_coord_stdGauss i

lemma sqrt_sqNorm_le_sum_abs (x : ι → ℝ) : √(sqNorm x) ≤ ∑ i, |x i| := by
  have hnonneg : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  rw [Real.sqrt_le_left hnonneg]
  rw [sqNorm, sq, Finset.sum_mul_sum]
  have hdiag : ∑ i, x i ^ 2 = ∑ i, |x i| * |x i| :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← sq, sq_abs]
  rw [hdiag]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Finset.single_le_sum (f := fun j ↦ |x i| * |x j|)
    (fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)

lemma integrable_sqrt_sqNorm_stdGauss :
    Integrable (fun x : ι → ℝ ↦ √(sqNorm x)) (stdGauss ι) := by
  have hdom : Integrable (fun x : ι → ℝ ↦ ∑ i, |x i|) (stdGauss ι) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_abs_coord_stdGauss i
  refine Integrable.mono' hdom (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact sqrt_sqNorm_le_sum_abs x

lemma integral_coord_mul_stdGauss [DecidableEq ι] (i j : ι) :
    ∫ x, x i * x j ∂stdGauss ι = if i = j then 1 else 0 := by
  unfold stdGauss
  set F : ι → ℝ → ℝ := fun k y ↦ (if k = i then y else 1) * (if k = j then y else 1)
  have key : ∀ x : ι → ℝ, x i * x j = ∏ k, F k (x k) := by
    intro x
    simp only [F, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [key]
  rw [integral_fintype_prod_eq_prod]
  have h1 : ∫ y, y ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have h2 : ∫ y, y * y ∂gaussianReal 0 1 = 1 := by
    have := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at this
    simpa [integral_id_gaussianReal, sq] using this
  split_ifs with hij
  · subst hij
    rw [Finset.prod_eq_single i]
    · simpa [F] using h2
    · intro k _ hk; simp [F, hk]
    · simp
  · rw [Finset.prod_eq_mul i j hij]
    · simp [F, hij, Ne.symm hij, h1]
    · intro k _ hk; simp [F, hk.1, hk.2]
    · simp
    · simp

lemma integral_sqNorm_stdGauss : ∫ x, sqNorm x ∂stdGauss ι = Fintype.card ι := by
  classical
  unfold sqNorm
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_sq_coord_stdGauss i]
  have h : ∀ i : ι, ∫ x, x i ^ 2 ∂stdGauss ι = 1 := fun i ↦ by
    simpa [sq] using integral_coord_mul_stdGauss i i
  simp [h]

lemma integral_lin_sq_stdGauss (w : ι → ℝ) :
    ∫ x, (w ⬝ᵥ x) ^ 2 ∂stdGauss ι = sqNorm w := by
  classical
  have hpt : ∀ x : ι → ℝ, (w ⬝ᵥ x) ^ 2 = ∑ i, ∑ j, (w i * w j) * (x i * x j) := by
    intro x
    simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ i j : ι, Integrable (fun x : ι → ℝ ↦ (w i * w j) * (x i * x j)) (stdGauss ι) :=
    fun i j ↦ (((memLp_coord_stdGauss i).integrable_mul (memLp_coord_stdGauss j)).congr
      (ae_of_all _ fun x ↦ rfl)).const_mul _
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint _ j, integral_const_mul,
    integral_coord_mul_stdGauss]
  simp [sqNorm, sq]

lemma integral_sub_mulVec_sq_stdGauss {α : Type*} (A : Matrix α ι ℝ) (i j : α) :
    ∫ x, ((A *ᵥ x) i - (A *ᵥ x) j) ^ 2 ∂stdGauss ι = sqNorm (A i - A j) := by
  have hpt : ∀ x : ι → ℝ, (A *ᵥ x) i - (A *ᵥ x) j = (A i - A j) ⬝ᵥ x := by
    intro x; simp [mulVec, sub_dotProduct]
  simp_rw [hpt]
  exact integral_lin_sq_stdGauss (A i - A j)

lemma integrable_abs_mulVec_stdGauss {α : Type*} (A : Matrix α ι ℝ) (i : α) :
    Integrable (fun x : ι → ℝ ↦ |(A *ᵥ x) i|) (stdGauss ι) := by
  have hlin : Integrable (fun x : ι → ℝ ↦ (A *ᵥ x) i) (stdGauss ι) := by
    simp only [mulVec, dotProduct]
    exact integrable_finsetSum Finset.univ fun k _ ↦ (integrable_coord_stdGauss k).const_mul _
  exact hlin.abs

end Moments

/-! ### Measure-preserving equivalences for `stdGauss` -/

/-- Currying equivalence `(α × β → ℝ) ≃ᵐ (α → β → ℝ)`. -/
def curryMeasurableEquiv (α β : Type*) : (α × β → ℝ) ≃ᵐ (α → β → ℝ) where
  toEquiv := Equiv.curry α β ℝ
  measurable_toFun :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ measurable_pi_apply (i, j)
  measurable_invFun :=
    measurable_pi_iff.2 fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

lemma measurePreserving_curry_stdGauss (α β : Type*) [Fintype α] [Fintype β] :
    MeasurePreserving (curryMeasurableEquiv α β) (stdGauss (α × β))
      (Measure.pi fun _ : α ↦ stdGauss β) := by
  set e := curryMeasurableEquiv α β
  refine MeasurePreserving.symm e.symm ?_
  refine ⟨e.symm.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  have hpre : e.symm ⁻¹' (univ.pi s) = univ.pi fun i ↦ univ.pi fun j ↦ s (i, j) := by
    ext M
    simp [e, curryMeasurableEquiv, Set.mem_pi, Prod.forall]
  rw [e.symm.map_apply, hpre, Measure.pi_pi]
  simp_rw [stdGauss, Measure.pi_pi]
  exact (Fintype.prod_prod_type fun p : α × β ↦ gaussianReal 0 1 (s p)).symm

lemma measurePreserving_sum_stdGauss (α β : Type*) [Fintype α] [Fintype β] :
    MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β ↦ ℝ))
      (stdGauss (α ⊕ β)) ((stdGauss α).prod (stdGauss β)) :=
  measurePreserving_sumPiEquivProdPi (fun _ : α ⊕ β ↦ gaussianReal 0 1)

/-- Splitting a single coordinate `k` out of `κ → ℝ`. -/
def splitAtMeasurableEquiv {κ : Type*} [DecidableEq κ] (k : κ) :
    (κ → ℝ) ≃ᵐ ℝ × ({j : κ // j ≠ k} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ ↦ ℝ) (fun j ↦ j = k)).trans
    ((MeasurableEquiv.funUnique {j : κ // j = k} ℝ).prodCongr (MeasurableEquiv.refl _))

lemma splitAtMeasurableEquiv_apply {κ : Type*} [DecidableEq κ] (k : κ) (x : κ → ℝ) :
    splitAtMeasurableEquiv k x = (x k, fun j : {j : κ // j ≠ k} ↦ x j.1) := rfl

lemma splitAtMeasurableEquiv_symm_apply {κ : Type*} [DecidableEq κ] (k : κ)
    (p : ℝ × ({j : κ // j ≠ k} → ℝ)) (j : κ) :
    (splitAtMeasurableEquiv k).symm p j = if h : j = k then p.1 else p.2 ⟨j, h⟩ := by
  change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ ↦ ℝ) (fun j ↦ j = k)).symm
    ((fun _ : {j : κ // j = k} ↦ p.1), p.2) j = _
  rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]

lemma splitAtMeasurableEquiv_symm_update {κ : Type*} [DecidableEq κ] (k : κ) (t s : ℝ)
    (y : {j : κ // j ≠ k} → ℝ) :
    Function.update ((splitAtMeasurableEquiv k).symm (t, y)) k s =
      (splitAtMeasurableEquiv k).symm (s, y) := by
  ext j
  by_cases h : j = k
  · subst h; simp [splitAtMeasurableEquiv_symm_apply]
  · simp [splitAtMeasurableEquiv_symm_apply, h]

lemma measurePreserving_splitAt_stdGauss {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) :
    MeasurePreserving (splitAtMeasurableEquiv k) (stdGauss κ)
      ((gaussianReal 0 1).prod (stdGauss {j : κ // j ≠ k})) := by
  set e := splitAtMeasurableEquiv k
  refine MeasurePreserving.symm e.symm ?_
  refine ⟨e.symm.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  have hpre : e.symm ⁻¹' (univ.pi s) =
      s k ×ˢ univ.pi (fun j : {j : κ // j ≠ k} ↦ s j.1) := by
    ext ⟨t, y⟩
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod,
      e, splitAtMeasurableEquiv_symm_apply]
    constructor
    · intro h
      refine ⟨by simpa using h k, fun j ↦ by simpa [j.2] using h j.1⟩
    · rintro ⟨hk, hy⟩ j
      split_ifs with hjk
      · subst hjk; exact hk
      · exact hy ⟨j, hjk⟩
  rw [e.symm.map_apply, hpre, Measure.prod_prod, stdGauss, Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  congr 1
  refine Finset.prod_bij (fun j _ ↦ j.1)
    (fun j _ ↦ Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.1 hj).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-! ### Continuous linear map for dot product -/

/-- The continuous linear functional `v ↦ g ⬝ᵥ v` on `ι → ℝ`. -/
def dotCLM {ι : Type*} [Fintype ι] (g : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i : ι, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i

@[simp]
lemma dotCLM_apply {ι : Type*} [Fintype ι] (g v : ι → ℝ) : dotCLM g v = g ⬝ᵥ v := by
  simp [dotCLM, dotProduct]

/-! ### One-dimensional and multivariate Stein's lemma -/

private lemma hasDerivAt_stdPDF (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2) / 2) (-x) x := by
    have hsq := ((hasDerivAt_pow 2 x).neg).div_const 2
    refine hsq.congr_deriv ?_; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ (√(2 * π))⁻¹ * rexp (-(t ^ 2) / 2))
      (-x * ((√(2 * π))⁻¹ * rexp (-(x ^ 2) / 2))) x := by
    refine ((h1.exp).const_mul (√(2 * π))⁻¹).congr_deriv ?_; ring
  have hfun : gaussianPDFReal 0 1 = fun t ↦ (√(2 * π))⁻¹ * rexp (-(t ^ 2) / 2) := by
    ext t; simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [hfun]; exact h2

private lemma integrable_pow_mul_stdPDF (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ k * gaussianPDFReal 0 1 x) := by
  have h0 : Integrable (fun x : ℝ ↦ rexp (-(1 / 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h2k : Integrable (fun x : ℝ ↦ x ^ (2 * k) * rexp (-(1 / 2) * x ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
      (s := ((2 * k : ℕ) : ℝ)) (by have : (0 : ℝ) ≤ (2 * k : ℕ) := Nat.cast_nonneg _; linarith)
    simpa only [Real.rpow_natCast] using h
  have hdom : Integrable (fun x : ℝ ↦ (√(2 * π))⁻¹ *
      (rexp (-(1 / 2) * x ^ 2) + x ^ (2 * k) * rexp (-(1 / 2) * x ^ 2))) :=
    (h0.add h2k).const_mul (√(2 * π))⁻¹
  refine Integrable.mono' hdom (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  have hφ : gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * rexp (-(1 / 2) * x ^ 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    congr 2; ring
  have hpow : |x| ^ k ≤ 1 + x ^ (2 * k) := by
    have hx2k : x ^ (2 * k) = |x| ^ (2 * k) := by rw [pow_mul, ← sq_abs, ← pow_mul]
    rw [hx2k]
    rcases le_or_gt |x| 1 with hle | hgt
    · have h1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hle
      have h2 : 0 ≤ |x| ^ (2 * k) := pow_nonneg (abs_nonneg x) _
      linarith
    · have h1 : |x| ^ k ≤ |x| ^ (2 * k) := pow_le_pow_right₀ hgt.le (by omega)
      linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (abs_nonneg x) k),
    abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x), hφ]
  have hc : 0 ≤ (√(2 * π))⁻¹ * rexp (-(1 / 2) * x ^ 2) := by positivity
  calc |x| ^ k * ((√(2 * π))⁻¹ * rexp (-(1 / 2) * x ^ 2))
      ≤ (1 + x ^ (2 * k)) * ((√(2 * π))⁻¹ * rexp (-(1 / 2) * x ^ 2)) :=
        mul_le_mul_of_nonneg_right hpow hc
    _ = (√(2 * π))⁻¹ * (rexp (-(1 / 2) * x ^ 2) + x ^ (2 * k) * rexp (-(1 / 2) * x ^ 2)) := by
        ring

/-- One-dimensional Stein's lemma (Gaussian integration by parts): for `g : ℝ → ℝ` with continuous
bounded derivative `g'` and linear growth `|g x| ≤ C (1 + |x|)`,
`E[X g(X)] = E[g'(X)]` for `X ~ N(0, 1)`.

Reference: Vershynin (2018), Lemma 7.2.5.

Status: proved. -/
theorem stein_oneDim {g g' : ℝ → ℝ} {C M : ℝ}
    (hderiv : ∀ x, HasDerivAt g (g' x) x) (hg'c : Continuous g')
    (hg_bound : ∀ x, |g x| ≤ C * (1 + |x|)) (hg'_bound : ∀ x, |g' x| ≤ M) :
    ∫ x, x * g x ∂gaussianReal 0 1 = ∫ x, g' x ∂gaussianReal 0 1 := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (hderiv x).continuousAt
  set φ := gaussianPDFReal 0 1
  have hφ0 : ∀ x, 0 ≤ φ x := fun x ↦ gaussianPDFReal_nonneg 0 1 x
  have hC : 0 ≤ C := by
    have := (abs_nonneg (g 0)).trans (hg_bound 0); norm_num at this; exact this
  have hM : 0 ≤ M := (abs_nonneg (g' 0)).trans (hg'_bound 0)
  have hint_gφ : Integrable (fun x ↦ g x * φ x) := by
    have hdom : Integrable (fun x : ℝ ↦ C * (|x| ^ 0 * φ x + |x| ^ 1 * φ x)) :=
      ((integrable_pow_mul_stdPDF 0).add (integrable_pow_mul_stdPDF 1)).const_mul C
    refine Integrable.mono' hdom (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 x)]
    have hb := hg_bound x
    have h1 : |g x| * φ x ≤ C * (1 + |x|) * φ x := mul_le_mul_of_nonneg_right hb (hφ0 x)
    linarith [pow_zero |x|, pow_one |x|]
  have hint_g'φ : Integrable (fun x ↦ g' x * φ x) := by
    have hdom : Integrable (fun x : ℝ ↦ M * (|x| ^ 0 * φ x)) :=
      (integrable_pow_mul_stdPDF 0).const_mul M
    refine Integrable.mono' hdom (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 x), pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right (hg'_bound x) (hφ0 x)
  have hint_xgφ : Integrable (fun x ↦ x * g x * φ x) := by
    have hdom : Integrable (fun x : ℝ ↦ C * (|x| ^ 1 * φ x + |x| ^ 2 * φ x)) :=
      ((integrable_pow_mul_stdPDF 1).add (integrable_pow_mul_stdPDF 2)).const_mul C
    refine Integrable.mono' hdom (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hφ0 x)]
    have hb := hg_bound x
    have h1 : |x| * |g x| * φ x ≤ |x| * (C * (1 + |x|)) * φ x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (abs_nonneg x)) (hφ0 x)
    have h2 : |x| * (C * (1 + |x|)) * φ x = C * (|x| ^ 1 * φ x + |x| ^ 2 * φ x) := by ring
    linarith
  have hd : ∀ x, HasDerivAt (fun t ↦ g t * φ t) (g' x * φ x - x * g x * φ x) x := by
    intro x
    convert (hderiv x).mul (hasDerivAt_stdPDF x) using 1
    ring
  have hzero : ∫ x, (g' x * φ x - x * g x * φ x) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hd (hint_g'φ.sub hint_xgφ) hint_gφ
  rw [integral_sub hint_g'φ hint_xgφ, sub_eq_zero] at hzero
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hL : (fun x ↦ φ x * (x * g x)) = fun x ↦ x * g x * φ x := by ext x; ring
  have hR : (fun x ↦ φ x * g' x) = fun x ↦ g' x * φ x := by ext x; ring
  rw [hL, hR, hzero]

private lemma sum_abs_splitAt {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ)
    (p : ℝ × ({j : κ // j ≠ k} → ℝ)) :
    ∑ l : κ, |(splitAtMeasurableEquiv k).symm p l| = |p.1| + ∑ j : {j : κ // j ≠ k}, |p.2 j| := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  congr 1
  · simp [splitAtMeasurableEquiv_symm_apply]
  · refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.1 hj).1⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j _ ↦ ⟨j.1, Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
      (fun j hj ↦ ?_)
    have hjk : j ≠ k := (Finset.mem_erase.1 hj).1
    simp [splitAtMeasurableEquiv_symm_apply, hjk]

/-- Coordinatewise Stein's lemma for a standard Gaussian vector `ξ ~ N(0, I_κ)`:
`E[ξ_k h(ξ)] = E[∂_k h(ξ)]`.

Reference: Vershynin (2018), Section 7.2.

Status: proved. -/
theorem stein_stdGauss {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ)
    {h h' : (κ → ℝ) → ℝ} {C M : ℝ}
    (hderiv : ∀ x t, HasDerivAt (fun s ↦ h (Function.update x k s))
      (h' (Function.update x k t)) t)
    (hhc : Continuous h) (hh'c : Continuous h')
    (hh_bound : ∀ x, |h x| ≤ C * (1 + ∑ l, |x l|)) (hh'_bound : ∀ x, |h' x| ≤ M) :
    ∫ x, x k * h x ∂stdGauss κ = ∫ x, h' x ∂stdGauss κ := by
  set e := splitAtMeasurableEquiv k
  have hmp := measurePreserving_splitAt_stdGauss k
  have hC : 0 ≤ C := by
    have := (abs_nonneg (h 0)).trans (hh_bound 0)
    simpa only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, add_zero, mul_one] using this
  have hcont_symm : Continuous e.symm := by
    refine continuous_pi fun j ↦ ?_
    simp only [e, splitAtMeasurableEquiv_symm_apply]
    split_ifs
    · exact continuous_fst
    · exact (continuous_apply _).comp continuous_snd
  have hint_prod : Integrable
      (fun p : ℝ × ({j : κ // j ≠ k} → ℝ) ↦ p.1 * h (e.symm p))
      ((gaussianReal 0 1).prod (stdGauss {j : κ // j ≠ k})) := by
    have ht1 : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal' 2 (by norm_num)).integrable (by norm_num)).abs
    have ht2 : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal' 2 (by norm_num)).integrable_mul
        (memLp_id_gaussianReal' 2 (by norm_num))).congr (ae_of_all _ fun t ↦ by simp [sq])
    have hdom1 : Integrable (fun p : ℝ × ({j : κ // j ≠ k} → ℝ) ↦
        C * (|p.1| + p.1 ^ 2)) ((gaussianReal 0 1).prod (stdGauss {j : κ // j ≠ k})) := by
      have h1 := ((ht1.add ht2).const_mul C).comp_fst (stdGauss {j : κ // j ≠ k})
      exact h1.congr (ae_of_all _ fun p ↦ rfl)
    have hdom2 : Integrable (fun p : ℝ × ({j : κ // j ≠ k} → ℝ) ↦
        C * (|p.1| * ∑ j : {j : κ // j ≠ k}, |p.2 j|))
        ((gaussianReal 0 1).prod (stdGauss {j : κ // j ≠ k})) := by
      have hy : Integrable (fun y : {j : κ // j ≠ k} → ℝ ↦ ∑ j, |y j|)
          (stdGauss {j : κ // j ≠ k}) :=
        integrable_finsetSum Finset.univ fun j _ ↦ integrable_abs_coord_stdGauss j
      exact (ht1.mul_prod hy).const_mul C
    refine Integrable.mono' (hdom1.add hdom2)
      ((continuous_fst.mul (hhc.comp hcont_symm)).aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply, abs_mul]
    have hsum := sum_abs_splitAt k p
    have hb := hh_bound (e.symm p)
    simp only [e] at hb ⊢
    rw [hsum] at hb
    have hmul : |p.1| * |h ((splitAtMeasurableEquiv k).symm p)| ≤
        |p.1| * (C * (1 + (|p.1| + ∑ j, |p.2 j|))) :=
      mul_le_mul_of_nonneg_left hb (abs_nonneg p.1)
    have hsq : |p.1| * |p.1| = p.1 ^ 2 := by rw [← sq, sq_abs]
    nlinarith
  have hint_prod' : Integrable
      (fun p : ℝ × ({j : κ // j ≠ k} → ℝ) ↦ h' (e.symm p))
      ((gaussianReal 0 1).prod (stdGauss {j : κ // j ≠ k})) :=
    Integrable.of_bound (hh'c.comp hcont_symm).aestronglyMeasurable M
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hh'_bound _)
  have hL : ∫ x, x k * h x ∂stdGauss κ =
      ∫ p, p.1 * h (e.symm p) ∂((gaussianReal 0 1).prod (stdGauss {j : κ // j ≠ k})) := by
    rw [← hmp.map_eq, integral_map_equiv]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change x k * h x = (e x).1 * h (e.symm (e x))
    rw [e.symm_apply_apply]; rfl
  have hR : ∫ x, h' x ∂stdGauss κ =
      ∫ p, h' (e.symm p) ∂((gaussianReal 0 1).prod (stdGauss {j : κ // j ≠ k})) := by
    rw [← hmp.map_eq, integral_map_equiv]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change h' x = h' (e.symm (e x))
    rw [e.symm_apply_apply]
  rw [hL, hR, integral_prod_symm _ hint_prod, integral_prod_symm _ hint_prod']
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  set Cy := C * (1 + ∑ j : {j : κ // j ≠ k}, |y j|)
  refine stein_oneDim (g := fun t ↦ h (e.symm (t, y))) (g' := fun t ↦ h' (e.symm (t, y)))
    (C := Cy) (M := M) (fun t ↦ ?_) ?_ (fun t ↦ ?_) (fun t ↦ hh'_bound _)
  · have hd := hderiv (e.symm (0, y)) t
    simpa only [e, splitAtMeasurableEquiv_symm_update] using hd
  · exact hh'c.comp (hcont_symm.comp (continuous_id.prodMk continuous_const))
  · have hsum := sum_abs_splitAt k (t, y)
    have hb := hh_bound (e.symm (t, y))
    simp only [e, Cy] at hb ⊢
    rw [hsum] at hb
    dsimp only at hb
    have hy0 : 0 ≤ ∑ j : {j : κ // j ≠ k}, |y j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h1 : 1 + (|t| + ∑ j : {j : κ // j ≠ k}, |y j|) ≤
        (1 + ∑ j : {j : κ // j ≠ k}, |y j|) * (1 + |t|) := by
      nlinarith [abs_nonneg t, hy0]
    exact hb.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hC)

/-- Multivariate Stein's lemma (Gaussian integration by parts) for a centered Gaussian vector
`X = A *ᵥ ξ`, `ξ ~ N(0, I_κ)`, with covariance `Σ = A * Aᵀ`:
`E[X_i h(X)] = ∑_j Σ_ij E[∂_j h(X)]`.

Reference: Vershynin (2018), Lemma 7.2.5 / Section 7.2.

Status: proved. -/
theorem stein_linear {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) {h : (ι → ℝ) → ℝ} {gh : (ι → ℝ) → ι → ℝ} {C M : ℝ}
    (hderiv : ∀ z, HasFDerivAt h (dotCLM (gh z)) z)
    (hghc : ∀ j, Continuous fun z ↦ gh z j)
    (hh_bound : ∀ z, |h z| ≤ C) (hgh_bound : ∀ z j, |gh z j| ≤ M) (i : ι) :
    ∫ ξ, (A *ᵥ ξ) i * h (A *ᵥ ξ) ∂stdGauss κ =
      ∑ j, (A * Aᵀ) i j * ∫ ξ, gh (A *ᵥ ξ) j ∂stdGauss κ := by
  classical
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun z ↦ (hderiv z).continuousAt
  have hA_cont : Continuous (fun ξ : κ → ℝ ↦ A *ᵥ ξ) :=
    continuous_pi fun j ↦ by simp only [mulVec, dotProduct]; fun_prop
  have hC : 0 ≤ C := (abs_nonneg (h 0)).trans (hh_bound 0)
  have hpt : ∀ ξ : κ → ℝ, (A *ᵥ ξ) i * h (A *ᵥ ξ) = ∑ k, A i k * (ξ k * h (A *ᵥ ξ)) := by
    intro ξ; simp only [mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_k : ∀ k : κ, Integrable (fun ξ : κ → ℝ ↦ ξ k * h (A *ᵥ ξ)) (stdGauss κ) := by
    intro k
    refine Integrable.mono' ((integrable_abs_coord_stdGauss k).const_mul C)
      (((continuous_apply k).mul (hhc.comp hA_cont)).aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hh_bound _) (abs_nonneg _)
  have hint_gh : ∀ j : ι, Integrable (fun ξ : κ → ℝ ↦ gh (A *ᵥ ξ) j) (stdGauss κ) := fun j ↦
    Integrable.of_bound ((hghc j).comp hA_cont).aestronglyMeasurable M
      (ae_of_all _ fun ξ ↦ by rw [Real.norm_eq_abs]; exact hgh_bound _ j)
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun k _ ↦ (hint_k k).const_mul _]
  have hstep : ∀ k : κ, ∫ ξ, ξ k * h (A *ᵥ ξ) ∂stdGauss κ =
      ∑ j, A j k * ∫ ξ, gh (A *ᵥ ξ) j ∂stdGauss κ := by
    intro k
    set col : ι → ℝ := fun j ↦ A j k
    have hcomp : ∀ (ξ : κ → ℝ) (t : ℝ),
        HasDerivAt (fun s ↦ h (A *ᵥ Function.update ξ k s))
          (∑ j, A j k * gh (A *ᵥ Function.update ξ k t) j) t := by
      intro ξ t
      have hupd : HasDerivAt (fun s : ℝ ↦ A *ᵥ Function.update ξ k s) col t := by
        rw [hasDerivAt_pi]
        intro j
        have hlin : (fun s : ℝ ↦ (A *ᵥ Function.update ξ k s) j) =
            fun s ↦ (A *ᵥ Function.update ξ k 0) j + s * A j k := by
          ext s
          simp only [mulVec, dotProduct]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          simp only [Function.update_self, mul_zero, zero_add]
          have heq : ∑ l ∈ Finset.univ.erase k, A j l * Function.update ξ k s l =
              ∑ l ∈ Finset.univ.erase k, A j l * Function.update ξ k 0 l :=
            Finset.sum_congr rfl fun l hl ↦ by
              have hlk := (Finset.mem_erase.1 hl).1
              simp [hlk]
          rw [heq]; ring
        rw [hlin]
        simpa [col] using ((hasDerivAt_id t).mul_const (A j k)).const_add
          ((A *ᵥ Function.update ξ k 0) j)
      have hc := (hderiv (A *ᵥ Function.update ξ k t)).comp_hasDerivAt t hupd
      refine hc.congr_deriv ?_
      rw [dotCLM_apply]
      simp only [dotProduct, col]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hcont_h' : Continuous (fun ξ : κ → ℝ ↦ ∑ j, A j k * gh (A *ᵥ ξ) j) := by
      have : ∀ j : ι, Continuous (fun ξ : κ → ℝ ↦ A j k * gh (A *ᵥ ξ) j) :=
        fun j ↦ continuous_const.mul ((hghc j).comp hA_cont)
      fun_prop
    have hM' : ∀ ξ : κ → ℝ, |∑ j, A j k * gh (A *ᵥ ξ) j| ≤ ∑ j, |A j k| * M := fun ξ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgh_bound _ j) (abs_nonneg _))
    have hst := stein_stdGauss k (h := fun ξ ↦ h (A *ᵥ ξ))
      (h' := fun ξ ↦ ∑ j, A j k * gh (A *ᵥ ξ) j) (C := C) (M := ∑ j, |A j k| * M)
      hcomp (hhc.comp hA_cont) hcont_h'
      (fun ξ ↦ (hh_bound _).trans (le_mul_of_one_le_right hC
        (by linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) ↦ abs_nonneg (ξ l)])))
      hM'
    rw [hst, integral_finsetSum Finset.univ fun j _ ↦ (hint_gh j).const_mul _]
    simp_rw [integral_const_mul]
  simp_rw [integral_const_mul, hstep, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1

/-! ### Gaussian interpolation -/

section Interp

variable {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₁] [Fintype κ₂]

/-- The Gaussian interpolation path `Z(t, ξ, η) = √t • (A *ᵥ ξ) + √(1 - t) • (B *ᵥ η)`. -/
noncomputable def interpVec (A : Matrix ι κ₁ ℝ) (B : Matrix ι κ₂ ℝ) (t : ℝ)
    (p : (κ₁ → ℝ) × (κ₂ → ℝ)) : ι → ℝ :=
  √t • (A *ᵥ p.1) + √(1 - t) • (B *ᵥ p.2)

omit [Fintype ι] in
lemma continuous_interpVec (A : Matrix ι κ₁ ℝ) (B : Matrix ι κ₂ ℝ) :
    Continuous fun q : ℝ × ((κ₁ → ℝ) × (κ₂ → ℝ)) ↦ interpVec A B q.1 q.2 := by
  refine continuous_pi fun i ↦ ?_
  simp only [interpVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  fun_prop

private lemma integrable_sum_abs_mulVec (A : Matrix ι κ₁ ℝ) (B : Matrix ι κ₂ ℝ) (C : ℝ) :
    Integrable (fun p : (κ₁ → ℝ) × (κ₂ → ℝ) ↦
        C * (1 + ∑ i, (|(A *ᵥ p.1) i| + |(B *ᵥ p.2) i|)))
      ((stdGauss κ₁).prod (stdGauss κ₂)) := by
  set μ := (stdGauss κ₁).prod (stdGauss κ₂)
  have h1 : Integrable (fun p : (κ₁ → ℝ) × (κ₂ → ℝ) ↦ ∑ i, |(A *ᵥ p.1) i|) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_abs_mulVec_stdGauss A i).comp_fst (stdGauss κ₂)
  have h2 : Integrable (fun p : (κ₁ → ℝ) × (κ₂ → ℝ) ↦ ∑ i, |(B *ᵥ p.2) i|) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_abs_mulVec_stdGauss B i).comp_snd (stdGauss κ₁)
  have h := ((integrable_const (1 : ℝ)).add (h1.add h2)).const_mul C
  refine h.congr (ae_of_all _ fun p ↦ ?_)
  simp only [Pi.add_apply, Finset.sum_add_distrib]

/-- Continuity of `t ↦ E F(√t X + √(1 - t) Y)` on `[0, 1]`.

Status: proved. -/
theorem gaussian_interp_continuousOn (A : Matrix ι κ₁ ℝ) (B : Matrix ι κ₂ ℝ)
    {F : (ι → ℝ) → ℝ} {C : ℝ} (hFc : Continuous F)
    (hF_bound : ∀ z, |F z| ≤ C * (1 + ∑ i, |z i|)) :
    ContinuousOn
      (fun t ↦ ∫ p, F (interpVec A B t p) ∂((stdGauss κ₁).prod (stdGauss κ₂))) (Icc 0 1) := by
  set μ := (stdGauss κ₁).prod (stdGauss κ₂)
  have hC : 0 ≤ C := by
    have := (abs_nonneg (F 0)).trans (hF_bound 0)
    simpa only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, add_zero, mul_one] using this
  set bound : (κ₁ → ℝ) × (κ₂ → ℝ) → ℝ :=
    fun p ↦ C * (1 + ∑ i, (|(A *ᵥ p.1) i| + |(B *ᵥ p.2) i|))
  have hbound_int : Integrable bound μ := integrable_sum_abs_mulVec A B C
  refine continuousOn_of_dominated (bound := bound) (fun t _ ↦ ?_) (fun t ht ↦ ?_) hbound_int ?_
  · exact (hFc.comp ((continuous_interpVec A B).comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · refine ae_of_all _ fun p ↦ ?_
    rw [Real.norm_eq_abs]
    refine (hF_bound _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC)
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [interpVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hst : √t ≤ 1 := Real.sqrt_le_one.2 ht.2
    have hs1t : √(1 - t) ≤ 1 := Real.sqrt_le_one.2 (by linarith [ht.1])
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) hst
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) hs1t
  · exact ae_of_all _ fun p ↦
      (hFc.comp ((continuous_interpVec A B).comp
        (continuous_id.prodMk continuous_const))).continuousOn

/-- Gaussian interpolation derivative formula: for `t ∈ (0, 1)`,
`d/dt E F(√t X + √(1 - t) Y) = (1/2) ∑_{i,j} ((AAᵀ)_ij - (BBᵀ)_ij) E[∂_ij F(Z(t))]`.

Reference: Vershynin (2018), Lemma 7.2.7.

Status: proved. -/
theorem gaussian_interp_hasDerivAt (A : Matrix ι κ₁ ℝ) (B : Matrix ι κ₂ ℝ)
    {F : (ι → ℝ) → ℝ} {gF : (ι → ℝ) → ι → ℝ} {HF : (ι → ℝ) → Matrix ι ι ℝ} {C M₁ M₂ : ℝ}
    (hF_deriv : ∀ z, HasFDerivAt F (dotCLM (gF z)) z)
    (hgF_deriv : ∀ i z, HasFDerivAt (fun w ↦ gF w i) (dotCLM (HF z i)) z)
    (hHF_cont : ∀ i j, Continuous fun z ↦ HF z i j)
    (hF_bound : ∀ z, |F z| ≤ C * (1 + ∑ i, |z i|))
    (hgF_bound : ∀ z i, |gF z i| ≤ M₁)
    (hHF_bound : ∀ z i j, |HF z i j| ≤ M₂)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun s ↦ ∫ p, F (interpVec A B s p) ∂((stdGauss κ₁).prod (stdGauss κ₂)))
      ((1 / 2) * ∑ i, ∑ j, ((A * Aᵀ) i j - (B * Bᵀ) i j) *
        ∫ p, HF (interpVec A B t p) i j ∂((stdGauss κ₁).prod (stdGauss κ₂))) t := by
  set μ := (stdGauss κ₁).prod (stdGauss κ₂)
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hconst : (fun s ↦ ∫ p, F (interpVec A B s p) ∂μ) = fun _ ↦ F 0 := by
      ext s
      have hz : ∀ p, interpVec A B s p = 0 := fun p ↦ funext fun i ↦ isEmptyElim i
      simp [hz]
    rw [hconst]
    have hsum : (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, ((A * Aᵀ) i j - (B * Bᵀ) i j) *
        ∫ p, HF (interpVec A B t p) i j ∂μ = 0 := by simp
    rw [hsum]
    exact hasDerivAt_const t (F 0)
  obtain ⟨i₀⟩ := hNonempty
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun z ↦ (hF_deriv z).continuousAt
  have hgFc : ∀ i, Continuous (fun z ↦ gF z i) := fun i ↦
    continuous_iff_continuousAt.2 fun z ↦ (hgF_deriv i z).continuousAt
  have hC : 0 ≤ C := by
    have := (abs_nonneg (F 0)).trans (hF_bound 0)
    simpa only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, add_zero, mul_one] using this
  have hM₁ : 0 ≤ M₁ := (abs_nonneg (gF 0 i₀)).trans (hgF_bound 0 i₀)
  have hM₂ : 0 ≤ M₂ := (abs_nonneg (HF 0 i₀ i₀)).trans (hHF_bound 0 i₀ i₀)
  set δ := min t (1 - t) / 2
  have hδ : 0 < δ := by
    have ht0 := ht.1; have ht1 := ht.2
    exact div_pos (lt_min ht0 (by linarith)) two_pos
  have hball_pos : ∀ s ∈ Metric.ball t δ, δ ≤ s ∧ δ ≤ 1 - s := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have h1 : δ ≤ t / 2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
    have h2 : δ ≤ (1 - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
    exact ⟨by linarith, by linarith⟩
  set F' : ℝ → (κ₁ → ℝ) × (κ₂ → ℝ) → ℝ := fun s p ↦
    ∑ i, gF (interpVec A B s p) i *
      ((2 * √s)⁻¹ * (A *ᵥ p.1) i - (2 * √(1 - s))⁻¹ * (B *ᵥ p.2) i)
  have hdiff : ∀ p, ∀ s ∈ Metric.ball t δ,
      HasDerivAt (fun r ↦ F (interpVec A B r p)) (F' s p) s := by
    intro p s hs
    obtain ⟨hs0, hs1⟩ := hball_pos s hs
    have hs_pos : 0 < s := hδ.trans_le hs0
    have h1s_pos : 0 < 1 - s := hδ.trans_le hs1
    have hZ : HasDerivAt (fun r ↦ interpVec A B r p)
        ((2 * √s)⁻¹ • (A *ᵥ p.1) - (2 * √(1 - s))⁻¹ • (B *ᵥ p.2)) s := by
      rw [hasDerivAt_pi]
      intro i
      have h1 : HasDerivAt (fun r ↦ √r * (A *ᵥ p.1) i) ((2 * √s)⁻¹ * (A *ᵥ p.1) i) s := by
        simpa [one_div] using (Real.hasDerivAt_sqrt hs_pos.ne').mul_const ((A *ᵥ p.1) i)
      have h2 : HasDerivAt (fun r ↦ √(1 - r) * (B *ᵥ p.2) i)
          (-((2 * √(1 - s))⁻¹ * (B *ᵥ p.2) i)) s := by
        have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s := by
          have := (hasDerivAt_id s).const_sub (1 : ℝ)
          exact this.congr_deriv (by ring)
        have hc := ((Real.hasDerivAt_sqrt h1s_pos.ne').comp s hsub).mul_const ((B *ᵥ p.2) i)
        refine hc.congr_deriv ?_
        rw [one_div]; ring
      have hadd := h1.add h2
      refine hadd.congr_deriv ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg]
    have hcomp := (hF_deriv (interpVec A B s p)).comp_hasDerivAt s hZ
    refine hcomp.congr_deriv ?_
    rw [dotCLM_apply]
    simp [F', dotProduct]
  set bound : (κ₁ → ℝ) × (κ₂ → ℝ) → ℝ := fun p ↦
    ∑ i, M₁ * ((2 * √δ)⁻¹ * |(A *ᵥ p.1) i| + (2 * √δ)⁻¹ * |(B *ᵥ p.2) i|)
  have hbound_int : Integrable bound μ := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have h1 := ((integrable_abs_mulVec_stdGauss A i).comp_fst (stdGauss κ₂)).const_mul (2 * √δ)⁻¹
    have h2 := ((integrable_abs_mulVec_stdGauss B i).comp_snd (stdGauss κ₁)).const_mul (2 * √δ)⁻¹
    exact ((h1.add h2).const_mul M₁).congr (ae_of_all _ fun p ↦ rfl)
  have hF_int : Integrable (fun p ↦ F (interpVec A B t p)) μ := by
    refine Integrable.mono' (integrable_sum_abs_mulVec A B C)
      ((hFc.comp ((continuous_interpVec A B).comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (hF_bound _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC)
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [interpVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.2 ht.2.le)
    · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.2 (by linarith [ht.1]))
  have hA_cont : Continuous (fun p : (κ₁ → ℝ) × (κ₂ → ℝ) ↦ A *ᵥ p.1) :=
    continuous_pi fun j ↦ by simp only [mulVec, dotProduct]; fun_prop
  have hB_cont : Continuous (fun p : (κ₁ → ℝ) × (κ₂ → ℝ) ↦ B *ᵥ p.2) :=
    continuous_pi fun j ↦ by simp only [mulVec, dotProduct]; fun_prop
  have hZt_cont : Continuous (fun p : (κ₁ → ℝ) × (κ₂ → ℝ) ↦ interpVec A B t p) :=
    (continuous_interpVec A B).comp (continuous_const.prodMk continuous_id)
  have hF'_meas : AEStronglyMeasurable (F' t) μ := by
    have hterm : ∀ i : ι, Continuous (fun p : (κ₁ → ℝ) × (κ₂ → ℝ) ↦
        gF (interpVec A B t p) i *
          ((2 * √t)⁻¹ * (A *ᵥ p.1) i - (2 * √(1 - t))⁻¹ * (B *ᵥ p.2) i)) := fun i ↦
      ((hgFc i).comp hZt_cont).mul
        ((continuous_const.mul ((continuous_apply i).comp hA_cont)).sub
          (continuous_const.mul ((continuous_apply i).comp hB_cont)))
    have hcont : Continuous (F' t) := by unfold F'; fun_prop
    exact hcont.aestronglyMeasurable
  have hF'_bound : ∀ᵐ p ∂μ, ∀ s ∈ Metric.ball t δ, ‖F' s p‖ ≤ bound p := by
    refine ae_of_all _ fun p s hs ↦ ?_
    obtain ⟨hs0, hs1⟩ := hball_pos s hs
    have hsqrtδ : 0 < √δ := Real.sqrt_pos.2 hδ
    have hinv1 : (2 * √s)⁻¹ ≤ (2 * √δ)⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs0) two_pos.le)
    have hinv2 : (2 * √(1 - s))⁻¹ ≤ (2 * √δ)⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs1) two_pos.le)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_mul (hgF_bound _ i) ?_ (abs_nonneg _) hM₁
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hinv1 (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hinv2 (abs_nonneg _)
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s p ↦ F (interpVec A B s p)) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds t hδ)
    (Eventually.of_forall fun s ↦ (hFc.comp ((continuous_interpVec A B).comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    hF_int hF'_meas hF'_bound hbound_int (ae_of_all _ hdiff)
  have hderiv_val : ∫ p, F' t p ∂μ =
      (1 / 2) * ∑ i, ∑ j, ((A * Aᵀ) i j - (B * Bᵀ) i j) *
        ∫ p, HF (interpVec A B t p) i j ∂μ := by
    have hA_term : ∀ i : ι,
        Integrable (fun p : (κ₁ → ℝ) × (κ₂ → ℝ) ↦
          gF (interpVec A B t p) i * ((2 * √t)⁻¹ * (A *ᵥ p.1) i)) μ := by
      intro i
      refine Integrable.mono'
        (((integrable_abs_mulVec_stdGauss A i).comp_fst (stdGauss κ₂)).const_mul
          (M₁ * (2 * √t)⁻¹))
        ((((hgFc i).comp hZt_cont).mul
          (continuous_const.mul ((continuous_apply i).comp hA_cont))).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * √t)⁻¹),
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hgF_bound _ i)
        (by positivity)) (abs_nonneg _)
    have hB_term : ∀ i : ι,
        Integrable (fun p : (κ₁ → ℝ) × (κ₂ → ℝ) ↦
          gF (interpVec A B t p) i * ((2 * √(1 - t))⁻¹ * (B *ᵥ p.2) i)) μ := by
      intro i
      refine Integrable.mono'
        (((integrable_abs_mulVec_stdGauss B i).comp_snd (stdGauss κ₁)).const_mul
          (M₁ * (2 * √(1 - t))⁻¹))
        ((((hgFc i).comp hZt_cont).mul
          (continuous_const.mul ((continuous_apply i).comp hB_cont))).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (2 * √(1 - t))⁻¹), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hgF_bound _ i)
        (by positivity)) (abs_nonneg _)
    have hHF_int : ∀ i j : ι, Integrable (fun p ↦ HF (interpVec A B t p) i j) μ := fun i j ↦
      Integrable.of_bound (((hHF_cont i j).comp hZt_cont).aestronglyMeasurable) M₂
        (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hHF_bound _ i j)
    have hsplit : ∀ p, F' t p =
        ∑ i, (gF (interpVec A B t p) i * ((2 * √t)⁻¹ * (A *ᵥ p.1) i) -
              gF (interpVec A B t p) i * ((2 * √(1 - t))⁻¹ * (B *ᵥ p.2) i)) := by
      intro p; refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hsplit]
    have hAB_int : ∀ i : ι, Integrable (fun p : (κ₁ → ℝ) × (κ₂ → ℝ) ↦
        gF (interpVec A B t p) i * ((2 * √t)⁻¹ * (A *ᵥ p.1) i) -
          gF (interpVec A B t p) i * ((2 * √(1 - t))⁻¹ * (B *ᵥ p.2) i)) μ :=
      fun i ↦ ((hA_term i).sub (hB_term i)).congr (ae_of_all _ fun _ ↦ rfl)
    rw [integral_finsetSum Finset.univ fun i _ ↦ hAB_int i]
    have hEA : ∀ i : ι,
        ∫ p, gF (interpVec A B t p) i * ((2 * √t)⁻¹ * (A *ᵥ p.1) i) ∂μ =
          (1 / 2) * ∑ j, (A * Aᵀ) i j * ∫ p, HF (interpVec A B t p) i j ∂μ := by
      intro i
      have hrew : (fun p : (κ₁ → ℝ) × (κ₂ → ℝ) ↦
          gF (interpVec A B t p) i * ((2 * √t)⁻¹ * (A *ᵥ p.1) i)) =
          fun p ↦ (2 * √t)⁻¹ * ((A *ᵥ p.1) i * gF (interpVec A B t p) i) := by
        ext p; ring
      rw [hrew, integral_const_mul, integral_prod_symm _ (by
        have := (hA_term i).const_mul (2 * √t)
        refine this.congr (ae_of_all _ fun p ↦ ?_)
        have htne : √t ≠ 0 := (Real.sqrt_pos.2 ht.1).ne'
        field_simp)]
      have hinner : ∀ y : κ₂ → ℝ,
          ∫ x, (A *ᵥ x) i * gF (interpVec A B t (x, y)) i ∂stdGauss κ₁ =
            √t * ∑ j, (A * Aᵀ) i j * ∫ x, HF (interpVec A B t (x, y)) i j ∂stdGauss κ₁ := by
        intro y
        set c : ι → ℝ := √(1 - t) • (B *ᵥ y)
        set h_y : (ι → ℝ) → ℝ := fun z ↦ gF (√t • z + c) i
        set gh_y : (ι → ℝ) → ι → ℝ := fun z j ↦ √t * HF (√t • z + c) i j
        have hhd : ∀ z, HasFDerivAt h_y (dotCLM (gh_y z)) z := by
          intro z
          have haff : HasFDerivAt (fun w : ι → ℝ ↦ √t • w + c)
              (√t • ContinuousLinearMap.id ℝ (ι → ℝ)) z :=
            ((hasFDerivAt_id z).const_smul (√t)).add_const c
          have hc := (hgF_deriv i (√t • z + c)).comp z haff
          refine hc.congr_fderiv ?_
          ext v
          simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
            ContinuousLinearMap.id_apply, dotCLM_apply, dotProduct, smul_eq_mul, gh_y]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hst := stein_linear A (h := h_y) (gh := gh_y) (C := M₁) (M := √t * M₂)
          hhd (fun j ↦ continuous_const.mul ((hHF_cont i j).comp (by fun_prop)))
          (fun z ↦ hgF_bound _ i)
          (fun z j ↦ by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hHF_bound _ i j) (Real.sqrt_nonneg _)) i
        have heq_z : ∀ x : κ₁ → ℝ, √t • (A *ᵥ x) + c = interpVec A B t (x, y) := fun _ ↦ rfl
        simp only [h_y, gh_y, heq_z, integral_const_mul] at hst
        rw [hst, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hinner]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
        ((hHF_int i j).integral_prod_right).const_mul _]
      simp_rw [integral_const_mul, ← integral_prod_symm _ (hHF_int i _)]
      have htpos : √t ≠ 0 := (Real.sqrt_pos.2 ht.1).ne'
      rw [← mul_assoc]
      congr 1
      field_simp
    have hEB : ∀ i : ι,
        ∫ p, gF (interpVec A B t p) i * ((2 * √(1 - t))⁻¹ * (B *ᵥ p.2) i) ∂μ =
          (1 / 2) * ∑ j, (B * Bᵀ) i j * ∫ p, HF (interpVec A B t p) i j ∂μ := by
      intro i
      have hrew : (fun p : (κ₁ → ℝ) × (κ₂ → ℝ) ↦
          gF (interpVec A B t p) i * ((2 * √(1 - t))⁻¹ * (B *ᵥ p.2) i)) =
          fun p ↦ (2 * √(1 - t))⁻¹ * ((B *ᵥ p.2) i * gF (interpVec A B t p) i) := by
        ext p; ring
      rw [hrew, integral_const_mul, integral_prod _ (by
        have := (hB_term i).const_mul (2 * √(1 - t))
        refine this.congr (ae_of_all _ fun p ↦ ?_)
        have htne : √(1 - t) ≠ 0 := (Real.sqrt_pos.2 (by linarith [ht.2])).ne'
        field_simp)]
      have hinner : ∀ x : κ₁ → ℝ,
          ∫ y, (B *ᵥ y) i * gF (interpVec A B t (x, y)) i ∂stdGauss κ₂ =
            √(1 - t) * ∑ j, (B * Bᵀ) i j * ∫ y, HF (interpVec A B t (x, y)) i j ∂stdGauss κ₂ := by
        intro x
        set c : ι → ℝ := √t • (A *ᵥ x)
        set h_x : (ι → ℝ) → ℝ := fun z ↦ gF (c + √(1 - t) • z) i
        set gh_x : (ι → ℝ) → ι → ℝ := fun z j ↦ √(1 - t) * HF (c + √(1 - t) • z) i j
        have hhd : ∀ z, HasFDerivAt h_x (dotCLM (gh_x z)) z := by
          intro z
          have haff : HasFDerivAt (fun w : ι → ℝ ↦ c + √(1 - t) • w)
              (√(1 - t) • ContinuousLinearMap.id ℝ (ι → ℝ)) z :=
            ((hasFDerivAt_id z).const_smul (√(1 - t))).const_add c
          have hc := (hgF_deriv i (c + √(1 - t) • z)).comp z haff
          refine hc.congr_fderiv ?_
          ext v
          simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
            ContinuousLinearMap.id_apply, dotCLM_apply, dotProduct, smul_eq_mul, gh_x]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hst := stein_linear B (h := h_x) (gh := gh_x) (C := M₁) (M := √(1 - t) * M₂)
          hhd (fun j ↦ continuous_const.mul ((hHF_cont i j).comp (by fun_prop)))
          (fun z ↦ hgF_bound _ i)
          (fun z j ↦ by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hHF_bound _ i j) (Real.sqrt_nonneg _)) i
        have heq_z : ∀ y : κ₂ → ℝ, c + √(1 - t) • (B *ᵥ y) = interpVec A B t (x, y) := fun _ ↦ rfl
        simp only [h_x, gh_x, heq_z, integral_const_mul] at hst
        rw [hst, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hinner]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
        ((hHF_int i j).integral_prod_left).const_mul _]
      simp_rw [integral_const_mul, ← integral_prod _ (hHF_int i _)]
      have htpos : √(1 - t) ≠ 0 := (Real.sqrt_pos.2 (by linarith [ht.2])).ne'
      rw [← mul_assoc]
      congr 1
      field_simp
    have hsub_int : ∀ i : ι,
        ∫ p, (gF (interpVec A B t p) i * ((2 * √t)⁻¹ * (A *ᵥ p.1) i) -
              gF (interpVec A B t p) i * ((2 * √(1 - t))⁻¹ * (B *ᵥ p.2) i)) ∂μ =
          (1 / 2) * ∑ j, ((A * Aᵀ) i j - (B * Bᵀ) i j) *
            ∫ p, HF (interpVec A B t p) i j ∂μ := by
      intro i
      rw [integral_sub (hA_term i) (hB_term i), hEA i, hEB i, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hsub_int, ← Finset.mul_sum]
  rw [← hderiv_val]
  exact hparam.2

/-- Algebraic rewriting of `∑_{i,j} (AAᵀ)_ij H_ij` in terms of increment distances
`sqNorm (A i - A j)` when `H` is symmetric with zero row sums. -/
lemma sum_cov_mul_hess_eq_neg_half_sqNorm {α κ : Type*} [Fintype α] [Fintype κ]
    (A : Matrix α κ ℝ) (H : Matrix α α ℝ)
    (hsymm : ∀ i j, H i j = H j i) (hrow : ∀ i, ∑ j, H i j = 0) :
    ∑ i, ∑ j, (A * Aᵀ) i j * H i j =
      -(1 / 2) * ∑ i, ∑ j, sqNorm (A i - A j) * H i j := by
  have hsq : ∀ i j : α, sqNorm (A i - A j) = (A * Aᵀ) i i + (A * Aᵀ) j j - 2 * (A * Aᵀ) i j := by
    intro i j
    rw [sqNorm_sub, sqNorm_eq_dot, sqNorm_eq_dot]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    ring
  simp_rw [hsq]
  have h1 : ∑ i, ∑ j, ((A * Aᵀ) i i + (A * Aᵀ) j j - 2 * (A * Aᵀ) i j) * H i j =
      (∑ i, (A * Aᵀ) i i * ∑ j, H i j) +
      (∑ j, (A * Aᵀ) j j * ∑ i, H i j) -
      2 * ∑ i, ∑ j, (A * Aᵀ) i j * H i j := by
    have hsplit : ∀ i j : α,
        ((A * Aᵀ) i i + (A * Aᵀ) j j - 2 * (A * Aᵀ) i j) * H i j =
          ((A * Aᵀ) i i * H i j + (A * Aᵀ) j j * H i j) - 2 * ((A * Aᵀ) i j * H i j) := by
      intro i j; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
  rw [h1]
  have hcol : ∀ j, ∑ i, H i j = 0 := fun j ↦ by
    simp_rw [hsymm _ j]; exact hrow j
  simp_rw [hrow, hcol, mul_zero, Finset.sum_const_zero]
  ring

/-- Gaussian comparison for smooth functions whose Hessian has zero row sums:
if `-(sqNorm (A i - A j) - sqNorm (B i - B j)) * HF z i j ≥ 0` everywhere, then
`E F(B *ᵥ η) ≤ E F(A *ᵥ ξ)`.

Reference: Vershynin (2018), Theorem 7.2.11 / Gordon (1985).

Status: proved. -/
theorem gaussian_interp_le_of_hess_row_sum_zero (A : Matrix ι κ₁ ℝ) (B : Matrix ι κ₂ ℝ)
    {F : (ι → ℝ) → ℝ} {gF : (ι → ℝ) → ι → ℝ} {HF : (ι → ℝ) → Matrix ι ι ℝ} {C M₁ M₂ : ℝ}
    (hF_deriv : ∀ z, HasFDerivAt F (dotCLM (gF z)) z)
    (hgF_deriv : ∀ i z, HasFDerivAt (fun w ↦ gF w i) (dotCLM (HF z i)) z)
    (hHF_cont : ∀ i j, Continuous fun z ↦ HF z i j)
    (hF_bound : ∀ z, |F z| ≤ C * (1 + ∑ i, |z i|))
    (hgF_bound : ∀ z i, |gF z i| ≤ M₁)
    (hHF_bound : ∀ z i j, |HF z i j| ≤ M₂)
    (hsymm : ∀ z i j, HF z i j = HF z j i)
    (hrow : ∀ z i, ∑ j, HF z i j = 0)
    (hsign : ∀ z i j, 0 ≤ -(sqNorm (A i - A j) - sqNorm (B i - B j)) * HF z i j) :
    ∫ η, F (B *ᵥ η) ∂stdGauss κ₂ ≤ ∫ ξ, F (A *ᵥ ξ) ∂stdGauss κ₁ := by
  set μ := (stdGauss κ₁).prod (stdGauss κ₂)
  set Φ : ℝ → ℝ := fun s ↦ ∫ p, F (interpVec A B s p) ∂μ
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun z ↦ (hF_deriv z).continuousAt
  have hcont : ContinuousOn Φ (Icc 0 1) := gaussian_interp_continuousOn A B hFc hF_bound
  have hmono : MonotoneOn Φ (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcont
      (f' := fun t ↦ (1 / 2) * ∑ i, ∑ j, ((A * Aᵀ) i j - (B * Bᵀ) i j) *
        ∫ p, HF (interpVec A B t p) i j ∂μ) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact (gaussian_interp_hasDerivAt A B hF_deriv hgF_deriv hHF_cont
        hF_bound hgF_bound hHF_bound ht).hasDerivWithinAt
    · rw [interior_Icc] at ht
      set Hbar : Matrix ι ι ℝ := fun i j ↦ ∫ p, HF (interpVec A B t p) i j ∂μ
      have hHF_int : ∀ i j : ι, Integrable (fun p ↦ HF (interpVec A B t p) i j) μ := by
        intro i j
        exact Integrable.of_bound
          (((hHF_cont i j).comp ((continuous_interpVec A B).comp
            (continuous_const.prodMk continuous_id))).aestronglyMeasurable) M₂
          (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hHF_bound _ i j)
      have hHsymm : ∀ i j, Hbar i j = Hbar j i := fun i j ↦
        integral_congr_ae (ae_of_all _ fun p ↦ hsymm _ i j)
      have hHrow : ∀ i, ∑ j, Hbar i j = 0 := fun i ↦ by
        change ∑ j, ∫ p, HF (interpVec A B t p) i j ∂μ = 0
        rw [← integral_finsetSum Finset.univ fun j _ ↦ hHF_int i j]
        simp_rw [hrow]
        exact integral_zero _ _
      have hsub : ∑ i, ∑ j, ((A * Aᵀ) i j - (B * Bᵀ) i j) * Hbar i j =
          (∑ i, ∑ j, (A * Aᵀ) i j * Hbar i j) - ∑ i, ∑ j, (B * Bᵀ) i j * Hbar i j := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [hsub, sum_cov_mul_hess_eq_neg_half_sqNorm A Hbar hHsymm hHrow,
        sum_cov_mul_hess_eq_neg_half_sqNorm B Hbar hHsymm hHrow]
      have hcomb : (1 / 2 : ℝ) * (-(1 / 2) * ∑ i, ∑ j, sqNorm (A i - A j) * Hbar i j -
          -(1 / 2) * ∑ i, ∑ j, sqNorm (B i - B j) * Hbar i j) =
          (1 / 4) * ∑ i, ∑ j, ∫ p, -(sqNorm (A i - A j) - sqNorm (B i - B j)) *
            HF (interpVec A B t p) i j ∂μ := by
        simp_rw [integral_const_mul]
        have hrew : ∀ i j : ι, -(sqNorm (A i - A j) - sqNorm (B i - B j)) *
            ∫ p, HF (interpVec A B t p) i j ∂μ =
            sqNorm (B i - B j) * Hbar i j - sqNorm (A i - A j) * Hbar i j := fun i j ↦ by
          simp only [Hbar]; ring
        simp_rw [hrew, Finset.sum_sub_distrib]
        ring
      rw [hcomb]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
      exact integral_nonneg fun p ↦ hsign _ i j
  have h01 : Φ 0 ≤ Φ 1 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_le_one
  have hΦ0 : Φ 0 = ∫ η, F (B *ᵥ η) ∂stdGauss κ₂ := by
    have : ∀ p : (κ₁ → ℝ) × (κ₂ → ℝ), interpVec A B 0 p = B *ᵥ p.2 := fun p ↦ by
      simp [interpVec]
    simp only [Φ, this, μ]
    rw [integral_fun_snd (fun η ↦ F (B *ᵥ η))]
    simp
  have hΦ1 : Φ 1 = ∫ ξ, F (A *ᵥ ξ) ∂stdGauss κ₁ := by
    have : ∀ p : (κ₁ → ℝ) × (κ₂ → ℝ), interpVec A B 1 p = A *ᵥ p.1 := fun p ↦ by
      simp [interpVec]
    simp only [Φ, this, μ]
    rw [integral_fun_fst (fun ξ ↦ F (A *ᵥ ξ))]
    simp
  rwa [hΦ0, hΦ1] at h01

end Interp

end BayesEIVR.Gordon
