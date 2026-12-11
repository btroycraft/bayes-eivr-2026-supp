import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Standard Gaussian product laws

Canonical definitions of the standard Gaussian product law `N(0, I_ι)` on `ι → ℝ` (`stdGauss`)
and the i.i.d. standard Gaussian matrix law on `Matrix α β ℝ` (`stdGaussMat`), together with
their `IsProbabilityMeasure` instances, coordinate moments, and measure-preserving equivalences.
-/

open MeasureTheory ProbabilityTheory Set Matrix

namespace BayesEIVR

/-- The standard Gaussian product law `N(0, I_ι)` on `ι → ℝ`. -/
noncomputable abbrev stdGauss (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ gaussianReal 0 1

/-- The law of an `α × β` matrix with independent `N(0, 1)` entries. -/
noncomputable abbrev stdGaussMat (α β : Type*) [Fintype α] [Fintype β] :
    Measure (Matrix α β ℝ) :=
  Measure.pi fun _ : α ↦ stdGauss β

instance instIsProbabilityMeasureStdGauss (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (stdGauss ι) :=
  inferInstanceAs <| IsProbabilityMeasure (Measure.pi fun _ : ι ↦ gaussianReal 0 1)

instance instIsProbabilityMeasureStdGaussMat (α β : Type*) [Fintype α] [Fintype β] :
    IsProbabilityMeasure (stdGaussMat α β) :=
  inferInstanceAs <|
    IsProbabilityMeasure (Measure.pi fun _ : α ↦ Measure.pi fun _ : β ↦ gaussianReal 0 1)

/-! ### Moments of products of independent coordinates -/

section PiMoments

variable {ι E : Type*} [Fintype ι] [MeasurableSpace E]

/-- For coordinates of a product of probability measures,
`∫ f(xᵢ) g(xⱼ) = ∫ f g` if `i = j` and `(∫ f)(∫ g)` otherwise. -/
lemma integral_pi_mul [DecidableEq ι] (μ : Measure E) [IsProbabilityMeasure μ]
    (f g : E → ℝ) (i j : ι) :
    ∫ x, f (x i) * g (x j) ∂Measure.pi (fun _ ↦ μ) =
      if i = j then ∫ y, f y * g y ∂μ else (∫ y, f y ∂μ) * ∫ y, g y ∂μ := by
  set F : ι → E → ℝ := fun k y ↦ (if k = i then f y else 1) * (if k = j then g y else 1)
  have key : ∀ x : ι → E, f (x i) * g (x j) = ∏ k, F k (x k) := by
    intro x
    simp only [F, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [key]
  rw [integral_fintype_prod_eq_prod]
  split_ifs with hij
  · subst hij
    rw [Finset.prod_eq_single i]
    · simp [F]
    · intro k _ hk; simp [F, hk]
    · simp
  · rw [Finset.prod_eq_mul i j hij]
    · simp [F, hij, Ne.symm hij]
    · intro k _ hk; simp [F, hk.1, hk.2]
    · simp
    · simp

/-- For a coordinate of a product of probability measures, `∫ f(xᵢ) = ∫ f`. -/
lemma integral_pi_eval (μ : Measure E) [IsProbabilityMeasure μ] (f : E → ℝ) (i : ι) :
    ∫ x, f (x i) ∂Measure.pi (fun _ ↦ μ) = ∫ y, f y ∂μ := by
  classical
  have := integral_pi_mul μ f (fun _ ↦ 1) i i
  simpa using this

end PiMoments

/-- `E[ξ] = 0` for `ξ ∼ N(0, 1)`. -/
lemma integral_id_std : ∫ x, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal

/-- `E[ξ²] = 1` for `ξ ∼ N(0, 1)`. -/
lemma integral_mul_self_std : ∫ x, x * x ∂gaussianReal 0 1 = 1 := by
  have := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at this
  simpa [integral_id_gaussianReal, sq] using this

/-- Coordinates of `N_m(0, I_m)`: `∫ xᵢ xⱼ = δᵢⱼ`. -/
lemma integral_pi_std_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∫ x, x i * x j ∂stdGauss ι = if i = j then 1 else 0 := by
  have h := integral_pi_mul (gaussianReal 0 1) id id i j
  simp only [id] at h
  rw [h]
  simp [integral_mul_self_std]

/-- Coordinates of `N_m(0, I_m)` are centred. -/
lemma integral_pi_std {ι : Type*} [Fintype ι] (i : ι) :
    ∫ x, x i ∂stdGauss ι = 0 := by
  classical
  have h := integral_pi_eval (gaussianReal 0 1) id i
  simp only [id] at h
  rw [h]
  exact integral_id_std

/-! ### Coordinate projections and integrability -/

section Coords

variable {ι : Type*} [Fintype ι]

lemma measurePreserving_eval_stdGauss (i : ι) :
    MeasurePreserving (fun x : ι → ℝ ↦ x i) (stdGauss ι) (gaussianReal 0 1) :=
  measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i

lemma measurePreserving_eval_stdGaussMat {α β : Type*} [Fintype α] [Fintype β] (i : α) (j : β) :
    MeasurePreserving (fun A : Matrix α β ℝ ↦ A i j) (stdGaussMat α β) (gaussianReal 0 1) :=
  (measurePreserving_eval (fun _ : β ↦ gaussianReal 0 1) j).comp
    (measurePreserving_eval (fun _ : α ↦ stdGauss β) i)

lemma memLp_coord_stdGauss (i : ι) : MemLp (fun x : ι → ℝ ↦ x i) 2 (stdGauss ι) :=
  (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
    (measurePreserving_eval_stdGauss i)

lemma integrable_coord_stdGauss (i : ι) : Integrable (fun x : ι → ℝ ↦ x i) (stdGauss ι) :=
  (memLp_coord_stdGauss i).integrable (by norm_num)

lemma integrable_abs_coord_stdGauss (i : ι) : Integrable (fun x : ι → ℝ ↦ |x i|) (stdGauss ι) :=
  (integrable_coord_stdGauss i).abs

lemma integrable_sq_coord_stdGauss (i : ι) :
    Integrable (fun x : ι → ℝ ↦ x i ^ 2) (stdGauss ι) := by
  have h := (memLp_coord_stdGauss i).integrable_mul (memLp_coord_stdGauss i)
  exact h.congr (ae_of_all _ fun x ↦ by simp [sq])

end Coords

/-! ### Measure-preserving equivalences -/

/-- Measurable equivalence flattening a matrix `Matrix α β ℝ` to a vector `(α × β) → ℝ`. -/
def matUncurryEquiv (α β : Type*) : Matrix α β ℝ ≃ᵐ (α × β → ℝ) where
  toFun := Function.uncurry
  invFun := fun z i j ↦ z (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    Measurable.of_eval fun p : α × β ↦ Matrix.measurable_apply (i := p.1) (j := p.2)
  measurable_invFun := Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)

/-- Flattening an i.i.d. `N(0, 1)` matrix preserves the product standard normal law. -/
lemma measurePreserving_matUncurry (α β : Type*) [Fintype α] [Fintype β] :
    MeasurePreserving (matUncurryEquiv α β) (stdGaussMat α β) (stdGauss (α × β)) := by
  refine ⟨(matUncurryEquiv α β).measurable, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hS : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  rw [Measure.map_apply (matUncurryEquiv α β).measurable hS]
  have hpre : (matUncurryEquiv α β) ⁻¹' (univ.pi s) =
      univ.pi fun i : α ↦ univ.pi fun j : β ↦ s (i, j) := by
    ext A
    simp only [mem_preimage]
    exact ⟨fun h i _ j _ ↦ h (i, j) (mem_univ _), fun h p _ ↦ h p.1 (mem_univ _) p.2 (mem_univ _)⟩
  rw [hpre]
  change (Measure.pi fun _ : α ↦ Measure.pi fun _ : β ↦ gaussianReal 0 1)
      (univ.pi fun i : α ↦ univ.pi fun j : β ↦ s (i, j)) = _
  rw [Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-- Currying a flat standard Gaussian vector into a matrix preserves the product standard normal
law. -/
lemma measurePreserving_matCurry (α β : Type*) [Fintype α] [Fintype β] :
    MeasurePreserving (matUncurryEquiv α β).symm (stdGauss (α × β)) (stdGaussMat α β) :=
  (measurePreserving_matUncurry α β).symm (matUncurryEquiv α β)

/-- Splitting a sum index type into a product preserves `stdGauss`. -/
lemma measurePreserving_sum_stdGauss (α β : Type*) [Fintype α] [Fintype β] :
    MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β ↦ ℝ))
      (stdGauss (α ⊕ β)) ((stdGauss α).prod (stdGauss β)) :=
  measurePreserving_sumPiEquivProdPi (fun _ : α ⊕ β ↦ gaussianReal 0 1)

/-- Reindexing coordinates by an equivalence preserves `stdGauss`. -/
lemma measurePreserving_piCongrLeft_stdGauss {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e) (stdGauss ι) (stdGauss κ) :=
  measurePreserving_piCongrLeft (fun _ : κ ↦ gaussianReal 0 1) e

end BayesEIVR
