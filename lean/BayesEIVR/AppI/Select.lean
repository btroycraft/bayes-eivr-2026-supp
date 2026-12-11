import BayesEIVR.AppC.Identities
import BayesEIVR.AppI.Wish
import BayesEIVR.MeasSelect

/-!
# Appendix I: Design law, column splitting, and Borel measurable selection of `β⋆`

Paper: Appendix I, Subsections `appI:sec:setting` and `appI:sec:design` (before Lemma
`appI:lem:design`: "The pseudo-true coefficient `β⋆` is defined for every realization as a Borel
measurable selection of minimizers of `E₀[J_{S₀}]`, as a function of `X_{0,S₀}`").

Instead of appealing to the measurable maximum theorem (Aliprantis--Border, Theorem 18.19), we
use the shared explicit Borel measurable selection of global minimizers via nested dyadic cubes
(`dyadicSelMin` in `MeasSelect.lean`).

## Main results

* `designLawCols`, `designLaw`: the product i.i.d. `N(0, τ_x² σ²)` law on `Matrix (Fin n) ι ℝ`
  and `Matrix (Fin n) (Fin p) ℝ`.
* `measurePreserving_scaleMat_design`: scaling `V ↦ (τ_x σ) • V` pushes `stdGaussMat` to
  `designLawCols`.
* `designColSplit`, `designColMerge`, `measurePreserving_designColSplit`: splitting a design
  matrix into columns in `S` and columns outside `S` is measure preserving onto the product law.
* `measBetaStar`, `measurable_measBetaStar`, `measBetaStar_isMin`,
  `measBetaStar_eq_betaStar_of_unique`: Borel measurable selection of minimizers of
  `E₀[J_{S₀}]` as a function of `X_{0,S₀}`, agreeing with `Scales.betaStar` whenever the
  minimizer is unique.
* `measQStar`, `measScoreBias`: `q⋆` and `L_j` evaluated at `measBetaStar`, measurable and
  agreeing with `Scales.qStar` and `Scales.scoreBias` whenever the minimizer is unique.

## Departures

* The paper invokes Aliprantis--Border Theorem 18.19; we use the shared nested dyadic bisection
  selection `dyadicSelMin` (`MeasSelect.lean`).
-/

open MeasureTheory ProbabilityTheory Real Set Matrix Filter Topology
open scoped NNReal

namespace BayesEIVR.AppI

/-! ### The design law, scaling, and column splitting -/

section DesignLaw

/-- Product i.i.d. `N(0, v)` law on `Matrix (Fin n) ι ℝ`. -/
noncomputable def iidMatLaw (n : ℕ) (ι : Type*) [Fintype ι] (v : ℝ≥0) :
    Measure (Matrix (Fin n) ι ℝ) :=
  Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 v

instance instIsProbabilityMeasureIidMatLaw (n : ℕ) (ι : Type*) [Fintype ι] (v : ℝ≥0) :
    IsProbabilityMeasure (iidMatLaw n ι v) :=
  inferInstanceAs <|
    IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 v)

/-- The design law of `X₀` on a column index type `ι`: entries i.i.d. `N(0, τ_x² σ²)`. -/
noncomputable def designLawCols (s : Scales) (n : ℕ) (ι : Type*) [Fintype ι] :
    Measure (Matrix (Fin n) ι ℝ) :=
  iidMatLaw n ι ⟨(s.τx * s.σ) ^ 2, sq_nonneg _⟩

instance instIsProbabilityMeasureDesignLawCols (s : Scales) (n : ℕ) (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (designLawCols s n ι) :=
  instIsProbabilityMeasureIidMatLaw n ι _

/-- The design law of `X₀ ∈ ℝ^{n × p}`: entries i.i.d. `N(0, τ_x² σ²)`. -/
noncomputable abbrev designLaw (s : Scales) (n p : ℕ) : Measure (Matrix (Fin n) (Fin p) ℝ) :=
  designLawCols s n (Fin p)

/-- Flattening preserves `iidMatLaw`. -/
lemma measurePreserving_matUncurry_iid (n : ℕ) (ι : Type*) [Fintype ι] (v : ℝ≥0) :
    MeasurePreserving (matUncurryEquiv (Fin n) ι) (iidMatLaw n ι v)
      (Measure.pi fun _ : Fin n × ι ↦ gaussianReal 0 v) := by
  refine ⟨(matUncurryEquiv (Fin n) ι).measurable, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hS : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  rw [Measure.map_apply (matUncurryEquiv (Fin n) ι).measurable hS]
  have hpre : (matUncurryEquiv (Fin n) ι) ⁻¹' (univ.pi s) =
      univ.pi fun i : Fin n ↦ univ.pi fun j : ι ↦ s (i, j) := by
    ext A
    simp only [mem_preimage]
    exact ⟨fun h i _ j _ ↦ h (i, j) (mem_univ _), fun h q _ ↦ h q.1 (mem_univ _) q.2 (mem_univ _)⟩
  rw [hpre]
  change (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 v)
      (univ.pi fun i : Fin n ↦ univ.pi fun j : ι ↦ s (i, j)) = _
  rw [Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-- Scaling `N(0, 1)` by `c` gives `N(0, c²)`. -/
lemma gaussianReal_map_mul_left (c : ℝ) :
    (gaussianReal 0 1).map (fun x : ℝ ↦ c * x) = gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩ := by
  set v : ℝ≥0 := ⟨c ^ 2, sq_nonneg c⟩
  have hv : (v : ℝ) = c ^ 2 := rfl
  have : IsProbabilityMeasure (gaussianReal 0 v) := inferInstance
  have : IsFiniteMeasure (gaussianReal 0 v) := inferInstance
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const.mul measurable_id
  have : IsProbabilityMeasure ((gaussianReal 0 1).map (fun x : ℝ ↦ c * x)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsFiniteMeasure ((gaussianReal 0 1).map (fun x : ℝ ↦ c * x)) := inferInstance
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, charFun_gaussianReal, integral_map hm.aemeasurable (by fun_prop)]
  have h : (fun x : ℝ ↦ Complex.exp (↑t * ↑(c * x) * Complex.I)) =
      fun x : ℝ ↦ Complex.exp (↑(t * c) * ↑x * Complex.I) := by
    ext x; push_cast; congr 1; ring
  rw [h, ← charFun_apply_real, charFun_gaussianReal, hv]
  push_cast
  congr 1
  ring

/-- Scaling an i.i.d. `N(0, 1)` matrix `V` by `c` gives `iidMatLaw n ι c²`. -/
lemma measurePreserving_scaleMat (n : ℕ) (ι : Type*) [Fintype ι] (c : ℝ) :
    MeasurePreserving (fun V : Matrix (Fin n) ι ℝ ↦ c • V)
      (stdGaussMat (Fin n) ι) (iidMatLaw n ι ⟨c ^ 2, sq_nonneg c⟩) := by
  set v : ℝ≥0 := ⟨c ^ 2, sq_nonneg c⟩
  have : IsProbabilityMeasure (gaussianReal 0 v) := inferInstance
  have h1 := measurePreserving_matUncurry (Fin n) ι
  have h2 : MeasurePreserving (fun z : Fin n × ι → ℝ ↦ fun q ↦ c * z q)
      (stdGauss (Fin n × ι))
      (Measure.pi fun _ : Fin n × ι ↦ gaussianReal 0 v) :=
    measurePreserving_pi _ _ fun _ ↦
      ⟨measurable_const.mul measurable_id, gaussianReal_map_mul_left c⟩
  have h3 := (measurePreserving_matUncurry_iid n ι v).symm (matUncurryEquiv (Fin n) ι)
  have hcomp := h3.comp (h2.comp h1)
  convert hcomp using 1
  ext V i j; rfl

/-- Scaling an i.i.d. `N(0, 1)` matrix `V` by `τ_x σ` gives `designLawCols s n ι`. -/
lemma measurePreserving_scaleMat_design (s : Scales) (n : ℕ) (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun V : Matrix (Fin n) ι ℝ ↦ (s.τx * s.σ) • V)
      (stdGaussMat (Fin n) ι) (designLawCols s n ι) :=
  measurePreserving_scaleMat n ι (s.τx * s.σ)

/-- Splitting a matrix `X ∈ ℝ^{n × p}` into columns in `S` and columns outside `S`. -/
def designColSplit {n p : ℕ} (S : Finset (Fin p)) (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) S ℝ × Matrix (Fin n) {j : Fin p // j ∉ S} ℝ :=
  (fun i j ↦ X i j.1, fun i j ↦ X i j.1)

/-- Merging columns in `S` and columns outside `S` back into a matrix `X ∈ ℝ^{n × p}`. -/
def designColMerge {n p : ℕ} (S : Finset (Fin p))
    (z : Matrix (Fin n) S ℝ × Matrix (Fin n) {j : Fin p // j ∉ S} ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  fun i j ↦ if h : j ∈ S then z.1 i ⟨j, h⟩ else z.2 i ⟨j, h⟩

lemma designColMerge_split {n p : ℕ} (S : Finset (Fin p)) (X : Matrix (Fin n) (Fin p) ℝ) :
    designColMerge S (designColSplit S X) = X := by
  ext i j
  simp only [designColMerge, designColSplit]
  split_ifs <;> rfl

lemma designColSplit_merge {n p : ℕ} (S : Finset (Fin p))
    (z : Matrix (Fin n) S ℝ × Matrix (Fin n) {j : Fin p // j ∉ S} ℝ) :
    designColSplit S (designColMerge S z) = z := by
  ext i j
  · simp [designColSplit, designColMerge]
  · simp [designColSplit, designColMerge, j.2]

/-- Measurable equivalence splitting a matrix by column membership in `S`. -/
def designColSplitEquiv {n p : ℕ} (S : Finset (Fin p)) :
    Matrix (Fin n) (Fin p) ℝ ≃ᵐ
      Matrix (Fin n) S ℝ × Matrix (Fin n) {j : Fin p // j ∉ S} ℝ where
  toFun := designColSplit S
  invFun := designColMerge S
  left_inv := designColMerge_split S
  right_inv := designColSplit_merge S
  measurable_toFun := by
    change Measurable (designColSplit (n := n) S)
    exact (Matrix.measurable_iff.mpr fun (i : Fin n) (j : S) ↦
        Matrix.measurable_apply (i := i) (j := j.1)).prodMk
      (Matrix.measurable_iff.mpr fun (i : Fin n) (j : {j : Fin p // j ∉ S}) ↦
        Matrix.measurable_apply (i := i) (j := j.1))
  measurable_invFun := by
    change Measurable (designColMerge (n := n) S)
    refine Matrix.measurable_iff.mpr fun i j ↦ ?_
    by_cases h : j ∈ S
    · have e : (fun z : Matrix (Fin n) S ℝ × Matrix (Fin n) {j : Fin p // j ∉ S} ℝ ↦
          designColMerge S z i j) = fun z ↦ z.1 i ⟨j, h⟩ := by
        ext z; simp [designColMerge, h]
      rw [e]
      exact (Matrix.measurable_apply (i := i) (j := (⟨j, h⟩ : S))).comp measurable_fst
    · have e : (fun z : Matrix (Fin n) S ℝ × Matrix (Fin n) {j : Fin p // j ∉ S} ℝ ↦
          designColMerge S z i j) = fun z ↦ z.2 i ⟨j, h⟩ := by
        ext z; simp [designColMerge, h]
      rw [e]
      exact (Matrix.measurable_apply (i := i) (j := (⟨j, h⟩ : {j : Fin p // j ∉ S}))).comp
        measurable_snd

/-- Splitting columns of an `iidMatLaw` matrix into `S` and `Sᶜ` is measure preserving onto the
product of the two block laws. -/
lemma measurePreserving_designColSplit_iid {n p : ℕ} (S : Finset (Fin p)) (v : ℝ≥0) :
    MeasurePreserving (designColSplitEquiv (n := n) S) (iidMatLaw n (Fin p) v)
      ((iidMatLaw n S v).prod (iidMatLaw n {j : Fin p // j ∉ S} v)) := by
  set pred : Fin n × Fin p → Prop := fun q ↦ q.2 ∈ S
  let e1 : {q : Fin n × Fin p // pred q} ≃ Fin n × S :=
    { toFun := fun q ↦ (q.1.1, ⟨q.1.2, q.2⟩)
      invFun := fun r ↦ ⟨(r.1, r.2.1), r.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  let e2 : {q : Fin n × Fin p // ¬ pred q} ≃ Fin n × {j : Fin p // j ∉ S} :=
    { toFun := fun q ↦ (q.1.1, ⟨q.1.2, q.2⟩)
      invFun := fun r ↦ ⟨(r.1, r.2.1), r.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have h1 := measurePreserving_matUncurry_iid n (Fin p) v
  have h2 := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin n × Fin p ↦ gaussianReal 0 v) pred
  have h3a := measurePreserving_piCongrLeft (fun _ : Fin n × S ↦ gaussianReal 0 v) e1
  have h3b := measurePreserving_piCongrLeft
    (fun _ : Fin n × {j : Fin p // j ∉ S} ↦ gaussianReal 0 v) e2
  have h4a := (measurePreserving_matUncurry_iid n S v).symm (matUncurryEquiv (Fin n) S)
  have h4b := (measurePreserving_matUncurry_iid n {j : Fin p // j ∉ S} v).symm
    (matUncurryEquiv (Fin n) {j : Fin p // j ∉ S})
  have hcomp := ((h4a.comp h3a).prod (h4b.comp h3b)).comp (h2.comp h1)
  have hfn : (designColSplitEquiv (n := n) S : Matrix (Fin n) (Fin p) ℝ → _) =
      Prod.map
        ((matUncurryEquiv (Fin n) S).symm ∘
          MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e1)
        ((matUncurryEquiv (Fin n) {j : Fin p // j ∉ S}).symm ∘
          MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e2) ∘
        MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) pred ∘
        matUncurryEquiv (Fin n) (Fin p) := by
    funext X
    refine Prod.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_)
    · change X i j.1 =
        (Equiv.piCongrLeft (fun _ ↦ ℝ) e1
          (fun q : {q : Fin n × Fin p // pred q} ↦ X q.1.1 q.1.2)) (i, j)
      rw [show (i, j) = e1 ⟨(i, j.1), j.2⟩ by rfl]
      simp only [Equiv.piCongrLeft_apply_apply]
    · change X i j.1 =
        (Equiv.piCongrLeft (fun _ ↦ ℝ) e2
          (fun q : {q : Fin n × Fin p // ¬ pred q} ↦ X q.1.1 q.1.2)) (i, j)
      rw [show (i, j) = e2 ⟨(i, j.1), j.2⟩ by rfl]
      simp only [Equiv.piCongrLeft_apply_apply]
  rw [hfn]
  exact hcomp

/-- Column-split measure preservation for `designLaw`. -/
lemma measurePreserving_designColSplit (s : Scales) {n p : ℕ} (S : Finset (Fin p)) :
    MeasurePreserving (designColSplitEquiv (n := n) S) (designLaw s n p)
      ((designLawCols s n S).prod (designLawCols s n {j : Fin p // j ∉ S})) :=
  measurePreserving_designColSplit_iid S ⟨(s.τx * s.σ) ^ 2, sq_nonneg _⟩

end DesignLaw

/-! ### Borel measurable pseudo-true coefficient `measBetaStar` -/

section MeasBetaStar

variable (s : Scales) {n p : ℕ}

/-- The true support `S₀ = {j : β₀ⱼ ≠ 0}` as a function of `β₀`. -/
noncomputable abbrev suppOf (β0 : Fin p → ℝ) : Finset (Fin p) :=
  Finset.univ.filter (β0 · ≠ 0)

/-- The population criterion `E₀[J_{S₀}](b)` expressed directly as a function of the active-column
submatrix `XS : Fin n → S₀ → ℝ` and `b : S₀ → ℝ`. -/
noncomputable def popJS0 (β0 : Fin p → ℝ) (XS : Fin n → suppOf β0 → ℝ) (b : suppOf β0 → ℝ) : ℝ :=
  let S0 := suppOf β0
  let r : ℝ := 1 +
    (∑ i : Fin n, (∑ j : S0, XS i j * (β0 j.1 - s.α * b j)) ^ 2) / (n * s.σ ^ 2) +
    s.α * s.ω * sqNorm b
  Real.log (s.v b) / 2 + r / (2 * s.v b) + sqNorm b / (2 * n * s.σ ^ 2 * s.τβ ^ 2)

/-- `popJS0` agrees with `Scales.popJ` on `S₀` for every design matrix `X` (`n ≥ 1`). -/
lemma popJS0_eq_popJ (hn : 0 < n) (β0 : Fin p → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (b : suppOf β0 → ℝ) :
    popJS0 s β0 (colSubmatrix X (suppOf β0)) b = s.popJ ⟨X, β0⟩ (suppOf β0) b := by
  let θ : Truth n p := ⟨X, β0⟩
  have hS0 : θ.supp = suppOf β0 := rfl
  rw [Scales.popJ, s.E0_J_U θ hn (suppOf β0) b]
  have hr : s.popr θ (suppOf β0) b =
      1 + (∑ i : Fin n, (∑ j : suppOf β0, X i j.1 * (β0 j.1 - s.α * b j)) ^ 2) /
          (n * s.σ ^ 2) + s.α * s.ω * sqNorm b := by
    have hpeq := s.popr_eq θ (U := suppOf β0) (by rw [hS0]) b
    rw [hpeq]
    congr 2
    let u : suppOf β0 → ℝ := restr (suppOf β0) β0 - s.α • b
    have hu : ∀ j : suppOf β0, u j = β0 j.1 - s.α * b j := fun j ↦ by
      simp [u, restr]
    have hquad : u ⬝ᵥ (θ.Gblk s (suppOf β0) (suppOf β0) *ᵥ u) =
        sqNorm (θ.X0 *ᵥ extZero u) / (n * s.σ ^ 2) := by
      have h1 : ∀ j ∉ suppOf β0, extZero u j = 0 := fun j hj ↦ extZero_of_not_mem u hj
      have h2 := quad_restr (θ.G s) h1
      rw [restr_extZero] at h2
      rw [Truth.Gblk, h2, θ.dot_G_eq s (extZero u)]
    rw [hquad]
    congr 1
    unfold sqNorm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp only [mulVec, dotProduct, θ]
    rw [← sum_subtype_of_zero (U := suppOf β0) (f := fun j ↦ X i j * extZero u j)
      (fun j hj ↦ by simp [extZero_of_not_mem u hj])]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [extZero_coe, hu]
  simp only [popJS0, colSubmatrix, submatrix_apply, id_eq, hr]

/-- `popJS0` is jointly continuous in `(XS, b)`. -/
lemma continuous_popJS0 (β0 : Fin p → ℝ) :
    Continuous (Function.uncurry (popJS0 s (n := n) β0)) := by
  have hv : Continuous fun z : (Fin n → suppOf β0 → ℝ) × (suppOf β0 → ℝ) ↦ s.v z.2 := by
    unfold Scales.v sqNorm; fun_prop
  have hvne : ∀ z : (Fin n → suppOf β0 → ℝ) × (suppOf β0 → ℝ), s.v z.2 ≠ 0 :=
    fun z ↦ (s.v_pos z.2).ne'
  have hr : Continuous fun z : (Fin n → suppOf β0 → ℝ) × (suppOf β0 → ℝ) ↦
      1 + (∑ i : Fin n, (∑ j : suppOf β0, z.1 i j * (β0 j.1 - s.α * z.2 j)) ^ 2) /
          (n * s.σ ^ 2) + s.α * s.ω * sqNorm z.2 := by
    unfold sqNorm; fun_prop
  have hsq : Continuous fun z : (Fin n → suppOf β0 → ℝ) × (suppOf β0 → ℝ) ↦
      sqNorm z.2 / (2 * n * s.σ ^ 2 * s.τβ ^ 2) := by
    unfold sqNorm; fun_prop
  change Continuous fun z : (Fin n → suppOf β0 → ℝ) × (suppOf β0 → ℝ) ↦
    Real.log (s.v z.2) / 2 +
      (1 + (∑ i : Fin n, (∑ j : suppOf β0, z.1 i j * (β0 j.1 - s.α * z.2 j)) ^ 2) /
          (n * s.σ ^ 2) + s.α * s.ω * sqNorm z.2) / (2 * s.v z.2) +
      sqNorm z.2 / (2 * n * s.σ ^ 2 * s.τβ ^ 2)
  refine ((hv.log hvne).div_const 2 |>.add ?_).add hsq
  exact hr.div (continuous_const.mul hv) fun z ↦ by have := s.v_pos z.2; positivity

/-- For `n ≥ 1`, `popJS0 s β0 XS` attains a global minimum for every `XS`. -/
lemma exists_popJS0_min (hn : 0 < n) (β0 : Fin p → ℝ) (XS : Fin n → suppOf β0 → ℝ) :
    ∃ b : suppOf β0 → ℝ, ∀ b', popJS0 s β0 XS b ≤ popJS0 s β0 XS b' := by
  let X : Matrix (Fin n) (Fin p) ℝ :=
    fun i j ↦ if h : j ∈ suppOf β0 then XS i ⟨j, h⟩ else 0
  have hcol : colSubmatrix X (suppOf β0) = XS := by
    ext i j
    have hj : j.1 ∈ suppOf β0 := j.2
    change (if h : j.1 ∈ suppOf β0 then XS i ⟨j.1, h⟩ else 0) = XS i j
    rw [dite_eq_left hj]
  obtain ⟨b, hb⟩ := s.exists_popJ_min ⟨X, β0⟩ hn (suppOf β0)
  refine ⟨b, fun b' ↦ ?_⟩
  rw [← hcol, popJS0_eq_popJ s hn β0 X b, popJS0_eq_popJ s hn β0 X b']
  exact hb b'

/-- Borel measurable selection of global minimizers of `E₀[J_{S₀}]` as a function of the
active-column submatrix `XS ∈ ℝ^{n × S₀}`. -/
noncomputable def measBetaStar (β0 : Fin p → ℝ) (XS : Matrix (Fin n) (suppOf β0) ℝ) :
    suppOf β0 → ℝ :=
  dyadicSelMin (popJS0 s (n := n) β0 XS)

/-- `measBetaStar` is Borel measurable as a function of `XS`.

Status: proved. -/
theorem measurable_measBetaStar (β0 : Fin p → ℝ) :
    Measurable (measBetaStar s (n := n) β0) := by
  have hcast : Measurable (fun XS : Matrix (Fin n) (suppOf β0) ℝ ↦
      (XS : Fin n → suppOf β0 → ℝ)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      Matrix.measurable_apply (i := i) (j := j)
  exact (measurable_dyadicSelMin (continuous_popJS0 s β0)).comp hcast

/-- For `n ≥ 1`, `measBetaStar` is a global minimizer of `E₀[J_{S₀}]`.

Status: proved. -/
theorem measBetaStar_isMin (hn : 0 < n) (β0 : Fin p → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (b' : suppOf β0 → ℝ) :
    s.popJ ⟨X, β0⟩ (suppOf β0) (measBetaStar s β0 (colSubmatrix X (suppOf β0))) ≤
      s.popJ ⟨X, β0⟩ (suppOf β0) b' := by
  unfold measBetaStar
  rw [← popJS0_eq_popJ s hn β0 X, ← popJS0_eq_popJ s hn β0 X]
  have hcont : Continuous (popJS0 s β0 (colSubmatrix X (suppOf β0))) := by
    have h : ∀ (F : (Fin n → suppOf β0 → ℝ) → (suppOf β0 → ℝ) → ℝ),
        Continuous (Function.uncurry F) → ∀ XS, Continuous (F XS) :=
      fun _ hF _ ↦ hF.comp (continuous_const.prodMk continuous_id)
    exact h _ (continuous_popJS0 s β0) (colSubmatrix X (suppOf β0))
  exact dyadicSelMin_isMin hcont (exists_popJS0_min s hn β0 _) b'

/-- Whenever `E₀[J_{S₀}]` has a unique global minimizer, `measBetaStar` equals `Scales.betaStar`.

Status: proved. -/
theorem measBetaStar_eq_betaStar_of_unique (hn : 0 < n) (β0 : Fin p → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ)
    (huniq : ∀ b', (∀ b, s.popJ ⟨X, β0⟩ (suppOf β0) b' ≤ s.popJ ⟨X, β0⟩ (suppOf β0) b) →
      b' = s.betaStar ⟨X, β0⟩) :
    measBetaStar s β0 (colSubmatrix X (suppOf β0)) = s.betaStar ⟨X, β0⟩ :=
  huniq _ (measBetaStar_isMin s hn β0 X)

/-- `q⋆` evaluated at `measBetaStar`, as a function of `XS ∈ ℝ^{n × S₀}`. -/
noncomputable def measQStar (β0 : Fin p → ℝ) (XS : Matrix (Fin n) (suppOf β0) ℝ) : ℝ :=
  (∑ i : Fin n,
    (∑ j : suppOf β0, XS i j * (β0 j.1 - s.α * measBetaStar s β0 XS j)) ^ 2) / (n * s.σ ^ 2)

lemma measQStar_nonneg (β0 : Fin p → ℝ) (XS : Matrix (Fin n) (suppOf β0) ℝ) :
    0 ≤ measQStar s β0 XS := by
  unfold measQStar
  have := s.σ_pos
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)

lemma measurable_measQStar (β0 : Fin p → ℝ) :
    Measurable (measQStar s (n := n) β0) := by
  unfold measQStar
  have hβ := measurable_measBetaStar s (n := n) β0
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).div_const _
  refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).pow_const 2
  have hX : Measurable (fun XS : Matrix (Fin n) (suppOf β0) ℝ ↦ XS i j) :=
    Matrix.measurable_apply (i := i) (j := j)
  have hbj : Measurable (fun XS : Matrix (Fin n) (suppOf β0) ℝ ↦
      β0 j.1 - s.α * measBetaStar s β0 XS j) :=
    measurable_const.sub (measurable_const.mul ((measurable_pi_apply j).comp hβ))
  exact hX.mul hbj

lemma measQStar_eq_qStar (β0 : Fin p → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (heq : measBetaStar s β0 (colSubmatrix X (suppOf β0)) = s.betaStar ⟨X, β0⟩) :
    measQStar s β0 (colSubmatrix X (suppOf β0)) = s.qStar ⟨X, β0⟩ := by
  let θ : Truth n p := ⟨X, β0⟩
  let u : θ.supp → ℝ := restr θ.supp θ.β0 - s.α • s.betaStar θ
  have hu : ∀ j : θ.supp, u j = β0 j.1 - s.α * s.betaStar θ j := fun j ↦ by
    simp [u, restr, θ]
  have hquad : s.qStar θ = sqNorm (θ.X0 *ᵥ extZero u) / (n * s.σ ^ 2) := by
    have h1 : ∀ j ∉ θ.supp, extZero u j = 0 := fun j hj ↦ extZero_of_not_mem u hj
    have h2 := quad_restr (θ.G s) h1
    rw [restr_extZero] at h2
    change u ⬝ᵥ (θ.Gblk s θ.supp θ.supp *ᵥ u) = _
    rw [Truth.Gblk, h2, θ.dot_G_eq s (extZero u)]
  rw [hquad, measQStar, heq]
  congr 1
  unfold sqNorm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  simp only [mulVec, dotProduct, θ, colSubmatrix, submatrix_apply, id_eq]
  rw [← sum_subtype_of_zero (U := θ.supp) (f := fun j ↦ X i j * extZero u j)
    (fun j hj ↦ by simp [extZero_of_not_mem u hj])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : extZero u j.1 = u j := extZero_coe u (⟨j.1, j.2⟩ : θ.supp)
  rw [hj]
  exact congrArg (X i j.1 * ·) (hu ⟨j.1, j.2⟩).symm

/-- The score bias `L_j` evaluated at `measBetaStar`, as a function of `X ∈ ℝ^{n × p}`. -/
noncomputable def measScoreBias (β0 : Fin p → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : ℝ :=
  √(n : ℝ) * ∑ k : suppOf β0,
    (Truth.G s ⟨X, β0⟩ j k.1) *
      (s.α * measBetaStar s β0 (colSubmatrix X (suppOf β0)) k - β0 k.1)

lemma measurable_colSubmatrix (S : Finset (Fin p)) :
    Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ colSubmatrix X S) :=
  Matrix.measurable_iff.mpr fun i j ↦ Matrix.measurable_apply (i := i) (j := j.1)

lemma measurable_measScoreBias (β0 : Fin p → ℝ) (j : Fin p) :
    Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ measScoreBias s β0 X j) := by
  have hβ : Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦
      measBetaStar s β0 (colSubmatrix X (suppOf β0))) :=
    (measurable_measBetaStar s β0).comp (measurable_colSubmatrix _)
  have hterm : ∀ k : suppOf β0, Measurable fun X : Matrix (Fin n) (Fin p) ℝ ↦
      Truth.G s ⟨X, β0⟩ j k.1 *
        (s.α * measBetaStar s β0 (colSubmatrix X (suppOf β0)) k - β0 k.1) := by
    intro k
    have hG : Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ Truth.G s ⟨X, β0⟩ j k.1) := by
      have hGsum : Measurable fun X : Matrix (Fin n) (Fin p) ℝ ↦
          ∑ i : Fin n, X i j * X i k.1 :=
        Finset.measurable_sum Finset.univ fun i _ ↦
          (Matrix.measurable_apply (i := i) (j := j)).mul
            (Matrix.measurable_apply (i := i) (j := k.1))
      simpa only [Truth.G, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        smul_eq_mul] using hGsum.const_mul (1 / ((n : ℝ) * s.σ ^ 2))
    have hb : Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦
        s.α * measBetaStar s β0 (colSubmatrix X (suppOf β0)) k - β0 k.1) :=
      (measurable_const.mul ((measurable_pi_apply k).comp hβ)).sub measurable_const
    exact hG.mul hb
  have hsum : Measurable fun X : Matrix (Fin n) (Fin p) ℝ ↦
      ∑ k : suppOf β0, Truth.G s ⟨X, β0⟩ j k.1 *
        (s.α * measBetaStar s β0 (colSubmatrix X (suppOf β0)) k - β0 k.1) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ hterm k
  exact measurable_const.mul hsum

lemma measScoreBias_eq_scoreBias (β0 : Fin p → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (heq : measBetaStar s β0 (colSubmatrix X (suppOf β0)) = s.betaStar ⟨X, β0⟩) (j : Fin p) :
    measScoreBias s β0 X j = s.scoreBias ⟨X, β0⟩ j := by
  simp only [measScoreBias, Scales.scoreBias, heq]
  rfl

/-- Explicit inner-product form of `measScoreBias`:
`L_j = ∑ᵢ X_{ij} v_i(X_{S₀})` where `∑ᵢ (τ_x σ v_i)² = τ_x² q⋆`. -/
lemma measScoreBias_eq_sum (hn : 0 < n) (β0 : Fin p → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) :
    measScoreBias s β0 X j =
      ∑ i : Fin n, X i j *
        ((∑ k : suppOf β0, X i k.1 *
            (s.α * measBetaStar s β0 (colSubmatrix X (suppOf β0)) k - β0 k.1)) /
          (√(n : ℝ) * s.σ ^ 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have hσ := s.σ_pos
  unfold measScoreBias
  simp only [Truth.G, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
  calc √(n : ℝ) * ∑ k : suppOf β0,
        (1 / (n * s.σ ^ 2) * ∑ i : Fin n, X i j * X i k.1) *
          (s.α * measBetaStar s β0 (colSubmatrix X (suppOf β0)) k - β0 k.1)
      = ∑ k : suppOf β0, ∑ i : Fin n,
          X i j * (X i k.1 *
            (s.α * measBetaStar s β0 (colSubmatrix X (suppOf β0)) k - β0 k.1)) /
          (√(n : ℝ) * s.σ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : √(n : ℝ) / ((n : ℝ) * s.σ ^ 2) = 1 / (√(n : ℝ) * s.σ ^ 2) := by
          field_simp
          rw [Real.sq_sqrt hn'.le]
        calc √(n : ℝ) * (1 / (n * s.σ ^ 2) * (X i j * X i k.1) *
              (s.α * measBetaStar s β0 (colSubmatrix X (suppOf β0)) k - β0 k.1))
            = (√(n : ℝ) / ((n : ℝ) * s.σ ^ 2)) *
                (X i j * (X i k.1 *
                  (s.α * measBetaStar s β0 (colSubmatrix X (suppOf β0)) k - β0 k.1))) := by ring
          _ = _ := by rw [h1]; ring
    _ = ∑ i : Fin n, ∑ k : suppOf β0,
          X i j * (X i k.1 *
            (s.α * measBetaStar s β0 (colSubmatrix X (suppOf β0)) k - β0 k.1)) /
          (√(n : ℝ) * s.σ ^ 2) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]

end MeasBetaStar

end BayesEIVR.AppI
