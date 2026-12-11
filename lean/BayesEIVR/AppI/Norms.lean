import BayesEIVR.AppG.Concentration

/-!
# Appendix I / G: Gaussian matrix norm tails from Gordon's bounds

Paper: Appendix I, Lemma `appG:lem:norms`(b) (Gaussian vector and matrix norms; part (a) is
already proved as `BayesEIVR.GaussConc.gauss_vec_norm_tail`).

## Main results

* `GordonBounds`: hypothesis bundling Gordon's expectation bounds for a `P × d` matrix `A`
  with i.i.d. `N(0, 1)` entries (`E‖A‖_op ≤ √P + √d`, and `√P - √d ≤ E s_min(A)` for `d ≥ 1`).
* `gaussMat_opNorm_tail`, `gaussMat_sMin_tail`, `gaussMat_norms_b`: Lemma `appG:lem:norms`(b),
  combining `GordonBounds` with `GaussConc.gaussMat_opNorm_upper_tail_of_mean_le` and
  `GaussConc.gaussMat_sMin_lower_tail_of_mean_ge` at deviation `t = √(2x)`.
* `gaussMat_opNorm_tail_fintype`, `gaussMat_sMin_tail_fintype`: reindexed forms for arbitrary
  finite index types `α, β`.

## Departures

* `0 < d` is required for the lower-tail `matSMin` bound (and the second conjunct of
  `GordonBounds`), because when `d = 0` the unit sphere in `ℝ⁰` is empty and Lean's `iInf` gives
  `matSMin A = 0`, whereas `√P - √0 = √P > 0` for `P ≥ 1` (so the `matSMin` tail fails at
  `d = 0`, `P ≥ 1`, `0 < x < P / 2`).
-/

open MeasureTheory ProbabilityTheory Real Set Matrix

namespace BayesEIVR.AppI

/-- Gordon's expectation bounds for a `P × d` matrix `A` with independent `N(0, 1)` entries:
`E‖A‖_op ≤ √P + √d` for all `P, d`, and `√P - √d ≤ E s_min(A)` for `d ≥ 1`. Carried as an
explicit hypothesis through all Appendix I results depending on Lemma `appG:lem:norms`(b). -/
def GordonBounds : Prop :=
  ∀ (P d : ℕ),
    (∫ A, GaussConc.matOpNorm A ∂GaussConc.gaussMatLaw (Fin P) (Fin d) ≤
        √(P : ℝ) + √(d : ℝ)) ∧
    (0 < d → √(P : ℝ) - √(d : ℝ) ≤
        ∫ A, GaussConc.matSMin A ∂GaussConc.gaussMatLaw (Fin P) (Fin d))

/-! ### Lemma `appG:lem:norms`(b) on `Fin P × Fin d` -/

/-- Lemma `appG:lem:norms`(b), operator-norm upper tail: if `A ∈ ℝ^{P × d}` has independent
`N(0, 1)` entries and `x ≥ 0`, then `P{‖A‖_op > √P + √d + √(2x)} ≤ e^{-x}`.

Status: proved. -/
theorem gaussMat_opNorm_tail (hG : GordonBounds) (P d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (GaussConc.gaussMatLaw (Fin P) (Fin d)
      {A | √(P : ℝ) + √(d : ℝ) + √(2 * x) < GaussConc.matOpNorm A}).toReal ≤
        Real.exp (-x) := by
  have h := GaussConc.gaussMat_opNorm_upper_tail_of_mean_le (hG P d).1
    (Real.sqrt_nonneg (2 * x))
  have hsq : -(√(2 * x)) ^ 2 / 2 = -x := by
    rw [Real.sq_sqrt (by positivity)]; ring
  rwa [hsq] at h

/-- Lemma `appG:lem:norms`(b), smallest-singular-value lower tail: if `A ∈ ℝ^{P × d}` (`d ≥ 1`)
has independent `N(0, 1)` entries and `x ≥ 0`, then
`P{s_min(A) < √P - √d - √(2x)} ≤ e^{-x}`.

Status: proved. -/
theorem gaussMat_sMin_tail (hG : GordonBounds) (P d : ℕ) (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    (GaussConc.gaussMatLaw (Fin P) (Fin d)
      {A | GaussConc.matSMin A < √(P : ℝ) - √(d : ℝ) - √(2 * x)}).toReal ≤
        Real.exp (-x) := by
  have h := GaussConc.gaussMat_sMin_lower_tail_of_mean_ge ((hG P d).2 hd)
    (Real.sqrt_nonneg (2 * x))
  have hsq : -(√(2 * x)) ^ 2 / 2 = -x := by
    rw [Real.sq_sqrt (by positivity)]; ring
  rwa [hsq] at h

/-- Lemma `appG:lem:norms`(b), stated with `opNormRect A` (`‖A‖_op`) and `√(lamMin (Aᵀ * A))`
(`λ_min(AᵀA)^{1/2}`), matching the paper's notation.

Status: proved. -/
theorem gaussMat_norms_b (hG : GordonBounds) (P d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (GaussConc.gaussMatLaw (Fin P) (Fin d)
      {A | √(P : ℝ) + √(d : ℝ) + √(2 * x) < opNormRect A}).toReal ≤ Real.exp (-x) ∧
    (0 < d → (GaussConc.gaussMatLaw (Fin P) (Fin d)
      {A | √(lamMin (Aᵀ * A)) < √(P : ℝ) - √(d : ℝ) - √(2 * x)}).toReal ≤
        Real.exp (-x)) := by
  refine ⟨?_, fun hd ↦ ?_⟩
  · simpa only [GaussConc.matOpNorm_eq_opNormRect] using gaussMat_opNorm_tail hG P d hx
  · simpa only [GaussConc.matSMin_eq_sqrt_lamMin] using gaussMat_sMin_tail hG P d hd hx

/-! ### Reindexing to arbitrary finite index types -/

section Reindex

variable {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']

/-- Measurable equivalence reindexing the rows and columns of a matrix. -/
def matReindexMeasEquiv (e₁ : α ≃ α') (e₂ : β ≃ β') :
    Matrix α β ℝ ≃ᵐ Matrix α' β' ℝ where
  toFun A := A.submatrix e₁.symm e₂.symm
  invFun B := B.submatrix e₁ e₂
  left_inv A := by ext i j; simp
  right_inv B := by ext i j; simp
  measurable_toFun := Matrix.measurable_iff.mpr fun i j ↦
    Matrix.measurable_apply (i := e₁.symm i) (j := e₂.symm j)
  measurable_invFun := Matrix.measurable_iff.mpr fun i j ↦
    Matrix.measurable_apply (i := e₁ i) (j := e₂ j)

/-- Reindexing rows and columns preserves the i.i.d. `N(0, 1)` matrix law. -/
lemma measurePreserving_matReindex (e₁ : α ≃ α') (e₂ : β ≃ β') :
    MeasurePreserving (matReindexMeasEquiv e₁ e₂)
      (GaussConc.gaussMatLaw α β) (GaussConc.gaussMatLaw α' β') := by
  have h1 := GaussConc.measurePreserving_matUncurry α β
  have h2 := measurePreserving_piCongrLeft (fun _ : α' × β' ↦ gaussianReal 0 1)
    (Equiv.prodCongr e₁ e₂)
  have h3 := (GaussConc.measurePreserving_matUncurry α' β').symm
    (GaussConc.matUncurryEquiv α' β')
  have hcomp := h3.comp (h2.comp h1)
  convert hcomp using 1
  ext A i' j'
  change A (e₁.symm i') (e₂.symm j') =
    (Equiv.piCongrLeft (fun _ ↦ ℝ) (e₁.prodCongr e₂) (Function.uncurry A)) (i', j')
  rw [show (i', j') = (e₁.prodCongr e₂) (e₁.symm i', e₂.symm j') by simp]
  simp only [Equiv.piCongrLeft_apply_apply, Function.uncurry]

private lemma sqNorm_comp_equiv (e : β ≃ β') (u : β' → ℝ) :
    sqNorm (u ∘ e) = sqNorm u := by
  unfold sqNorm
  exact Fintype.sum_equiv e (fun j ↦ (u (e j)) ^ 2) (fun j' ↦ u j' ^ 2) fun _ ↦ rfl

private lemma sqNorm_submatrix_mulVec (e₁ : α ≃ α') (e₂ : β ≃ β')
    (A : Matrix α β ℝ) (u : β' → ℝ) :
    sqNorm (A.submatrix e₁.symm e₂.symm *ᵥ u) = sqNorm (A *ᵥ (u ∘ e₂)) := by
  have hmul : ∀ i' : α',
      (A.submatrix e₁.symm e₂.symm *ᵥ u) i' = (A *ᵥ (u ∘ e₂)) (e₁.symm i') := by
    intro i'
    simp only [mulVec, dotProduct, submatrix_apply]
    exact (Fintype.sum_equiv e₂ (fun j ↦ A (e₁.symm i') j * u (e₂ j))
      (fun j' ↦ A (e₁.symm i') (e₂.symm j') * u j')
      (fun j ↦ by simp)).symm
  unfold sqNorm
  simp_rw [hmul]
  exact Fintype.sum_equiv e₁.symm
    (fun i' ↦ ((A *ᵥ (u ∘ e₂)) (e₁.symm i')) ^ 2)
    (fun i ↦ ((A *ᵥ (u ∘ e₂)) i) ^ 2) fun _ ↦ rfl

/-- Reindexing preserves `matOpNorm`. -/
lemma matOpNorm_submatrix (e₁ : α ≃ α') (e₂ : β ≃ β') (A : Matrix α β ℝ) :
    GaussConc.matOpNorm (A.submatrix e₁.symm e₂.symm) = GaussConc.matOpNorm A := by
  unfold GaussConc.matOpNorm
  let eqv : {u : β' → ℝ // sqNorm u = 1} ≃ {v : β → ℝ // sqNorm v = 1} :=
    { toFun := fun u ↦ ⟨u.1 ∘ e₂, by rw [sqNorm_comp_equiv, u.2]⟩
      invFun := fun v ↦ ⟨v.1 ∘ e₂.symm, by
        have := sqNorm_comp_equiv e₂.symm v.1
        rw [this, v.2]⟩
      left_inv := fun u ↦ Subtype.ext (by ext j'; simp)
      right_inv := fun v ↦ Subtype.ext (by ext j; simp) }
  exact eqv.iSup_congr fun u ↦ by rw [sqNorm_submatrix_mulVec]; rfl

/-- Reindexing preserves `matSMin`. -/
lemma matSMin_submatrix (e₁ : α ≃ α') (e₂ : β ≃ β') (A : Matrix α β ℝ) :
    GaussConc.matSMin (A.submatrix e₁.symm e₂.symm) = GaussConc.matSMin A := by
  unfold GaussConc.matSMin
  let eqv : {u : β' → ℝ // sqNorm u = 1} ≃ {v : β → ℝ // sqNorm v = 1} :=
    { toFun := fun u ↦ ⟨u.1 ∘ e₂, by rw [sqNorm_comp_equiv, u.2]⟩
      invFun := fun v ↦ ⟨v.1 ∘ e₂.symm, by
        have := sqNorm_comp_equiv e₂.symm v.1
        rw [this, v.2]⟩
      left_inv := fun u ↦ Subtype.ext (by ext j'; simp)
      right_inv := fun v ↦ Subtype.ext (by ext j; simp) }
  exact eqv.iInf_congr fun u ↦ by rw [sqNorm_submatrix_mulVec]; rfl

/-- Measurability of `matOpNorm` on `Matrix α β ℝ`. -/
lemma measurable_matOpNorm : Measurable (GaussConc.matOpNorm (α := α) (β := β)) := by
  set e := GaussConc.matUncurryEquiv α β
  have hcG : Continuous (fun z : α × β → ℝ ↦ GaussConc.matOpNorm (e.symm z)) :=
    GaussConc.continuous_of_euclid_lipschitz zero_le_one fun u v ↦ by
      have h := GaussConc.matOpNorm_lipschitz (e.symm u) (e.symm v)
      rw [GaussConc.frobSqNorm_eq_sqNorm_uncurry] at h
      have hsub : Function.uncurry (e.symm u - e.symm v) = u - v := by
        ext ⟨i, j⟩; rfl
      rw [hsub] at h
      simpa using h
  have hcomp : GaussConc.matOpNorm = (fun z ↦ GaussConc.matOpNorm (e.symm z)) ∘ e := by
    ext A; simp [e]
  rw [hcomp]
  exact hcG.measurable.comp e.measurable

/-- Measurability of `matSMin` on `Matrix α β ℝ`. -/
lemma measurable_matSMin : Measurable (GaussConc.matSMin (α := α) (β := β)) := by
  set e := GaussConc.matUncurryEquiv α β
  have hcG : Continuous (fun z : α × β → ℝ ↦ GaussConc.matSMin (e.symm z)) :=
    GaussConc.continuous_of_euclid_lipschitz zero_le_one fun u v ↦ by
      have h := GaussConc.matSMin_lipschitz (e.symm u) (e.symm v)
      rw [GaussConc.frobSqNorm_eq_sqNorm_uncurry] at h
      have hsub : Function.uncurry (e.symm u - e.symm v) = u - v := by
        ext ⟨i, j⟩; rfl
      rw [hsub] at h
      simpa using h
  have hcomp : GaussConc.matSMin = (fun z ↦ GaussConc.matSMin (e.symm z)) ∘ e := by
    ext A; simp [e]
  rw [hcomp]
  exact hcG.measurable.comp e.measurable

/-- Operator-norm upper tail of Lemma `appG:lem:norms`(b) for arbitrary finite index types.

Status: proved. -/
theorem gaussMat_opNorm_tail_fintype (hG : GordonBounds) (α β : Type*) [Fintype α] [Fintype β]
    {x : ℝ} (hx : 0 ≤ x) :
    (GaussConc.gaussMatLaw α β
      {A | √(Fintype.card α : ℝ) + √(Fintype.card β : ℝ) + √(2 * x) <
        GaussConc.matOpNorm A}).toReal ≤ Real.exp (-x) := by
  let e₁ := Fintype.equivFin α
  let e₂ := Fintype.equivFin β
  have hmp := measurePreserving_matReindex e₁ e₂
  set S : Set (Matrix (Fin (Fintype.card α)) (Fin (Fintype.card β)) ℝ) :=
    {B | √(Fintype.card α : ℝ) + √(Fintype.card β : ℝ) + √(2 * x) <
      GaussConc.matOpNorm B}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const measurable_matOpNorm
  have hpre : {A : Matrix α β ℝ |
      √(Fintype.card α : ℝ) + √(Fintype.card β : ℝ) + √(2 * x) <
        GaussConc.matOpNorm A} =
      (matReindexMeasEquiv e₁ e₂) ⁻¹' S := by
    ext A
    simp only [mem_ofPred_eq, mem_preimage, S, matReindexMeasEquiv, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk, matOpNorm_submatrix]
  rw [hpre, hmp.measure_preimage hSm.nullMeasurableSet]
  exact gaussMat_opNorm_tail hG (Fintype.card α) (Fintype.card β) hx

/-- Smallest-singular-value lower tail of Lemma `appG:lem:norms`(b) for arbitrary finite index
types (`0 < Fintype.card β`).

Status: proved. -/
theorem gaussMat_sMin_tail_fintype (hG : GordonBounds) (α β : Type*) [Fintype α] [Fintype β]
    (hβ : 0 < Fintype.card β) {x : ℝ} (hx : 0 ≤ x) :
    (GaussConc.gaussMatLaw α β
      {A | GaussConc.matSMin A <
        √(Fintype.card α : ℝ) - √(Fintype.card β : ℝ) - √(2 * x)}).toReal ≤
        Real.exp (-x) := by
  let e₁ := Fintype.equivFin α
  let e₂ := Fintype.equivFin β
  have hmp := measurePreserving_matReindex e₁ e₂
  set S : Set (Matrix (Fin (Fintype.card α)) (Fin (Fintype.card β)) ℝ) :=
    {B | GaussConc.matSMin B <
      √(Fintype.card α : ℝ) - √(Fintype.card β : ℝ) - √(2 * x)}
  have hSm : MeasurableSet S := measurableSet_lt measurable_matSMin measurable_const
  have hpre : {A : Matrix α β ℝ |
      GaussConc.matSMin A < √(Fintype.card α : ℝ) - √(Fintype.card β : ℝ) - √(2 * x)} =
      (matReindexMeasEquiv e₁ e₂) ⁻¹' S := by
    ext A
    simp only [mem_ofPred_eq, mem_preimage, S, matReindexMeasEquiv, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk, matSMin_submatrix]
  rw [hpre, hmp.measure_preimage hSm.nullMeasurableSet]
  exact gaussMat_sMin_tail hG (Fintype.card α) (Fintype.card β) hβ hx

end Reindex

end BayesEIVR.AppI
