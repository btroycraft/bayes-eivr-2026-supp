import BayesEIVR.AppB.Quad

/-!
# Gaussian laws of orthogonal linear forms

Paper: Appendix E, Lemma `appE:lem:decomp` (Gaussian part of the true-model fit), proof of (b)
and (c): the generic Gaussian facts behind the exact laws.

- `sum_sq_comb_orth`: `∑ₖ (∑ᵢ tᵢ Wᵢₖ)² = ∑ᵢ tᵢ² dᵢ` for orthogonal rows with `‖Wᵢ‖² = dᵢ`.
- `integral_cexp_pi_var`: the characteristic function of a linear form under
  `⊗ᵢ N(0, dᵢ)`.
- `map_orthRows_noise`, `map_orthRows_pi`: linear forms of the noise (resp. of a standard
  Gaussian vector) with orthogonal coefficient rows of squared norms `dᵢ` are independent
  `N(0, dᵢ)`; this generalizes `map_orth_noise` to an arbitrary finite index set and to
  orthogonal (not only orthonormal) rows.
- `map_lin_pi`: a linear form `∑ᵢ cᵢ xᵢ` under `⊗ᵢ N(0, dᵢ)` has law `N(0, ∑ᵢ cᵢ² dᵢ)`.
- `IsCentGauss μ C`: the representation of `N(0, C)` on `ℝ^ι` used in `appE:lem:decomp`(b):
  every linear functional `x ↦ tᵀx` has law `N(0, tᵀCt)` under `μ`. For a probability measure
  this determines `μ` (Cramér–Wold; `IsCentGauss.ext`), so it is the law `N(0, C)`.
  `isCentGauss_map_mulVec`: the image of `N(0, I)` under `x ↦ Fx` is `N(0, FFᵀ)`.

Status: proved. No departures (these are standard facts proved here).
-/

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped NNReal

namespace BayesEIVR

section OrthRows

/-- Orthogonal rows: `∑ₖ (∑ᵢ tᵢ Wᵢₖ)² = ∑ᵢ tᵢ² dᵢ` when `∑ₖ Wᵢₖ Wᵢ'ₖ = δᵢᵢ' dᵢ`. -/
lemma sum_sq_comb_orth {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (W : ι → κ → ℝ)
    (d : ι → ℝ) (hW : ∀ i i', ∑ k, W i k * W i' k = if i = i' then d i else 0) (t : ι → ℝ) :
    ∑ k, (∑ i, t i * W i k) ^ 2 = ∑ i, t i ^ 2 * d i := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc _ = ∑ y, ∑ i, t y * t i * ∑ x, W y x * W i x := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ = _ := by simp [hW]

lemma orthRows_diag_nonneg {ι κ : Type*} [Fintype κ] [DecidableEq ι] {W : ι → κ → ℝ}
    {d : ι → ℝ} (hW : ∀ i i', ∑ k, W i k * W i' k = if i = i' then d i else 0) (i : ι) :
    0 ≤ d i := by
  have h := hW i i
  simp only [ite_true] at h
  rw [← h]
  exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _

/-- The characteristic function of a linear form under `⊗ᵢ N(0, dᵢ)`:
`E exp(i ∑ᵢ cᵢ xᵢ) = exp(-∑ᵢ cᵢ² dᵢ/2)`. -/
lemma integral_cexp_pi_var {ι : Type*} [Fintype ι] (d : ι → ℝ≥0) (c : ι → ℝ) :
    ∫ x, cexp ((∑ i, c i * x i : ℝ) * I) ∂Measure.pi (fun i ↦ gaussianReal 0 (d i)) =
      cexp (-((∑ i, c i ^ 2 * d i : ℝ) : ℂ) / 2) := by
  have h : ∀ x : ι → ℝ, cexp ((∑ i, c i * x i : ℝ) * I) = ∏ i, cexp ((c i * x i : ℝ) * I) := by
    intro x; rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.sum_mul]
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod (f := fun i (y : ℝ) ↦ cexp ((c i * y : ℝ) * I))]
  have h2 : ∀ i, ∫ y, cexp ((c i * y : ℝ) * I) ∂gaussianReal 0 (d i) =
      cexp (-((c i ^ 2 * d i : ℝ) : ℂ) / 2) := by
    intro i
    have := charFun_gaussianReal (μ := 0) (v := d i) (c i)
    rw [charFun_apply_real] at this
    push_cast at this ⊢
    rw [this]; congr 1; ring
  simp_rw [h2, ← Complex.exp_sum]
  congr 1; push_cast; rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]; simp [neg_div]

variable {n p : ℕ}

/-- Linear forms of the noise with orthogonal coefficient rows `Wᵢ`, `‖Wᵢ‖² = dᵢ`, are
independent `N(0, dᵢ)`.

Status: proved. -/
theorem map_orthRows_noise {ι : Type*} [Fintype ι] [DecidableEq ι] (W : ι → NIdx n p → ℝ)
    (d : ι → ℝ) (hW : ∀ i i', ∑ k, W i k * W i' k = if i = i' then d i else 0) :
    (noiseLaw n p).map (fun ω i ↦ ∑ k, W i k * noiseCoord k ω) =
      Measure.pi fun i ↦ gaussianReal 0 (d i).toNNReal := by
  have hm : Measurable fun ω : Noise n p ↦ fun i ↦ ∑ k, W i k * noiseCoord k ω :=
    measurable_pi_iff.2 fun i ↦ measurable_lin (W i)
  rw [← charFun_eq_pi_iff]
  intro t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    integral_map hm.aemeasurable (by fun_prop)]
  have h : ∀ ω : Noise n p,
      cexp ((inner ℝ (WithLp.toLp 2 fun i ↦ ∑ k, W i k * noiseCoord k ω) t : ℝ) * I) =
      cexp ((∑ k, (∑ i, t i * W i k) * noiseCoord k ω : ℝ) * I) := by
    intro ω
    congr 2
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [h, integral_cexp_noise]
  have hs := sum_sq_comb_orth W d hW (fun i ↦ t i)
  rw [hs, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_div, Complex.exp_sum]
  congr 1; ext i
  rw [charFun_gaussianReal, Real.coe_toNNReal _ (orthRows_diag_nonneg hW i)]
  push_cast; congr 1; ring

/-- Linear forms of a standard Gaussian vector with orthogonal coefficient rows `Wᵢ`,
`‖Wᵢ‖² = dᵢ`, are independent `N(0, dᵢ)`.

Status: proved. -/
theorem map_orthRows_pi {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (W : ι → κ → ℝ) (d : ι → ℝ) (hW : ∀ i i', ∑ k, W i k * W i' k = if i = i' then d i else 0) :
    (Measure.pi fun _ : κ ↦ gaussianReal 0 1).map (fun x i ↦ ∑ k, W i k * x k) =
      Measure.pi fun i ↦ gaussianReal 0 (d i).toNNReal := by
  have hm : Measurable fun x : κ → ℝ ↦ fun i ↦ ∑ k, W i k * x k :=
    measurable_pi_iff.2 fun i ↦ Finset.measurable_sum _ fun k _ ↦
      (measurable_pi_apply k).const_mul _
  rw [← charFun_eq_pi_iff]
  intro t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    integral_map hm.aemeasurable (by fun_prop)]
  have h : ∀ x : κ → ℝ,
      cexp ((inner ℝ (WithLp.toLp 2 fun i ↦ ∑ k, W i k * x k) t : ℝ) * I) =
      cexp ((∑ k, (∑ i, t i * W i k) * x k : ℝ) * I) := by
    intro x
    congr 2
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [h, integral_cexp_pi]
  have hs := sum_sq_comb_orth W d hW (fun i ↦ t i)
  rw [hs, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_div, Complex.exp_sum]
  congr 1; ext i
  rw [charFun_gaussianReal, Real.coe_toNNReal _ (orthRows_diag_nonneg hW i)]
  push_cast; congr 1; ring

/-- A linear form `∑ᵢ cᵢ xᵢ` under `⊗ᵢ N(0, dᵢ)` has law `N(0, ∑ᵢ cᵢ² dᵢ)`.

Status: proved. -/
theorem map_lin_pi {ι : Type*} [Fintype ι] (d : ι → ℝ≥0) (c : ι → ℝ) :
    (Measure.pi fun i ↦ gaussianReal 0 (d i)).map (fun x ↦ ∑ i, c i * x i) =
      gaussianReal 0 (∑ i, c i ^ 2 * (d i : ℝ)).toNNReal := by
  have hm : Measurable fun x : ι → ℝ ↦ ∑ i, c i * x i :=
    Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).const_mul _
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, charFun_gaussianReal, integral_map hm.aemeasurable (by fun_prop)]
  have h : ∀ x : ι → ℝ, cexp (t * (∑ i, c i * x i : ℝ) * I) =
      cexp ((∑ i, (t * c i) * x i : ℝ) * I) := by
    intro x; congr 2; push_cast; rw [Finset.mul_sum]; congr 1; ext k; ring
  simp_rw [h, integral_cexp_pi_var]
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ ↦ by positivity)]
  congr 1
  push_cast
  have hs : ∑ i, ((t : ℂ) * (c i : ℂ)) ^ 2 * (d i : ℂ) =
      (∑ i, (c i : ℂ) ^ 2 * (d i : ℂ)) * (t : ℂ) ^ 2 := by
    rw [Finset.sum_mul]; congr 1; ext k; ring
  rw [hs]; ring

end OrthRows

/-! ### Centered Gaussian laws on `ℝ^ι` -/

section CentGauss

variable {ι : Type*} [Fintype ι]

/-- The representation of `N(0, C)` on `ℝ^ι`: under `μ`, every linear functional `x ↦ tᵀx` has
law `N(0, tᵀCt)` (`appE:lem:decomp`(b)). For a probability measure this determines `μ`
(`IsCentGauss.ext`). -/
def IsCentGauss (μ : Measure (ι → ℝ)) (C : Matrix ι ι ℝ) : Prop :=
  ∀ t : ι → ℝ, μ.map (fun x ↦ t ⬝ᵥ x) = gaussianReal 0 (t ⬝ᵥ (C *ᵥ t)).toNNReal

/-- `IsCentGauss` determines the law (Cramér–Wold): two probability measures that are both
`N(0, C)` in the sense of `IsCentGauss` are equal.

Status: proved. -/
theorem IsCentGauss.ext {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C : Matrix ι ι ℝ} (hμ : IsCentGauss μ C) (hν : IsCentGauss ν C) : μ = ν := by
  have key : ∀ (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ], IsCentGauss ρ C →
      ∀ t : EuclideanSpace ℝ ι, charFun (ρ.map (WithLp.toLp 2)) t =
        charFun (gaussianReal 0 ((t.ofLp) ⬝ᵥ (C *ᵥ t.ofLp)).toNNReal) 1 := by
    intro ρ _ hρ t
    rw [← hρ t.ofLp, charFun_apply, charFun_apply_real,
      integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    congr 1; ext x
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct, Complex.ofReal_one, one_mul]
  refine (MeasurableEquiv.toLp 2 (ι → ℝ)).map_measurableEquiv_injective
    (Measure.ext_of_charFun (funext fun t ↦ ?_))
  rw [MeasurableEquiv.coe_toLp, key μ hμ t, key ν hν t]

/-- The image of `N(0, I)` under `x ↦ Fx` is `N(0, FFᵀ)`.

Status: proved. -/
theorem isCentGauss_map_mulVec (F : Matrix ι ι ℝ) :
    IsCentGauss ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (F *ᵥ ·)) (F * Fᵀ) := by
  intro t
  have hF : Measurable (F *ᵥ · : (ι → ℝ) → ι → ℝ) := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).const_mul _
  rw [Measure.map_map (by fun_prop) hF]
  have e : (fun x ↦ t ⬝ᵥ x) ∘ (F *ᵥ · : (ι → ℝ) → ι → ℝ) =
      fun x ↦ ∑ k, (Fᵀ *ᵥ t) k * x k := by
    funext x
    simp only [Function.comp, dotProduct_mulVec, ← mulVec_transpose]
    rfl
  rw [e]
  have := map_lin_pi (fun _ : ι ↦ (1 : ℝ≥0)) (Fᵀ *ᵥ t)
  simp only [NNReal.coe_one, mul_one] at this
  rw [this]
  congr 2
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← sqNorm_eq_dot]
  rfl

end CentGauss

end BayesEIVR
