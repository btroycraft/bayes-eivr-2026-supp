import BayesEIVR.AppI.Rates
import BayesEIVR.AppI.Select
import BayesEIVR.AppB.Quad

/-!
# Appendix I: Probability and algebraic helpers for the design lemma

Paper: Appendix I, proof of Lemma `appI:lem:design` (The design lemma), clauses (i)--(v) and the
perturbation estimates for `q⋆` and `∇²E₀[J_{S₀}](β⋆)`.

## Main results

* `stdGauss_map_orthRows`, `stdGauss_lin_tail`: orthogonal linear forms of independent standard
  normals are independent centred normals, with the Gaussian tail bound of `appB:lem:tails`.
* `prob_clause_i`, `prob_clause_ii`: Wishart probability bounds for clauses (i) and (ii) of
  `cE_des` (carrying `hG : GordonBounds`).
* `prob_clause_iii_meas`: conditional Gaussian score-bias tail for clause (iii) (using the Borel
  measurable selection `measBetaStar`).
* `opNormRect_le_two_mul_of_nets`, `prob_clause_iv`: bilinear `1/4`-net bound and conditional
  probability bound for the cross-Gram clause (iv).
* `householderUnit`, `prob_clause_v`: Householder rotation invariance and probability bound
  `4 / log(e^e n)` for the calibration-error clause (v).
* `opNormSym_smul`, `opNormSym_add_le`, `opNormSym_sub_le`, `opNormSym_vecMulVec_sub_le`,
  `opNormRect_offdiag_le_opNormSym`, `calErr_le_mul_opNormSym`: deterministic operator-norm
  helpers used in `Design.lean` and `Curv.lean`.

## Departures

* In clause (iv), the union bound over subset sizes `1 ≤ k ≤ s̄` uses weights `2^{-k}` (whose sum
  is at most `1`) in place of `6 / (π² (k + 1)²)`; the resulting level satisfies the same bound
  `y_k ≤ 7 n ρ`, yielding the paper's exact constant `56 = 8 · 7`.
-/

open MeasureTheory ProbabilityTheory Real Set Matrix Filter Topology
open scoped NNReal

namespace BayesEIVR.AppI

/-! ### Orthogonal linear forms of standard Gaussian vectors -/

section GaussOrth

open Complex

/-- Linear forms `Yᵢ = ∑ₖ Wᵢₖ xₖ` of a standard Gaussian vector `x ∼ N_κ(0, I)` with orthogonal
coefficient rows `Wᵢ` have law `⊗ᵢ N(0, ‖Wᵢ‖²)`. -/
lemma stdGauss_map_orthRows {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : ι → κ → ℝ) (hW : ∀ i i', i ≠ i' → ∑ k, W i k * W i' k = 0) :
    (GaussConc.stdGaussLaw κ).map (fun x i ↦ ∑ k, W i k * x k) =
      Measure.pi fun i ↦ gaussianReal 0 (∑ k, W i k ^ 2).toNNReal := by
  classical
  have hm : Measurable fun x : κ → ℝ ↦ fun i ↦ ∑ k, W i k * x k :=
    measurable_pi_iff.2 fun i ↦ Finset.measurable_sum Finset.univ fun k _ ↦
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
  have hs : ∑ k, (∑ i, t i * W i k) ^ 2 = ∑ i, t i ^ 2 * ∑ k, W i k ^ 2 := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc _ = ∑ y, ∑ i, t y * t i * ∑ k, W y k * W i k := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ y, t y * t y * ∑ k, W y k * W y k := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_eq_single y]
          · intro i _ hi; rw [hW y i (Ne.symm hi), mul_zero]
          · simp
      _ = _ := Finset.sum_congr rfl fun y _ ↦ by simp only [Finset.mul_sum]
  rw [hs, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_div, Complex.exp_sum]
  congr 1; ext i
  rw [charFun_gaussianReal, Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
  push_cast; congr 1; ring

/-- A linear form `∑ₖ cₖ xₖ` of `x ∼ N_κ(0, I)` has law `N(0, ∑ₖ cₖ²)`. -/
lemma stdGauss_map_lin {κ : Type*} [Fintype κ] (c : κ → ℝ) :
    (GaussConc.stdGaussLaw κ).map (fun x ↦ ∑ k, c k * x k) =
      gaussianReal 0 (∑ k, c k ^ 2).toNNReal := by
  have hm : Measurable fun x : κ → ℝ ↦ ∑ k, c k * x k :=
    Finset.measurable_sum Finset.univ fun k _ ↦ (measurable_pi_apply k).const_mul _
  set v : ℝ≥0 := (∑ k, c k ^ 2).toNNReal
  have : IsProbabilityMeasure (gaussianReal 0 v) := inferInstance
  have : IsFiniteMeasure (gaussianReal 0 v) := inferInstance
  have : IsProbabilityMeasure ((GaussConc.stdGaussLaw κ).map (fun x ↦ ∑ k, c k * x k)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsFiniteMeasure ((GaussConc.stdGaussLaw κ).map (fun x ↦ ∑ k, c k * x k)) := inferInstance
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, charFun_gaussianReal, integral_map hm.aemeasurable (by fun_prop)]
  have h : ∀ x : κ → ℝ, cexp (t * (∑ k, c k * x k : ℝ) * I) =
      cexp ((∑ k, (t * c k) * x k : ℝ) * I) := by
    intro x; congr 2; push_cast; rw [Finset.mul_sum]; congr 1; ext k; ring
  simp_rw [h, integral_cexp_pi]
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
  congr 1
  push_cast
  have hs : ∑ k, ((t : ℂ) * (c k : ℂ)) ^ 2 = (∑ k, (c k : ℂ) ^ 2) * (t : ℂ) ^ 2 := by
    rw [Finset.sum_mul]; congr 1; ext k; ring
  rw [hs]; ring

/-- Tail bound for a linear form of `x ∼ N_κ(0, I)`: for `u > 0`,
`P{|∑ₖ cₖ xₖ| > √(2 (∑ₖ cₖ²) u)} ≤ e^{-u}`. -/
lemma stdGauss_lin_tail {κ : Type*} [Fintype κ] (c : κ → ℝ) {u : ℝ} (hu : 0 < u) :
    GaussConc.stdGaussLaw κ {x | √(2 * (∑ k, c k ^ 2) * u) < |∑ k, c k * x k|} ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  have hm : Measurable fun x : κ → ℝ ↦ ∑ k, c k * x k :=
    Finset.measurable_sum Finset.univ fun k _ ↦ (measurable_pi_apply k).const_mul _
  by_cases h0 : ∑ k, c k ^ 2 = 0
  · have hc : ∀ k, c k = 0 := fun k ↦ (pow_eq_zero_iff (n := 2) (by norm_num)).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (c k)).mp h0 k (Finset.mem_univ _))
    have hemp : {x : κ → ℝ | √(2 * (∑ k, c k ^ 2) * u) < |∑ k, c k * x k|} = ∅ := by
      ext x; simp [hc]
    rw [hemp, measure_empty]; exact zero_le
  · set w : ℝ≥0 := (∑ k, c k ^ 2).toNNReal
    have hw : (w : ℝ) = ∑ k, c k ^ 2 :=
      Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    have hw0 : w ≠ 0 := by intro h; apply h0; rw [← hw, h]; rfl
    have hpre : {x : κ → ℝ | √(2 * (∑ k, c k ^ 2) * u) < |∑ k, c k * x k|} =
        (fun x ↦ ∑ k, c k * x k) ⁻¹' {ζ | √(2 * w * u) < |ζ|} := by
      ext x; simp [hw]
    rw [hpre]
    calc GaussConc.stdGaussLaw κ ((fun x ↦ ∑ k, c k * x k) ⁻¹' {ζ | √(2 * w * u) < |ζ|})
        ≤ ((GaussConc.stdGaussLaw κ).map (fun x ↦ ∑ k, c k * x k)) {ζ | √(2 * w * u) < |ζ|} :=
          Measure.le_map_apply hm.aemeasurable _
      _ = gaussianReal 0 w {ζ | √(2 * w * u) < |ζ|} := by rw [stdGauss_map_lin]
      _ = ENNReal.ofReal (gaussianReal 0 w {ζ | √(2 * w * u) < |ζ|}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (Real.exp (-u)) :=
          ENNReal.ofReal_le_ofReal (gaussianReal_abs_tail hw0 hu)

/-- Tail bound for a bilinear/linear form `∑ᵢ ∑ⱼ a_{ij} V_{ij}` of `V ∼ gaussMatLaw α β`. -/
lemma gaussMat_lin_tail {α β : Type*} [Fintype α] [Fintype β] (a : α → β → ℝ)
    {u : ℝ} (hu : 0 < u) :
    GaussConc.gaussMatLaw α β
      {V | √(2 * (∑ i, ∑ j, a i j ^ 2) * u) < |∑ i, ∑ j, a i j * V i j|} ≤
        ENNReal.ofReal (Real.exp (-u)) := by
  have hmp := GaussConc.measurePreserving_matUncurry α β
  set S : Set (α × β → ℝ) :=
    {z | √(2 * (∑ q : α × β, a q.1 q.2 ^ 2) * u) < |∑ q : α × β, a q.1 q.2 * z q|}
  have hSm : MeasurableSet S := by
    have hsum : Measurable fun z : α × β → ℝ ↦ ∑ q : α × β, a q.1 q.2 * z q :=
      Finset.measurable_sum Finset.univ fun q _ ↦ (measurable_pi_apply q).const_mul _
    exact measurableSet_lt measurable_const hsum.abs
  have hpre : {V : Matrix α β ℝ |
      √(2 * (∑ i, ∑ j, a i j ^ 2) * u) < |∑ i, ∑ j, a i j * V i j|} =
      GaussConc.matUncurryEquiv α β ⁻¹' S := by
    ext V
    simp only [mem_ofPred_eq, mem_preimage, S, Fintype.sum_prod_type]
    rfl
  rw [hpre, hmp.measure_preimage hSm.nullMeasurableSet]
  exact stdGauss_lin_tail (fun q : α × β ↦ a q.1 q.2) hu

end GaussOrth

/-! ### Operator-norm algebraic helpers -/

section OpNormHelpers

variable {ι : Type*} [Fintype ι]

lemma opNormSym_smul (c : ℝ) (M : Matrix ι ι ℝ) :
    opNormSym (c • M) = |c| * opNormSym M := by
  rcases isEmpty_or_nonempty {x : ι → ℝ // sqNorm x = 1} with h | h
  · rw [opNormSym, opNormSym, Real.iSup_of_isEmpty, Real.iSup_of_isEmpty, mul_zero]
  · refine le_antisymm ?_ ?_
    · refine ciSup_le fun x ↦ ?_
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_quad_unit_le_opNormSym M x.2) (abs_nonneg c)
    · by_cases hc : c = 0
      · subst hc; simp [opNormSym_nonneg]
      · have hcp : 0 < |c| := abs_pos.mpr hc
        rw [← le_div_iff₀' hcp]
        refine ciSup_le fun x ↦ ?_
        rw [le_div_iff₀' hcp]
        have hx := abs_quad_unit_le_opNormSym (c • M) x.2
        rwa [smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul] at hx

lemma opNormSym_add_le (A B : Matrix ι ι ℝ) :
    opNormSym (A + B) ≤ opNormSym A + opNormSym B := by
  refine Real.iSup_le (fun x ↦ ?_) (add_nonneg (opNormSym_nonneg A) (opNormSym_nonneg B))
  rw [add_mulVec, dotProduct_add]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_quad_unit_le_opNormSym A x.2) (abs_quad_unit_le_opNormSym B x.2))

lemma opNormSym_neg (A : Matrix ι ι ℝ) : opNormSym (-A) = opNormSym A := by
  simpa using opNormSym_smul (-1 : ℝ) A

lemma opNormSym_sub_le (A B : Matrix ι ι ℝ) :
    opNormSym (A - B) ≤ opNormSym A + opNormSym B := by
  rw [sub_eq_add_neg]
  exact (opNormSym_add_le A (-B)).trans (by rw [opNormSym_neg])

lemma opNormSym_one_le [DecidableEq ι] : opNormSym (1 : Matrix ι ι ℝ) ≤ 1 := by
  refine Real.iSup_le (fun x ↦ ?_) zero_le_one
  rw [one_mulVec, ← sqNorm_eq_dot, x.2, abs_one]

lemma vecMulVec_mulVec_eq (u v x : ι → ℝ) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

lemma opNormSym_vecMulVec_le (u : ι → ℝ) : opNormSym (vecMulVec u u) ≤ sqNorm u := by
  refine Real.iSup_le (fun x ↦ ?_) (sqNorm_nonneg u)
  rw [vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul, dotProduct_comm x.1 u, ← sq,
    abs_of_nonneg (sq_nonneg _)]
  have := dot_sq_le u x.1
  rwa [x.2, mul_one] at this

lemma opNormSym_vecMulVec_sub_le (u v : ι → ℝ) :
    opNormSym (vecMulVec u u - vecMulVec v v) ≤
      √(sqNorm (u - v)) * (√(sqNorm u) + √(sqNorm v)) := by
  refine Real.iSup_le (fun x ↦ ?_) (by positivity)
  rw [sub_mulVec, dotProduct_sub, vecMulVec_mulVec_eq, vecMulVec_mulVec_eq,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm x.1 u, dotProduct_comm x.1 v]
  have hfac : u ⬝ᵥ x.1 * (u ⬝ᵥ x.1) - v ⬝ᵥ x.1 * (v ⬝ᵥ x.1) =
      ((u - v) ⬝ᵥ x.1) * ((u + v) ⬝ᵥ x.1) := by
    rw [sub_dotProduct, add_dotProduct]; ring
  rw [hfac, abs_mul]
  have h1 : |(u - v) ⬝ᵥ x.1| ≤ √(sqNorm (u - v)) := by
    have := abs_dot_le (u - v) x.1
    rwa [x.2, Real.sqrt_one, mul_one] at this
  have h2 : |(u + v) ⬝ᵥ x.1| ≤ √(sqNorm u) + √(sqNorm v) := by
    have := abs_dot_le (u + v) x.1
    rw [x.2, Real.sqrt_one, mul_one] at this
    exact this.trans (sqrt_sqNorm_add_le u v)
  exact mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)

/-- For a scaled design `X = (τ_x σ) • V`, `G_U - τ_x² I = τ_x² (V_Uᵀ V_U / n - I)`. -/
lemma Gblk_sub_eq_scale {n p : ℕ} (s : Scales) (V : Matrix (Fin n) (Fin p) ℝ)
    (β0 : Fin p → ℝ) (U : Finset (Fin p)) :
    Truth.Gblk s ⟨(s.τx * s.σ) • V, β0⟩ U U - s.τx ^ 2 • (1 : Matrix U U ℝ) =
      s.τx ^ 2 • ((1 / (n : ℝ)) • ((colSubmatrix V U)ᵀ * colSubmatrix V U) - 1) := by
  have hσ := s.σ_pos.ne'
  ext i j
  simp only [Truth.Gblk, Truth.G, submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, colSubmatrix, id_eq, Matrix.one_apply]
  have hsum : ∑ k : Fin n, s.τx * s.σ * V k i.1 * (s.τx * s.σ * V k j.1) =
      (s.τx ^ 2 * s.σ ^ 2) * ∑ k : Fin n, V k i.1 * V k j.1 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  by_cases hij : i = j
  · subst hij; simp only [ite_true]; field_simp
  · simp only [hij, ite_false]; field_simp

/-- Off-diagonal block norm bounded by symmetric deviation norm: for `A` disjoint from `S₀`,
`‖G_{S₀, A}‖_op ≤ ‖G_{S₀ ∪ A} - τ_x² I‖_op`. -/
lemma opNormRect_offdiag_le_opNormSym {n p : ℕ} (s : Scales) (θ : Truth n p)
    {S₀ A : Finset (Fin p)} (hdisj : Disjoint A S₀) :
    opNormRect (θ.Gblk s S₀ A) ≤
      opNormSym (θ.Gblk s (S₀ ∪ A) (S₀ ∪ A) -
        s.τx ^ 2 • (1 : Matrix (S₀ ∪ A : Finset (Fin p)) (S₀ ∪ A : Finset (Fin p)) ℝ)) := by
  refine opNormRect_le _ (opNormSym_nonneg _) fun x y hx hy ↦ ?_
  let u : (S₀ ∪ A : Finset (Fin p)) → ℝ :=
    fun j ↦ if h : (j : Fin p) ∈ S₀ then x ⟨j.1, h⟩ else 0
  let v : (S₀ ∪ A : Finset (Fin p)) → ℝ :=
    fun j ↦ if h : (j : Fin p) ∈ A then y ⟨j.1, h⟩ else 0
  have hu : sqNorm u = 1 := by
    rw [← hx]
    let emb : S₀ ↪ (S₀ ∪ A : Finset (Fin p)) :=
      ⟨fun j ↦ ⟨j.1, Finset.mem_union_left A j.2⟩, fun a b h ↦ Subtype.ext (by simpa using h)⟩
    have h1 := Finset.sum_subset_zero_on_sdiff (s₁ := Finset.univ.map emb) (s₂ := Finset.univ)
      (f := fun j : (S₀ ∪ A : Finset (Fin p)) ↦ u j ^ 2) (Finset.subset_univ _)
      (fun j hj ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, true_and, not_exists] at hj
        have hnot : (j : Fin p) ∉ S₀ := fun h ↦ hj ⟨j.1, h⟩ (Subtype.ext rfl)
        simp [u, hnot]) (fun _ _ ↦ rfl)
    unfold sqNorm
    rw [← h1, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (if h : j.1 ∈ S₀ then x ⟨j.1, h⟩ else 0) ^ 2 = x j ^ 2
    simp [j.2]
  have hv : sqNorm v = 1 := by
    rw [← hy]
    let emb : A ↪ (S₀ ∪ A : Finset (Fin p)) :=
      ⟨fun j ↦ ⟨j.1, Finset.mem_union_right S₀ j.2⟩, fun a b h ↦ Subtype.ext (by simpa using h)⟩
    have h1 := Finset.sum_subset_zero_on_sdiff (s₁ := Finset.univ.map emb) (s₂ := Finset.univ)
      (f := fun j : (S₀ ∪ A : Finset (Fin p)) ↦ v j ^ 2) (Finset.subset_univ _)
      (fun j hj ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, true_and, not_exists] at hj
        have hnot : (j : Fin p) ∉ A := fun h ↦ hj ⟨j.1, h⟩ (Subtype.ext rfl)
        simp [v, hnot]) (fun _ _ ↦ rfl)
    unfold sqNorm
    rw [← h1, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (if h : j.1 ∈ A then y ⟨j.1, h⟩ else 0) ^ 2 = y j ^ 2
    simp [j.2]
  have huv : u ⬝ᵥ v = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hS : (j : Fin p) ∈ S₀
    · have hA : (j : Fin p) ∉ A := Finset.disjoint_right.mp hdisj hS
      simp [u, v, hA]
    · simp [u, hS]
  have hbilin : x ⬝ᵥ (θ.Gblk s S₀ A *ᵥ y) =
      u ⬝ᵥ ((θ.Gblk s (S₀ ∪ A) (S₀ ∪ A) - s.τx ^ 2 • 1) *ᵥ v) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, huv,
      mul_zero, sub_zero]
    let embS : S₀ ↪ (S₀ ∪ A : Finset (Fin p)) :=
      ⟨fun j ↦ ⟨j.1, Finset.mem_union_left A j.2⟩, fun a b h ↦ Subtype.ext (by simpa using h)⟩
    let embA : A ↪ (S₀ ∪ A : Finset (Fin p)) :=
      ⟨fun j ↦ ⟨j.1, Finset.mem_union_right S₀ j.2⟩, fun a b h ↦ Subtype.ext (by simpa using h)⟩
    simp only [dotProduct, mulVec]
    have houter := Finset.sum_subset_zero_on_sdiff (s₁ := Finset.univ.map embS) (s₂ := Finset.univ)
      (f := fun i : (S₀ ∪ A : Finset (Fin p)) ↦
        u i * ∑ j : (S₀ ∪ A : Finset (Fin p)), θ.Gblk s (S₀ ∪ A) (S₀ ∪ A) i j * v j)
      (Finset.subset_univ _)
      (fun i hi ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, true_and, not_exists] at hi
        have hnot : (i : Fin p) ∉ S₀ := fun h ↦ hi ⟨i.1, h⟩ (Subtype.ext rfl)
        simp [u, hnot]) (fun _ _ ↦ rfl)
    rw [← houter, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hui : u (embS i) = x i := by
      change (if h : i.1 ∈ S₀ then x ⟨i.1, h⟩ else 0) = x i; simp [i.2]
    rw [hui]
    congr 1
    have hinner := Finset.sum_subset_zero_on_sdiff (s₁ := Finset.univ.map embA) (s₂ := Finset.univ)
      (f := fun j : (S₀ ∪ A : Finset (Fin p)) ↦ θ.Gblk s (S₀ ∪ A) (S₀ ∪ A) (embS i) j * v j)
      (Finset.subset_univ _)
      (fun j hj ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, true_and, not_exists] at hj
        have hnot : (j : Fin p) ∉ A := fun h ↦ hj ⟨j.1, h⟩ (Subtype.ext rfl)
        simp [v, hnot]) (fun _ _ ↦ rfl)
    rw [← hinner, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hvj : v (embA j) = y j := by
      change (if h : j.1 ∈ A then y ⟨j.1, h⟩ else 0) = y j; simp [j.2]
    rw [hvj]; rfl
  have hsymm : (θ.Gblk s (S₀ ∪ A) (S₀ ∪ A) -
      s.τx ^ 2 • (1 : Matrix (S₀ ∪ A : Finset (Fin p)) (S₀ ∪ A : Finset (Fin p)) ℝ))ᵀ =
      θ.Gblk s (S₀ ∪ A) (S₀ ∪ A) - s.τx ^ 2 • 1 := by
    rw [transpose_sub, transpose_smul, transpose_one, Truth.Gblk, transpose_submatrix,
      θ.G_transpose s]
  rw [hbilin]
  have hb := abs_bilin_le_opNormSym hsymm u v
  rwa [hu, hv, Real.sqrt_one, mul_one, mul_one] at hb

/-- Calibration error bound: `‖(G_{S₀} - τ_x² I) β_{0,S₀}‖ ≤ ‖β₀‖ · ‖G_{S₀} - τ_x² I‖_op`. -/
lemma calErr_le_mul_opNormSym {n p : ℕ} (s : Scales) (θ : Truth n p) :
    s.calErr θ ≤ √(sqNorm θ.β0) *
      opNormSym (θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ)) := by
  set M := θ.AU s θ.supp
  have hM : M = θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ) := rfl
  have hsymm : Mᵀ = M := by
    rw [hM, transpose_sub, transpose_smul, transpose_one, Truth.Gblk, transpose_submatrix,
      θ.G_transpose s]
  set β := restr θ.supp θ.β0
  have hβsq : sqNorm β = sqNorm θ.β0 := sqNorm_restr (θ.β0_zero_off (subset_refl _))
  set w := M *ᵥ β
  have hcal : s.calErr θ = √(sqNorm w) := rfl
  rw [hcal, ← hβsq, ← hM]
  by_cases hw : w = 0
  · rw [hw, show sqNorm (0 : θ.supp → ℝ) = 0 by simp [sqNorm], Real.sqrt_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (opNormSym_nonneg _)
  · have hwpos : 0 < √(sqNorm w) := Real.sqrt_pos.mpr (sqNorm_pos hw)
    have h1 : sqNorm w = w ⬝ᵥ (M *ᵥ β) := by rw [sqNorm_eq_dot]
    have h2 : sqNorm w ≤ opNormSym M * √(sqNorm w) * √(sqNorm β) := by
      calc sqNorm w = w ⬝ᵥ (M *ᵥ β) := h1
        _ ≤ |w ⬝ᵥ (M *ᵥ β)| := le_abs_self _
        _ ≤ opNormSym M * √(sqNorm w) * √(sqNorm β) := abs_bilin_le_opNormSym hsymm w β
    have hsq : sqNorm w = √(sqNorm w) * √(sqNorm w) := (Real.mul_self_sqrt (sqNorm_nonneg w)).symm
    nlinarith

/-- Bilinear `1/4`-net bound for a rectangular matrix: if `N₁, N₂` are `1/4`-nets of the unit
spheres and `|wᵀ M u| ≤ C` on `N₁ × N₂`, then `‖M‖_op ≤ 2 C`. -/
lemma opNormRect_le_two_mul_of_nets {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) {N₁ : Finset (α → ℝ)} {N₂ : Finset (β → ℝ)}
    (hN₁ : IsNet (1 / 4) N₁) (hN₂ : IsNet (1 / 4) N₂) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ w ∈ N₁, ∀ u ∈ N₂, |w ⬝ᵥ (M *ᵥ u)| ≤ C) :
    opNormRect M ≤ 2 * C := by
  have hhalf : opNormRect M ≤ C + opNormRect M / 2 := by
    refine opNormRect_le M (by linarith [opNormRect_nonneg M]) fun w u hw hu ↦ ?_
    obtain ⟨w', hw'N, hww'⟩ := hN₁.2 w hw
    obtain ⟨u', hu'N, huu'⟩ := hN₂.2 u hu
    have hdw : √(sqNorm (w - w')) ≤ 1 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      exact Real.sqrt_le_sqrt hww'
    have hdu : √(sqNorm (u - u')) ≤ 1 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      exact Real.sqrt_le_sqrt huu'
    have he : w ⬝ᵥ (M *ᵥ u) =
        w' ⬝ᵥ (M *ᵥ u') + (w - w') ⬝ᵥ (M *ᵥ u) + w' ⬝ᵥ (M *ᵥ (u - u')) := by
      simp only [sub_dotProduct, mulVec_sub, dotProduct_sub]; ring
    have b0 : |w' ⬝ᵥ (M *ᵥ u')| ≤ C := hbound w' hw'N u' hu'N
    have b1 : |(w - w') ⬝ᵥ (M *ᵥ u)| ≤ opNormRect M / 4 := by
      have h := abs_dot_le_opNormRect M (w - w') u
      rw [hu, Real.sqrt_one, mul_one] at h
      have := mul_le_mul_of_nonneg_left hdw (opNormRect_nonneg M)
      linarith
    have b2 : |w' ⬝ᵥ (M *ᵥ (u - u'))| ≤ opNormRect M / 4 := by
      have h := abs_dot_le_opNormRect M w' (u - u')
      rw [hN₁.1 w' hw'N, Real.sqrt_one, mul_one] at h
      have := mul_le_mul_of_nonneg_left hdu (opNormRect_nonneg M)
      linarith
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))
  linarith

end OpNormHelpers

/-! ### Probability bounds for clauses (i)--(iv) of `cE_des` -/

section ClauseProbs

/-- Pulling back any set (not necessarily measurable) along `V ↦ (τ_x σ) • V` gives an equality
between `designLawCols s n ι` and `gaussMatLaw (Fin n) ι`, since nonzero scaling is a
`MeasurableEquiv`. -/
lemma designLawCols_apply_eq_scale (s : Scales) (n : ℕ) (ι : Type*) [Fintype ι]
    (E : Set (Matrix (Fin n) ι ℝ)) :
    designLawCols s n ι E =
      GaussConc.gaussMatLaw (Fin n) ι
        ((fun V : Matrix (Fin n) ι ℝ ↦ (s.τx * s.σ) • V) ⁻¹' E) := by
  have hc : s.τx * s.σ ≠ 0 := (mul_pos s.τx_pos s.σ_pos).ne'
  let e : Matrix (Fin n) ι ℝ ≃ᵐ Matrix (Fin n) ι ℝ :=
    { toFun := fun V ↦ (s.τx * s.σ) • V
      invFun := fun X ↦ (s.τx * s.σ)⁻¹ • X
      left_inv := fun V ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      right_inv := fun X ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
      measurable_toFun := Matrix.measurable_iff.mpr fun i j ↦
        (Matrix.measurable_apply (i := i) (j := j)).const_mul _
      measurable_invFun := Matrix.measurable_iff.mpr fun i j ↦
        (Matrix.measurable_apply (i := i) (j := j)).const_mul _ }
  have hmp := measurePreserving_scaleMat_design s n ι
  rw [← hmp.map_eq]
  exact e.measurableEmbedding.map_apply _ _

/-- Clause (i): sparse Wishart deviation on `designLaw s n p` for all `|U| ≤ d`. -/
lemma prob_clause_i (hG : GordonBounds) (s : Scales) {n p d : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    (hdp : d ≤ p) (β0 : Fin p → ℝ) {x : ℝ} (hx : 0 < x) :
    let y := wishartLevel p d x
    designLaw s n p
      {X | ∃ U : Finset (Fin p), U.card ≤ d ∧
        4 * s.τx ^ 2 * (√(y / n) + y / n) <
          opNormSym (Truth.Gblk s ⟨X, β0⟩ U U - s.τx ^ 2 • (1 : Matrix U U ℝ))} ≤
      ENNReal.ofReal (Real.exp (-x)) := by
  intro y
  have hτ2 : 0 < s.τx ^ 2 := pow_pos s.τx_pos 2
  set E : Set (Matrix (Fin n) (Fin p) ℝ) :=
    {X | ∃ U : Finset (Fin p), U.card ≤ d ∧
      4 * s.τx ^ 2 * (√(y / n) + y / n) <
        opNormSym (Truth.Gblk s ⟨X, β0⟩ U U - s.τx ^ 2 • (1 : Matrix U U ℝ))}
  have hpre : (fun V : Matrix (Fin n) (Fin p) ℝ ↦ (s.τx * s.σ) • V) ⁻¹' E =
      {V | ∃ U : Finset (Fin p), U.card ≤ d ∧
        4 * (√(y / n) + y / n) <
          opNormSym ((1 / (n : ℝ)) • ((colSubmatrix V U)ᵀ * colSubmatrix V U) - 1)} := by
    ext V
    simp only [mem_preimage, mem_ofPred_eq, E, Gblk_sub_eq_scale, opNormSym_smul, abs_of_pos hτ2]
    constructor <;> rintro ⟨U, hU, hlt⟩ <;> refine ⟨U, hU, ?_⟩ <;> nlinarith
  rw [designLaw, designLawCols_apply_eq_scale, hpre]
  exact sparse_wishart_ennreal hG hn hd hdp hx

/-- Clause (ii): active-block Wishart deviation on `designLaw s n p`. -/
lemma prob_clause_ii (hG : GordonBounds) (s : Scales) {n p : ℕ} (hn : 0 < n) (β0 : Fin p → ℝ)
    (hS0 : 1 ≤ (suppOf β0).card) {x : ℝ} (hx : 0 < x) :
    let y₀ := x + Real.log (2 * (9 : ℝ) ^ (suppOf β0).card)
    designLaw s n p
      {X | 4 * s.τx ^ 2 * (√(y₀ / n) + y₀ / n) <
        opNormSym (Truth.Gblk s ⟨X, β0⟩ (suppOf β0) (suppOf β0) -
          s.τx ^ 2 • (1 : Matrix (suppOf β0) (suppOf β0) ℝ))} ≤
      ENNReal.ofReal (Real.exp (-x)) := by
  intro y₀
  set S0 := suppOf β0
  set k := S0.card
  have hτ2 : 0 < s.τx ^ 2 := pow_pos s.τx_pos 2
  have hy0 : y₀ = wishartLevel k k x := by
    simp [y₀, wishartLevel, Nat.choose_self, k, S0]
  -- Pull back along scaling `V ↦ (τ_x σ) • V`, column projection `V ↦ V_{S₀}`, and reindexing
  let e2 : S0 ≃ Fin k := Fintype.equivFinOfCardEq (Fintype.card_coe S0)
  have hmp2 := measurePreserving_colSubmatrix (n := n) (P := p) S0
  have hmp3 := measurePreserving_matReindex (Equiv.refl (Fin n)) e2
  have hmp_comp : MeasurePreserving
      (fun V : Matrix (Fin n) (Fin p) ℝ ↦ (matReindexMeasEquiv (Equiv.refl (Fin n)) e2)
        (colSubmatrix V S0))
      (GaussConc.gaussMatLaw (Fin n) (Fin p)) (GaussConc.gaussMatLaw (Fin n) (Fin k)) :=
    hmp3.comp hmp2
  set E : Set (Matrix (Fin n) (Fin p) ℝ) :=
    {X | 4 * s.τx ^ 2 * (√(y₀ / n) + y₀ / n) <
      opNormSym (Truth.Gblk s ⟨X, β0⟩ S0 S0 - s.τx ^ 2 • (1 : Matrix S0 S0 ℝ))}
  set F : Set (Matrix (Fin n) (Fin k) ℝ) :=
    {W | ∃ U : Finset (Fin k), U.card ≤ k ∧
      4 * (√(wishartLevel k k x / n) + wishartLevel k k x / n) <
        opNormSym ((1 / (n : ℝ)) • ((colSubmatrix W U)ᵀ * colSubmatrix W U) - 1)}
  have hsub : (fun V : Matrix (Fin n) (Fin p) ℝ ↦ (s.τx * s.σ) • V) ⁻¹' E ⊆
      (fun V ↦ (matReindexMeasEquiv (Equiv.refl (Fin n)) e2) (colSubmatrix V S0)) ⁻¹' F := by
    intro V hV
    simp only [mem_preimage, mem_ofPred_eq, E, Gblk_sub_eq_scale, opNormSym_smul,
      abs_of_pos hτ2, hy0] at hV
    set U0 : Finset (Fin k) := Finset.univ
    refine ⟨U0, by simp [U0], ?_⟩
    set W := (matReindexMeasEquiv (Equiv.refl (Fin n)) e2) (colSubmatrix V S0)
    have hlt : 4 * (√(wishartLevel k k x / n) + wishartLevel k k x / n) <
        opNormSym ((1 / (n : ℝ)) • ((colSubmatrix V S0)ᵀ * colSubmatrix V S0) - 1) := by
      nlinarith
    -- `opNormSym` is preserved by reindexing `S0 ≃ Fin k ≃ U0`
    have hop_eq : opNormSym ((1 / (n : ℝ)) • ((colSubmatrix V S0)ᵀ * colSubmatrix V S0) - 1) ≤
        opNormSym ((1 / (n : ℝ)) • ((colSubmatrix W U0)ᵀ * colSubmatrix W U0) - 1) := by
      refine Real.iSup_le (fun u ↦ ?_) (opNormSym_nonneg _)
      let w : U0 → ℝ := fun j ↦ u.1 (e2.symm j.1)
      let e3 : U0 ≃ S0 :=
        { toFun := fun j ↦ e2.symm j.1
          invFun := fun i ↦ ⟨e2 i, Finset.mem_univ _⟩
          left_inv := fun j ↦ Subtype.ext (e2.apply_symm_apply j.1)
          right_inv := fun i ↦ e2.symm_apply_apply i }
      have hw : sqNorm w = 1 := by
        rw [← u.2]; unfold sqNorm
        exact Fintype.sum_equiv e3 (fun j ↦ w j ^ 2) (fun i ↦ u.1 i ^ 2) fun _ ↦ rfl
      have hmul : colSubmatrix W U0 *ᵥ w = colSubmatrix V S0 *ᵥ u.1 := by
        ext i
        simp only [mulVec, dotProduct, colSubmatrix, submatrix_apply, id_eq, W,
          matReindexMeasEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.refl_symm,
          Equiv.refl_apply, w]
        exact Fintype.sum_equiv e3 _ _ fun _ ↦ rfl
      have hq : ∀ {β : Type} [Fintype β] [DecidableEq β] (A : Matrix (Fin n) β ℝ) (v : β → ℝ),
          v ⬝ᵥ (((1 / (n : ℝ)) • (Aᵀ * A) - 1) *ᵥ v) =
            (1 / (n : ℝ)) * sqNorm (A *ᵥ v) - sqNorm v := by
        intro β _ _ A v
        rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
          ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
          ← sqNorm_eq_dot, ← sqNorm_eq_dot]
      have heq :
          u.1 ⬝ᵥ (((1 / (n : ℝ)) • ((colSubmatrix V S0)ᵀ * colSubmatrix V S0) - 1) *ᵥ u.1) =
          w ⬝ᵥ (((1 / (n : ℝ)) • ((colSubmatrix W U0)ᵀ * colSubmatrix W U0) - 1) *ᵥ w) := by
        rw [hq (colSubmatrix V S0) u.1, hq (colSubmatrix W U0) w, hmul, hw, u.2]
      rw [heq]
      exact abs_quad_unit_le_opNormSym _ hw
    exact hlt.trans_le hop_eq
  calc designLaw s n p E
      = GaussConc.gaussMatLaw (Fin n) (Fin p)
          ((fun V : Matrix (Fin n) (Fin p) ℝ ↦ (s.τx * s.σ) • V) ⁻¹' E) :=
        designLawCols_apply_eq_scale s n (Fin p) E
    _ ≤ GaussConc.gaussMatLaw (Fin n) (Fin p)
          ((fun V ↦ (matReindexMeasEquiv (Equiv.refl (Fin n)) e2) (colSubmatrix V S0)) ⁻¹' F) :=
        measure_mono hsub
    _ ≤ GaussConc.gaussMatLaw (Fin n) (Fin k) F := by
        rw [← hmp_comp.map_eq]
        exact Measure.le_map_apply hmp_comp.measurable.aemeasurable F
    _ ≤ ENNReal.ofReal (Real.exp (-x)) :=
        sparse_wishart_ennreal hG hn hS0 le_rfl hx

/-- Clause (iii) with the measurable selection `measBetaStar`:
`P(∃ j ∉ S₀, L_j² > 4 τ_x² q⋆ log{e(p - |S₀|)}) ≤ 1 / {e(p - |S₀|)}`. -/
lemma prob_clause_iii_meas (s : Scales) {n p : ℕ} (hn : 0 < n) (β0 : Fin p → ℝ)
    (hp : (suppOf β0).card < p) :
    let S0 := suppOf β0
    let m : ℝ := (p : ℝ) - S0.card
    designLaw s n p
      {X | ∃ j ∉ S0, 4 * s.τx ^ 2 * measQStar s β0 (colSubmatrix X S0) *
          Real.log (Real.exp 1 * m) < measScoreBias s β0 X j ^ 2} ≤
      ENNReal.ofReal (1 / (Real.exp 1 * m)) := by
  intro S0 m
  have hm1 : (1 : ℝ) ≤ m := by
    have : (S0.card : ℝ) + 1 ≤ p := by exact_mod_cast hp
    linarith
  have hm0 : 0 < m := by linarith
  have he := Real.exp_pos 1
  have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hlogem1 : 1 ≤ Real.log (Real.exp 1 * m) := by
    rw [Real.log_mul he.ne' hm0.ne', Real.log_exp]; linarith
  set u : ℝ := Real.log m + Real.log (Real.exp 1 * m)
  have hu_pos : 0 < u := by linarith
  have hu_le : u ≤ 2 * Real.log (Real.exp 1 * m) := by
    have : Real.log m ≤ Real.log (Real.exp 1 * m) :=
      Real.log_le_log hm0 (by nlinarith [Real.one_le_exp zero_le_one])
    linarith
  -- Split into `(X_{S₀}, X_{S₀ᶜ})` via `designColSplitEquiv`
  set T : Set (Matrix (Fin n) S0 ℝ × Matrix (Fin n) {j : Fin p // j ∉ S0} ℝ) :=
    {z | ∃ j : {j : Fin p // j ∉ S0},
      4 * s.τx ^ 2 * measQStar s β0 z.1 * Real.log (Real.exp 1 * m) <
        measScoreBias s β0 (designColMerge S0 z) j.1 ^ 2}
  have hTm : MeasurableSet T := by
    have hEq : T = ⋃ j ∈ (Finset.univ : Finset {j : Fin p // j ∉ S0}),
        {z | 4 * s.τx ^ 2 * measQStar s β0 z.1 * Real.log (Real.exp 1 * m) <
          measScoreBias s β0 (designColMerge S0 z) j.1 ^ 2} := by
      ext z; simp [T]
    rw [hEq]
    refine Finset.measurableSet_biUnion _ fun j _ ↦ ?_
    have hL : Measurable fun z : Matrix (Fin n) S0 ℝ × Matrix (Fin n) {j : Fin p // j ∉ S0} ℝ ↦
        4 * s.τx ^ 2 * measQStar s β0 z.1 * Real.log (Real.exp 1 * m) :=
      (((measurable_measQStar s β0).comp measurable_fst).const_mul _).mul_const _
    have hR : Measurable fun z : Matrix (Fin n) S0 ℝ × Matrix (Fin n) {j : Fin p // j ∉ S0} ℝ ↦
        measScoreBias s β0 (designColMerge S0 z) j.1 ^ 2 :=
      ((measurable_measScoreBias s β0 j.1).comp
        (designColSplitEquiv S0).symm.measurable).pow_const 2
    exact measurableSet_lt hL hR
  have hpre :
      {X : Matrix (Fin n) (Fin p) ℝ | ∃ j ∉ S0,
        4 * s.τx ^ 2 * measQStar s β0 (colSubmatrix X S0) * Real.log (Real.exp 1 * m) <
          measScoreBias s β0 X j ^ 2} =
      (designColSplitEquiv S0) ⁻¹' T := by
    ext X
    simp only [mem_ofPred_eq, mem_preimage, T, designColSplitEquiv, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk, designColMerge_split]
    constructor
    · rintro ⟨j, hj, hlt⟩; exact ⟨⟨j, hj⟩, hlt⟩
    · rintro ⟨⟨j, hj⟩, hlt⟩; exact ⟨j, hj, hlt⟩
  have hmp := measurePreserving_designColSplit s (n := n) S0
  rw [hpre, hmp.measure_preimage hTm.nullMeasurableSet, Measure.prod_apply hTm]
  -- Bound each section `XS`
  have hsec : ∀ XS : Matrix (Fin n) S0 ℝ,
      designLawCols s n {j : Fin p // j ∉ S0} (Prod.mk XS ⁻¹' T) ≤
        ENNReal.ofReal (1 / (Real.exp 1 * m)) := by
    intro XS
    have hq0 : 0 ≤ measQStar s β0 XS := measQStar_nonneg s β0 XS
    have hsec_eq : Prod.mk XS ⁻¹' T =
        ⋃ j ∈ (Finset.univ : Finset {j : Fin p // j ∉ S0}),
          {XR | 4 * s.τx ^ 2 * measQStar s β0 XS * Real.log (Real.exp 1 * m) <
            measScoreBias s β0 (designColMerge S0 (XS, XR)) j.1 ^ 2} := by
      ext XR; simp [T]
    rw [hsec_eq]
    have hcol : ∀ j : {j : Fin p // j ∉ S0},
        designLawCols s n {j : Fin p // j ∉ S0}
          {XR | 4 * s.τx ^ 2 * measQStar s β0 XS * Real.log (Real.exp 1 * m) <
            measScoreBias s β0 (designColMerge S0 (XS, XR)) j.1 ^ 2} ≤
          ENNReal.ofReal (Real.exp (-u)) := by
      intro j
      have hsc := measurePreserving_scaleMat_design s n {j : Fin p // j ∉ S0}
      let a : Fin n → {j : Fin p // j ∉ S0} → ℝ := fun i l ↦
        if l = j then
          (s.τx * s.σ) * ((∑ k : S0, XS i k * (s.α * measBetaStar s β0 XS k - β0 k.1)) /
            (√(n : ℝ) * s.σ ^ 2))
        else 0
      have hasq : ∑ i : Fin n, ∑ l : {j : Fin p // j ∉ S0}, a i l ^ 2 =
          s.τx ^ 2 * measQStar s β0 XS := by
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have hσ := s.σ_pos
        simp only [a, ite_pow, zero_pow two_ne_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, measQStar]
        rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hneg : (∑ k : S0, XS i k * (s.α * measBetaStar s β0 XS k - β0 k.1)) ^ 2 =
            (∑ k : S0, XS i k * (β0 k.1 - s.α * measBetaStar s β0 XS k)) ^ 2 := by
          have : ∑ k : S0, XS i k * (s.α * measBetaStar s β0 XS k - β0 k.1) =
              -(∑ k : S0, XS i k * (β0 k.1 - s.α * measBetaStar s β0 XS k)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [this, neg_sq]
        rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hn'.le, hneg]
        field_simp
        rfl
      have hsub :
          (fun V ↦ (s.τx * s.σ) • V) ⁻¹'
            {XR | 4 * s.τx ^ 2 * measQStar s β0 XS * Real.log (Real.exp 1 * m) <
              measScoreBias s β0 (designColMerge S0 (XS, XR)) j.1 ^ 2} ⊆
          {V : Matrix (Fin n) {j : Fin p // j ∉ S0} ℝ |
            √(2 * (∑ i, ∑ l, a i l ^ 2) * u) < |∑ i, ∑ l, a i l * V i l|} := by
        intro V hV
        simp only [mem_preimage, mem_ofPred_eq] at hV ⊢
        have hcol_eq : colSubmatrix (designColMerge S0 (XS, (s.τx * s.σ) • V)) S0 = XS := by
          ext i k; simp [colSubmatrix, designColMerge, k.2]
        have hbias : measScoreBias s β0 (designColMerge S0 (XS, (s.τx * s.σ) • V)) j.1 =
            ∑ i, ∑ l, a i l * V i l := by
          rw [measScoreBias_eq_sum s hn β0 _ j.1, hcol_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hS : ∀ k : S0, designColMerge S0 (XS, (s.τx * s.σ) • V) i k.1 = XS i k :=
            fun k ↦ by simp [designColMerge, k.2]
          simp_rw [hS]
          simp only [a, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
            designColMerge, j.2, dite_false, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [← hbias, hasq]
        have hle : 2 * (s.τx ^ 2 * measQStar s β0 XS) * u ≤
            4 * s.τx ^ 2 * measQStar s β0 XS * Real.log (Real.exp 1 * m) := by
          have : 0 ≤ s.τx ^ 2 * measQStar s β0 XS := by positivity
          nlinarith
        have hlt2 : 2 * (s.τx ^ 2 * measQStar s β0 XS) * u <
            measScoreBias s β0 (designColMerge S0 (XS, (s.τx * s.σ) • V)) j.1 ^ 2 :=
          lt_of_le_of_lt hle hV
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (by positivity) hlt2
      calc designLawCols s n {j : Fin p // j ∉ S0} _
          = GaussConc.gaussMatLaw (Fin n) {j : Fin p // j ∉ S0}
              ((fun V ↦ (s.τx * s.σ) • V) ⁻¹' _) :=
            designLawCols_apply_eq_scale s n {j : Fin p // j ∉ S0} _
        _ ≤ GaussConc.gaussMatLaw (Fin n) {j : Fin p // j ∉ S0}
              {V | √(2 * (∑ i, ∑ l, a i l ^ 2) * u) < |∑ i, ∑ l, a i l * V i l|} :=
            measure_mono hsub
        _ ≤ ENNReal.ofReal (Real.exp (-u)) := gaussMat_lin_tail a hu_pos
    have hcard : (Finset.univ : Finset {j : Fin p // j ∉ S0}).card = p - S0.card := by
      rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    have hcard_real : ((p - S0.card : ℕ) : ℝ) = m := by
      rw [Nat.cast_sub hp.le]
    have hexp_u : m * Real.exp (-u) = 1 / (Real.exp 1 * m) := by
      simp only [u, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hm0,
        Real.exp_log (mul_pos he hm0)]
      field_simp
    calc designLawCols s n {j : Fin p // j ∉ S0} (⋃ j ∈ _, _)
        ≤ ∑ j ∈ (Finset.univ : Finset {j : Fin p // j ∉ S0}),
            designLawCols s n {j : Fin p // j ∉ S0} _ := measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ (Finset.univ : Finset {j : Fin p // j ∉ S0}),
            ENNReal.ofReal (Real.exp (-u)) := Finset.sum_le_sum fun j _ ↦ hcol j
      _ = ENNReal.ofReal (m * Real.exp (-u)) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast, hcard_real,
              ← ENNReal.ofReal_mul hm0.le]
      _ = ENNReal.ofReal (1 / (Real.exp 1 * m)) := by rw [hexp_u]
  calc ∫⁻ XS, designLawCols s n {j : Fin p // j ∉ S0} (Prod.mk XS ⁻¹' T) ∂designLawCols s n S0
      ≤ ∫⁻ _, ENNReal.ofReal (1 / (Real.exp 1 * m)) ∂designLawCols s n S0 :=
        lintegral_mono hsec
    _ = ENNReal.ofReal (1 / (Real.exp 1 * m)) := by simp

/-- Geometric sum bound: `∑_{k=1}^{sbar} (1/2)^k ≤ 1`. -/
private lemma sum_half_pow_Icc_le_one (sbar : ℕ) :
    ∑ k ∈ Finset.Icc 1 sbar, ((1 / 2 : ℝ) ^ k) ≤ 1 := by
  induction sbar with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have h1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      -- Use exact formula `∑_{k=1}^M (1/2)^k = 1 - (1/2)^M`
      have hexact : ∀ M : ℕ, ∑ k ∈ Finset.Icc 1 M, ((1 / 2 : ℝ) ^ k) = 1 - (1 / 2 : ℝ) ^ M := by
        intro M
        induction M with
        | zero => simp
        | succ r ihr =>
          have hI : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnr : r + 1 ∉ Finset.Icc 1 r := by simp
          rw [hI, Finset.sum_insert hnr, ihr, pow_succ]
          ring
      rw [hexact]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
      linarith

/-- Clause (iv): cross-Gram bound `‖G_{S₀, A}‖_op² ≤ 56 τ_x² (τ_x² + κ) ρ` for all `A ⊆ S₀ᶜ`
with `1 ≤ |A| ≤ s̄`, restricted to the active-block event `G_{S₀} ⪯ (τ_x² + κ) I`. -/
lemma prob_clause_iv (s : Scales) {n p sbar : ℕ} (hn : 0 < n) (β0 : Fin p → ℝ)
    (hs0 : 1 ≤ (suppOf β0).card) (hsbar : (suppOf β0).card ≤ sbar) (hp : sbar < p)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    let S0 := suppOf β0
    let m : ℝ := (p : ℝ) - S0.card
    let ρ : ℝ := ((S0.card : ℝ) + Real.log n + sbar * Real.log (Real.exp 1 * m)) / n
    designLaw s n p
      {X | (∀ w : S0 → ℝ, w ⬝ᵥ (Truth.Gblk s ⟨X, β0⟩ S0 S0 *ᵥ w) ≤ (s.τx ^ 2 + κ) * sqNorm w) ∧
        ∃ A : Finset (Fin p), Disjoint A S0 ∧ 1 ≤ A.card ∧ A.card ≤ sbar ∧
          56 * s.τx ^ 2 * (s.τx ^ 2 + κ) * ρ <
            opNormRect (Truth.Gblk s ⟨X, β0⟩ S0 A) ^ 2} ≤
      ENNReal.ofReal (1 / (Real.exp 1 * m)) := by
  intro S0 m ρ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS0p : S0.card < p := lt_of_le_of_lt hsbar hp
  have hm1 : (1 : ℝ) ≤ m := by
    have : (S0.card : ℝ) + 1 ≤ p := by exact_mod_cast hS0p
    linarith
  have hm0 : 0 < m := by linarith
  have he := Real.exp_pos 1
  have hL1 : 1 ≤ Real.log (Real.exp 1 * m) := by
    rw [Real.log_mul he.ne' hm0.ne', Real.log_exp]
    linarith [Real.log_nonneg hm1]
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  -- Active-block condition as a predicate on `XS`
  let goodXS : Set (Matrix (Fin n) S0 ℝ) :=
    {XS | ∀ w : S0 → ℝ, sqNorm (XS *ᵥ w) / (n * s.σ ^ 2) ≤ (s.τx ^ 2 + κ) * sqNorm w}
  have hgood_eq : ∀ (X : Matrix (Fin n) (Fin p) ℝ),
      (∀ w : S0 → ℝ, w ⬝ᵥ (Truth.Gblk s ⟨X, β0⟩ S0 S0 *ᵥ w) ≤ (s.τx ^ 2 + κ) * sqNorm w) ↔
        colSubmatrix X S0 ∈ goodXS := by
    intro X
    refine forall_congr' fun w ↦ ?_
    have hq : w ⬝ᵥ (Truth.Gblk s ⟨X, β0⟩ S0 S0 *ᵥ w) =
        sqNorm (colSubmatrix X S0 *ᵥ w) / (n * s.σ ^ 2) := by
      have h1 : ∀ j ∉ S0, extZero w j = 0 := fun j hj ↦ extZero_of_not_mem w hj
      have h2 := quad_restr (Truth.G s ⟨X, β0⟩) h1
      rw [restr_extZero] at h2
      rw [Truth.Gblk, h2, Truth.dot_G_eq]
      congr 1; unfold sqNorm
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; simp only [mulVec, dotProduct, colSubmatrix, submatrix_apply, id_eq]
      rw [← sum_subtype_of_zero (U := S0) (f := fun j ↦ X i j * extZero w j)
        (fun j hj ↦ by simp [extZero_of_not_mem w hj])]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [extZero_coe]
    rw [hq]
  -- Choose `1/4`-nets on `ℝ^{S₀}` and on `ℝ^A` for every `A ⊆ S₀ᶜ`
  obtain ⟨N0, hN0net, hN0card⟩ := exists_net (ι := S0) (by norm_num : (0 : ℝ) < 1 / 4)
  have hN0c : (N0.card : ℝ) ≤ (9 : ℝ) ^ S0.card := by
    rw [Fintype.card_coe] at hN0card
    exact hN0card.trans (by norm_num)
  have hNA_ex : ∀ A : Finset (Fin p),
      ∃ NA : Finset (A → ℝ), IsNet (1 / 4) NA ∧ (NA.card : ℝ) ≤ (9 : ℝ) ^ A.card := by
    intro A
    obtain ⟨NA, h1, h2⟩ := exists_net (ι := A) (by norm_num : (0 : ℝ) < 1 / 4)
    rw [Fintype.card_coe] at h2
    exact ⟨NA, h1, h2.trans (by norm_num)⟩
  choose NA hNAnet hNAcard using hNA_ex
  -- For each `k ∈ [1, s̄]`, level `y_k` and `8 y_k / n ≤ 56 ρ`
  let yk : ℕ → ℝ := fun k ↦
    Real.log (Real.exp 1 * m) + k * Real.log 2 +
      Real.log ((p - S0.card).choose k : ℝ) + (k + S0.card) * Real.log 9
  have hyk_le : ∀ k : ℕ, 1 ≤ k → k ≤ sbar → yk k ≤ 7 * (n * ρ) := by
    intro k hk1 hksb
    have hk_pos : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hksb' : (k : ℝ) ≤ sbar := by exact_mod_cast hksb
    have hnρ : (n : ℝ) * ρ = S0.card + Real.log n + sbar * Real.log (Real.exp 1 * m) := by
      simp only [ρ]; field_simp
    have hch : Real.log ((p - S0.card).choose k : ℝ) ≤ k * Real.log (Real.exp 1 * m) := by
      have h1 : ((p - S0.card).choose k : ℝ) ≤ ((p - S0.card : ℕ) : ℝ) ^ k := by
        exact_mod_cast Nat.choose_le_pow (p - S0.card) k
      rw [Nat.cast_sub hS0p.le] at h1
      have h2 : m ^ k ≤ (Real.exp 1 * m) ^ k :=
        pow_le_pow_left₀ hm0.le (by nlinarith [Real.one_le_exp zero_le_one]) k
      by_cases hch0 : (p - S0.card).choose k = 0
      · rw [hch0, Nat.cast_zero, Real.log_zero]; positivity
      · have hpos : (0 : ℝ) < (p - S0.card).choose k := by exact_mod_cast Nat.pos_of_ne_zero hch0
        calc Real.log ((p - S0.card).choose k : ℝ)
            ≤ Real.log ((Real.exp 1 * m) ^ k) := Real.log_le_log hpos (h1.trans h2)
          _ = k * Real.log (Real.exp 1 * m) := Real.log_pow _ k
    have hlog2 := log_two_le_seven_tenths
    have hlog9 := log_nine_le_two_point_two
    have hS00 : (0 : ℝ) ≤ S0.card := Nat.cast_nonneg _
    have hkL : (k : ℝ) * Real.log (Real.exp 1 * m) ≤ sbar * Real.log (Real.exp 1 * m) :=
      mul_le_mul_of_nonneg_right hksb' (by linarith)
    rw [hnρ]
    simp only [yk]
    nlinarith
  -- Construct a measurable net-supremum superset of the bad event on `Matrix S0 × Matrix S0ᶜ`
  let netBadA : Finset (Fin p) →
      Set (Matrix (Fin n) S0 ℝ × Matrix (Fin n) {j : Fin p // j ∉ S0} ℝ) := fun A ↦
    {z | z.1 ∈ goodXS ∧ ∃ w ∈ N0, ∃ u ∈ NA A,
      √(2 * (s.τx ^ 2 * (s.τx ^ 2 + κ) / n) * yk A.card) <
        |w ⬝ᵥ (Truth.Gblk s ⟨designColMerge S0 z, β0⟩ S0 A *ᵥ u)|}
  let netBad : Set (Matrix (Fin n) S0 ℝ × Matrix (Fin n) {j : Fin p // j ∉ S0} ℝ) :=
    ⋃ k ∈ Finset.Icc 1 sbar, ⋃ A ∈ Finset.powersetCard k S0ᶜ, netBadA A
  have hgood_meas : MeasurableSet goodXS := by
    -- Closed in `Fin n → S0 → ℝ`, hence measurable; check via `N0` or direct closedness
    let hcast : Matrix (Fin n) S0 ℝ → (Fin n → S0 → ℝ) := id
    have hcm : Measurable hcast :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        Matrix.measurable_apply (i := i) (j := j)
    have hcl : IsClosed {XS : Fin n → S0 → ℝ |
        ∀ w : S0 → ℝ, sqNorm (Matrix.of XS *ᵥ w) / (n * s.σ ^ 2) ≤
          (s.τx ^ 2 + κ) * sqNorm w} := by
      have hEq : {XS : Fin n → S0 → ℝ |
          ∀ w : S0 → ℝ, sqNorm (Matrix.of XS *ᵥ w) / (n * s.σ ^ 2) ≤
            (s.τx ^ 2 + κ) * sqNorm w} =
          ⋂ w : S0 → ℝ, {XS | sqNorm (Matrix.of XS *ᵥ w) / (n * s.σ ^ 2) ≤
            (s.τx ^ 2 + κ) * sqNorm w} := by
        ext XS; simp
      rw [hEq]
      refine isClosed_iInter fun w ↦ isClosed_le ?_ continuous_const
      unfold sqNorm mulVec dotProduct
      fun_prop
    exact hcm hcl.measurableSet
  have hnetBad_meas : MeasurableSet netBad := by
    refine Finset.measurableSet_biUnion _ fun k _ ↦ Finset.measurableSet_biUnion _ fun A _ ↦ ?_
    have hEq : netBadA A = (Prod.fst ⁻¹' goodXS) ∩
        ⋃ w ∈ N0, ⋃ u ∈ NA A,
          {z : Matrix (Fin n) S0 ℝ × Matrix (Fin n) {j : Fin p // j ∉ S0} ℝ |
            √(2 * (s.τx ^ 2 * (s.τx ^ 2 + κ) / n) * yk A.card) <
              |w ⬝ᵥ (Truth.Gblk s ⟨designColMerge S0 z, β0⟩ S0 A *ᵥ u)|} := by
      ext z; simp [netBadA]
    rw [hEq]
    refine (measurable_fst hgood_meas).inter
      (Finset.measurableSet_biUnion _ fun w _ ↦ Finset.measurableSet_biUnion _ fun u _ ↦ ?_)
    have hm_bilin : Measurable fun z :
        Matrix (Fin n) S0 ℝ × Matrix (Fin n) {j : Fin p // j ∉ S0} ℝ ↦
        w ⬝ᵥ (Truth.Gblk s ⟨designColMerge S0 z, β0⟩ S0 A *ᵥ u) := by
      have hX : Measurable (designColMerge (n := n) S0) := (designColSplitEquiv S0).symm.measurable
      have hG : ∀ (j₁ : S0) (j₂ : A), Measurable fun X : Matrix (Fin n) (Fin p) ℝ ↦
          Truth.Gblk s ⟨X, β0⟩ S0 A j₁ j₂ := fun j₁ j₂ ↦ by
        have hs : Measurable fun X : Matrix (Fin n) (Fin p) ℝ ↦
            ∑ i : Fin n, X i j₁.1 * X i j₂.1 :=
          Finset.measurable_sum Finset.univ fun i _ ↦
            (Matrix.measurable_apply (i := i) (j := j₁.1)).mul
              (Matrix.measurable_apply (i := i) (j := j₂.1))
        simpa only [Truth.Gblk, Truth.G, submatrix_apply, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.transpose_apply, smul_eq_mul] using hs.const_mul (1 / ((n : ℝ) * s.σ ^ 2))
      have hinner : Measurable fun X : Matrix (Fin n) (Fin p) ℝ ↦
          ∑ j₁ : S0, w j₁ * ∑ j₂ : A, Truth.Gblk s ⟨X, β0⟩ S0 A j₁ j₂ * u j₂ :=
        Finset.measurable_sum Finset.univ fun j₁ _ ↦
          (Finset.measurable_sum Finset.univ fun j₂ _ ↦ (hG j₁ j₂).mul_const _).const_mul _
      exact hinner.comp hX
    exact measurableSet_lt measurable_const hm_bilin.abs
  -- Containment: original bad event ⊆ `designColSplitEquiv S0 ⁻¹' netBad`
  have hsub :
      {X : Matrix (Fin n) (Fin p) ℝ |
        (∀ w : S0 → ℝ, w ⬝ᵥ (Truth.Gblk s ⟨X, β0⟩ S0 S0 *ᵥ w) ≤ (s.τx ^ 2 + κ) * sqNorm w) ∧
        ∃ A : Finset (Fin p), Disjoint A S0 ∧ 1 ≤ A.card ∧ A.card ≤ sbar ∧
          56 * s.τx ^ 2 * (s.τx ^ 2 + κ) * ρ < opNormRect (Truth.Gblk s ⟨X, β0⟩ S0 A) ^ 2} ⊆
      designColSplitEquiv S0 ⁻¹' netBad := by
    intro X ⟨hgX, A, hdisj, hA1, hAsb, hlt⟩
    have hXS : colSubmatrix X S0 ∈ goodXS := (hgood_eq X).mp hgX
    have hAS : A ⊆ S0ᶜ := Finset.subset_compl_iff_disjoint_right.mpr hdisj
    refine Set.mem_iUnion₂.mpr ⟨A.card, Finset.mem_Icc.mpr ⟨hA1, hAsb⟩,
      Set.mem_iUnion₂.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨hAS, rfl⟩, hXS, ?_⟩⟩
    by_contra hno
    push Not at hno
    have hC0 : 0 ≤ √(2 * (s.τx ^ 2 * (s.τx ^ 2 + κ) / n) * yk A.card) := Real.sqrt_nonneg _
    have hop := opNormRect_le_two_mul_of_nets (Truth.Gblk s ⟨X, β0⟩ S0 A)
      hN0net (hNAnet A) hC0 (fun w hw u hu ↦ by
        simpa [designColSplitEquiv, designColMerge_split] using hno w hw u hu)
    have hyk0 : 0 ≤ yk A.card := by
      have : 0 ≤ Real.log ((p - S0.card).choose A.card : ℝ) := by
        have hA_le : A.card ≤ p - S0.card := by
          have := Finset.card_le_card hAS
          rwa [Finset.card_compl, Fintype.card_fin] at this
        have h1 : (1 : ℝ) ≤ (p - S0.card).choose A.card := by
          exact_mod_cast Nat.choose_pos hA_le
        exact Real.log_nonneg h1
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hlog9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
      simp only [yk]; positivity
    have hsq : opNormRect (Truth.Gblk s ⟨X, β0⟩ S0 A) ^ 2 ≤
        8 * s.τx ^ 2 * (s.τx ^ 2 + κ) * (yk A.card / n) := by
      have h1 := pow_le_pow_left₀ (opNormRect_nonneg _) hop 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
      exact h1.trans (le_of_eq (by ring))
    have h7 : yk A.card / n ≤ 7 * ρ := by
      rw [div_le_iff₀ hn']
      linarith [hyk_le A.card hA1 hAsb]
    have h56 : 8 * s.τx ^ 2 * (s.τx ^ 2 + κ) * (yk A.card / n) ≤
        56 * s.τx ^ 2 * (s.τx ^ 2 + κ) * ρ := by
      have : 0 ≤ 8 * s.τx ^ 2 * (s.τx ^ 2 + κ) := by positivity
      nlinarith
    linarith
  -- Section bound for fixed `XS`
  have hsec : ∀ XS : Matrix (Fin n) S0 ℝ,
      designLawCols s n {j : Fin p // j ∉ S0} (Prod.mk XS ⁻¹' netBad) ≤
        ENNReal.ofReal (1 / (Real.exp 1 * m)) := by
    intro XS
    by_cases hXS : XS ∈ goodXS
    · -- For fixed `k`, `A`, `w ∈ N0`, `u ∈ NA A`, bound the bilinear Gaussian tail
      have hwu : ∀ (k : ℕ), 1 ≤ k → k ≤ sbar →
          ∀ A ∈ Finset.powersetCard k S0ᶜ, ∀ w ∈ N0, ∀ u ∈ NA A,
          designLawCols s n {j : Fin p // j ∉ S0}
            {XR | √(2 * (s.τx ^ 2 * (s.τx ^ 2 + κ) / n) * yk k) <
              |w ⬝ᵥ (Truth.Gblk s ⟨designColMerge S0 (XS, XR), β0⟩ S0 A *ᵥ u)|} ≤
            ENNReal.ofReal (Real.exp (-yk k)) := by
        intro k hk1 hksb A hA w hw u hu
        have hAS : A ⊆ S0ᶜ := (Finset.mem_powersetCard.mp hA).1
        have hAcard : A.card = k := (Finset.mem_powersetCard.mp hA).2
        have hdisjA : Disjoint A S0 := Finset.subset_compl_iff_disjoint_right.mp hAS
        have hyk_pos : 0 < yk k := by
          have hk_le : k ≤ p - S0.card := by
            have := Finset.card_le_card hAS
            rw [Finset.card_compl, Fintype.card_fin, hAcard] at this
            exact this
          have h1 : (1 : ℝ) ≤ (p - S0.card).choose k := by exact_mod_cast Nat.choose_pos hk_le
          have hlogc : 0 ≤ Real.log ((p - S0.card).choose k : ℝ) := Real.log_nonneg h1
          have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          have hlog9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
          simp only [yk]; positivity
        have hsc := measurePreserving_scaleMat_design s n {j : Fin p // j ∉ S0}
        let a : Fin n → {j : Fin p // j ∉ S0} → ℝ := fun i l ↦
          if h : l.1 ∈ A then
            (s.τx * s.σ) * (XS *ᵥ w) i * u ⟨l.1, h⟩ / (n * s.σ ^ 2)
          else 0
        have hasq : ∑ i : Fin n, ∑ l : {j : Fin p // j ∉ S0}, a i l ^ 2 ≤
            s.τx ^ 2 * (s.τx ^ 2 + κ) / n := by
          have hσ := s.σ_pos
          have hinner : ∀ i : Fin n,
              ∑ l : {j : Fin p // j ∉ S0}, a i l ^ 2 =
                ((s.τx * s.σ) * (XS *ᵥ w) i / (n * s.σ ^ 2)) ^ 2 * sqNorm u := by
            intro i
            let emb : A ↪ {j : Fin p // j ∉ S0} :=
              ⟨fun j ↦ ⟨j.1, Finset.disjoint_left.mp hdisjA j.2⟩,
                fun b c h ↦ Subtype.ext (by simpa using h)⟩
            have h1 := Finset.sum_subset_zero_on_sdiff (s₁ := Finset.univ.map emb)
              (s₂ := Finset.univ) (f := fun l : {j : Fin p // j ∉ S0} ↦ a i l ^ 2)
              (Finset.subset_univ _)
              (fun l hl ↦ by
                simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, true_and,
                  not_exists] at hl
                have hnot : l.1 ∉ A := fun h ↦ hl ⟨l.1, h⟩ (Subtype.ext rfl)
                simp [a, hnot]) (fun _ _ ↦ rfl)
            rw [← h1, Finset.sum_map]
            unfold sqNorm
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            change (if h : j.1 ∈ A then (s.τx * s.σ) * (XS *ᵥ w) i * u ⟨j.1, h⟩ / (n * s.σ ^ 2)
              else 0) ^ 2 = _
            rw [dite_eq_left j.2]
            ring
          simp_rw [hinner, hNAnet A |>.1 u hu, mul_one]
          have hsum_eq : ∑ i : Fin n, ((s.τx * s.σ) * (XS *ᵥ w) i / (n * s.σ ^ 2)) ^ 2 =
              (s.τx ^ 2 / n) * (sqNorm (XS *ᵥ w) / (n * s.σ ^ 2)) := by
            unfold sqNorm
            rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp
          rw [hsum_eq]
          have hXw := hXS w
          rw [hN0net.1 w hw, mul_one] at hXw
          calc (s.τx ^ 2 / n) * (sqNorm (XS *ᵥ w) / (n * s.σ ^ 2))
              ≤ (s.τx ^ 2 / n) * (s.τx ^ 2 + κ) :=
                mul_le_mul_of_nonneg_left hXw (by positivity)
            _ = s.τx ^ 2 * (s.τx ^ 2 + κ) / n := by ring
        have hbilin_eq : ∀ V : Matrix (Fin n) {j : Fin p // j ∉ S0} ℝ,
            w ⬝ᵥ (Truth.Gblk s ⟨designColMerge S0 (XS, (s.τx * s.σ) • V), β0⟩ S0 A *ᵥ u) =
              ∑ i : Fin n, ∑ l : {j : Fin p // j ∉ S0}, a i l * V i l := by
          intro V
          simp only [dotProduct, mulVec, Truth.Gblk, Truth.G, submatrix_apply, Matrix.smul_apply,
            Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
          calc ∑ j₁ : S0, w j₁ * ∑ j₂ : A,
                (1 / (n * s.σ ^ 2) * ∑ i : Fin n,
                  designColMerge S0 (XS, (s.τx * s.σ) • V) i j₁.1 *
                    designColMerge S0 (XS, (s.τx * s.σ) • V) i j₂.1) * u j₂
              = ∑ j₁ : S0, ∑ j₂ : A, ∑ i : Fin n,
                  (w j₁ * XS i j₁) * (s.τx * s.σ * V i ⟨j₂.1, Finset.disjoint_left.mp hdisjA j₂.2⟩ *
                    u j₂) / (n * s.σ ^ 2) := by
                refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hj₁ : designColMerge S0 (XS, (s.τx * s.σ) • V) i j₁.1 = XS i j₁ := by
                  simp [designColMerge, j₁.2]
                have hj₂ : designColMerge S0 (XS, (s.τx * s.σ) • V) i j₂.1 =
                    s.τx * s.σ * V i ⟨j₂.1, Finset.disjoint_left.mp hdisjA j₂.2⟩ := by
                  simp [designColMerge, Finset.disjoint_left.mp hdisjA j₂.2]
                rw [hj₁, hj₂]; ring
            _ = ∑ i : Fin n, ∑ j₂ : A,
                  (s.τx * s.σ * (XS *ᵥ w) i * u j₂ / (n * s.σ ^ 2)) *
                    V i ⟨j₂.1, Finset.disjoint_left.mp hdisjA j₂.2⟩ := by
                rw [Finset.sum_comm]
                calc ∑ j₂ : A, ∑ j₁ : S0, ∑ i : Fin n, _
                    = ∑ j₂ : A, ∑ i : Fin n, ∑ j₁ : S0,
                        (w j₁ * XS i j₁) *
                          (s.τx * s.σ * V i ⟨j₂.1, Finset.disjoint_left.mp hdisjA j₂.2⟩ * u j₂) /
                          (n * s.σ ^ 2) :=
                      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                  _ = ∑ i : Fin n, ∑ j₂ : A, ∑ j₁ : S0, _ := Finset.sum_comm
                  _ = _ := by
                      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
                      rw [← Finset.sum_div, ← Finset.sum_mul]
                      have hXw : ∑ j₁ : S0, w j₁ * XS i j₁ = (XS *ᵥ w) i := by
                        simp only [mulVec, dotProduct]
                        exact Finset.sum_congr rfl fun j₁ _ ↦ mul_comm _ _
                      rw [hXw]; ring
            _ = ∑ i : Fin n, ∑ l : {j : Fin p // j ∉ S0}, a i l * V i l := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                let emb : A ↪ {j : Fin p // j ∉ S0} :=
                  ⟨fun j ↦ ⟨j.1, Finset.disjoint_left.mp hdisjA j.2⟩,
                    fun b c h ↦ Subtype.ext (by simpa using h)⟩
                have h1 := Finset.sum_subset_zero_on_sdiff (s₁ := Finset.univ.map emb)
                  (s₂ := Finset.univ) (f := fun l : {j : Fin p // j ∉ S0} ↦ a i l * V i l)
                  (Finset.subset_univ _)
                  (fun l hl ↦ by
                    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, true_and,
                      not_exists] at hl
                    have hnot : l.1 ∉ A := fun h ↦ hl ⟨l.1, h⟩ (Subtype.ext rfl)
                    simp [a, hnot]) (fun _ _ ↦ rfl)
                rw [← h1, Finset.sum_map]
                refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
                change _ = (if h : j₂.1 ∈ A then
                    (s.τx * s.σ) * (XS *ᵥ w) i * u ⟨j₂.1, h⟩ / (n * s.σ ^ 2) else 0) * _
                rw [dite_eq_left j₂.2]
                rfl
        have hsubV :
            (fun V ↦ (s.τx * s.σ) • V) ⁻¹'
              {XR | √(2 * (s.τx ^ 2 * (s.τx ^ 2 + κ) / n) * yk k) <
                |w ⬝ᵥ (Truth.Gblk s ⟨designColMerge S0 (XS, XR), β0⟩ S0 A *ᵥ u)|} ⊆
            {V : Matrix (Fin n) {j : Fin p // j ∉ S0} ℝ |
              √(2 * (∑ i, ∑ l, a i l ^ 2) * yk k) < |∑ i, ∑ l, a i l * V i l|} := by
          intro V hV
          simp only [mem_preimage, mem_ofPred_eq] at hV ⊢
          rw [← hbilin_eq V]
          refine lt_of_le_of_lt ?_ hV
          exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hasq zero_le_two) hyk_pos.le)
        calc designLawCols s n {j : Fin p // j ∉ S0} _
            = GaussConc.gaussMatLaw (Fin n) {j : Fin p // j ∉ S0}
                ((fun V ↦ (s.τx * s.σ) • V) ⁻¹' _) :=
              designLawCols_apply_eq_scale s n {j : Fin p // j ∉ S0} _
          _ ≤ GaussConc.gaussMatLaw (Fin n) {j : Fin p // j ∉ S0}
                {V | √(2 * (∑ i, ∑ l, a i l ^ 2) * yk k) < |∑ i, ∑ l, a i l * V i l|} :=
              measure_mono hsubV
          _ ≤ ENNReal.ofReal (Real.exp (-yk k)) := gaussMat_lin_tail a hyk_pos
      -- Union bound over `w ∈ N0`, `u ∈ NA A`, `A ∈ powersetCard k S0ᶜ`, `k ∈ Icc 1 sbar`
      have hsec_eq : Prod.mk XS ⁻¹' netBad =
          ⋃ k ∈ Finset.Icc 1 sbar, ⋃ A ∈ Finset.powersetCard k S0ᶜ,
            ⋃ w ∈ N0, ⋃ u ∈ NA A,
              {XR | √(2 * (s.τx ^ 2 * (s.τx ^ 2 + κ) / n) * yk k) <
                |w ⬝ᵥ (Truth.Gblk s ⟨designColMerge S0 (XS, XR), β0⟩ S0 A *ᵥ u)|} := by
        ext XR
        simp only [mem_preimage, netBad, netBadA, mem_iUnion, mem_ofPred_eq, hXS, true_and]
        constructor
        · rintro ⟨k, hk, A, hA, w, hw, u, hu, hlt⟩
          have hcard : A.card = k := (Finset.mem_powersetCard.mp hA).2
          exact ⟨k, hk, A, hA, w, hw, u, hu, by rwa [← hcard]⟩
        · rintro ⟨k, hk, A, hA, w, hw, u, hu, hlt⟩
          have hcard : A.card = k := (Finset.mem_powersetCard.mp hA).2
          exact ⟨k, hk, A, hA, w, hw, u, hu, by rwa [hcard]⟩
      rw [hsec_eq]
      have hk_bound : ∀ k ∈ Finset.Icc 1 sbar,
          designLawCols s n {j : Fin p // j ∉ S0}
            (⋃ A ∈ Finset.powersetCard k S0ᶜ, ⋃ w ∈ N0, ⋃ u ∈ NA A,
              {XR | √(2 * (s.τx ^ 2 * (s.τx ^ 2 + κ) / n) * yk k) <
                |w ⬝ᵥ (Truth.Gblk s ⟨designColMerge S0 (XS, XR), β0⟩ S0 A *ᵥ u)|}) ≤
            ENNReal.ofReal (1 / (Real.exp 1 * m) * (1 / 2 : ℝ) ^ k) := by
        intro k hk
        obtain ⟨hk1, hksb⟩ := Finset.mem_Icc.mp hk
        have hA_b : ∀ A ∈ Finset.powersetCard k S0ᶜ,
            designLawCols s n {j : Fin p // j ∉ S0}
              (⋃ w ∈ N0, ⋃ u ∈ NA A,
                {XR | √(2 * (s.τx ^ 2 * (s.τx ^ 2 + κ) / n) * yk k) <
                  |w ⬝ᵥ (Truth.Gblk s ⟨designColMerge S0 (XS, XR), β0⟩ S0 A *ᵥ u)|}) ≤
              ENNReal.ofReal ((9 : ℝ) ^ (k + S0.card) * Real.exp (-yk k)) := by
          intro A hA
          have hAcard : A.card = k := (Finset.mem_powersetCard.mp hA).2
          let Ewu : (S0 → ℝ) → (A → ℝ) → Set (Matrix (Fin n) {j : Fin p // j ∉ S0} ℝ) :=
            fun w u ↦ {XR | √(2 * (s.τx ^ 2 * (s.τx ^ 2 + κ) / n) * yk k) <
              |w ⬝ᵥ (Truth.Gblk s ⟨designColMerge S0 (XS, XR), β0⟩ S0 A *ᵥ u)|}
          refine (measure_biUnion_finset_le N0 fun w ↦ ⋃ u ∈ NA A, Ewu w u).trans ?_
          have h2 : ∀ w ∈ N0,
              designLawCols s n {j : Fin p // j ∉ S0} (⋃ u ∈ NA A, Ewu w u) ≤
                ENNReal.ofReal ((9 : ℝ) ^ k * Real.exp (-yk k)) := fun w hw ↦ by
            refine (measure_biUnion_finset_le (NA A) (Ewu w)).trans ?_
            refine (Finset.sum_le_sum fun u hu ↦ hwu k hk1 hksb A hA w hw u hu).trans ?_
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
              (by simpa [hAcard] using hNAcard A) (Real.exp_pos _).le)
          refine (Finset.sum_le_sum h2).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (N0.card : ℝ) * ((9 : ℝ) ^ k * Real.exp (-yk k))
              ≤ (9 : ℝ) ^ S0.card * ((9 : ℝ) ^ k * Real.exp (-yk k)) :=
                mul_le_mul_of_nonneg_right hN0c (by positivity)
            _ = (9 : ℝ) ^ (k + S0.card) * Real.exp (-yk k) := by rw [pow_add]; ring
        refine (measure_biUnion_finset_le (Finset.powersetCard k S0ᶜ) _).trans ?_
        refine (Finset.sum_le_sum hA_b).trans ?_
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hch0 : (p - S0.card).choose k = 0
        · rw [hch0, Nat.cast_zero, zero_mul]; positivity
        · have hch_pos : (0 : ℝ) < (p - S0.card).choose k := by
            exact_mod_cast Nat.pos_of_ne_zero hch0
          have hexp : Real.exp (-yk k) =
              (1 / (Real.exp 1 * m)) * (1 / 2 : ℝ) ^ k *
                ((p - S0.card).choose k : ℝ)⁻¹ * ((9 : ℝ) ^ (k + S0.card))⁻¹ := by
            simp only [yk]
            rw [show -(Real.log (Real.exp 1 * m) + ↑k * Real.log 2 +
                Real.log ↑((p - S0.card).choose k) + (↑k + ↑S0.card) * Real.log 9) =
                -Real.log (Real.exp 1 * m) + -(↑k * Real.log 2) +
                -Real.log ↑((p - S0.card).choose k) + -(↑(k + S0.card) * Real.log 9) by
                push_cast; ring]
            rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
              Real.exp_neg, Real.exp_neg, Real.exp_log (mul_pos he hm0),
              Real.exp_log hch_pos, Real.exp_nat_mul, Real.exp_nat_mul,
              Real.exp_log (by norm_num : (0 : ℝ) < 2),
              Real.exp_log (by norm_num : (0 : ℝ) < 9)]
            rw [one_div, one_div, inv_pow]
          rw [hexp]
          have h9 : (9 : ℝ) ^ (k + S0.card) ≠ 0 := by positivity
          field_simp
          rfl
      calc designLawCols s n {j : Fin p // j ∉ S0} (⋃ k ∈ Finset.Icc 1 sbar, _)
          ≤ ∑ k ∈ Finset.Icc 1 sbar, designLawCols s n {j : Fin p // j ∉ S0} _ :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 sbar,
              ENNReal.ofReal (1 / (Real.exp 1 * m) * (1 / 2 : ℝ) ^ k) :=
            Finset.sum_le_sum hk_bound
        _ = ENNReal.ofReal (∑ k ∈ Finset.Icc 1 sbar, (1 / (Real.exp 1 * m) * (1 / 2 : ℝ) ^ k)) :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity).symm
        _ ≤ ENNReal.ofReal (1 / (Real.exp 1 * m)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.mul_sum]
            exact mul_le_of_le_one_right (by positivity) (sum_half_pow_Icc_le_one sbar)
    · have hemp : Prod.mk XS ⁻¹' netBad = ∅ := by
        ext XR; simp [netBad, netBadA, hXS]
      rw [hemp, measure_empty]; exact zero_le
  have hmp := measurePreserving_designColSplit s (n := n) S0
  calc designLaw s n p _
      ≤ designLaw s n p (designColSplitEquiv S0 ⁻¹' netBad) := measure_mono hsub
    _ = ((designLawCols s n S0).prod (designLawCols s n {j : Fin p // j ∉ S0})) netBad :=
        hmp.measure_preimage hnetBad_meas.nullMeasurableSet
    _ = ∫⁻ XS, designLawCols s n {j : Fin p // j ∉ S0} (Prod.mk XS ⁻¹' netBad)
          ∂designLawCols s n S0 := Measure.prod_apply hnetBad_meas
    _ ≤ ∫⁻ _, ENNReal.ofReal (1 / (Real.exp 1 * m)) ∂designLawCols s n S0 :=
        lintegral_mono hsec
    _ = ENNReal.ofReal (1 / (Real.exp 1 * m)) := by simp

end ClauseProbs

/-! ### Householder rotation and clause (v) of `cE_des` -/

section ClauseV

/-- Symmetric orthogonal Householder reflection mapping `e_{j₀}` to a given unit vector `u`. -/
noncomputable def householderUnit {ι : Type*} [Fintype ι] [DecidableEq ι] (j₀ : ι)
    (u : ι → ℝ) : Matrix ι ι ℝ :=
  if u = Pi.single j₀ 1 then 1
  else 1 - (2 / sqNorm (u - Pi.single j₀ 1)) •
    vecMulVec (u - Pi.single j₀ 1) (u - Pi.single j₀ 1)

lemma householderUnit_props {ι : Type*} [Fintype ι] [DecidableEq ι] (j₀ : ι) {u : ι → ℝ}
    (hu : sqNorm u = 1) :
    let H := householderUnit j₀ u
    Hᵀ = H ∧ H * H = 1 ∧ H *ᵥ Pi.single j₀ 1 = u ∧ H *ᵥ u = Pi.single j₀ 1 := by
  intro H
  by_cases h : u = Pi.single j₀ 1
  · have hH : H = 1 := by simp [H, householderUnit, h]
    rw [hH, h]
    exact ⟨transpose_one, Matrix.one_mul 1, one_mulVec _, one_mulVec _⟩
  · have hH : H = 1 - (2 / sqNorm (u - Pi.single j₀ 1)) •
        vecMulVec (u - Pi.single j₀ 1) (u - Pi.single j₀ 1) := by
      simp [H, householderUnit, h]
    set e := (Pi.single j₀ 1 : ι → ℝ)
    set v := u - e
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr h
    have hv2 : 0 < sqNorm v := sqNorm_pos hv_ne
    have he1 : sqNorm e = 1 := by simp [e, sqNorm, Pi.single_apply]
    have hve : v ⬝ᵥ e = -sqNorm v / 2 := by
      have hsq : sqNorm v = sqNorm u - 2 * (u ⬝ᵥ e) + sqNorm e := sqNorm_sub u e
      have hdot : v ⬝ᵥ e = u ⬝ᵥ e - sqNorm e := by
        simp only [v, sub_dotProduct, ← sqNorm_eq_dot]
      rw [hu, he1] at hsq
      rw [he1] at hdot
      linarith
    have hT : Hᵀ = H := by
      rw [hH, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
    have hsqH : H * H = 1 := by
      rw [hH]
      have hvv : vecMulVec v v * vecMulVec v v = sqNorm v • vecMulVec v v := by
        rw [vecMulVec_mul_vecMulVec, ← sqNorm_eq_dot]
        ext a b; simp [vecMulVec_apply]; ring
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, hvv, smul_smul]
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hv0 := hv2.ne'
      field_simp
      ring
    have hHe : H *ᵥ e = u := by
      rw [hH, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec_eq, smul_smul, hve]
      have hc : 2 / sqNorm v * (-sqNorm v / 2) = -1 := by
        have := hv2.ne'; field_simp
      rw [hc]
      ext i; simp [v]
    have hHu : H *ᵥ u = e := by
      rw [← hHe, mulVec_mulVec, hsqH, one_mulVec]
    exact ⟨hT, hsqH, hHe, hHu⟩

/-- Right-multiplying an i.i.d. `N(0, 1)` matrix by an orthogonal matrix preserves `gaussMatLaw`. -/
lemma measurePreserving_mul_orth {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hT : Hᵀ = H) (hH : H * H = 1) :
    MeasurePreserving (fun V : Matrix (Fin n) ι ℝ ↦ V * H)
      (GaussConc.gaussMatLaw (Fin n) ι) (GaussConc.gaussMatLaw (Fin n) ι) := by
  have hm : Measurable fun V : Matrix (Fin n) ι ℝ ↦ V * H :=
    Matrix.measurable_iff.mpr fun i j ↦ by
      have hsum : Measurable fun V : Matrix (Fin n) ι ℝ ↦ ∑ k : ι, V i k * H k j :=
        Finset.measurable_sum Finset.univ fun k _ ↦
          (Matrix.measurable_apply (i := i) (j := k)).mul_const _
      exact hsum
  refine ⟨hm, ?_⟩
  let e := GaussConc.matUncurryEquiv (Fin n) ι
  have hmp := GaussConc.measurePreserving_matUncurry (Fin n) ι
  -- Apply `stdGauss_map_orthRows` to the uncurried linear map
  let W : (Fin n × ι) → (Fin n × ι) → ℝ :=
    fun p q ↦ if q.1 = p.1 then H q.2 p.2 else 0
  have hW_orth : ∀ p₁ p₂ : Fin n × ι, p₁ ≠ p₂ → ∑ q, W p₁ q * W p₂ q = 0 := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
    by_cases hi : i₁ = i₂
    · subst hi
      have hj : j₁ ≠ j₂ := fun h ↦ hne (by rw [h])
      rw [Fintype.sum_prod_type]
      simp only [W, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
      have hmul : ∑ k : ι, H k j₁ * H k j₂ = (Hᵀ * H) j₁ j₂ := by
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      rw [hmul, hT, hH, Matrix.one_apply_ne hj]
    · refine Finset.sum_eq_zero fun ⟨i, k⟩ _ ↦ ?_
      simp only [W]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hi
      · simp
      · simp
      · simp
  have hW_norm : ∀ p : Fin n × ι, ∑ q, W p q ^ 2 = 1 := by
    intro ⟨i, j⟩
    rw [Fintype.sum_prod_type]
    simp only [W, ite_pow, zero_pow two_ne_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    have hmul : ∑ k : ι, H k j ^ 2 = (Hᵀ * H) j j := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, sq]
    rw [hmul, hT, hH, Matrix.one_apply_eq]
  have hlin : (fun x : Fin n × ι → ℝ ↦ fun p ↦ ∑ q, W p q * x q) ∘ e =
      e ∘ (fun V : Matrix (Fin n) ι ℝ ↦ V * H) := by
    funext V ⟨i, j⟩
    simp only [Function.comp_apply, e, GaussConc.matUncurryEquiv, MeasurableEquiv.coe_mk,
      Fintype.sum_prod_type, W, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hmap_e : ((GaussConc.gaussMatLaw (Fin n) ι).map (fun V ↦ V * H)).map e =
      GaussConc.stdGaussLaw (Fin n × ι) := by
    rw [Measure.map_map e.measurable hm, ← hlin, ← Measure.map_map
      (measurable_pi_iff.mpr fun p ↦ Finset.measurable_sum Finset.univ fun q _ ↦
        (measurable_pi_apply q).const_mul _) e.measurable, hmp.map_eq,
      stdGauss_map_orthRows W hW_orth]
    simp only [hW_norm, Real.toNNReal_one]
  exact e.map_measurableEquiv_injective (hmap_e.trans hmp.map_eq.symm)

/-- Split one column `j₀` out of an `n × ι` matrix. -/
private def colSplitSingle {n : ℕ} {ι : Type*} [DecidableEq ι] (j₀ : ι) :
    Matrix (Fin n) ι ℝ ≃ᵐ (Fin n → ℝ) × Matrix (Fin n) {j : ι // j ≠ j₀} ℝ where
  toFun W := (fun i ↦ W i j₀, fun i j ↦ W i j.1)
  invFun p i j := if h : j = j₀ then p.1 i else p.2 i ⟨j, h⟩
  left_inv W := by ext i j; by_cases h : j = j₀ <;> simp [h]
  right_inv p := Prod.ext (funext fun i ↦ by simp) (Matrix.ext fun i j ↦ by simp [j.2])
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ Matrix.measurable_apply (i := i) (j := j₀)).prodMk
      (Matrix.measurable_iff.mpr fun i j ↦ Matrix.measurable_apply (i := i) (j := j.1))
  measurable_invFun := Matrix.measurable_iff.mpr fun i j ↦ by
    change Measurable fun p : (Fin n → ℝ) × Matrix (Fin n) {j : ι // j ≠ j₀} ℝ ↦
      if h : j = j₀ then p.1 i else p.2 i ⟨j, h⟩
    by_cases h : j = j₀
    · simp only [h, dite_true]
      exact (measurable_pi_apply i).comp measurable_fst
    · simp only [h, dite_false]
      exact (Matrix.measurable_apply (i := i) (j := (⟨j, h⟩ : {j : ι // j ≠ j₀}))).comp
        measurable_snd

private lemma measurePreserving_colSplitSingle {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j₀ : ι) :
    MeasurePreserving (colSplitSingle (n := n) j₀) (GaussConc.gaussMatLaw (Fin n) ι)
      ((GaussConc.stdGaussLaw (Fin n)).prod
        (GaussConc.gaussMatLaw (Fin n) {j : ι // j ≠ j₀})) := by
  let pred : Fin n × ι → Prop := fun q ↦ q.2 = j₀
  let e1 : {q : Fin n × ι // pred q} ≃ Fin n :=
    { toFun := fun q ↦ q.1.1
      invFun := fun i ↦ ⟨(i, j₀), rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hj⟩ ↦ Subtype.ext (Prod.ext rfl hj.symm)
      right_inv := fun _ ↦ rfl }
  let e2 : {q : Fin n × ι // ¬ pred q} ≃ Fin n × {j : ι // j ≠ j₀} :=
    { toFun := fun q ↦ (q.1.1, ⟨q.1.2, q.2⟩)
      invFun := fun r ↦ ⟨(r.1, r.2.1), r.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have ha := GaussConc.measurePreserving_matUncurry (Fin n) ι
  have hb := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin n × ι ↦ gaussianReal 0 1) pred
  have hc1 := measurePreserving_piCongrLeft (fun _ : Fin n ↦ gaussianReal 0 1) e1
  have hc2 := measurePreserving_piCongrLeft
    (fun _ : Fin n × {j : ι // j ≠ j₀} ↦ gaussianReal 0 1) e2
  have hd2 := (GaussConc.measurePreserving_matUncurry (Fin n) {j : ι // j ≠ j₀}).symm
    (GaussConc.matUncurryEquiv (Fin n) {j : ι // j ≠ j₀})
  have hcomp := (hc1.prod (hd2.comp hc2)).comp (hb.comp ha)
  have hfn : (colSplitSingle (n := n) j₀ : Matrix (Fin n) ι ℝ → _) =
      Prod.map (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e1)
        ((GaussConc.matUncurryEquiv (Fin n) {j : ι // j ≠ j₀}).symm ∘
          MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e2) ∘
        MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) pred ∘
        GaussConc.matUncurryEquiv (Fin n) ι := by
    funext W
    refine Prod.ext (funext fun i ↦ ?_) (Matrix.ext fun i j ↦ ?_)
    · change W i j₀ = (Equiv.piCongrLeft (fun _ ↦ ℝ) e1
          (fun q : {q : Fin n × ι // pred q} ↦ W q.1.1 q.1.2)) i
      rw [show i = e1 ⟨(i, j₀), rfl⟩ by rfl]
      simp only [Equiv.piCongrLeft_apply_apply]
      rfl
    · change W i j.1 = (Equiv.piCongrLeft (fun _ ↦ ℝ) e2
          (fun q : {q : Fin n × ι // ¬ pred q} ↦ W q.1.1 q.1.2)) (i, j)
      rw [show (i, j) = e2 ⟨(i, j.1), j.2⟩ by rfl]
      simp only [Equiv.piCongrLeft_apply_apply]
  rw [hfn]; exact hcomp

/-- Probability bound for the single-column deviation event of an i.i.d. `N(0, 1)` matrix. -/
private lemma prob_clause_v_goodW {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : 0 < n) (j₀ : ι) {x : ℝ} (hxpos : 0 < x) :
    let goodW : Set (Matrix (Fin n) ι ℝ) :=
      {W | |sqNorm (fun i ↦ W i j₀) / n - 1| ≤ 2 * √(x / n) + 2 * x / n ∧
        √(sqNorm (fun i ↦ W i j₀)) ≤ √(n : ℝ) + √(2 * x) ∧
        √(∑ j : {j : ι // j ≠ j₀}, (∑ i : Fin n, W i j.1 * W i j₀) ^ 2) ≤
          √(sqNorm (fun i ↦ W i j₀)) * (√(Fintype.card ι : ℝ) + √(2 * x))}
    GaussConc.gaussMatLaw (Fin n) ι goodWᶜ ≤ ENNReal.ofReal (4 * Real.exp (-x)) := by
  intro goodW
  let B1 : Set (Fin n → ℝ) := {z | 2 * √(x / n) + 2 * x / n < |sqNorm z / n - 1|}
  let B2 : Set (Fin n → ℝ) := {z | √(n : ℝ) + √(2 * x) < √(sqNorm z)}
  let B3 : Set ((Fin n → ℝ) × Matrix (Fin n) {j : ι // j ≠ j₀} ℝ) :=
    {p | √(sqNorm p.1) * (√(Fintype.card ι : ℝ) + √(2 * x)) <
      √(∑ j : {j : ι // j ≠ j₀}, (∑ i : Fin n, p.2 i j * p.1 i) ^ 2)}
  have hB1m : MeasurableSet B1 :=
    measurableSet_lt measurable_const
      (((continuous_sqNorm.measurable.div_const _).sub measurable_const).abs)
  have hB2m : MeasurableSet B2 :=
    measurableSet_lt measurable_const (continuous_sqNorm.measurable.sqrt)
  have hB3m : MeasurableSet B3 := by
    have hL : Measurable fun p : (Fin n → ℝ) × Matrix (Fin n) {j : ι // j ≠ j₀} ℝ ↦
        √(sqNorm p.1) * (√(Fintype.card ι : ℝ) + √(2 * x)) :=
      ((continuous_sqNorm.measurable.comp measurable_fst).sqrt).mul_const _
    have hR : Measurable fun p : (Fin n → ℝ) × Matrix (Fin n) {j : ι // j ≠ j₀} ℝ ↦
        √(∑ j : {j : ι // j ≠ j₀}, (∑ i : Fin n, p.2 i j * p.1 i) ^ 2) := by
      refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).sqrt
      refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).pow_const 2
      exact ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_snd).mul
        ((measurable_pi_apply i).comp measurable_fst)
    exact measurableSet_lt hL hR
  have hB1 : GaussConc.stdGaussLaw (Fin n) B1 ≤ ENNReal.ofReal (2 * Real.exp (-x)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (chiSq_two_sided hn hxpos)
  have hB2 : GaussConc.stdGaussLaw (Fin n) B2 ≤ ENNReal.ofReal (Real.exp (-x)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (GaussConc.gauss_vec_norm_tail n hxpos.le)
  have hB3_sec : ∀ z : Fin n → ℝ,
      GaussConc.gaussMatLaw (Fin n) {j : ι // j ≠ j₀} (Prod.mk z ⁻¹' B3) ≤
        ENNReal.ofReal (Real.exp (-x)) := by
    intro z
    by_cases hz : z = 0
    · have hemp : Prod.mk z ⁻¹' B3 = ∅ := by
        ext W'; simp [B3, hz, sqNorm]
      rw [hemp, measure_empty]; exact zero_le
    · have hzpos : 0 < √(sqNorm z) := Real.sqrt_pos.mpr (sqNorm_pos hz)
      let r := √(sqNorm z)
      let d := Fintype.card {j : ι // j ≠ j₀}
      have hd_le : d ≤ Fintype.card ι := Fintype.card_subtype_le (fun j : ι ↦ j ≠ j₀)
      let eJ : {j : ι // j ≠ j₀} ≃ Fin d := Fintype.equivFin _
      let L : Matrix (Fin n) {j : ι // j ≠ j₀} ℝ → (Fin d → ℝ) :=
        fun W' m ↦ ∑ i : Fin n, (z i / r) * W' i (eJ.symm m)
      have hL_mp : MeasurePreserving L
          (GaussConc.gaussMatLaw (Fin n) {j : ι // j ≠ j₀})
          (GaussConc.stdGaussLaw (Fin d)) := by
        have hLm : Measurable L := measurable_pi_iff.mpr fun m ↦
          Finset.measurable_sum Finset.univ fun i _ ↦
            (Matrix.measurable_apply (i := i) (j := eJ.symm m)).const_mul _
        refine ⟨hLm, ?_⟩
        let hmu := GaussConc.measurePreserving_matUncurry (Fin n) {j : ι // j ≠ j₀}
        let Wmat : Fin d → (Fin n × {j : ι // j ≠ j₀}) → ℝ :=
          fun m q ↦ if q.2 = eJ.symm m then z q.1 / r else 0
        have hWorth : ∀ m₁ m₂, m₁ ≠ m₂ → ∑ q, Wmat m₁ q * Wmat m₂ q = 0 := by
          intro m₁ m₂ hne
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          simp only [Wmat]
          split_ifs with h1 h2
          · exact absurd (eJ.symm.injective (h1.symm.trans h2)) hne
          · simp
          · simp
          · simp
        have hWnorm : ∀ m, ∑ q, Wmat m q ^ 2 = 1 := by
          intro m
          rw [Fintype.sum_prod_type]
          simp only [Wmat, ite_pow, zero_pow two_ne_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true]
          have hsum : ∑ i : Fin n, (z i / r) ^ 2 = sqNorm z / r ^ 2 := by
            unfold sqNorm; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ div_pow _ _ 2
          rw [hsum, Real.sq_sqrt (sqNorm_nonneg z), div_self (sqNorm_pos hz).ne']
        have hcomp_eq : L = (fun y m ↦ ∑ q, Wmat m q * y q) ∘
            GaussConc.matUncurryEquiv (Fin n) {j : ι // j ≠ j₀} := by
          funext W' m
          simp only [Function.comp_apply, L, Fintype.sum_prod_type, Wmat, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rfl
        rw [hcomp_eq, ← Measure.map_map
          (measurable_pi_iff.mpr fun m ↦ Finset.measurable_sum Finset.univ fun q _ ↦
            (measurable_pi_apply q).const_mul _)
          (GaussConc.matUncurryEquiv (Fin n) {j : ι // j ≠ j₀}).measurable,
          hmu.map_eq, stdGauss_map_orthRows Wmat hWorth]
        simp only [hWnorm, Real.toNNReal_one]
      set S : Set (Fin d → ℝ) := {ξ | √(d : ℝ) + √(2 * x) < √(sqNorm ξ)}
      have hSm : MeasurableSet S :=
        measurableSet_lt measurable_const continuous_sqNorm.measurable.sqrt
      have hsub3 : Prod.mk z ⁻¹' B3 ⊆ L ⁻¹' S := by
        intro W' hW'
        simp only [mem_preimage, mem_ofPred_eq, B3, S] at hW' ⊢
        have hsqL : sqNorm (L W') =
            (∑ j : {j : ι // j ≠ j₀}, (∑ i : Fin n, W' i j * z i) ^ 2) / r ^ 2 := by
          unfold sqNorm
          rw [Finset.sum_div]
          exact Fintype.sum_equiv eJ.symm _ _ fun m ↦ by
            simp only [L]
            have h1 : ∑ i : Fin n, z i / r * W' i (eJ.symm m) =
                (∑ i : Fin n, W' i (eJ.symm m) * z i) / r := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
            rw [h1, div_pow]
        have hsqrtL : r * √(sqNorm (L W')) =
            √(∑ j : {j : ι // j ≠ j₀}, (∑ i : Fin n, W' i j * z i) ^ 2) := by
          rw [hsqL, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Real.sqrt_sq hzpos.le, mul_div_cancel₀ _ hzpos.ne']
        have hd_real : √(d : ℝ) ≤ √(Fintype.card ι : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hd_le)
        nlinarith
      calc GaussConc.gaussMatLaw (Fin n) {j : ι // j ≠ j₀} (Prod.mk z ⁻¹' B3)
          ≤ GaussConc.gaussMatLaw (Fin n) {j : ι // j ≠ j₀} (L ⁻¹' S) := measure_mono hsub3
        _ = GaussConc.stdGaussLaw (Fin d) S := hL_mp.measure_preimage hSm.nullMeasurableSet
        _ = ENNReal.ofReal (GaussConc.stdGaussLaw (Fin d) S).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (Real.exp (-x)) :=
            ENNReal.ofReal_le_ofReal (GaussConc.gauss_vec_norm_tail d hxpos.le)
  have hB3 : ((GaussConc.stdGaussLaw (Fin n)).prod
      (GaussConc.gaussMatLaw (Fin n) {j : ι // j ≠ j₀})) B3 ≤
      ENNReal.ofReal (Real.exp (-x)) := by
    rw [Measure.prod_apply hB3m]
    calc ∫⁻ z, GaussConc.gaussMatLaw (Fin n) {j : ι // j ≠ j₀} (Prod.mk z ⁻¹' B3)
          ∂GaussConc.stdGaussLaw (Fin n)
        ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-x)) ∂GaussConc.stdGaussLaw (Fin n) :=
          lintegral_mono hB3_sec
      _ = ENNReal.ofReal (Real.exp (-x)) := by simp
  set μP := (GaussConc.stdGaussLaw (Fin n)).prod
    (GaussConc.gaussMatLaw (Fin n) {j : ι // j ≠ j₀})
  have hsubW : goodWᶜ ⊆
      colSplitSingle (n := n) j₀ ⁻¹' ((Prod.fst ⁻¹' B1) ∪ (Prod.fst ⁻¹' B2) ∪ B3) := by
    intro W hW
    simp only [mem_compl_iff, mem_ofPred_eq, goodW, not_and_or, not_le] at hW
    simp only [mem_preimage, mem_union, colSplitSingle, MeasurableEquiv.coe_mk,
      B1, B2, B3, mem_ofPred_eq]
    rcases hW with h | h | h
    · left; left; exact h
    · left; right; exact h
    · right; exact h
  have hUm : MeasurableSet ((Prod.fst ⁻¹' B1) ∪ (Prod.fst ⁻¹' B2) ∪ B3) :=
    ((measurable_fst hB1m).union (measurable_fst hB2m)).union hB3m
  calc GaussConc.gaussMatLaw (Fin n) ι goodWᶜ
      ≤ GaussConc.gaussMatLaw (Fin n) ι
          (colSplitSingle (n := n) j₀ ⁻¹' ((Prod.fst ⁻¹' B1) ∪ (Prod.fst ⁻¹' B2) ∪ B3)) :=
        measure_mono hsubW
    _ = μP ((Prod.fst ⁻¹' B1) ∪ (Prod.fst ⁻¹' B2) ∪ B3) :=
        (measurePreserving_colSplitSingle (n := n) j₀).measure_preimage hUm.nullMeasurableSet
    _ ≤ μP (Prod.fst ⁻¹' B1) + μP (Prod.fst ⁻¹' B2) + μP B3 :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = GaussConc.stdGaussLaw (Fin n) B1 + GaussConc.stdGaussLaw (Fin n) B2 + μP B3 := by
        have h1 : μP (Prod.fst ⁻¹' B1) = GaussConc.stdGaussLaw (Fin n) B1 :=
          measurePreserving_fst.measure_preimage hB1m.nullMeasurableSet
        have h2 : μP (Prod.fst ⁻¹' B2) = GaussConc.stdGaussLaw (Fin n) B2 :=
          measurePreserving_fst.measure_preimage hB2m.nullMeasurableSet
        rw [h1, h2]
    _ ≤ ENNReal.ofReal (2 * Real.exp (-x)) + ENNReal.ofReal (Real.exp (-x)) +
          ENNReal.ofReal (Real.exp (-x)) :=
        add_le_add (add_le_add hB1 hB2) hB3
    _ = ENNReal.ofReal (4 * Real.exp (-x)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Clause (v): calibration error bound
`P(‖(G_{S₀} - τ_x² I) β_{0,S₀}‖ > 11 τ_x² B {(|S₀| + log log(e^e n))/n}^{1/2}) ≤ 4 / log(e^e n)`. -/
lemma prob_clause_v (s : Scales) {n p : ℕ} (hn : 0 < n) (β0 : Fin p → ℝ) {B : ℝ}
    (hB : √(sqNorm β0) ≤ B) :
    let x := Real.log (Real.log (Real.exp (Real.exp 1) * n))
    designLaw s n p
      {X | 11 * s.τx ^ 2 * B * √(((suppOf β0).card + x) / n) < s.calErr ⟨X, β0⟩} ≤
      ENNReal.ofReal (4 / Real.log (Real.exp (Real.exp 1) * n)) := by
  intro x
  set S0 := suppOf β0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have hx1 : 1 ≤ x := one_le_log_log_exp_exp_mul hn
  have hxn : x ≤ n := log_log_exp_exp_mul_le hn
  have hxpos : 0 < x := by linarith
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  have hτ2 : 0 < s.τx ^ 2 := pow_pos s.τx_pos 2
  have hexp_x : Real.exp (-x) = 1 / Real.log (Real.exp (Real.exp 1) * n) := by
    have hlog_pos : 0 < Real.log (Real.exp (Real.exp 1) * n) := by
      have : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) * n) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hn'.ne', Real.log_exp]
        linarith [Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
      linarith [Real.exp_pos 1]
    rw [Real.exp_neg, Real.exp_log hlog_pos, one_div]
  by_cases hβzero : β0 = 0
  · have hemp : {X : Matrix (Fin n) (Fin p) ℝ |
        11 * s.τx ^ 2 * B * √((S0.card + x) / n) < s.calErr ⟨X, β0⟩} = ∅ := by
      ext X
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have hcal0 : s.calErr ⟨X, β0⟩ = 0 := by
        unfold Scales.calErr
        have hr0 : restr (Truth.supp ⟨X, β0⟩) β0 = 0 := by ext j; simp [restr, hβzero]
        rw [hr0, mulVec_zero, show sqNorm (0 : (Truth.supp ⟨X, β0⟩) → ℝ) = 0 by simp [sqNorm],
          Real.sqrt_zero]
      rw [hcal0]
      positivity
    rw [hemp, measure_empty]; exact zero_le
  · -- `β₀ ≠ 0`, so `S0` is nonempty
    have hS0ne : S0.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hβzero; ext j
      by_contra hj
      have : j ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [h] at this; exact Finset.notMem_empty j this
    obtain ⟨j₀, hj₀⟩ := hS0ne
    let j₀' : S0 := ⟨j₀, hj₀⟩
    let βS : S0 → ℝ := restr S0 β0
    have hβS_sq : sqNorm βS = sqNorm β0 := sqNorm_restr (fun j hj ↦ by
      by_contra h; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
    have hβpos : 0 < √(sqNorm β0) := Real.sqrt_pos.mpr (sqNorm_pos hβzero)
    let u : S0 → ℝ := (√(sqNorm β0))⁻¹ • βS
    have hu : sqNorm u = 1 := by
      rw [sqNorm_smul, inv_pow, hβS_sq, Real.sq_sqrt (sqNorm_nonneg _),
        inv_mul_cancel₀ (sqNorm_pos hβzero).ne']
    let H := householderUnit j₀' u
    obtain ⟨hHT, hHH, hHe, hHu⟩ := householderUnit_props j₀' hu
    -- Pull back via scaling `V ↦ (τ_x σ) • V`, column projection `V ↦ V_{S₀}`, and `V ↦ V * H`
    have hmp1 := measurePreserving_scaleMat_design s n (Fin p)
    have hmp2 := measurePreserving_colSubmatrix (n := n) (P := p) S0
    have hmp3 := measurePreserving_mul_orth (n := n) hHT hHH
    -- Express `calErr` in terms of `W = V_{S₀} * H`
    have hcal_eq : ∀ V : Matrix (Fin n) (Fin p) ℝ,
        s.calErr ⟨(s.τx * s.σ) • V, β0⟩ =
          s.τx ^ 2 * √(sqNorm β0) *
            √(sqNorm (((1 / (n : ℝ)) • (((colSubmatrix V S0 * H)ᵀ *
              (colSubmatrix V S0 * H))) - 1) *ᵥ Pi.single j₀' 1)) := by
      intro V
      set A := colSubmatrix V S0
      set W := A * H
      have hA : A = W * H := by rw [Matrix.mul_assoc, hHH, Matrix.mul_one]
      have hβ_eq : βS = √(sqNorm β0) • u := by
        ext j; simp only [u, Pi.smul_apply, smul_eq_mul]
        rw [mul_inv_cancel_left₀ hβpos.ne']
      have hGeq : Truth.AU s ⟨(s.τx * s.σ) • V, β0⟩ S0 =
          s.τx ^ 2 • ((1 / (n : ℝ)) • (Aᵀ * A) - 1) := Gblk_sub_eq_scale s V β0 S0
      have hmat : ((1 / (n : ℝ)) • (Aᵀ * A) - 1) *ᵥ u =
          H *ᵥ (((1 / (n : ℝ)) • (Wᵀ * W) - 1) *ᵥ Pi.single j₀' 1) := by
        have hAtA : Aᵀ * A = H * (Wᵀ * W) * H := by
          calc Aᵀ * A = (W * H)ᵀ * (W * H) := by rw [hA]
            _ = Hᵀ * Wᵀ * (W * H) := by rw [transpose_mul]
            _ = H * (Wᵀ * W) * H := by
              rw [show Hᵀ = H from hHT]; simp only [Matrix.mul_assoc]
        have hmatM : ((1 / (n : ℝ)) • (Aᵀ * A) - 1) * H =
            H * ((1 / (n : ℝ)) • (Wᵀ * W) - 1) := by
          rw [hAtA, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.mul_assoc, show H * H = 1 from hHH, Matrix.mul_one]
        rw [← hHe, mulVec_mulVec, hmatM, ← mulVec_mulVec]
      have horth_norm : ∀ y : S0 → ℝ, sqNorm (H *ᵥ y) = sqNorm y := fun y ↦ by
        rw [sqNorm_eq_dot, dotProduct_mulVec, ← mulVec_transpose, hHT, mulVec_mulVec, hHH,
          one_mulVec, ← sqNorm_eq_dot]
      change √(sqNorm (Truth.AU s ⟨(s.τx * s.σ) • V, β0⟩ S0 *ᵥ βS)) = _
      rw [hGeq, hβ_eq, smul_mulVec, mulVec_smul, smul_smul, hmat, sqNorm_smul, horth_norm,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    -- Bound `√(sqNorm (((1/n) Wᵀ W - 1) e_{j₀}))` by `|‖z‖²/n - 1| + √(∑_{j ≠ j₀} (W_j · z)²) / n`
    let goodW : Set (Matrix (Fin n) S0 ℝ) :=
      {W | |sqNorm (fun i ↦ W i j₀') / n - 1| ≤ 2 * √(x / n) + 2 * x / n ∧
        √(sqNorm (fun i ↦ W i j₀')) ≤ √(n : ℝ) + √(2 * x) ∧
        √(∑ j : {j : S0 // j ≠ j₀'}, (∑ i : Fin n, W i j.1 * W i j₀') ^ 2) ≤
          √(sqNorm (fun i ↦ W i j₀')) * (√(S0.card : ℝ) + √(2 * x))}
    have hgood_imp : ∀ W ∈ goodW,
        √(sqNorm (((1 / (n : ℝ)) • (Wᵀ * W) - 1) *ᵥ Pi.single j₀' 1)) ≤
          11 * √((S0.card + x) / n) := by
      intro W ⟨h1, h2, h3⟩
      set z : Fin n → ℝ := fun i ↦ W i j₀'
      set v : S0 → ℝ := ((1 / (n : ℝ)) • (Wᵀ * W) - 1) *ᵥ Pi.single j₀' 1
      have hv_apply : ∀ j : S0,
          v j = (∑ i : Fin n, W i j * z i) / n - (if j = j₀' then 1 else 0) := by
        intro j
        simp only [v, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, z]
        ring
      have hv_j0 : v j₀' = sqNorm z / n - 1 := by
        rw [hv_apply j₀']; simp [sqNorm, sq, z]
      have hv_split : sqNorm v = v j₀' ^ 2 +
          (∑ j : {j : S0 // j ≠ j₀'}, (∑ i : Fin n, W i j.1 * z i) ^ 2) / n ^ 2 := by
        unfold sqNorm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀')]
        congr 1
        rw [Finset.sum_div]
        let emb : {j : S0 // j ≠ j₀'} ≃ (Finset.univ.erase j₀' : Finset S0) :=
          { toFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
            invFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← Finset.sum_coe_sort (Finset.univ.erase j₀')]
        exact (Fintype.sum_equiv emb _ _ fun j ↦ by
          change (∑ i, W i j.1 * z i) ^ 2 / (n : ℝ) ^ 2 = v j.1 ^ 2
          rw [hv_apply j.1]; simp [j.2, div_pow]).symm
      have hnorm_le : √(sqNorm v) ≤ |sqNorm z / n - 1| +
          √(∑ j : {j : S0 // j ≠ j₀'}, (∑ i : Fin n, W i j.1 * z i) ^ 2) / n := by
        have hA := Real.sqrt_nonneg (v j₀' ^ 2)
        have hB' : 0 ≤ √(∑ j : {j : S0 // j ≠ j₀'}, (∑ i : Fin n, W i j.1 * z i) ^ 2) / n := by
          positivity
        rw [← Real.sqrt_sq (add_nonneg (abs_nonneg _) hB')]
        refine Real.sqrt_le_sqrt ?_
        rw [hv_split, hv_j0]
        have hsq2 : (√(∑ j : {j : S0 // j ≠ j₀'}, (∑ i : Fin n, W i j.1 * z i) ^ 2) / n) ^ 2 =
            (∑ j : {j : S0 // j ≠ j₀'}, (∑ i : Fin n, W i j.1 * z i) ^ 2) / n ^ 2 := by
          rw [div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        rw [add_sq, sq_abs, hsq2]
        have : 0 ≤ 2 * |sqNorm z / n - 1| *
            (√(∑ j : {j : S0 // j ≠ j₀'}, (∑ i : Fin n, W i j.1 * z i) ^ 2) / n) := by
          positivity
        linarith
      -- Numeric simplification using `x ≤ n` and `√2 < 3/2`
      have hxn_div : x / n ≤ √(x / n) := by
        have hle1 : x / n ≤ 1 := (div_le_one hn').mpr hxn
        have hs1 : √(x / n) ≤ 1 := by simpa using Real.sqrt_le_sqrt hle1
        have hsq : x / n = √(x / n) * √(x / n) := (Real.mul_self_sqrt (by positivity)).symm
        nlinarith [Real.sqrt_nonneg (x / n)]
      have h2x_le : √(2 * x) ≤ √2 * √(n : ℝ) := by
        rw [Real.sqrt_mul zero_le_two]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxn) (Real.sqrt_nonneg 2)
      have hz_le : √(sqNorm z) / n ≤ (1 + √2) / √(n : ℝ) := by
        rw [div_le_div_iff₀ hn' hsn]
        have h2' : √(sqNorm z) ≤ (1 + √2) * √(n : ℝ) := by linarith
        have hsn2 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
        calc √(sqNorm z) * √(n : ℝ) ≤ (1 + √2) * √(n : ℝ) * √(n : ℝ) :=
              mul_le_mul_of_nonneg_right h2' hsn.le
          _ = (1 + √2) * n := by rw [mul_assoc, hsn2]
      have hsqrt2 : √2 ≤ 3 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hpart1 : |sqNorm z / n - 1| ≤ 4 * √(x / n) := by
        have h1' : 2 * x / n = 2 * (x / n) := by ring
        linarith
      have hpart2 : √(∑ j : {j : S0 // j ≠ j₀'}, (∑ i : Fin n, W i j.1 * z i) ^ 2) / n ≤
          (1 + √2) * (√(S0.card : ℝ) / √(n : ℝ) + √2 * √(x / n)) := by
        calc √(∑ j : {j : S0 // j ≠ j₀'}, (∑ i : Fin n, W i j.1 * z i) ^ 2) / n
            ≤ (√(sqNorm z) * (√(S0.card : ℝ) + √(2 * x))) / n :=
              div_le_div_of_nonneg_right h3 hn'.le
          _ = (√(sqNorm z) / n) * (√(S0.card : ℝ) + √(2 * x)) := by ring
          _ ≤ ((1 + √2) / √(n : ℝ)) * (√(S0.card : ℝ) + √(2 * x)) :=
              mul_le_mul_of_nonneg_right hz_le (by positivity)
          _ = (1 + √2) * (√(S0.card : ℝ) / √(n : ℝ) + √(2 * x) / √(n : ℝ)) := by ring
          _ = (1 + √2) * (√(S0.card : ℝ) / √(n : ℝ) + √2 * √(x / n)) := by
              rw [Real.sqrt_mul zero_le_two, Real.sqrt_div hxpos.le]; ring
      have hs0_le : √(S0.card : ℝ) / √(n : ℝ) ≤ √((S0.card + x) / n) := by
        rw [← Real.sqrt_div (Nat.cast_nonneg _)]
        exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hn'.le)
      have hx_le : √(x / n) ≤ √((S0.card + x) / n) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
          (by linarith [Nat.cast_nonneg (α := ℝ) S0.card]) hn'.le)
      have hsq2_2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
      have hcoeff : 4 + (1 + √2) + (1 + √2) * √2 ≤ 11 := by nlinarith
      have h0s : 0 ≤ √(S0.card : ℝ) / √(n : ℝ) := by positivity
      have h0x : 0 ≤ √(x / n) := Real.sqrt_nonneg _
      have h12 : 0 ≤ 1 + √2 := by positivity
      have h12' : 0 ≤ (1 + √2) * √2 := by positivity
      nlinarith
    have hgoodW_compl : GaussConc.gaussMatLaw (Fin n) S0 goodWᶜ ≤
        ENNReal.ofReal (4 * Real.exp (-x)) := by
      simpa [goodW, Fintype.card_coe] using prob_clause_v_goodW (ι := S0) hn j₀' hxpos
    -- Combine with `hmp2`, `hmp3`
    have hmp_all : MeasurePreserving (fun V : Matrix (Fin n) (Fin p) ℝ ↦ colSubmatrix V S0 * H)
        (GaussConc.gaussMatLaw (Fin n) (Fin p)) (GaussConc.gaussMatLaw (Fin n) S0) :=
      hmp3.comp hmp2
    set E5 : Set (Matrix (Fin n) (Fin p) ℝ) :=
      {X | 11 * s.τx ^ 2 * B * √((S0.card + x) / n) < s.calErr ⟨X, β0⟩}
    have hsub5 : (fun V : Matrix (Fin n) (Fin p) ℝ ↦ (s.τx * s.σ) • V) ⁻¹' E5 ⊆
        (fun V ↦ colSubmatrix V S0 * H) ⁻¹' goodWᶜ := by
      intro V hV
      simp only [mem_preimage, mem_ofPred_eq, E5, hcal_eq] at hV
      intro hgood
      have h1 := hgood_imp _ hgood
      have h2 : s.τx ^ 2 * √(sqNorm β0) *
            √(sqNorm (((1 / (n : ℝ)) • ((colSubmatrix V S0 * H)ᵀ * (colSubmatrix V S0 * H)) - 1) *ᵥ
              Pi.single j₀' 1)) ≤
          s.τx ^ 2 * B * (11 * √((S0.card + x) / n)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hB hτ2.le) h1 (Real.sqrt_nonneg _) (by positivity)
      linarith
    calc designLaw s n p E5
        = GaussConc.gaussMatLaw (Fin n) (Fin p)
            ((fun V : Matrix (Fin n) (Fin p) ℝ ↦ (s.τx * s.σ) • V) ⁻¹' E5) :=
          designLawCols_apply_eq_scale s n (Fin p) E5
      _ ≤ GaussConc.gaussMatLaw (Fin n) (Fin p)
            ((fun V ↦ colSubmatrix V S0 * H) ⁻¹' goodWᶜ) := measure_mono hsub5
      _ ≤ GaussConc.gaussMatLaw (Fin n) S0 goodWᶜ := by
          rw [← hmp_all.map_eq]
          exact Measure.le_map_apply hmp_all.measurable.aemeasurable goodWᶜ
      _ ≤ ENNReal.ofReal (4 * Real.exp (-x)) := hgoodW_compl
      _ = ENNReal.ofReal (4 / Real.log (Real.exp (Real.exp 1) * n)) := by
          rw [hexp_x]; ring_nf

end ClauseV

end BayesEIVR.AppI
