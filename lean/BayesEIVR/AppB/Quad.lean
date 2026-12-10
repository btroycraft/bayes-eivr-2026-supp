import BayesEIVR.AppC.Criterion
import BayesEIVR.AppB.Tails

/-!
# Quadratic forms of the sufficient statistics

Paper: Appendix B, Lemma `appB:lem:quad` (Quadratic forms of the statistics), display
`appB:eq:quad`, and the means `appB:eq:means`.

**Extended coordinates.** A vector `y = (y₀, y_T) ∈ ℝ^{1+|T|}` is a function `Option T → ℝ`:
`none` is the first coordinate `y₀` and `some j` the coordinate `j ∈ T`; `ytail y = y_T`.
A symmetric block matrix with blocks `a` (top left), `v` (off-diagonal) and `A` (bottom right) is
`blockM a v A`, and `quad_blockM` gives `yᵀ(blockM a v A)y = a y₀² + 2 y₀ vᵀy_T + y_Tᵀ A y_T`.

**The statistics.** `Mhat D T` is the matrix `M̂_T` with blocks `‖Y‖²/(nσ²)`, `-g_T` and `H_T`, so
that `r_T(b) = (1, bᵀ) M̂_T (1, bᵀ)ᵀ`; `EMhat θ T` is its entrywise expectation `E₀[M̂_T]`,
computed by `EMhat_eq` from `appB:eq:means`; and `V θ D T = M̂_T - E₀[M̂_T]`.

**Gaussian laws.** A linear form `∑ₖ wₖ xₖ` in the noise coordinates has law `N(0, ∑ₖ wₖ²)`
(`map_lin_noise`), and `n` linear forms with orthonormal coefficient rows are independent standard
normals (`map_orth_noise`); both are proved with characteristic functions. This is the step
`y₀ε - ατ_z E_U y_U = ℓ_y 𝐳`, `𝐳 ∼ N_n(0, I_n)`, of the paper's proof.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace BayesEIVR

/-! ### Gaussian laws of linear forms in the noise -/

section GaussianLaw

open Complex

/-- The characteristic function of a linear form under `N_m(0, I_m)`:
`E exp(i ∑ᵢ cᵢ xᵢ) = exp(-∑ᵢ cᵢ²/2)`. -/
lemma integral_cexp_pi {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ∫ x, cexp ((∑ i, c i * x i : ℝ) * I) ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1) =
      cexp (-((∑ i, c i ^ 2 : ℝ) : ℂ) / 2) := by
  have h : ∀ x : ι → ℝ, cexp ((∑ i, c i * x i : ℝ) * I) = ∏ i, cexp ((c i * x i : ℝ) * I) := by
    intro x; rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.sum_mul]
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod (f := fun i (y : ℝ) ↦ cexp ((c i * y : ℝ) * I))]
  have h2 : ∀ i, ∫ y, cexp ((c i * y : ℝ) * I) ∂gaussianReal 0 1 =
      cexp (-((c i ^ 2 : ℝ) : ℂ) / 2) := by
    intro i
    have := charFun_gaussianReal (μ := 0) (v := 1) (c i)
    rw [charFun_apply_real] at this
    push_cast at this ⊢
    rw [this]; congr 1; ring
  simp_rw [h2, ← Complex.exp_sum]
  congr 1; push_cast; rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]; simp [neg_div]

/-- Orthonormal rows preserve squared norms: `∑ₖ (∑ᵢ tᵢ Wᵢₖ)² = ∑ᵢ tᵢ²` when
`∑ₖ Wᵢₖ Wᵢ'ₖ = δᵢᵢ'`. -/
lemma sum_sq_comb {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (W : ι → κ → ℝ)
    (hW : ∀ i i', ∑ k, W i k * W i' k = if i = i' then 1 else 0) (t : ι → ℝ) :
    ∑ k, (∑ i, t i * W i k) ^ 2 = ∑ i, t i ^ 2 := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc _ = ∑ y, ∑ i, t y * t i * ∑ x, W y x * W i x := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ = _ := by simp [hW]

variable {n p : ℕ}

/-- The characteristic function of a linear form in the noise coordinates:
`E exp(i ∑ₖ wₖ xₖ) = exp(-∑ₖ wₖ²/2)` (independence of `ε` and `E`, and of their entries). -/
lemma integral_cexp_noise (w : NIdx n p → ℝ) :
    ∫ ω, cexp ((∑ k, w k * noiseCoord k ω : ℝ) * I) ∂noiseLaw n p =
      cexp (-((∑ k, w k ^ 2 : ℝ) : ℂ) / 2) := by
  have hsplit : ∀ ω : Noise n p, (∑ k, w k * noiseCoord k ω : ℝ) =
      (∑ i, w (.inl i) * ω.1 i) + ∑ i, ∑ j, w (.inr (i, j)) * ω.2 i j := by
    intro ω; simp [Fintype.sum_sum_type, Fintype.sum_prod_type, noiseCoord]
  have hrow : ∀ E : Fin n → Fin p → ℝ,
      cexp ((∑ i, ∑ j, w (.inr (i, j)) * E i j : ℝ) * I) =
        ∏ i, cexp ((∑ j, w (.inr (i, j)) * E i j : ℝ) * I) := by
    intro E; rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.sum_mul]
  simp_rw [hsplit, Complex.ofReal_add, add_mul, Complex.exp_add]
  unfold noiseLaw
  rw [integral_prod_mul (fun ε : Fin n → ℝ ↦ cexp ((∑ i, w (.inl i) * ε i : ℝ) * I))
    (fun E : Fin n → Fin p → ℝ ↦ cexp ((∑ i, ∑ j, w (.inr (i, j)) * E i j : ℝ) * I))]
  simp_rw [hrow]
  rw [integral_fintype_prod_eq_prod
    (f := fun i (e : Fin p → ℝ) ↦ cexp ((∑ j, w (.inr (i, j)) * e j : ℝ) * I)),
    integral_cexp_pi]
  simp_rw [integral_cexp_pi, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  push_cast
  rw [← Finset.sum_div]
  simp only [Finset.sum_neg_distrib]
  ring

/-- The noise coordinates are measurable. -/
@[fun_prop]
lemma measurable_noiseCoord (k : NIdx n p) : Measurable (noiseCoord (n := n) (p := p) k) := by
  rcases k with i | ⟨i, j⟩
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)

/-- Linear forms in the noise coordinates are measurable. -/
lemma measurable_lin (w : NIdx n p → ℝ) :
    Measurable fun ω : Noise n p ↦ ∑ k, w k * noiseCoord k ω :=
  Finset.measurable_sum _ fun k _ ↦ (measurable_noiseCoord k).const_mul _

/-- A linear form `∑ₖ wₖ xₖ` in the noise coordinates has law `N(0, ∑ₖ wₖ²)`.

Status: proved. -/
theorem map_lin_noise (w : NIdx n p → ℝ) :
    (noiseLaw n p).map (fun ω ↦ ∑ k, w k * noiseCoord k ω) =
      gaussianReal 0 (∑ k, w k ^ 2).toNNReal := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, charFun_gaussianReal, integral_map (measurable_lin w).aemeasurable
    (by fun_prop)]
  have h : ∀ ω : Noise n p, cexp (t * (∑ k, w k * noiseCoord k ω : ℝ) * I) =
      cexp ((∑ k, (t * w k) * noiseCoord k ω : ℝ) * I) := by
    intro ω; congr 2; push_cast; rw [Finset.mul_sum]; congr 1; ext k; ring
  simp_rw [h, integral_cexp_noise]
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
  congr 1
  push_cast
  have hs : ∑ k, ((t : ℂ) * (w k : ℂ)) ^ 2 = (∑ k, (w k : ℂ) ^ 2) * (t : ℂ) ^ 2 := by
    rw [Finset.sum_mul]; congr 1; ext k; ring
  rw [hs]; ring

/-- If the coefficient rows `Wᵢ` are orthonormal, the forms `𝐳ᵢ = ∑ₖ Wᵢₖ xₖ`, `i ≤ n`, are
independent standard normals: `𝐳 ∼ N_n(0, I_n)`.

Status: proved. -/
theorem map_orth_noise (W : Fin n → NIdx n p → ℝ)
    (hW : ∀ i i', ∑ k, W i k * W i' k = if i = i' then 1 else 0) :
    (noiseLaw n p).map (fun ω i ↦ ∑ k, W i k * noiseCoord k ω) =
      Measure.pi fun _ ↦ gaussianReal 0 1 := by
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
  have hs := sum_sq_comb W hW (fun i ↦ t i)
  rw [hs, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_div, Complex.exp_sum]
  congr 1; ext i
  rw [charFun_gaussianReal]
  push_cast; congr 1; ring

/-- Lemma `appB:lem:tails`, first claim, for a linear form in the noise:
`P{|∑ₖ wₖ xₖ| > (2 (∑ₖ wₖ²) t)^{1/2}} ≤ e^{-t}`.

Status: proved. -/
theorem noiseLaw_lin_tail (w : NIdx n p → ℝ) {t : ℝ} (ht : 0 < t) :
    noiseLaw n p {ω | √(2 * (∑ k, w k ^ 2) * t) < |∑ k, w k * noiseCoord k ω|} ≤
      ENNReal.ofReal (Real.exp (-t)) := by
  by_cases h0 : ∑ k, w k ^ 2 = 0
  · have hw : ∀ k, w k = 0 := fun k ↦ pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (w k))).1 h0 k (Finset.mem_univ _))
    have : {ω : Noise n p | √(2 * (∑ k, w k ^ 2) * t) < |∑ k, w k * noiseCoord k ω|} = ∅ := by
      ext ω; simp [hw]
    rw [this, measure_empty]; exact bot_le
  · set v : ℝ≥0 := (∑ k, w k ^ 2).toNNReal
    have hv : (v : ℝ) = ∑ k, w k ^ 2 :=
      Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    have hv0 : v ≠ 0 := by intro h; apply h0; rw [← hv, h]; rfl
    calc noiseLaw n p {ω | √(2 * (∑ k, w k ^ 2) * t) < |∑ k, w k * noiseCoord k ω|}
        = noiseLaw n p ((fun ω ↦ ∑ k, w k * noiseCoord k ω) ⁻¹' {ζ | √(2 * v * t) < |ζ|}) := by
          rw [hv]; rfl
      _ ≤ (noiseLaw n p).map (fun ω ↦ ∑ k, w k * noiseCoord k ω) {ζ | √(2 * v * t) < |ζ|} :=
          Measure.le_map_apply (measurable_lin w).aemeasurable _
      _ = gaussianReal 0 v {ζ | √(2 * v * t) < |ζ|} := by rw [map_lin_noise]
      _ = ENNReal.ofReal (gaussianReal 0 v {ζ | √(2 * v * t) < |ζ|}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (Real.exp (-t)) := ENNReal.ofReal_le_ofReal (gaussianReal_abs_tail hv0 ht)

/-- Lemma `appB:lem:tails`, last claim, for `n` linear forms with orthonormal rows: their vector
`𝐳` is `N_n(0, I_n)`, so `P{|‖𝐳‖²/n - 1| > 2(t/n)^{1/2} + 2t/n} ≤ 2e^{-t}`.

Status: proved. -/
theorem noiseLaw_chi_tail (hn : 0 < n) (W : Fin n → NIdx n p → ℝ)
    (hW : ∀ i i', ∑ k, W i k * W i' k = if i = i' then 1 else 0) {t : ℝ} (ht : 0 < t) :
    noiseLaw n p {ω | 2 * √(t / n) + 2 * t / n <
        |sqNorm (fun i ↦ ∑ k, W i k * noiseCoord k ω) / n - 1|} ≤
      ENNReal.ofReal (2 * Real.exp (-t)) := by
  have hm : Measurable fun ω : Noise n p ↦ fun i ↦ ∑ k, W i k * noiseCoord k ω :=
    measurable_pi_iff.2 fun i ↦ measurable_lin (W i)
  set A : Set (Fin n → ℝ) := {z | 2 * √(t / n) + 2 * t / n < |sqNorm z / n - 1|}
  calc noiseLaw n p {ω | 2 * √(t / n) + 2 * t / n <
        |sqNorm (fun i ↦ ∑ k, W i k * noiseCoord k ω) / n - 1|}
        = noiseLaw n p ((fun ω i ↦ ∑ k, W i k * noiseCoord k ω) ⁻¹' A) := rfl
      _ ≤ (noiseLaw n p).map (fun ω i ↦ ∑ k, W i k * noiseCoord k ω) A :=
          Measure.le_map_apply hm.aemeasurable _
      _ = (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) A := by rw [map_orth_noise W hW]
      _ = ENNReal.ofReal ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) A).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (2 * Real.exp (-t)) := ENNReal.ofReal_le_ofReal (chiSq_two_sided hn ht)

end GaussianLaw

/-! ### Block matrices on `ℝ^{1+|T|}` -/

section Block

variable {T : Type*}

/-- The tail `y_T` of an extended vector `y = (y₀, y_T)`. -/
def ytail (y : Option T → ℝ) : T → ℝ := fun j ↦ y (some j)

/-- The symmetric block matrix with blocks `a` (top left), `v` (off-diagonal) and `A` (bottom
right), indexed by `Option T` (`none` the first coordinate). -/
def blockM (a : ℝ) (v : T → ℝ) (A : Matrix T T ℝ) : Matrix (Option T) (Option T) ℝ :=
  fun i j ↦ match i, j with
    | none, none => a
    | none, some k => v k
    | some j, none => v j
    | some j, some k => A j k

@[simp] lemma blockM_none_none (a : ℝ) (v : T → ℝ) (A : Matrix T T ℝ) :
    blockM a v A none none = a := rfl
@[simp] lemma blockM_none_some (a : ℝ) (v : T → ℝ) (A : Matrix T T ℝ) (k : T) :
    blockM a v A none (some k) = v k := rfl
@[simp] lemma blockM_some_none (a : ℝ) (v : T → ℝ) (A : Matrix T T ℝ) (j : T) :
    blockM a v A (some j) none = v j := rfl
@[simp] lemma blockM_some_some (a : ℝ) (v : T → ℝ) (A : Matrix T T ℝ) (j k : T) :
    blockM a v A (some j) (some k) = A j k := rfl

lemma blockM_transpose (a : ℝ) (v : T → ℝ) (A : Matrix T T ℝ) :
    (blockM a v A)ᵀ = blockM a v Aᵀ := by
  ext i j; rcases i with _ | i <;> rcases j with _ | j <;> rfl

/-- `yᵀ (blockM a v A) y = a y₀² + 2 y₀ vᵀ y_T + y_Tᵀ A y_T`. -/
lemma quad_blockM [Fintype T] (a : ℝ) (v : T → ℝ) (A : Matrix T T ℝ) (y : Option T → ℝ) :
    y ⬝ᵥ (blockM a v A *ᵥ y) =
      a * y none ^ 2 + 2 * y none * (v ⬝ᵥ ytail y) + ytail y ⬝ᵥ (A *ᵥ ytail y) := by
  simp only [dotProduct, mulVec, Fintype.sum_option, blockM_none_none, blockM_none_some,
    blockM_some_none, blockM_some_some, ytail, mul_add, Finset.sum_add_distrib]
  have : ∑ j, y (some j) * (v j * y none) = y none * ∑ j, v j * y (some j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [this]
  ring

end Block

/-! ### The matrix of the statistics and its centring -/

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- The matrix `M̂_T` of Lemma `appB:lem:quad`: blocks `‖Y‖²/(nσ²)`, `-g_T` and `H_T`, so that
`r_T(b) = (1, bᵀ) M̂_T (1, bᵀ)ᵀ` (`r_eq_quad_Mhat`). -/
noncomputable def Mhat (D : Data n p) (T : Finset (Fin p)) : Matrix (Option T) (Option T) ℝ :=
  blockM (sqNorm D.Y / (n * s.σ ^ 2)) (-s.g D T) (s.H D T)

/-- The entrywise expectation `E₀[M̂_T]`. -/
noncomputable def EMhat (T : Finset (Fin p)) : Matrix (Option T) (Option T) ℝ :=
  fun i j ↦ s.E0 θ (fun D ↦ s.Mhat D T i j)

/-- The centred matrix `V_T = M̂_T - E₀[M̂_T]` of Lemma `appB:lem:quad`. -/
noncomputable def V (D : Data n p) (T : Finset (Fin p)) : Matrix (Option T) (Option T) ℝ :=
  s.Mhat D T - s.EMhat θ T

/-- `r_T(b) = (1, bᵀ) M̂_T (1, bᵀ)ᵀ`.

Status: proved. -/
theorem r_eq_quad_Mhat (D : Data n p) (T : Finset (Fin p)) (b : T → ℝ) :
    s.r D T b = (fun i : Option T ↦ i.elim 1 b) ⬝ᵥ
      (s.Mhat D T *ᵥ fun i : Option T ↦ i.elim 1 b) := by
  have hb : ytail (fun i : Option T ↦ i.elim 1 b) = b := rfl
  rw [Mhat, quad_blockM, r_eq, hb]
  simp only [Option.elim, neg_dotProduct]
  ring

/-- The means `appB:eq:means` in matrix form: `E₀[M̂_T]` has blocks `1 + β₀ᵀGβ₀`,
`-α G_{T,S₀} β_{0,S₀}` and `α²(G_T + τ_z² I)`.

Status: proved. -/
theorem EMhat_eq (hn : 0 < n) (T : Finset (Fin p)) :
    s.EMhat θ T = blockM (1 + θ.β0 ⬝ᵥ (θ.G s *ᵥ θ.β0)) (-s.popg θ T) (s.popH θ T) := by
  ext i j
  rcases i with _ | i <;> rcases j with _ | j
  · exact s.E0_sqNorm_Y θ hn
  · change s.E0 θ (fun D ↦ -(s.g D T j)) = -(s.popg θ T j)
    rw [← s.E0_g θ T j]; unfold E0; exact integral_neg _
  · change s.E0 θ (fun D ↦ -(s.g D T i)) = -(s.popg θ T i)
    rw [← s.E0_g θ T i]; unfold E0; exact integral_neg _
  · exact s.E0_H θ hn T i j

/-- `V_T` has blocks `‖Y‖²/(nσ²) - E₀[‖Y‖²/(nσ²)]`, `-(g_T - E₀[g_T])` and `H_T - E₀[H_T]`.

Status: proved. -/
theorem V_eq (hn : 0 < n) (D : Data n p) (T : Finset (Fin p)) :
    s.V θ D T = blockM (sqNorm D.Y / (n * s.σ ^ 2) - (1 + θ.β0 ⬝ᵥ (θ.G s *ᵥ θ.β0)))
      (-(s.g D T - s.popg θ T)) (s.H D T - s.popH θ T) := by
  rw [V, EMhat_eq s θ hn, Mhat]
  ext i j
  rcases i with _ | i <;> rcases j with _ | j <;> simp [sub_eq_add_neg, add_comm]

/-- `V_T` is symmetric. -/
lemma V_transpose (hn : 0 < n) (D : Data n p) (T : Finset (Fin p)) :
    (s.V θ D T)ᵀ = s.V θ D T := by
  rw [V_eq s θ hn, blockM_transpose, transpose_sub, H_transpose, popH_transpose]

/-! ### The quadratic form `yᵀ M̂_U y` and its Gaussian decomposition -/

/-- `yᵀ M̂_U y = ‖y₀ Y - α Z_U y_U‖² / (nσ²)` (`appA:eq:stats`).

Status: proved. -/
theorem quad_Mhat (D : Data n p) (U : Finset (Fin p)) (y : Option U → ℝ) :
    y ⬝ᵥ (s.Mhat D U *ᵥ y) =
      sqNorm (y none • D.Y - s.α • (D.ZS U *ᵥ ytail y)) / (n * s.σ ^ 2) := by
  have hYZ : D.Y ⬝ᵥ (D.ZS U *ᵥ ytail y) = ((D.ZS U)ᵀ *ᵥ D.Y) ⬝ᵥ ytail y := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  rw [Mhat, quad_blockM, sqNorm_sub, sqNorm_smul, sqNorm_smul, dot_H_eq, g]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, neg_dotProduct, hYZ]
  ring

/-- The noise weights of the `i`-th coordinate of `y₀ Y - α Z c`: `σ y₀` on `εᵢ` and
`-α τ_z σ cⱼ` on `E_{ij}`. -/
noncomputable def qW (y0 : ℝ) (c : Fin p → ℝ) (i : Fin n) : NIdx n p → ℝ
  | .inl i' => if i' = i then s.σ * y0 else 0
  | .inr q => if q.1 = i then -(s.α * s.τz * s.σ) * c q.2 else 0

/-- `y₀ Y - α Z_U b = X₀(y₀ β₀ - α b) + σ(y₀ ε - α τ_z E b)`, coordinatewise, with `b` embedded
by zeros.

Status: proved. -/
theorem comb_data (y0 : ℝ) (U : Finset (Fin p)) (b : U → ℝ) (ω : Noise n p) (i : Fin n) :
    (y0 • (s.data θ ω).Y - s.α • ((s.data θ ω).ZS U *ᵥ b)) i =
      (θ.X0 *ᵥ (y0 • θ.β0 - s.α • extZero b)) i
        + ∑ k, s.qW y0 (extZero b) i k * noiseCoord k ω := by
  have hsum : ((s.data θ ω).ZS U *ᵥ b) i =
      ∑ j, (θ.X0 i j + s.τz * s.σ * ω.2 i j) * extZero b j := by
    simp only [mulVec, dotProduct, Data.ZS]
    rw [sum_mul_extZero]; rfl
  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hsum]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, qW, noiseCoord,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, data, mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e1 : ∑ x, θ.X0 i x * (y0 * θ.β0 x) = y0 * ∑ x, θ.X0 i x * θ.β0 x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  have e2 : ∑ x, θ.X0 i x * (s.α * extZero b x) = s.α * ∑ x, θ.X0 i x * extZero b x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  have e3 : ∑ x, -(s.α * s.τz * s.σ) * extZero b x * ω.2 i x =
      -(s.α * ∑ x, s.τz * s.σ * ω.2 i x * extZero b x) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [e1, e2, e3]
  ring

/-- `∑ₖ wᵢₖ wᵢ'ₖ = δᵢᵢ' σ² (y₀² + α² τ_z² ‖c‖²)` for the weights `qW`.

Status: proved. -/
theorem sum_qW_mul (y0 : ℝ) (c : Fin p → ℝ) (i i' : Fin n) :
    ∑ k, s.qW y0 c i k * s.qW y0 c i' k =
      if i = i' then s.σ ^ 2 * y0 ^ 2 + (s.α * s.τz * s.σ) ^ 2 * sqNorm c else 0 := by
  by_cases h : i = i'
  · subst h
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, qW, mul_ite, ite_mul, mul_zero,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero, sqNorm, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases k with i'' | ⟨i'', j⟩
    · simp only [qW]; split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) h | simp
    · simp only [qW]; split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) h | simp

/-- `yᵀ E₀[M̂_U] y = ‖X₀(y₀ β₀ - α y_U)‖²/(nσ²) + y₀² + αω‖y_U‖²`, with `y_U` embedded by zeros
(`appB:eq:means` and `α² τ_z² = αω`).

Status: proved. -/
theorem quad_EMhat (hn : 0 < n) (U : Finset (Fin p)) (y : Option U → ℝ) :
    y ⬝ᵥ (s.EMhat θ U *ᵥ y) =
      sqNorm (θ.X0 *ᵥ (y none • θ.β0 - s.α • extZero (ytail y))) / (n * s.σ ^ 2)
        + (y none ^ 2 + s.α * s.ω * sqNorm (ytail y)) := by
  set b := ytail y
  have hid := s.identities.2.1
  have hsymm : ∀ x z : Fin p → ℝ, x ⬝ᵥ (θ.G s *ᵥ z) = z ⬝ᵥ (θ.G s *ᵥ x) := by
    intro x z; rw [dotProduct_mulVec, ← mulVec_transpose, θ.G_transpose s, dotProduct_comm]
  have hg : s.popg θ U = s.α • restr U (θ.G s *ᵥ θ.β0) := by
    funext j; simp [popg_apply, restr]
  have hGc : θ.Gblk s U U *ᵥ b = restr U (θ.G s *ᵥ extZero b) := by
    funext j; rw [Truth.Gblk, submatrix_mulVec]; rfl
  have hH : s.popH θ U *ᵥ b = s.α ^ 2 • (θ.Gblk s U U *ᵥ b + s.τz ^ 2 • b) := by
    simp [popH, smul_mulVec, add_mulVec, one_mulVec]
  rw [EMhat_eq s θ hn, quad_blockM, ← Truth.dot_G_eq, hg, hH, hGc]
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, dotProduct_add, neg_dotProduct]
  rw [hsymm θ.β0 (extZero b), extZero_dotProduct, extZero_dotProduct, ← sqNorm_eq_dot,
    dotProduct_comm (restr U _) b]
  linear_combination (sqNorm b) * hid

/-! ### Lemma `appB:lem:quad` -/

/-- `ℓ_y = (y₀² + αω‖y_U‖²)^{1/2}` (Lemma `appB:lem:quad`). -/
noncomputable def ell {U : Finset (Fin p)} (y : Option U → ℝ) : ℝ :=
  √(y none ^ 2 + s.α * s.ω * sqNorm (ytail y))

/-- `m_y = ‖y₀ β_{0,U} - α y_U‖` (Lemma `appB:lem:quad`). -/
noncomputable def mis (U : Finset (Fin p)) (y : Option U → ℝ) : ℝ :=
  √(sqNorm (y none • restr U θ.β0 - s.α • ytail y))

/-- `(2 M t)^{1/2}/(Nσ) ≤ m (2K)^{1/2} (t/N)^{1/2}` when `M ≤ N σ² K m²`. -/
private lemma sqrt_term_le {N σ K M m t : ℝ} (hN : 0 < N) (hσ : 0 < σ) (hM : 0 ≤ M)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (h : M ≤ N * σ ^ 2 * K * m ^ 2) :
    √(2 * M * t) / (N * σ) ≤ m * √(2 * K) * √(t / N) := by
  rcases lt_or_ge K 0 with hK | hK
  · have hM0 : M = 0 := le_antisymm (h.trans (by
      have : N * σ ^ 2 * m ^ 2 * K ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hK.le
      linarith)) hM
    rw [hM0]; simp only [mul_zero, zero_mul, Real.sqrt_zero, zero_div]; positivity
  · rw [div_le_iff₀ (by positivity)]
    have hR : 0 ≤ m * √(2 * K) * √(t / N) * (N * σ) := by positivity
    calc √(2 * M * t) ≤ √((m * √(2 * K) * √(t / N) * (N * σ)) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]
          have : (m ^ 2 * (2 * K) * (t / N) * (N ^ 2 * σ ^ 2)) = 2 * t * (N * σ ^ 2 * K * m ^ 2) :=
            by field_simp
          rw [this]
          nlinarith
      _ = _ := Real.sqrt_sq hR

/-- Lemma `appB:lem:quad` (Quadratic forms of the statistics). Assume the upper bound of `D1` for
`U ⊇ S₀`: `xᵀGx ≤ (τ_x² + κ)‖x‖²` for every `x ∈ ℝ^p` vanishing off `U`. For a deterministic
`y = (y₀, y_U)` and `t > 0`, outside probability `4e^{-t}`,
`|yᵀV_U y| ≤ 2 ℓ_y m_y {2(τ_x² + κ)}^{1/2} (t/n)^{1/2} + ℓ_y² {2 (t/n)^{1/2} + 2t/n}`.

Proof as in the paper: `y₀Y - αZ_U y_U = μ_y + σℓ_y 𝐳` with `𝐳 ∼ N_n(0, I_n)` (`map_orth_noise`),
so `yᵀV_U y = 2ℓ_y μ_yᵀ𝐳/(nσ) + ℓ_y²(‖𝐳‖²/n - 1)`; the first term fails with probability at most
`e^{-t}` (`noiseLaw_lin_tail`) and the second at most `2e^{-t}` (`noiseLaw_chi_tail`). The case
`ℓ_y = 0` is `y = 0`, where the event is empty.

Status: proved. -/
theorem quad_concentration (hn : 0 < n) {U : Finset (Fin p)} (hU : θ.supp ⊆ U) {κ : ℝ}
    (hD1 : ∀ x : Fin p → ℝ, (∀ j ∉ U, x j = 0) →
      x ⬝ᵥ (θ.G s *ᵥ x) ≤ (s.τx ^ 2 + κ) * sqNorm x)
    (y : Option U → ℝ) {t : ℝ} (ht : 0 < t) :
    noiseLaw n p {ω | 2 * s.ell y * s.mis θ U y * √(2 * (s.τx ^ 2 + κ)) * √(t / n)
        + s.ell y ^ 2 * (2 * √(t / n) + 2 * t / n) < |y ⬝ᵥ (s.V θ (s.data θ ω) U *ᵥ y)|} ≤
      ENNReal.ofReal (4 * Real.exp (-t)) := by
  have hσ := s.σ_pos
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set y0 := y none with hy0_def
  set b := ytail y with hb_def
  set c : Fin p → ℝ := y0 • θ.β0 - s.α • extZero b with hc
  set L2 := y0 ^ 2 + s.α * s.ω * sqNorm b with hL2
  have hαω : 0 < s.α * s.ω := mul_pos s.α_pos s.ω_pos
  have hL2nn : 0 ≤ L2 := by have := sqNorm_nonneg b; positivity
  have hell : s.ell y = √L2 := rfl
  have hquadV : ∀ ω, y ⬝ᵥ (s.V θ (s.data θ ω) U *ᵥ y) =
      y ⬝ᵥ (s.Mhat (s.data θ ω) U *ᵥ y) - y ⬝ᵥ (s.EMhat θ U *ᵥ y) := by
    intro ω; rw [V, sub_mulVec, dotProduct_sub]
  by_cases hL : L2 = 0
  · have hαωb := mul_nonneg hαω.le (sqNorm_nonneg b)
    have hy0 : y0 = 0 := by nlinarith [sq_nonneg y0]
    have hb : b = 0 := (sqNorm_eq_zero_iff b).1 (by
      have := sqNorm_nonneg b
      have : s.α * s.ω * sqNorm b = 0 := by nlinarith [sq_nonneg y0]
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hαω.ne'
      · exact h)
    have hy : y = 0 := by
      funext i; rcases i with _ | j
      · exact hy0
      · exact congrFun hb j
    refine (measure_mono (t := ∅) fun ω hω ↦ ?_).trans (by simp)
    simp only [Set.mem_ofPred_eq, hell, hL, Real.sqrt_zero] at hω
    rw [hy] at hω
    simp at hω
  · have hℓ : 0 < √L2 := Real.sqrt_pos.2 (lt_of_le_of_ne hL2nn (Ne.symm hL))
    set ℓ := √L2 with hℓ_def
    have hℓ2 : ℓ ^ 2 = L2 := Real.sq_sqrt hL2nn
    set W : Fin n → NIdx n p → ℝ := fun i k ↦ s.qW y0 (extZero b) i k / (s.σ * ℓ) with hW_def
    have hW : ∀ i i', ∑ k, W i k * W i' k = if i = i' then 1 else 0 := by
      intro i i'
      have h := s.sum_qW_mul y0 (extZero b) i i'
      have : ∑ k, W i k * W i' k = (∑ k, s.qW y0 (extZero b) i k * s.qW y0 (extZero b) i' k) /
          (s.σ * ℓ) ^ 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by simp only [W]; ring
      rw [this, h]
      split_ifs
      · rw [sqNorm_extZero, div_eq_one_iff_eq (by positivity),
          show (s.σ * ℓ) ^ 2 = s.σ ^ 2 * ℓ ^ 2 by ring, hℓ2, hL2]
        linear_combination (s.σ ^ 2 * sqNorm b) * s.identities.2.1
      · simp
    set z : Noise n p → Fin n → ℝ := fun ω i ↦ ∑ k, W i k * noiseCoord k ω with hz
    have hcomb : ∀ ω, y0 • (s.data θ ω).Y - s.α • ((s.data θ ω).ZS U *ᵥ b) =
        θ.X0 *ᵥ c + (s.σ * ℓ) • z ω := by
      intro ω; funext i
      rw [s.comb_data θ y0 U b ω i]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z, W, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp
    set μv := θ.X0 *ᵥ c with hμv
    have hV : ∀ ω, y ⬝ᵥ (s.V θ (s.data θ ω) U *ᵥ y) =
        2 * ℓ * (μv ⬝ᵥ z ω) / (n * s.σ) + L2 * (sqNorm (z ω) / n - 1) := by
      intro ω
      rw [hquadV, s.quad_Mhat, s.quad_EMhat θ hn, hcomb, sqNorm_add_smul]
      have e : y none ^ 2 + s.α * s.ω * sqNorm (ytail y) = ℓ ^ 2 := by rw [hℓ2]
      rw [e, ← hℓ2]
      field_simp
      ring
    set wv : NIdx n p → ℝ := fun k ↦ ∑ i, μv i * W i k with hwv_def
    have hlin : ∀ ω, μv ⬝ᵥ z ω = ∑ k, wv k * noiseCoord k ω := by
      intro ω
      simp only [dotProduct, z, wv, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hwv : ∑ k, wv k ^ 2 = sqNorm μv := sum_sq_comb W hW μv
    -- the upper bound of `D1`
    have hcU : ∀ j ∉ U, c j = 0 := by
      intro j hj
      simp [hc, extZero_of_not_mem b hj, θ.β0_eq_zero_of_not_mem (fun h ↦ hj (hU h))]
    have hmis : s.mis θ U y ^ 2 = sqNorm c := by
      have hr : y0 • restr U θ.β0 - s.α • b = restr U c := by
        funext j; simp [hc, restr, extZero_coe]
      rw [mis, ← hy0_def, ← hb_def, hr, Real.sq_sqrt (sqNorm_nonneg _), sqNorm_restr hcU]
    have hμ : sqNorm μv ≤ n * s.σ ^ 2 * (s.τx ^ 2 + κ) * s.mis θ U y ^ 2 := by
      have h1 := hD1 c hcU
      rw [Truth.dot_G_eq, div_le_iff₀ (by positivity)] at h1
      rw [hmis]; linarith
    have hsub : {ω | 2 * s.ell y * s.mis θ U y * √(2 * (s.τx ^ 2 + κ)) * √(t / n)
        + s.ell y ^ 2 * (2 * √(t / n) + 2 * t / n) < |y ⬝ᵥ (s.V θ (s.data θ ω) U *ᵥ y)|} ⊆
        {ω | √(2 * (∑ k, wv k ^ 2) * t) < |∑ k, wv k * noiseCoord k ω|} ∪
        {ω | 2 * √(t / n) + 2 * t / n <
          |sqNorm (fun i ↦ ∑ k, W i k * noiseCoord k ω) / n - 1|} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot hω
      obtain ⟨h1, h2⟩ := hnot
      rw [← hlin, hwv] at h1
      have h3 := sqrt_term_le hn' hσ (sqNorm_nonneg μv) (Real.sqrt_nonneg _) ht.le hμ
      rw [hV ω, hell] at hω
      have h4 : |2 * ℓ * (μv ⬝ᵥ z ω) / (n * s.σ) + L2 * (sqNorm (z ω) / n - 1)| ≤
          2 * ℓ * (√(2 * sqNorm μv * t) / (n * s.σ)) + L2 * (2 * √(t / n) + 2 * t / n) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ℓ),
            abs_of_pos (by positivity : (0 : ℝ) < n * s.σ), mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity))
            (by positivity)
        · rw [abs_mul, abs_of_nonneg hL2nn]
          exact mul_le_mul_of_nonneg_left h2 hL2nn
      have h5 : 2 * ℓ * (√(2 * sqNorm μv * t) / (n * s.σ)) ≤
          2 * ℓ * s.mis θ U y * √(2 * (s.τx ^ 2 + κ)) * √(t / n) := by
        calc _ ≤ 2 * ℓ * (s.mis θ U y * √(2 * (s.τx ^ 2 + κ)) * √(t / n)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = _ := by ring
      rw [hℓ2] at hω
      linarith
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-t)) + ENNReal.ofReal (2 * Real.exp (-t)) :=
          add_le_add (noiseLaw_lin_tail wv ht) (noiseLaw_chi_tail hn W hW ht)
      _ = ENNReal.ofReal (3 * Real.exp (-t)) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]; ring_nf
      _ ≤ ENNReal.ofReal (4 * Real.exp (-t)) :=
          ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-t)])

end Scales

end BayesEIVR
