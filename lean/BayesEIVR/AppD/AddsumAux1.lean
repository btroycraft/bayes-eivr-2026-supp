import BayesEIVR.AppD.Leak

/-!
# The addition sum: Gaussian and probabilistic tools

Paper: Appendix D (`app:supermodels`), proof of Theorem `appD:thm:addsum` (The addition sum):
the Gaussian identity used for the moment generating function `appD:eq:mgf`, the conditioning on
`(ε, E_{S₀})` by a column split of the noise, Markov's inequality, and the first-moment count
`appD:eq:first-moment`.

* `addGauss s w m = (1 - 2sw)^{-1/2} exp{sm²/(1 - 2sw)}` and `addGauss_lintegral`: for
  `ξ ∼ N(0, w)` and `2sw < 1`, `E exp{s(ξ + m)²} = addGauss s w m` (completing the square).
* `AddStdCoords μ x`: the coordinates `x_k` are independent standard normals under `μ` (stated
  through the characteristic functions of their linear forms); `addStd_noise`, `addStd_cols`.
* `addMapOrth`: linear forms with orthogonal coefficient rows are independent centred normals with
  the squared row norms as variances; `addLintegral_orth`: the expectation of
  `exp{∑ᵢ sᵢ(Yᵢ + mᵢ)²}` for such forms is the product of the one-dimensional values.
* `addColSplit`: the noise `(ε, E)` is split into `((ε, E_{·,Aᶜ}), E_{·,A})`, measure preserving
  (`addColSplit_mp`); `addLintegral_split` and `addLintegral_rest` are Tonelli's theorem for it.
  This realizes the paper's independence of `E_A` from `(ε, E_{S₀})` for `A ⊆ S₀ᶜ`.
* `addMarkov`: `P{f > eʸ E f} ≤ e^{-y}` for every real `y`.
* `addSum_powersetCard_le`: `∑_{|A| = k} ∏_{j ∈ A} yⱼ ≤ (∑ⱼ yⱼ)^k` for `y ≥ 0`. This replaces
  Maclaurin's inequality of the paper (see `AppD/Addsum.lean`).
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace BayesEIVR

/-! ### The one-dimensional Gaussian identity -/

/-- `(1 - 2sw)^{-1/2} exp{sm²/(1 - 2sw)}`, the value of `E exp{s(ξ + m)²}` for `ξ ∼ N(0, w)`
(proof of Theorem `appD:thm:addsum`). -/
noncomputable def addGauss (s w m : ℝ) : ℝ :=
  Real.exp (s * m ^ 2 / (1 - 2 * s * w)) / √(1 - 2 * s * w)

lemma addGauss_pos (s w m : ℝ) : 0 < addGauss s w m ∨ 1 - 2 * s * w ≤ 0 := by
  rcases lt_or_ge 0 (1 - 2 * s * w) with h | h
  · exact Or.inl (div_pos (Real.exp_pos _) (Real.sqrt_pos.2 h))
  · exact Or.inr h

/-- For `ξ ∼ N(0, w)` and `2sw < 1`: `E exp{s(ξ + m)²} = (1 - 2sw)^{-1/2} exp{sm²/(1 - 2sw)}`.
Used in the proof of Theorem `appD:thm:addsum`.

Status: proved. -/
theorem addGauss_lintegral {s w m : ℝ} (hw : 0 ≤ w) (h : 2 * s * w < 1) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (s * (y + m) ^ 2)) ∂gaussianReal 0 w.toNNReal =
      ENNReal.ofReal (addGauss s w m) := by
  rcases hw.eq_or_lt with h0 | hpos
  · subst h0
    simp [addGauss, lintegral_dirac]
  have hv : w.toNNReal ≠ 0 := by simp [hpos]
  have hvw : ((w.toNNReal : ℝ≥0) : ℝ) = w := Real.coe_toNNReal _ hw
  have hd : 0 < 1 - 2 * s * w := by linarith
  set D := 1 - 2 * s * w with hDdef
  set a := D / (2 * w) with ha_def
  have ha : 0 < a := div_pos hd (by positivity)
  set c := s * m / a
  set K := s * m ^ 2 / (1 - 2 * s * w)
  set C := (√(2 * Real.pi * w))⁻¹ * Real.exp K
  have hpt : ∀ y : ℝ, gaussianPDFReal 0 w.toNNReal y * Real.exp (s * (y + m) ^ 2) =
      C * Real.exp (-a * (y - c) ^ 2) := by
    intro y
    have e1 : gaussianPDFReal 0 w.toNNReal y =
        (√(2 * Real.pi * w))⁻¹ * Real.exp (-(y - 0) ^ 2 / (2 * w)) := by
      unfold gaussianPDFReal; rw [hvw]
    have e2 : -(y - 0) ^ 2 / (2 * w) + s * (y + m) ^ 2 = K + -a * (y - c) ^ 2 := by
      have hd0 : D ≠ 0 := hd.ne'
      have hw0 : w ≠ 0 := hpos.ne'
      have hc : c = 2 * s * m * w / D := by simp only [c, a]; field_simp
      have hK : K = s * m ^ 2 / D := rfl
      rw [hc, hK, ha_def]
      field_simp
      rw [hDdef]
      ring
    rw [e1]
    calc (√(2 * Real.pi * w))⁻¹ * Real.exp (-(y - 0) ^ 2 / (2 * w)) * Real.exp (s * (y + m) ^ 2)
        = (√(2 * Real.pi * w))⁻¹ * Real.exp (-(y - 0) ^ 2 / (2 * w) + s * (y + m) ^ 2) := by
          rw [Real.exp_add]; ring
      _ = _ := by rw [e2, Real.exp_add]; simp only [C]; ring
  have hint : Integrable (fun y ↦ C * Real.exp (-a * (y - c) ^ 2)) :=
    ((integrable_exp_neg_mul_sq ha).comp_sub_right c).const_mul C
  rw [gaussianReal_of_var_ne_zero 0 hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 _) (by fun_prop)]
  have e1 : ∀ y, ((gaussianPDF 0 w.toNNReal) * fun y ↦ ENNReal.ofReal
      (Real.exp (s * (y + m) ^ 2))) y = ENNReal.ofReal (C * Real.exp (-a * (y - c) ^ 2)) := by
    intro y
    simp only [Pi.mul_apply, gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), hpt]
  simp_rw [e1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun y ↦ by positivity)]
  congr 1
  rw [integral_const_mul, integral_sub_right_eq_self (fun y ↦ Real.exp (-a * y ^ 2)) c,
    integral_gaussian]
  have e2 : Real.pi / a = 2 * Real.pi * w / D := by
    simp only [a]; field_simp
  rw [e2, Real.sqrt_div' _ hd.le]
  have h3 : 0 < √(2 * Real.pi * w) := Real.sqrt_pos.2 (by positivity)
  have h4 : 0 < √D := Real.sqrt_pos.2 hd
  simp only [C, addGauss, K]
  rw [← hDdef]
  field_simp

/-! ### Linear forms with orthogonal rows -/

section OrthLaw

open Complex

variable {Ω : Type*} [MeasurableSpace Ω] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The coordinates `x_k`, `k ∈ ι`, are independent standard normals under `μ`, stated through the
characteristic functions of their linear forms: `E exp(i ∑ₖ cₖxₖ) = exp(-∑ₖ cₖ²/2)`.
Used in the proof of Theorem `appD:thm:addsum`. -/
def AddStdCoords (μ : Measure Ω) (x : ι → Ω → ℝ) : Prop :=
  (∀ k, Measurable (x k)) ∧ ∀ c : ι → ℝ,
    ∫ ω, cexp ((∑ k, c k * x k ω : ℝ) * I) ∂μ = cexp (-((∑ k, c k ^ 2 : ℝ) : ℂ) / 2)

/-- Orthogonal rows: `∑ₖ (∑ᵢ tᵢWᵢₖ)² = ∑ᵢ tᵢ² ∑ₖ Wᵢₖ²`. -/
lemma addSumSq_comb (W : κ → ι → ℝ) (hW : ∀ i i', i ≠ i' → ∑ k, W i k * W i' k = 0)
    (t : κ → ℝ) : ∑ k, (∑ i, t i * W i k) ^ 2 = ∑ i, t i ^ 2 * ∑ k, W i k ^ 2 := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc _ = ∑ y, ∑ i, t y * t i * ∑ x, W y x * W i x := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ = ∑ y, t y * t y * ∑ x, W y x * W y x := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_eq_single y]
        · intro i _ hi; rw [hW y i (Ne.symm hi), mul_zero]
        · simp
    _ = _ := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [Finset.mul_sum]

/-- Linear forms `Yᵢ = ∑ₖ Wᵢₖ xₖ` of independent standard normal coordinates, with orthogonal
coefficient rows, are independent with `Yᵢ ∼ N(0, ∑ₖ Wᵢₖ²)`.
Used in the proof of Theorem `appD:thm:addsum`.

Status: proved. -/
theorem addMapOrth (μ : Measure Ω) [IsProbabilityMeasure μ] {x : ι → Ω → ℝ}
    (hx : AddStdCoords μ x) (W : κ → ι → ℝ)
    (hW : ∀ i i', i ≠ i' → ∑ k, W i k * W i' k = 0) :
    μ.map (fun ω i ↦ ∑ k, W i k * x k ω) =
      Measure.pi fun i ↦ gaussianReal 0 (∑ k, W i k ^ 2).toNNReal := by
  have hm : Measurable fun ω ↦ fun i ↦ ∑ k, W i k * x k ω :=
    measurable_pi_iff.2 fun i ↦ Finset.measurable_sum _ fun k _ ↦ (hx.1 k).const_mul _
  rw [← charFun_eq_pi_iff]
  intro t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    integral_map hm.aemeasurable (by fun_prop)]
  have h : ∀ ω : Ω,
      cexp ((inner ℝ (WithLp.toLp 2 fun i ↦ ∑ k, W i k * x k ω) t : ℝ) * I) =
      cexp ((∑ k, (∑ i, t i * W i k) * x k ω : ℝ) * I) := by
    intro ω
    congr 2
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [h, hx.2]
  rw [addSumSq_comb W hW (fun i ↦ t i), Complex.ofReal_sum, ← Finset.sum_neg_distrib,
    Finset.sum_div, Complex.exp_sum]
  congr 1; ext i
  rw [charFun_gaussianReal, Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
  push_cast; congr 1; ring

/-- `∫⁻ ∏ᵢ fᵢ(yᵢ) d(⊗ᵢ νᵢ) = ∏ᵢ ∫⁻ fᵢ dνᵢ`. -/
lemma addLintegral_prod_pi (ν : κ → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (f : κ → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ y, ∏ i, f i (y i) ∂Measure.pi ν = ∏ i, ∫⁻ z, f i z ∂ν i := by
  have hind := iIndepFun_pi (μ := ν) (X := f) fun i ↦ (hf i).aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    (fun i ↦ (hf i).comp (measurable_pi_apply i))]
  exact Finset.prod_congr rfl fun i _ ↦ (measurePreserving_eval ν i).lintegral_comp (hf i)

/-- For forms `Yᵢ = ∑ₖ Wᵢₖ xₖ` with orthogonal rows, `wᵢ = ∑ₖ Wᵢₖ²` and `2sᵢwᵢ < 1`:
`E exp{∑ᵢ sᵢ(Yᵢ + mᵢ)²} = ∏ᵢ (1 - 2sᵢwᵢ)^{-1/2} exp{sᵢmᵢ²/(1 - 2sᵢwᵢ)}`.
Used in the proof of Theorem `appD:thm:addsum` (display `appD:eq:mgf`).

Status: proved. -/
theorem addLintegral_orth (μ : Measure Ω) [IsProbabilityMeasure μ] {x : ι → Ω → ℝ}
    (hx : AddStdCoords μ x) (W : κ → ι → ℝ) (hW : ∀ i i', i ≠ i' → ∑ k, W i k * W i' k = 0)
    (s m : κ → ℝ) (h2 : ∀ i, 2 * s i * (∑ k, W i k ^ 2) < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i, s i * (∑ k, W i k * x k ω + m i) ^ 2)) ∂μ =
      ∏ i, ENNReal.ofReal (addGauss (s i) (∑ k, W i k ^ 2) (m i)) := by
  have hm : Measurable fun ω ↦ fun i ↦ ∑ k, W i k * x k ω :=
    measurable_pi_iff.2 fun i ↦ Finset.measurable_sum _ fun k _ ↦ (hx.1 k).const_mul _
  set F : (κ → ℝ) → ℝ≥0∞ := fun y ↦ ∏ i, ENNReal.ofReal (Real.exp (s i * (y i + m i) ^ 2))
  have hF : Measurable F := Finset.measurable_prod _ fun i _ ↦ by fun_prop
  have e : ∀ ω, ENNReal.ofReal (Real.exp (∑ i, s i * (∑ k, W i k * x k ω + m i) ^ 2)) =
      F (fun i ↦ ∑ k, W i k * x k ω) := by
    intro ω
    simp only [F]
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le]
  simp_rw [e]
  rw [← lintegral_map hF hm, addMapOrth μ hx W hW,
    addLintegral_prod_pi _ (fun i z ↦ ENNReal.ofReal (Real.exp (s i * (z + m i) ^ 2)))
      (fun i ↦ by fun_prop)]
  exact Finset.prod_congr rfl fun i _ ↦
    addGauss_lintegral (Finset.sum_nonneg fun k _ ↦ sq_nonneg _) (h2 i)

end OrthLaw

/-! ### Standard coordinates of the noise and of a block of columns -/

section StdCoords

open Complex

variable {n p : ℕ}

/-- The noise coordinates `εᵢ`, `E_{ij}` are independent standard normals. -/
lemma addStd_noise : AddStdCoords (noiseLaw n p) (noiseCoord (n := n) (p := p)) :=
  ⟨measurable_noiseCoord, integral_cexp_noise⟩

/-- The entries `c_{ia}` of `c ∼ ⊗ᵢ ⊗ₐ N(0, 1)` are independent standard normals. -/
lemma addStd_cols {α : Type*} [Fintype α] :
    AddStdCoords (stdGaussMat (Fin n) α)
      (fun (q : Fin n × α) (c : Matrix (Fin n) α ℝ) ↦ c q.1 q.2) := by
  refine ⟨fun q ↦ (measurable_pi_apply q.2).comp (measurable_pi_apply q.1), fun w ↦ ?_⟩
  have hrow : ∀ E : Matrix (Fin n) α ℝ,
      cexp ((∑ q : Fin n × α, w q * E q.1 q.2 : ℝ) * I) =
        ∏ i, cexp ((∑ j, w (i, j) * E i j : ℝ) * I) := by
    intro E; rw [← Complex.exp_sum]; congr 1; rw [Fintype.sum_prod_type]; push_cast
    simp only [Finset.sum_mul]
  simp_rw [hrow]
  refine (integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ stdGauss α)
    (f := fun i (e : α → ℝ) ↦ cexp ((∑ j, w (i, j) * e j : ℝ) * I))).trans ?_
  simp_rw [integral_cexp_pi, ← Complex.exp_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  push_cast
  rw [← Finset.sum_div]
  simp only [Finset.sum_neg_distrib]

end StdCoords

/-! ### The column split -/

section ColSplit

variable {n p : ℕ}

/-- The law of the columns of `E` outside `A`. -/
noncomputable def addLawR (n p : ℕ) (A : Finset (Fin p)) :
    Measure (Fin n → {l : Fin p // l ∉ A} → ℝ) :=
  stdGaussMat (Fin n) {l : Fin p // l ∉ A}

/-- The law of the columns of `E` in `A`, indexed by `{l // ¬ l ∉ A}`. -/
noncomputable def addLawC (n p : ℕ) (A : Finset (Fin p)) :
    Measure (Fin n → {l : Fin p // ¬ l ∉ A} → ℝ) :=
  stdGaussMat (Fin n) {l : Fin p // ¬ l ∉ A}

instance (A : Finset (Fin p)) : IsProbabilityMeasure (addLawR n p A) := by
  unfold addLawR; infer_instance

instance (A : Finset (Fin p)) : IsProbabilityMeasure (addLawC n p A) := by
  unfold addLawC; infer_instance

/-- The law of `(ε, E_{·,Aᶜ})`. -/
noncomputable def addLawRest (n p : ℕ) (A : Finset (Fin p)) :
    Measure ((Fin n → ℝ) × (Fin n → {l : Fin p // l ∉ A} → ℝ)) :=
  (stdGauss (Fin n)).prod (addLawR n p A)

instance (A : Finset (Fin p)) : IsProbabilityMeasure (addLawRest n p A) := by
  unfold addLawRest; infer_instance

/-- The split `(ε, E) ↦ ((ε, E_{·,Aᶜ}), E_{·,A})` of the noise at the columns `A`. -/
def addColSplit (A : Finset (Fin p)) (ω : Noise n p) :
    ((Fin n → ℝ) × (Fin n → {l : Fin p // l ∉ A} → ℝ)) × (Fin n → {l : Fin p // ¬ l ∉ A} → ℝ) :=
  ((ω.1, fun i l ↦ ω.2 i l), fun i l ↦ ω.2 i l)

/-- The inverse of the column split. -/
def addColEmbed (A : Finset (Fin p))
    (z : ((Fin n → ℝ) × (Fin n → {l : Fin p // l ∉ A} → ℝ)) ×
      (Fin n → {l : Fin p // ¬ l ∉ A} → ℝ)) : Noise n p :=
  (z.1.1, fun i l ↦ if h : l ∉ A then z.1.2 i ⟨l, h⟩ else z.2 i ⟨l, h⟩)

lemma addColEmbed_split (A : Finset (Fin p)) (ω : Noise n p) :
    addColEmbed A (addColSplit A ω) = ω := by
  ext i l
  · rfl
  · simp only [addColEmbed, addColSplit]
    split_ifs <;> rfl

lemma measurable_addColEmbed (A : Finset (Fin p)) :
    Measurable (addColEmbed (n := n) A) := by
  refine Measurable.prodMk (measurable_fst.fst) ?_
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun l ↦ ?_
  by_cases h : l ∉ A
  · have e : ∀ z : ((Fin n → ℝ) × (Fin n → {l : Fin p // l ∉ A} → ℝ)) ×
        (Fin n → {l : Fin p // ¬ l ∉ A} → ℝ), (addColEmbed A z).2 i l = z.1.2 i ⟨l, h⟩ :=
      fun z ↦ dif_pos h
    have hm : Measurable fun z : ((Fin n → ℝ) × (Fin n → {l : Fin p // l ∉ A} → ℝ)) ×
        (Fin n → {l : Fin p // ¬ l ∉ A} → ℝ) ↦ z.1.2 i ⟨l, h⟩ := by fun_prop
    convert hm using 1; funext z; exact e z
  · have e : ∀ z : ((Fin n → ℝ) × (Fin n → {l : Fin p // l ∉ A} → ℝ)) ×
        (Fin n → {l : Fin p // ¬ l ∉ A} → ℝ), (addColEmbed A z).2 i l = z.2 i ⟨l, h⟩ :=
      fun z ↦ dif_neg h
    have hm : Measurable fun z : ((Fin n → ℝ) × (Fin n → {l : Fin p // l ∉ A} → ℝ)) ×
        (Fin n → {l : Fin p // ¬ l ∉ A} → ℝ) ↦ z.2 i ⟨l, h⟩ := by fun_prop
    convert hm using 1; funext z; exact e z

lemma measurable_addColSplit (A : Finset (Fin p)) :
    Measurable (addColSplit (n := n) A) := by
  refine Measurable.prodMk (measurable_fst.prodMk ?_) ?_ <;>
  exact measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun l ↦
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)

/-- The column split is measure preserving from the noise law onto
`(N_n(0, I) ⊗ law of E_{·,Aᶜ}) ⊗ law of E_{·,A}`.
Used in the proof of Theorem `appD:thm:addsum`.

Status: proved. -/
theorem addColSplit_mp (A : Finset (Fin p)) :
    MeasurePreserving (addColSplit (n := n) A) (noiseLaw n p)
      ((addLawRest n p A).prod (addLawC n p A)) := by
  have h1 : MeasurePreserving
      (fun (E : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) ↦
        MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin p ↦ ℝ) (· ∉ A) (E i))
      (stdGaussMat (Fin n) (Fin p))
      (Measure.pi fun _ : Fin n ↦ (stdGauss {l : Fin p // l ∉ A}).prod
        (stdGauss {l : Fin p // ¬ l ∉ A})) :=
    measurePreserving_pi _ _ fun _ ↦
      measurePreserving_piEquivPiSubtypeProd (fun _ : Fin p ↦ gaussianReal 0 1) (· ∉ A)
  have h2 := measurePreserving_arrowProdEquivProdArrow ({l : Fin p // l ∉ A} → ℝ)
    ({l : Fin p // ¬ l ∉ A} → ℝ) (Fin n)
    (fun _ ↦ stdGauss {l : Fin p // l ∉ A})
    (fun _ ↦ stdGauss {l : Fin p // ¬ l ∉ A})
  have h3 := (MeasurePreserving.id (stdGauss (Fin n))).prod (h2.comp h1)
  have h4 := (measurePreserving_prodAssoc (stdGauss (Fin n))
    (addLawR n p A) (addLawC n p A)).symm MeasurableEquiv.prodAssoc
  have h5 := h4.comp h3
  have hf : addColSplit (n := n) A =
      ⇑MeasurableEquiv.prodAssoc.symm ∘
        Prod.map id (⇑(MeasurableEquiv.arrowProdEquivProdArrow
          ({l : Fin p // l ∉ A} → ℝ) ({l : Fin p // ¬ l ∉ A} → ℝ) (Fin n)) ∘
          fun (E : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) ↦
            MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin p ↦ ℝ) (· ∉ A) (E i)) := by
    funext ω; rfl
  rw [hf]
  exact h5

/-- Tonelli's theorem for the column split: for measurable `F ≥ 0` on the noise,
`E F = ∫∫ F(embed(r, c)) dP_C(c) dP_R(r)`. -/
theorem addLintegral_split (A : Finset (Fin p)) (F : Noise n p → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F ω ∂noiseLaw n p =
      ∫⁻ r, ∫⁻ c, F (addColEmbed A (r, c)) ∂addLawC n p A ∂addLawRest n p A := by
  have hmp := addColSplit_mp (n := n) A
  have hG : Measurable fun z ↦ F (addColEmbed A z) := hF.comp (measurable_addColEmbed A)
  calc ∫⁻ ω, F ω ∂noiseLaw n p
      = ∫⁻ ω, F (addColEmbed A (addColSplit A ω)) ∂noiseLaw n p := by
        simp_rw [addColEmbed_split]
    _ = ∫⁻ z, F (addColEmbed A z) ∂((addLawRest n p A).prod (addLawC n p A)) :=
        hmp.lintegral_comp hG
    _ = _ := lintegral_prod _ hG.aemeasurable

/-- Integrals over `(ε, E_{·,Aᶜ})` are integrals over the noise. -/
theorem addLintegral_rest (A : Finset (Fin p))
    (G : (Fin n → ℝ) × (Fin n → {l : Fin p // l ∉ A} → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ r, G r ∂addLawRest n p A = ∫⁻ ω, G (addColSplit A ω).1 ∂noiseLaw n p := by
  have hmp := addColSplit_mp (n := n) A
  have h1 : MeasurePreserving (fun ω : Noise n p ↦ (addColSplit A ω).1) (noiseLaw n p)
      (addLawRest n p A) := by
    refine ⟨measurable_fst.comp (measurable_addColSplit A), ?_⟩
    have := (measurePreserving_fst (μ := addLawRest n p A) (ν := addLawC n p A)).comp hmp
    exact this.map_eq
  exact (h1.lintegral_comp hG).symm

end ColSplit

/-! ### Markov's inequality and the first-moment count -/

/-- Markov's inequality in the form `P{f > eʸ E f} ≤ e^{-y}`, for every real `y`.
Used in the proof of Theorem `appD:thm:addsum`.

Status: proved. -/
theorem addMarkov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) (y : ℝ) :
    μ {ω | ENNReal.ofReal (Real.exp y) * ∫⁻ ω', f ω' ∂μ < f ω} ≤
      ENNReal.ofReal (Real.exp (-y)) := by
  set I := ∫⁻ ω', f ω' ∂μ
  have hey : ENNReal.ofReal (Real.exp y) ≠ 0 := by
    simp [Real.exp_pos]
  have hey' : ENNReal.ofReal (Real.exp y) ≠ ⊤ := ENNReal.ofReal_ne_top
  rcases eq_or_ne I ⊤ with htop | htop
  · have : {ω | ENNReal.ofReal (Real.exp y) * I < f ω} = ∅ := by
      ext ω; simp [htop, ENNReal.mul_top hey]
    rw [this, measure_empty]; exact bot_le
  rcases eq_or_ne I 0 with h0 | h0
  · have hae : f =ᵐ[μ] 0 := (lintegral_eq_zero_iff' hf).1 h0
    refine (measure_mono_null (t := {ω | f ω ≠ 0}) (fun ω hω ↦ ?_) ?_).trans_le bot_le
    · simp only [Set.mem_ofPred_eq, h0, mul_zero] at hω ⊢
      exact hω.ne'
    · exact hae
  have hε : ENNReal.ofReal (Real.exp y) * I ≠ 0 := mul_ne_zero hey h0
  calc μ {ω | ENNReal.ofReal (Real.exp y) * I < f ω}
      ≤ μ {ω | ENNReal.ofReal (Real.exp y) * I ≤ f ω} :=
        measure_mono (Set.ofPred_subset_ofPred.2 fun ω h ↦ h.le)
    _ ≤ I / (ENNReal.ofReal (Real.exp y) * I) := meas_ge_le_lintegral_div hf hε
        (ENNReal.mul_ne_top hey' htop)
    _ = (ENNReal.ofReal (Real.exp y))⁻¹ := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hey) (Or.inl hey'), mul_assoc,
          ENNReal.inv_mul_cancel h0 htop, mul_one]
    _ = ENNReal.ofReal (Real.exp (-y)) := by
        rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos y)]

/-- `∑_{A ⊆ T, |A| = k} ∏_{j ∈ A} yⱼ ≤ (∑_{j ∈ T} yⱼ)^k` for `y ≥ 0` on `T` (the first-moment
count of the proof of Theorem `appD:thm:addsum`; it replaces Maclaurin's inequality).

Status: proved. -/
theorem addSum_powersetCard_le {α : Type*} [DecidableEq α] (T : Finset α) (y : α → ℝ)
    (hy : ∀ j ∈ T, 0 ≤ y j) (k : ℕ) :
    ∑ A ∈ T.powersetCard k, ∏ j ∈ A, y j ≤ (∑ j ∈ T, y j) ^ k := by
  induction T using Finset.induction_on generalizing k with
  | empty =>
      cases k with
      | zero => simp
      | succ k =>
          rw [Finset.powersetCard_eq_empty.2 (by simp)]; simp
  | insert x T hx ih =>
      have hyT : ∀ j ∈ T, 0 ≤ y j := fun j hj ↦ hy j (Finset.mem_insert_of_mem hj)
      have hyx : 0 ≤ y x := hy x (Finset.mem_insert_self x T)
      have hS : 0 ≤ ∑ j ∈ T, y j := Finset.sum_nonneg hyT
      cases k with
      | zero => simp
      | succ k =>
          rw [Finset.powersetCard_succ_insert hx, Finset.sum_union, Finset.sum_image,
            Finset.sum_insert hx]
          · have h1 := ih hyT (k + 1)
            have h2 := ih hyT k
            have e : ∀ A ∈ T.powersetCard k, ∏ j ∈ insert x A, y j = y x * ∏ j ∈ A, y j := by
              intro A hA
              have hxA : x ∉ A := fun h ↦ hx ((Finset.mem_powersetCard.1 hA).1 h)
              rw [Finset.prod_insert hxA]
            rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
            have h3 : y x * ∑ A ∈ T.powersetCard k, ∏ j ∈ A, y j ≤ y x * (∑ j ∈ T, y j) ^ k :=
              mul_le_mul_of_nonneg_left h2 hyx
            have h4 : (∑ j ∈ T, y j) ^ (k + 1) + y x * (∑ j ∈ T, y j) ^ k ≤
                (y x + ∑ j ∈ T, y j) ^ (k + 1) := by
              have h5 : (∑ j ∈ T, y j) ^ k ≤ (y x + ∑ j ∈ T, y j) ^ k :=
                pow_le_pow_left₀ hS (by linarith) k
              have h6 : 0 ≤ (∑ j ∈ T, y j) ^ k := pow_nonneg hS k
              calc (∑ j ∈ T, y j) ^ (k + 1) + y x * (∑ j ∈ T, y j) ^ k
                  = (y x + ∑ j ∈ T, y j) * (∑ j ∈ T, y j) ^ k := by ring
                _ ≤ (y x + ∑ j ∈ T, y j) * (y x + ∑ j ∈ T, y j) ^ k :=
                    mul_le_mul_of_nonneg_left h5 (by linarith)
                _ = _ := by ring
            linarith
          · intro A hA B hB hAB
            have hxA : x ∉ A := fun h ↦ hx ((Finset.mem_powersetCard.1 (Finset.mem_coe.1 hA)).1 h)
            have hxB : x ∉ B := fun h ↦ hx ((Finset.mem_powersetCard.1 (Finset.mem_coe.1 hB)).1 h)
            rw [← Finset.erase_insert hxA, ← Finset.erase_insert hxB]
            exact congrArg (fun C ↦ Finset.erase C x) hAB
          · rw [Finset.disjoint_left]
            intro A hA hA'
            obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 hA'
            exact hx ((Finset.mem_powersetCard.1 hA).1 (Finset.mem_insert_self x B))

end BayesEIVR
