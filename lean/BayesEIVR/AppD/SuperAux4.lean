import BayesEIVR.AppB.Quad

/-!
# Size of the realized score bias: Gaussian laws and the column split

Paper: Appendix D (`app:supermodels`), proof of Lemma `appD:lem:leak` (Size of the realized score
bias): the probability bounds.

* `leakPi_lin_map`, `leakPi_lin_tail`: a linear form `∑ᵢ vᵢyᵢ` of `y ∼ N_m(0, I_m)` is
  `N(0, ‖v‖²)`, with the Gaussian tail of `appB:lem:tails`.
* `leakMapOrth`: `m` linear forms in the noise coordinates with orthonormal coefficient rows are
  `N_m(0, I_m)` (the form of `map_orth_noise` with an arbitrary number `m` of forms). It gives the
  law of `E_{S₀}ᵀX_{0,j}/‖X_{0,j}‖ ∼ N(0, I_{|S₀|})`.
* `leakColSplit`, `leakColSplit_mp`: the noise `(ε, E)` is split into `((ε, E_{·,-j}), E_{·,j})`,
  where `E_{·,-j}` collects the columns `l ≠ j`; the map is measure preserving onto the product of
  the two laws. This realizes the paper's independence of `E_j` from `(ε, E_{S₀})` for `j ∉ S₀`.
* `leakCol_tail`: for a measurable function `V` of `(ε, E_{·,-j})`,
  `P{|E_jᵀV| > (2‖V‖²t)^{1/2}} ≤ e^{-t}` (conditioning on `(ε, E_{·,-j})` by Tonelli's theorem).
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace BayesEIVR

section GaussLin

open Complex

/-- A linear form `∑ᵢ vᵢyᵢ` of `y ∼ N_m(0, I_m)` has law `N(0, ∑ᵢ vᵢ²)`.
Used in the proof of Lemma `appD:lem:leak`. -/
theorem leakPi_lin_map {m : ℕ} (v : Fin m → ℝ) :
    (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map (fun y ↦ ∑ i, v i * y i) =
      gaussianReal 0 (∑ i, v i ^ 2).toNNReal := by
  have hm : Measurable fun y : Fin m → ℝ ↦ ∑ i, v i * y i :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_mul _
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, charFun_gaussianReal, integral_map hm.aemeasurable (by fun_prop)]
  have h : ∀ y : Fin m → ℝ, cexp (t * (∑ i, v i * y i : ℝ) * I) =
      cexp ((∑ i, (t * v i) * y i : ℝ) * I) := by
    intro y; congr 2; push_cast; rw [Finset.mul_sum]; congr 1; ext i; ring
  simp_rw [h, integral_cexp_pi]
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  congr 1
  push_cast
  have hs : ∑ i, ((t : ℂ) * (v i : ℂ)) ^ 2 = (∑ i, (v i : ℂ) ^ 2) * (t : ℂ) ^ 2 := by
    rw [Finset.sum_mul]; congr 1; ext i; ring
  rw [hs]; ring

/-- `P{|∑ᵢ vᵢyᵢ| > (2‖v‖²t)^{1/2}} ≤ e^{-t}` for `y ∼ N_m(0, I_m)` and `t > 0`.
Used in the proof of Lemma `appD:lem:leak`. -/
theorem leakPi_lin_tail {m : ℕ} (v : Fin m → ℝ) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
        {y | √(2 * (∑ i, v i ^ 2) * t) < |∑ i, v i * y i|} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  have hm : Measurable fun y : Fin m → ℝ ↦ ∑ i, v i * y i :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_mul _
  by_cases h0 : ∑ i, v i ^ 2 = 0
  · have hv : ∀ i, v i = 0 := fun i ↦ pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (v i))).1 h0 i (Finset.mem_univ _))
    have : {y : Fin m → ℝ | √(2 * (∑ i, v i ^ 2) * t) < |∑ i, v i * y i|} = ∅ := by
      ext y; simp [hv]
    rw [this, measure_empty]; exact bot_le
  · set w : ℝ≥0 := (∑ i, v i ^ 2).toNNReal
    have hw : (w : ℝ) = ∑ i, v i ^ 2 :=
      Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have hw0 : w ≠ 0 := by intro h; apply h0; rw [← hw, h]; rfl
    calc (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
          {y | √(2 * (∑ i, v i ^ 2) * t) < |∑ i, v i * y i|}
        = (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
            ((fun y ↦ ∑ i, v i * y i) ⁻¹' {ζ | √(2 * w * t) < |ζ|}) := by rw [hw]; rfl
      _ ≤ ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map (fun y ↦ ∑ i, v i * y i))
            {ζ | √(2 * w * t) < |ζ|} := Measure.le_map_apply hm.aemeasurable _
      _ = gaussianReal 0 w {ζ | √(2 * w * t) < |ζ|} := by rw [leakPi_lin_map]
      _ = ENNReal.ofReal (gaussianReal 0 w {ζ | √(2 * w * t) < |ζ|}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (Real.exp (-t)) :=
          ENNReal.ofReal_le_ofReal (gaussianReal_abs_tail hw0 ht)

end GaussLin

section Orth

open Complex

variable {n p : ℕ}

/-- `m` linear forms `𝐳ᵢ = ∑ₖ Wᵢₖ xₖ` in the noise coordinates with orthonormal coefficient rows
are independent standard normals: `𝐳 ∼ N_m(0, I_m)`.
Used in the proof of Lemma `appD:lem:leak`. -/
theorem leakMapOrth {m : ℕ} (W : Fin m → NIdx n p → ℝ)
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

end Orth

section ColSplit

variable {n p : ℕ}

/-- The law of the columns `l ≠ j` of `E`.
Used in the proof of Lemma `appD:lem:leak`. -/
noncomputable def leakLawR (n p : ℕ) (j : Fin p) : Measure (Fin n → {l : Fin p // l ≠ j} → ℝ) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1

/-- The law of the column `j` of `E`, written on `{l // ¬ l ≠ j}`.
Used in the proof of Lemma `appD:lem:leak`. -/
noncomputable def leakLawC (n p : ℕ) (j : Fin p) :
    Measure (Fin n → {l : Fin p // ¬ l ≠ j} → ℝ) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1

instance (j : Fin p) : IsProbabilityMeasure (leakLawR n p j) := by
  unfold leakLawR; infer_instance

instance (j : Fin p) : IsProbabilityMeasure (leakLawC n p j) := by
  unfold leakLawC; infer_instance

/-- The split `(ε, E) ↦ ((ε, E_{·,-j}), E_{·,j})` of the noise at the column `j`.
Used in the proof of Lemma `appD:lem:leak`. -/
def leakColSplit (j : Fin p) (ω : Noise n p) :
    ((Fin n → ℝ) × (Fin n → {l : Fin p // l ≠ j} → ℝ)) × (Fin n → {l : Fin p // ¬ l ≠ j} → ℝ) :=
  ((ω.1, fun i l ↦ ω.2 i l), fun i l ↦ ω.2 i l)

/-- The column split is measure preserving from the noise law onto
`(N_n(0, I) ⊗ law of E_{·,-j}) ⊗ law of E_{·,j}`.
Used in the proof of Lemma `appD:lem:leak`. -/
theorem leakColSplit_mp (j : Fin p) :
    MeasurePreserving (leakColSplit (n := n) j) (noiseLaw n p)
      (((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod (leakLawR n p j)).prod
        (leakLawC n p j)) := by
  have h1 : MeasurePreserving
      (fun (E : Fin n → Fin p → ℝ) (i : Fin n) ↦
        MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin p ↦ ℝ) (· ≠ j) (E i))
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin n ↦ (Measure.pi fun _ : {l : Fin p // l ≠ j} ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : {l : Fin p // ¬ l ≠ j} ↦ gaussianReal 0 1)) :=
    measurePreserving_pi _ _ fun _ ↦
      measurePreserving_piEquivPiSubtypeProd (fun _ : Fin p ↦ gaussianReal 0 1) (· ≠ j)
  have h2 := measurePreserving_arrowProdEquivProdArrow ({l : Fin p // l ≠ j} → ℝ)
    ({l : Fin p // ¬ l ≠ j} → ℝ) (Fin n)
    (fun _ ↦ Measure.pi fun _ : {l : Fin p // l ≠ j} ↦ gaussianReal 0 1)
    (fun _ ↦ Measure.pi fun _ : {l : Fin p // ¬ l ≠ j} ↦ gaussianReal 0 1)
  have h3 := (MeasurePreserving.id (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).prod (h2.comp h1)
  have h4 := (measurePreserving_prodAssoc (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    (leakLawR n p j) (leakLawC n p j)).symm MeasurableEquiv.prodAssoc
  have h5 := h4.comp h3
  convert h5 using 1
  · funext ω; rfl
  · rfl

/-- The conditional Gaussian tail: for a measurable function `V` of `(ε, E_{·,-j})`,
`P{|∑ᵢ Vᵢ E_{ij}| > (2‖V‖²t)^{1/2}} ≤ e^{-t}`, `t > 0`.
Used in the proof of Lemma `appD:lem:leak`. -/
theorem leakCol_tail (j : Fin p)
    (V : (Fin n → ℝ) × (Fin n → {l : Fin p // l ≠ j} → ℝ) → Fin n → ℝ) (hV : Measurable V)
    {t : ℝ} (ht : 0 < t) :
    noiseLaw n p {ω | √(2 * (∑ i, V (leakColSplit j ω).1 i ^ 2) * t) <
      |∑ i, V (leakColSplit j ω).1 i * ω.2 i j|} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  set u₀ : {l : Fin p // ¬ l ≠ j} := ⟨j, not_not.2 rfl⟩
  set T : Set (((Fin n → ℝ) × (Fin n → {l : Fin p // l ≠ j} → ℝ)) ×
      (Fin n → {l : Fin p // ¬ l ≠ j} → ℝ)) :=
    {z | √(2 * (∑ i, V z.1 i ^ 2) * t) < |∑ i, V z.1 i * z.2 i u₀|} with hTdef
  have hT : MeasurableSet T := by
    have h1 : Measurable fun z : ((Fin n → ℝ) × (Fin n → {l : Fin p // l ≠ j} → ℝ)) ×
        (Fin n → {l : Fin p // ¬ l ≠ j} → ℝ) ↦ √(2 * (∑ i, V z.1 i ^ 2) * t) := by
      have : Measurable fun z : ((Fin n → ℝ) × (Fin n → {l : Fin p // l ≠ j} → ℝ)) ×
          (Fin n → {l : Fin p // ¬ l ≠ j} → ℝ) ↦ V z.1 := hV.comp measurable_fst
      fun_prop
    have h2 : Measurable fun z : ((Fin n → ℝ) × (Fin n → {l : Fin p // l ≠ j} → ℝ)) ×
        (Fin n → {l : Fin p // ¬ l ≠ j} → ℝ) ↦ |∑ i, V z.1 i * z.2 i u₀| := by
      have : Measurable fun z : ((Fin n → ℝ) × (Fin n → {l : Fin p // l ≠ j} → ℝ)) ×
          (Fin n → {l : Fin p // ¬ l ≠ j} → ℝ) ↦ V z.1 := hV.comp measurable_fst
      fun_prop
    exact measurableSet_lt h1 h2
  have hpre : {ω : Noise n p | √(2 * (∑ i, V (leakColSplit j ω).1 i ^ 2) * t) <
      |∑ i, V (leakColSplit j ω).1 i * ω.2 i j|} = leakColSplit j ⁻¹' T := rfl
  rw [hpre, (leakColSplit_mp j).measure_preimage hT.nullMeasurableSet,
    Measure.prod_apply hT]
  have hsec : ∀ x : (Fin n → ℝ) × (Fin n → {l : Fin p // l ≠ j} → ℝ),
      leakLawC n p j (Prod.mk x ⁻¹' T) ≤ ENNReal.ofReal (Real.exp (-t)) := by
    intro x
    have hev : MeasurePreserving (fun (c : Fin n → {l : Fin p // ¬ l ≠ j} → ℝ) (i : Fin n) ↦ c i u₀)
        (leakLawC n p j) (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
      measurePreserving_pi _ _ fun _ ↦
        measurePreserving_eval (fun _ : {l : Fin p // ¬ l ≠ j} ↦ gaussianReal 0 1) u₀
    have hS : MeasurableSet {y : Fin n → ℝ | √(2 * (∑ i, V x i ^ 2) * t) < |∑ i, V x i * y i|} :=
      measurableSet_lt measurable_const (by fun_prop)
    have e : Prod.mk x ⁻¹' T = (fun (c : Fin n → {l : Fin p // ¬ l ≠ j} → ℝ) (i : Fin n) ↦ c i u₀)
        ⁻¹' {y : Fin n → ℝ | √(2 * (∑ i, V x i ^ 2) * t) < |∑ i, V x i * y i|} := rfl
    rw [e, hev.measure_preimage hS.nullMeasurableSet]
    exact leakPi_lin_tail (V x) ht
  calc ∫⁻ x, leakLawC n p j (Prod.mk x ⁻¹' T)
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod (leakLawR n p j)
      ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-t))
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod (leakLawR n p j) :=
        lintegral_mono hsec
    _ = ENNReal.ofReal (Real.exp (-t)) := by simp

end ColSplit

end BayesEIVR
