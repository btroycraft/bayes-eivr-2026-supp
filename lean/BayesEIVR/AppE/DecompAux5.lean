import BayesEIVR.AppE.DecompAux4

/-!
# The Gaussian part of the true-model fit: the event `𝓔_G(x)`

Paper: Appendix E, Lemma `appE:lem:decomp`(c), first claim, and the first paragraph of the proof
of (c): `z_e ∼ N(0, (1 + αω‖β⋆‖²)q⋆)`, `‖e⋆‖²/(1 + αω‖β⋆‖²) ∼ χ²_n` and `𝐚 = Σ⋆^{1/2}𝐳`, so that
`P₀{𝓔_G(x)ᶜ} ≤ 5e^{-x}`.

Definitions: `𝓔_G(x)` is `eventG`.

Results: `eventG_compl_le` (`P₀{𝓔_G(x)ᶜ} ≤ 5e^{-x}` for `x > 0`, on outer measure),
`measurableSet_eventG`.

Departures. The three bounds of the paper come with probabilities `2e^{-x}`, `2e^{-x}`, `e^{-x}`;
the Gaussian tail used here gives `e^{-x}` for the first (`noiseLaw_lin_tail`), so the total is
`4e^{-x} ≤ 5e^{-x}`. In place of `𝐚 = Σ⋆^{1/2}𝐳` the representation `𝐚 ∼ F𝐳` with `FFᵀ = Σ⋆`,
`‖Fz‖ ≤ ‖z‖` is used (`law_abold`, `sqNorm_decF_mulVec_le`). The bound holds for every `x > 0`
(the paper's `x ≤ n` is not needed here) and `n ≥ 1`.

Status: proved.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace BayesEIVR

/-- The tail of `‖z‖²` under `N(0, I_ι)` depends only on `|ι|`. -/
lemma pi_std_sqNorm_tail {ι : Type*} [Fintype ι] (y : ℝ) :
    (stdLaw ι) {z | y < sqNorm z} =
      (Measure.pi fun _ : Fin (Fintype.card ι) ↦ gaussianReal 0 1) {z | y < sqNorm z} := by
  have h := measurePreserving_piCongrLeft (fun _ : ι ↦ gaussianReal 0 1)
    (Fintype.equivFin ι).symm
  have hm : MeasurableSet {z : ι → ℝ | y < sqNorm z} :=
    measurableSet_lt measurable_const continuous_sqNorm.measurable
  rw [← h.measure_preimage hm.nullMeasurableSet]
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, sqNorm]
  rw [← (Fintype.equivFin ι).symm.sum_comp]
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

/-- The upper chi-square tail on `ℝ^ι`, `|ι| = k ≥ 1`:
`P{‖z‖² > k + 2(kx)^{1/2} + 2x} ≤ e^{-x}`. -/
lemma pi_std_chiSq_upper {ι : Type*} [Fintype ι] (hk : 0 < Fintype.card ι) {x : ℝ}
    (hx : 0 < x) :
    (stdLaw ι) {z | Fintype.card ι + 2 * √(Fintype.card ι * x) + 2 * x < sqNorm z} ≤
      ENNReal.ofReal (Real.exp (-x)) := by
  rw [pi_std_sqNorm_tail]
  have h := chiSq_upper_tail hk hx
  have e : {z : Fin (Fintype.card ι) → ℝ |
      (Fintype.card ι : ℝ) + 2 * √(Fintype.card ι * x) + 2 * x < sqNorm z} =
      {z | 2 * √(Fintype.card ι * x) + 2 * x < sqNorm z - Fintype.card ι} := by
    ext z; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [e, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal h

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- The event `𝓔_G(x)` of `appE:lem:decomp`(c): `|z_e| ≤ (2(1+αω‖β⋆‖²)q⋆x)^{1/2}`,
`|χ_e| ≤ (1+αω‖β⋆‖²)(2x^{1/2} + 2x/n^{1/2})` and `‖𝐚‖ ≤ |S₀|^{1/2} + (2x)^{1/2}`. -/
def eventG (x : ℝ) : Set (Noise n p) :=
  {ω | |s.zE θ ω| ≤ √(2 * s.decVar θ * s.qStar θ * x) ∧
    |s.chiE θ ω| ≤ s.decVar θ * (2 * √x + 2 * x / √(n : ℝ)) ∧
    √(sqNorm (s.abold θ ω)) ≤ √(θ.supp.card : ℝ) + √(2 * x)}

lemma measurable_zE : Measurable (s.zE θ (n := n) (p := p)) := by
  have he := s.measurable_eStar θ
  unfold zE
  simp only [dotProduct]
  exact (Finset.measurable_sum _ fun i _ ↦
    ((measurable_pi_apply i).comp he).const_mul _).div_const _

lemma measurable_chiE : Measurable (s.chiE θ (n := n) (p := p)) := by
  have he := s.measurable_eStar θ
  unfold chiE
  exact ((continuous_sqNorm.measurable.comp he).sub_const _).div_const _

lemma measurableSet_eventG (x : ℝ) : MeasurableSet (s.eventG θ (n := n) (p := p) x) := by
  have h1 := s.measurable_zE θ
  have h2 := s.measurable_chiE θ
  have h3 := s.measurable_abold θ
  exact (measurableSet_le (continuous_abs.measurable.comp h1) measurable_const).inter
    ((measurableSet_le (continuous_abs.measurable.comp h2) measurable_const).inter
      (measurableSet_le ((continuous_sqNorm.measurable.comp h3).sqrt) measurable_const))

/-- `z_e` as a linear form in the noise. -/
lemma zE_eq_lin (ω : Noise n p) :
    s.zE θ ω = ∑ m, (∑ i, s.decM θ i / √(n : ℝ) * s.decW θ (.inl i) m) * noiseCoord m ω := by
  simp only [zE, dotProduct, eStar_eq_W, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

lemma decW_inl_orth (i i' : Fin n) :
    ∑ m, s.decW θ (.inl i) m * s.decW θ (.inl i') m = if i = i' then s.decVar θ else 0 := by
  rw [s.decW_orth θ]
  simp [decD]

/-- `P{|z_e| > (2(1+αω‖β⋆‖²)q⋆x)^{1/2}} ≤ e^{-x}`. -/
lemma zE_tail (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    noiseLaw n p {ω | √(2 * s.decVar θ * s.qStar θ * x) < |s.zE θ ω|} ≤
      ENNReal.ofReal (Real.exp (-x)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set w : NIdx n p → ℝ := fun m ↦ ∑ i, s.decM θ i / √(n : ℝ) * s.decW θ (.inl i) m
  have hw : ∑ m, w m ^ 2 = s.decVar θ * s.qStar θ := by
    have := sum_sq_comb_orth (fun i ↦ s.decW θ (.inl i)) (fun _ ↦ s.decVar θ)
      (s.decW_inl_orth θ) (fun i ↦ s.decM θ i / √(n : ℝ))
    simp only [w]
    rw [this, ← Finset.sum_mul]
    simp only [div_pow, Real.sq_sqrt hn'.le, ← Finset.sum_div]
    rw [← sqNorm, s.sqNorm_decM θ hn]
    field_simp
  have e : {ω : Noise n p | √(2 * s.decVar θ * s.qStar θ * x) < |s.zE θ ω|} =
      {ω | √(2 * (∑ m, w m ^ 2) * x) < |∑ m, w m * noiseCoord m ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hw, s.zE_eq_lin θ ω, w, mul_assoc]
  rw [e]
  exact noiseLaw_lin_tail w hx

/-- `P{|χ_e| > (1+αω‖β⋆‖²)(2x^{1/2} + 2x/n^{1/2})} ≤ 2e^{-x}`. -/
lemma chiE_tail (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    noiseLaw n p {ω | s.decVar θ * (2 * √x + 2 * x / √(n : ℝ)) < |s.chiE θ ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-x)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc := s.decVar_pos θ
  have hρ : 0 < √(s.decVar θ) := Real.sqrt_pos.2 hc
  have ht : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  set W : Fin n → NIdx n p → ℝ := fun i ↦ (√(s.decVar θ))⁻¹ • s.decW θ (.inl i)
  have hW : ∀ i i', ∑ m, W i m * W i' m = if i = i' then 1 else 0 := by
    intro i i'
    have h := s.decW_inl_orth θ i i'
    simp only [W, Pi.smul_apply, smul_eq_mul]
    have e : ∀ m, (√(s.decVar θ))⁻¹ * s.decW θ (.inl i) m *
        ((√(s.decVar θ))⁻¹ * s.decW θ (.inl i') m) =
        (s.decVar θ)⁻¹ * (s.decW θ (.inl i) m * s.decW θ (.inl i') m) := by
      intro m
      rw [show (s.decVar θ)⁻¹ = (√(s.decVar θ))⁻¹ * (√(s.decVar θ))⁻¹ by
        rw [← mul_inv, Real.mul_self_sqrt hc.le]]
      ring
    simp_rw [e]
    rw [← Finset.mul_sum, h]
    split_ifs <;> simp [hc.ne']
  refine le_trans (measure_mono ?_) (noiseLaw_chi_tail hn W hW hx)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hz : sqNorm (fun i ↦ ∑ m, W i m * noiseCoord m ω) = sqNorm (s.eStar θ ω) / s.decVar θ := by
    simp only [sqNorm, W, Pi.smul_apply, smul_eq_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [s.eStar_eq_W θ ω i]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, mul_pow, inv_pow, Real.sq_sqrt hc.le]
    field_simp
  rw [hz]
  have heq : s.chiE θ ω = s.decVar θ * √(n : ℝ) *
      (sqNorm (s.eStar θ ω) / s.decVar θ / n - 1) := by
    rw [chiE]
    set t := √(n : ℝ) with htdef
    have htn : (n : ℝ) = t ^ 2 := by rw [htdef, Real.sq_sqrt hn'.le]
    rw [htn]
    field_simp
  have hchi : |s.chiE θ ω| = s.decVar θ * √(n : ℝ) *
      |sqNorm (s.eStar θ ω) / s.decVar θ / n - 1| := by
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < s.decVar θ * √(n : ℝ))]
  have hthr : s.decVar θ * (2 * √x + 2 * x / √(n : ℝ)) =
      s.decVar θ * √(n : ℝ) * (2 * √(x / n) + 2 * x / n) := by
    rw [Real.sqrt_div hx.le]
    set t := √(n : ℝ) with htdef
    have htn : (n : ℝ) = t ^ 2 := by rw [htdef, Real.sq_sqrt hn'.le]
    rw [htn]
    field_simp
  rw [hchi, hthr] at hω
  exact lt_of_mul_lt_mul_left hω (by positivity)

/-- `P{‖𝐚‖ > |S₀|^{1/2} + (2x)^{1/2}} ≤ e^{-x}`. -/
lemma abold_tail (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    noiseLaw n p {ω | √(θ.supp.card : ℝ) + √(2 * x) < √(sqNorm (s.abold θ ω))} ≤
      ENNReal.ofReal (Real.exp (-x)) := by
  set k : ℕ := Fintype.card θ.supp
  have hk : (θ.supp.card : ℝ) = k := by simp [k]
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have hempty : {ω : Noise n p |
        √(θ.supp.card : ℝ) + √(2 * x) < √(sqNorm (s.abold θ ω))} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have : sqNorm (s.abold θ ω) = 0 := by
        have : IsEmpty θ.supp := Fintype.card_eq_zero_iff.1 hk0
        simp [sqNorm]
      rw [this, Real.sqrt_zero]; positivity
    rw [hempty, measure_empty]; exact bot_le
  set A : Set (θ.supp → ℝ) := {a | √(θ.supp.card : ℝ) + √(2 * x) < √(sqNorm a)}
  calc noiseLaw n p {ω | √(θ.supp.card : ℝ) + √(2 * x) < √(sqNorm (s.abold θ ω))}
      = noiseLaw n p (s.abold θ ⁻¹' A) := rfl
    _ ≤ (noiseLaw n p).map (s.abold θ) A :=
        Measure.le_map_apply (s.measurable_abold θ).aemeasurable _
    _ = (stdLaw θ.supp).map (s.decF θ *ᵥ ·) A := by rw [s.law_abold θ hn]
    _ = stdLaw θ.supp ((s.decF θ *ᵥ ·) ⁻¹' A) := by
        refine Measure.map_apply (measurable_mulVec _) ?_
        exact measurableSet_lt measurable_const continuous_sqNorm.measurable.sqrt
    _ ≤ stdLaw θ.supp {z | (k : ℝ) + 2 * √(k * x) + 2 * x < sqNorm z} := by
        refine measure_mono fun z hz ↦ ?_
        simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, hk] at hz ⊢
        have h1 := s.sqNorm_decF_mulVec_le θ z
        have h0 : 0 ≤ √(k : ℝ) + √(2 * x) := by positivity
        have h2 : (√(k : ℝ) + √(2 * x)) ^ 2 < sqNorm (s.decF θ *ᵥ z) := by
          have := mul_self_lt_mul_self h0 hz
          rwa [Real.mul_self_sqrt (sqNorm_nonneg _), ← sq] at this
        have h3 : (√(k : ℝ) + √(2 * x)) ^ 2 = k + 2 * (√(k : ℝ) * √(2 * x)) + 2 * x := by
          rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity)]; ring
        have h4 : √((k : ℝ) * x) ≤ √(k : ℝ) * √(2 * x) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
          exact Real.sqrt_le_sqrt (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
        nlinarith
    _ ≤ ENNReal.ofReal (Real.exp (-x)) := pi_std_chiSq_upper hkpos hx

/-- Lemma `appE:lem:decomp`(c), first claim: for `x > 0`, `P₀{𝓔_G(x)ᶜ} ≤ 5e^{-x}`.

Status: proved. -/
theorem eventG_compl_le (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    noiseLaw n p (s.eventG θ x)ᶜ ≤ ENNReal.ofReal (5 * Real.exp (-x)) := by
  have hsub : (s.eventG θ x)ᶜ ⊆
      ({ω | √(2 * s.decVar θ * s.qStar θ * x) < |s.zE θ ω|} ∪
        {ω | s.decVar θ * (2 * √x + 2 * x / √(n : ℝ)) < |s.chiE θ ω|}) ∪
        {ω | √(θ.supp.card : ℝ) + √(2 * x) < √(sqNorm (s.abold θ ω))} := by
    intro ω hω
    simp only [eventG, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hω
    rcases hω with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have he : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  calc noiseLaw n p (s.eventG θ x)ᶜ
      ≤ noiseLaw n p (({ω | √(2 * s.decVar θ * s.qStar θ * x) < |s.zE θ ω|} ∪
        {ω | s.decVar θ * (2 * √x + 2 * x / √(n : ℝ)) < |s.chiE θ ω|}) ∪
        {ω | √(θ.supp.card : ℝ) + √(2 * x) < √(sqNorm (s.abold θ ω))}) := measure_mono hsub
    _ ≤ ENNReal.ofReal (Real.exp (-x)) + ENNReal.ofReal (2 * Real.exp (-x)) +
          ENNReal.ofReal (Real.exp (-x)) := by
        refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add (s.zE_tail θ hn hx) (s.chiE_tail θ hn hx))) (s.abold_tail θ hn hx))
    _ = ENNReal.ofReal (4 * Real.exp (-x)) := by
        rw [← ENNReal.ofReal_add he (by positivity), ← ENNReal.ofReal_add (by positivity) he]
        ring_nf
    _ ≤ ENNReal.ofReal (5 * Real.exp (-x)) := ENNReal.ofReal_le_ofReal (by linarith)

end Scales

end BayesEIVR
