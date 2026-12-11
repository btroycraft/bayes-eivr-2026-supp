import BayesEIVR.AppD.SuperAux5

/-!
# Size of the realized score bias: decomposition and the chi-square bound

Paper: Appendix D (`app:supermodels`), proof of Lemma `appD:lem:leak`.

* `leak_decomp`: inserting `Z_j = X_{0,j} + τ_zσE_j` and `Z_{S₀} = X_{0,S₀} + τ_zσE_{S₀}` in
  `H_{jS₀}w` gives `α²G_{j,S₀}w + α²τ_z{(E_{S₀}ᵀX_{0,j})ᵀw + E_jᵀZ_{S₀}w}/(nσ)`, for every `w`.
* `leak_inv_norm`: `‖Q⁻¹b‖ ≤ ‖b‖/λ` for `Q ⪰ λI`, `λ > 0`.
* `leak_B2`: `P{‖E_{S₀}ᵀX_{0,j}‖ > ‖X_{0,j}‖(|S₀|^{1/2} + (2x)^{1/2})} ≤ e^{-x}`, from the upper
  chi-square tail of `appB:lem:tails`, since `E_{S₀}ᵀX_{0,j}/‖X_{0,j}‖ ∼ N(0, I_{|S₀|})`
  (`leakMapOrth`).
* `leakEmbed`: the noise with the column `j` of `E` set to zero, as a function of
  `(ε, E_{·,-j})`; it agrees with `ω` off the column `j` (`leakEmbed_split`).
-/

open MeasureTheory ProbabilityTheory Matrix

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ}

/-- The decomposition of the realized score bias in the proof of Lemma `appD:lem:leak`. -/
lemma leak_decomp (hn : 0 < n) (θ : Truth n p) (ω : Noise n p) (S : Finset (Fin p)) (w : S → ℝ)
    (j : Fin p) :
    s.α ^ 2 / (n * s.σ ^ 2) * ∑ k, (s.data θ ω).Z k j * ∑ l : S, (s.data θ ω).Z k l * w l
      = s.α ^ 2 * ∑ l : S, θ.G s j l * w l
        + s.α ^ 2 * s.τz / (n * s.σ) * ∑ l : S, (∑ k, ω.2 k l * θ.X0 k j) * w l
        + s.α ^ 2 * s.τz / (n * s.σ) * ∑ k, ω.2 k j * ∑ l : S, (s.data θ ω).Z k l * w l := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hσ := s.σ_pos.ne'
  have hG : ∀ l : S, θ.G s j l = (∑ k, θ.X0 k j * θ.X0 k l) / (n * s.σ ^ 2) := by
    intro l; simp [Truth.G, Matrix.mul_apply, Matrix.transpose_apply, div_eq_inv_mul]
  have hL : s.α ^ 2 / (n * s.σ ^ 2) * ∑ k, (s.data θ ω).Z k j * ∑ l : S, (s.data θ ω).Z k l * w l
      = ∑ k, ∑ l : S, s.α ^ 2 / (n * s.σ ^ 2) * (θ.X0 k j + s.τz * s.σ * ω.2 k j)
          * ((θ.X0 k l + s.τz * s.σ * ω.2 k l) * w l) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [data]; ring
  have h1 : s.α ^ 2 * ∑ l : S, θ.G s j l * w l
      = ∑ k, ∑ l : S, s.α ^ 2 / (n * s.σ ^ 2) * θ.X0 k j * θ.X0 k l * w l := by
    simp only [hG, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have h2 : s.α ^ 2 * s.τz / (n * s.σ) * ∑ l : S, (∑ k, ω.2 k l * θ.X0 k j) * w l
      = ∑ k, ∑ l : S, s.α ^ 2 * s.τz / (n * s.σ) * ω.2 k l * θ.X0 k j * w l := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have h3 : s.α ^ 2 * s.τz / (n * s.σ) * ∑ k, ω.2 k j * ∑ l : S, (s.data θ ω).Z k l * w l
      = ∑ k, ∑ l : S, s.α ^ 2 * s.τz / (n * s.σ) * ω.2 k j
          * ((θ.X0 k l + s.τz * s.σ * ω.2 k l) * w l) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [data]; ring
  rw [hL, h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  field_simp
/-- `‖Q⁻¹b‖ ≤ ‖b‖/λ` when `λ‖x‖² ≤ xᵀQx` for all `x`, `λ > 0`. -/
lemma leak_inv_norm {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hQ : ∀ x : ι → ℝ, lam * sqNorm x ≤ x ⬝ᵥ (Q *ᵥ x)) (b : ι → ℝ) :
    √(sqNorm (Q⁻¹ *ᵥ b)) ≤ √(sqNorm b) / lam := by
  have hdet : IsUnit Q.det := by
    rw [← isUnit_iff_isUnit_det]
    refine (Matrix.mulVec_injective_iff_isUnit).mp fun x y hxy ↦ ?_
    have h := hQ (x - y)
    rw [mulVec_sub, hxy, sub_self, dotProduct_zero] at h
    have h0 : sqNorm (x - y) = 0 := le_antisymm (by nlinarith [sqNorm_nonneg (x - y)])
      (sqNorm_nonneg _)
    exact sub_eq_zero.mp ((sqNorm_eq_zero_iff _).mp h0)
  set z := Q⁻¹ *ᵥ b
  have hz : Q *ᵥ z = b := by simp [z, mulVec_mulVec, mul_nonsing_inv _ hdet]
  have h1 := hQ z
  rw [hz] at h1
  have h2 := abs_dot_le z b
  have h3 : lam * sqNorm z ≤ √(sqNorm z) * √(sqNorm b) := h1.trans ((le_abs_self _).trans h2)
  rw [le_div_iff₀ hlam]
  by_cases h0 : sqNorm z = 0
  · rw [h0, Real.sqrt_zero, zero_mul]; exact Real.sqrt_nonneg _
  · have hpos : 0 < √(sqNorm z) := Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm h0))
    have e : √(sqNorm z) * √(sqNorm z) = sqNorm z := Real.mul_self_sqrt (sqNorm_nonneg _)
    have h4 : √(sqNorm z) * (√(sqNorm z) * lam) ≤ √(sqNorm z) * √(sqNorm b) := by
      calc √(sqNorm z) * (√(sqNorm z) * lam) = lam * (√(sqNorm z) * √(sqNorm z)) := by ring
        _ = lam * sqNorm z := by rw [e]
        _ ≤ _ := h3
    exact le_of_mul_le_mul_left h4 hpos

end Scales

section B2

variable {n p : ℕ}

/-- `P{‖E_Sᵀx‖ > ‖x‖(|S|^{1/2} + (2t)^{1/2})} ≤ e^{-t}` for a fixed `x ∈ ℝⁿ` (here `x = X_{0,j}`),
`S ≠ ∅` and `t > 0` (the second term in the proof of Lemma `appD:lem:leak`). -/
theorem leak_B2 (S : Finset (Fin p)) (hS : 0 < S.card) (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    noiseLaw n p {ω | √(sqNorm x) * (√(S.card : ℝ) + √(2 * t)) <
      √(sqNorm (fun l : S ↦ ∑ k, ω.2 k l * x k))} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  set a := √(sqNorm x) with ha
  by_cases ha0 : sqNorm x = 0
  · have hx : x = 0 := (sqNorm_eq_zero_iff x).mp ha0
    have : {ω : Noise n p | a * (√(S.card : ℝ) + √(2 * t)) <
        √(sqNorm (fun l : S ↦ ∑ k, ω.2 k l * x k))} = ∅ := by
      ext ω; simp [hx, ha, sqNorm]
    rw [this, measure_empty]; exact bot_le
  have hapos : 0 < a := Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm ha0))
  have ha2 : a ^ 2 = sqNorm x := Real.sq_sqrt (sqNorm_nonneg _)
  set e := S.equivFin
  set m := S.card
  -- the orthonormal rows
  let W : Fin m → NIdx n p → ℝ := fun i k ↦ match k with
    | .inl _ => 0
    | .inr q => if q.2 = ((e.symm i : S) : Fin p) then x q.1 / a else 0
  have hW : ∀ i i', ∑ k, W i k * W i' k = if i = i' then 1 else 0 := by
    intro i i'
    simp only [W, Fintype.sum_sum_type, Fintype.sum_prod_type, mul_zero, Finset.sum_const_zero,
      zero_add, mul_ite, ite_mul, zero_mul]
    by_cases hii : i = i'
    · subst hii
      simp only [ite_true, Finset.sum_ite_eq', Finset.mem_univ]
      have : ∑ k, x k / a * (x k / a) = (∑ k, x k ^ 2) / a ^ 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [this, ha2]; exact div_self ha0
    · have hne : ((e.symm i : S) : Fin p) ≠ ((e.symm i' : S) : Fin p) := by
        intro h; exact hii (e.symm.injective (Subtype.ext h))
      simp only [hii, ite_false]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs with h1 h2 <;> first | rfl | (exact absurd (h2.symm.trans h1) hne)
  -- the forms are `E_Sᵀx/‖x‖`, reindexed by `e`
  have hform : ∀ ω : Noise n p, ∀ i : Fin m, ∑ k, W i k * noiseCoord k ω =
      (∑ k, ω.2 k (e.symm i) * x k) / a := by
    intro ω i
    simp only [W, Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero,
      zero_add, ite_mul, zero_mul, noiseCoord]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsq : ∀ ω : Noise n p, sqNorm (fun l : S ↦ ∑ k, ω.2 k l * x k) =
      a ^ 2 * sqNorm (fun i ↦ ∑ k, W i k * noiseCoord k ω) := by
    intro ω
    simp only [sqNorm, hform]
    rw [Finset.mul_sum]
    rw [← e.symm.sum_comp (fun l : S ↦ (∑ k, ω.2 k l * x k) ^ 2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp
  -- the inclusion in the chi-square tail
  have hsub : {ω : Noise n p | a * (√(m : ℝ) + √(2 * t)) <
      √(sqNorm (fun l : S ↦ ∑ k, ω.2 k l * x k))} ⊆
      (fun ω i ↦ ∑ k, W i k * noiseCoord k ω) ⁻¹' {z | 2 * √(m * t) + 2 * t < sqNorm z - m} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    set Z := sqNorm (fun i ↦ ∑ k, W i k * noiseCoord k ω)
    have hZ0 : 0 ≤ Z := sqNorm_nonneg _
    rw [hsq ω, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hapos.le] at hω
    have h1 : √(m : ℝ) + √(2 * t) < √Z := lt_of_mul_lt_mul_left hω hapos.le
    have h2 : 0 ≤ √(m : ℝ) + √(2 * t) := by positivity
    have h3 : (√(m : ℝ) + √(2 * t)) ^ 2 < Z := by
      have := mul_self_lt_mul_self h2 h1
      rwa [Real.mul_self_sqrt hZ0, ← sq] at this
    have h4 : √((m : ℝ) * t) ≤ √(m : ℝ) * √(2 * t) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have e1 : (√(m : ℝ) + √(2 * t)) ^ 2 = m + 2 * (√(m : ℝ) * √(2 * t)) + 2 * t := by
      rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity)]; ring
    rw [e1] at h3
    linarith
  have hm : Measurable fun ω : Noise n p ↦ fun i ↦ ∑ k, W i k * noiseCoord k ω :=
    measurable_pi_iff.2 fun i ↦ measurable_lin (W i)
  calc noiseLaw n p {ω | a * (√(m : ℝ) + √(2 * t)) <
        √(sqNorm (fun l : S ↦ ∑ k, ω.2 k l * x k))}
      ≤ noiseLaw n p ((fun ω i ↦ ∑ k, W i k * noiseCoord k ω) ⁻¹'
          {z | 2 * √(m * t) + 2 * t < sqNorm z - m}) := measure_mono hsub
    _ ≤ (noiseLaw n p).map (fun ω i ↦ ∑ k, W i k * noiseCoord k ω)
          {z | 2 * √(m * t) + 2 * t < sqNorm z - m} := Measure.le_map_apply hm.aemeasurable _
    _ = (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
          {z | 2 * √(m * t) + 2 * t < sqNorm z - m} := by rw [leakMapOrth W hW]
    _ = ENNReal.ofReal ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
          {z | 2 * √(m * t) + 2 * t < sqNorm z - m}).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-t)) := ENNReal.ofReal_le_ofReal (chiSq_upper_tail hS ht)

/-- The noise with the column `j` of `E` replaced by zero, as a function of `(ε, E_{·,-j})`
(proof of Lemma `appD:lem:leak`). -/
def leakEmbed (j : Fin p) (x : (Fin n → ℝ) × (Fin n → {l : Fin p // l ≠ j} → ℝ)) : Noise n p :=
  (x.1, fun i l ↦ if h : l = j then 0 else x.2 i ⟨l, h⟩)

lemma measurable_leakEmbed (j : Fin p) : Measurable (leakEmbed (n := n) j) := by
  refine Measurable.prodMk measurable_fst (Measurable.of_eval fun i ↦ Measurable.of_eval fun l ↦ ?_)
  by_cases h : l = j
  · simp only [h, dite_true]; exact measurable_const
  · simp only [h, dite_false]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)

/-- `leakEmbed` agrees with `ω` in `ε` and in every column `l ≠ j`. -/
lemma leakEmbed_split (j : Fin p) (ω : Noise n p) :
    (leakEmbed j (leakColSplit j ω).1).1 = ω.1 ∧
      ∀ i (l : Fin p), l ≠ j → (leakEmbed j (leakColSplit j ω).1).2 i l = ω.2 i l := by
  refine ⟨rfl, fun i l hl ↦ ?_⟩
  simp [leakEmbed, leakColSplit, hl]

end B2

end BayesEIVR
