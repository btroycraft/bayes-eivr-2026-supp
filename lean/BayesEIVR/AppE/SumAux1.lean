import BayesEIVR.AppE.Decomp
import BayesEIVR.AppE.Count
import BayesEIVR.AppA.OmitThm
import BayesEIVR.AppB.Event

/-!
# The omission part of the capped sum: generic tools

Paper: Appendix E, proof of Proposition `appE:prop:sum` (main.tex 5273-5682). This file collects
the generic facts used in the proof: bilinear bounds for positive semidefinite forms, the
invariance of the Schur complement `{(H⁻¹)_{OO}}⁻¹` under a change of the predicate that describes
the same index set, the truncated first moment of `appE:eq:trunc-fm` for a Gaussian variable, the
Gaussian tail used for the event `𝓔_𝒫`, and the counting identities over groupings.

Departures.
- The truncated first moment `appE:eq:trunc-fm` is proved for an exactly Gaussian variable
  `ζ ∼ N(0, ν²)` by bounding its density pointwise, with the constant `2` in place of the paper's
  `2 + at`: `E[e^{-(a+ζ)₊²/2} 1{ζ ≥ -νt}] ≤ 2e^{-F(a; ν, t)}` for `νt ≤ a`
  (`osum_gauss_trunc`). The paper's version needs only a tail bound; ours uses the density.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open scoped NNReal ENNReal

namespace BayesEIVR

section Forms

variable {ι : Type*} [Fintype ι]

/-- `|xᵀMy| ≤ L‖x‖‖y‖` for a symmetric `M` with `0 ⪯ M ⪯ L I`. -/
lemma osum_abs_bilin_le {M : Matrix ι ι ℝ} (hM : Mᵀ = M) {L : ℝ} (hL : 0 ≤ L)
    (hq : ∀ z, 0 ≤ z ⬝ᵥ (M *ᵥ z) ∧ z ⬝ᵥ (M *ᵥ z) ≤ L * sqNorm z) (x y : ι → ℝ) :
    |x ⬝ᵥ (M *ᵥ y)| ≤ L * √(sqNorm x) * √(sqNorm y) := by
  have hcs := psd_cauchy_schwarz hM (fun z ↦ (hq z).1) x y
  have h1 := (hq x).2
  have h2 := (hq y).2
  have hx := Real.sq_sqrt (sqNorm_nonneg x)
  have hy := Real.sq_sqrt (sqNorm_nonneg y)
  have h3 : (x ⬝ᵥ (M *ᵥ y)) ^ 2 ≤ (L * √(sqNorm x) * √(sqNorm y)) ^ 2 := by
    have e : (L * √(sqNorm x) * √(sqNorm y)) ^ 2 = (L * sqNorm x) * (L * sqNorm y) := by
      rw [mul_pow, mul_pow, hx, hy]; ring
    rw [e]
    exact hcs.trans (mul_le_mul h1 h2 (hq y).1 (mul_nonneg hL (sqNorm_nonneg x)))
  have h0 : 0 ≤ L * √(sqNorm x) * √(sqNorm y) :=
    mul_nonneg (mul_nonneg hL (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  exact abs_le_of_sq_le_sq h3 h0

end Forms

section Congr

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Schur complement `{(H⁻¹)_{OO}}⁻¹` depends only on the index set: for pointwise equivalent
predicates `P ↔ Q`, the quadratic forms agree on corresponding vectors. -/
lemma osum_omitCurv_congr (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ j, P j ↔ Q j) {H : Matrix ι ι ℝ} (hH : Hᵀ = H) {lam : ℝ} (hlam : 0 < lam)
    (hpos : ∀ x, lam * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x)) (w : {j // P j} → ℝ) :
    w ⬝ᵥ (omitCurv P H *ᵥ w) =
      (fun j : {j // Q j} ↦ w ⟨j.1, (hPQ j.1).2 j.2⟩) ⬝ᵥ
        (omitCurv Q H *ᵥ fun j : {j // Q j} ↦ w ⟨j.1, (hPQ j.1).2 j.2⟩) := by
  set w' : {j // Q j} → ℝ := fun j ↦ w ⟨j.1, (hPQ j.1).2 j.2⟩
  apply le_antisymm
  · obtain ⟨z, hz, hzq⟩ := exists_quad_eq_omitCurv Q hH hlam hpos w'
    rw [← hzq]
    exact omitCurv_le_quad P hH hlam hpos w z fun j ↦ hz ⟨j.1, (hPQ j.1).1 j.2⟩
  · obtain ⟨z, hz, hzq⟩ := exists_quad_eq_omitCurv P hH hlam hpos w
    rw [← hzq]
    exact omitCurv_le_quad Q hH hlam hpos w' z fun j ↦ hz ⟨j.1, (hPQ j.1).2 j.2⟩

end Congr

/-! ### The truncated Gaussian first moment -/

section Gauss

/-- The pointwise bound behind `osum_gauss_trunc`. -/
lemma osum_gauss_pointwise {v : ℝ≥0} (hv : v ≠ 0) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hta : √(v : ℝ) * t ≤ a) (x : ℝ) :
    gaussianPDFReal 0 v x * ((Ici (-(√(v : ℝ) * t))).indicator
        (fun x ↦ Real.exp (-(max (a + x) 0) ^ 2 / 2)) x) ≤
      Real.exp (-a ^ 2 / 2) * gaussianPDFReal 0 v x +
        Real.exp (-F a √(v : ℝ) t) *
          gaussianPDFReal (-(√(v : ℝ) * yF a √(v : ℝ) t)) v x := by
  have hv0 : (0 : ℝ) < v := by positivity
  set ν := √(v : ℝ) with hνdef
  have hν : 0 < ν := Real.sqrt_pos.2 hv0
  have hνsq : ν ^ 2 = v := Real.sq_sqrt hv0.le
  have hp0 : 0 ≤ gaussianPDFReal 0 v x := gaussianPDFReal_nonneg _ _ _
  have hp1 : 0 ≤ gaussianPDFReal (-(ν * yF a ν t)) v x := gaussianPDFReal_nonneg _ _ _
  have he1 := (Real.exp_pos (-a ^ 2 / 2)).le
  have he2 := (Real.exp_pos (-F a ν t)).le
  by_cases hx : x ∈ Ici (-(ν * t))
  · rw [indicator_of_mem hx]
    rcases le_or_gt 0 x with hx0 | hx0
    · -- `x ≥ 0`: the factor is at most `e^{-a²/2}`
      have hm : max (a + x) 0 = a + x := max_eq_left (by linarith)
      have : Real.exp (-(max (a + x) 0) ^ 2 / 2) ≤ Real.exp (-a ^ 2 / 2) := by
        rw [hm]; apply Real.exp_le_exp.2; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hp0, mul_nonneg he2 hp1]
    · -- `-νt ≤ x < 0`: write `x = -νy` with `0 < y ≤ t`
      set y := -x / ν with hydef
      have hxy : x = -(ν * y) := by rw [hydef]; field_simp
      have hy0 : 0 < y := by rw [hydef]; exact div_pos (by linarith) hν
      have hyt : y ≤ t := by
        rw [hydef, div_le_iff₀ hν]; simp only [mem_Ici] at hx; linarith
      have hay : 0 ≤ a + x := by
        rw [hxy]; nlinarith [mul_le_mul_of_nonneg_left hyt hν.le]
      have hm : max (a + x) 0 = a - ν * y := by rw [max_eq_left hay, hxy]; ring
      rw [hm]
      have hq := Fobj_sub_Fobj_yF (a := a) hν hyt
      rw [← F_eq ha hν ht] at hq
      simp only [gaussianPDFReal_def]
      set c := (√(2 * Real.pi * (v : ℝ)))⁻¹
      have hc : 0 ≤ c := by positivity
      have key : c * Real.exp (-(x - 0) ^ 2 / (2 * v)) * Real.exp (-(a - ν * y) ^ 2 / 2) ≤
          Real.exp (-F a ν t) *
            (c * Real.exp (-(x - -(ν * yF a ν t)) ^ 2 / (2 * v))) := by
        rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc
        have e1 : -(x - 0) ^ 2 / (2 * v) + -(a - ν * y) ^ 2 / 2 = -Fobj a ν y := by
          rw [hxy, ← hνsq]; unfold Fobj; field_simp; ring
        have e2 : (x - -(ν * yF a ν t)) ^ 2 / (2 * v) = (y - yF a ν t) ^ 2 / 2 := by
          rw [hxy, ← hνsq]; field_simp; ring
        rw [e1, neg_div, e2]
        have : (y - yF a ν t) ^ 2 / 2 ≤ (1 + ν ^ 2) / 2 * (y - yF a ν t) ^ 2 := by
          nlinarith [sq_nonneg (y - yF a ν t), sq_nonneg ν]
        linarith
      have hpos : 0 ≤ Real.exp (-a ^ 2 / 2) * (c * Real.exp (-(x - 0) ^ 2 / (2 * v))) :=
        mul_nonneg he1 (mul_nonneg hc (Real.exp_pos _).le)
      linarith
  · rw [indicator_of_notMem hx, mul_zero]
    positivity

/-- The truncated first moment `appE:eq:trunc-fm` for `ζ ∼ N(0, ν²)`, `ν = √v > 0`: for `a ≥ 0`,
`t ≥ 0` and `νt ≤ a`, `E[e^{-(a+ζ)₊²/2} 1{ζ ≥ -νt}] ≤ 2e^{-F(a; ν, t)}`.

Status: proved. -/
theorem osum_gauss_trunc {v : ℝ≥0} (hv : v ≠ 0) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hta : √(v : ℝ) * t ≤ a) :
    ∫⁻ x, ENNReal.ofReal ((Ici (-(√(v : ℝ) * t))).indicator
        (fun x ↦ Real.exp (-(max (a + x) 0) ^ 2 / 2)) x) ∂gaussianReal 0 v ≤
      ENNReal.ofReal (2 * Real.exp (-F a √(v : ℝ) t)) := by
  have hv0 : (0 : ℝ) < v := by positivity
  set ν := √(v : ℝ) with hνdef
  have hν : 0 < ν := Real.sqrt_pos.2 hv0
  set c := -(ν * yF a ν t)
  rw [gaussianReal_of_var_ne_zero 0 hv]
  refine (lintegral_withDensity_le_lintegral_mul _ (measurable_gaussianPDF 0 v) _).trans ?_
  have hpt : ∀ x, (gaussianPDF 0 v * fun x ↦ ENNReal.ofReal ((Ici (-(ν * t))).indicator
      (fun x ↦ Real.exp (-(max (a + x) 0) ^ 2 / 2)) x)) x ≤
      ENNReal.ofReal (Real.exp (-a ^ 2 / 2)) * gaussianPDF 0 v x +
        ENNReal.ofReal (Real.exp (-F a ν t)) * gaussianPDF c v x := by
    intro x
    simp only [Pi.mul_apply, gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul
      (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add
      (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _))]
    exact ENNReal.ofReal_le_ofReal (osum_gauss_pointwise hv ha ht hta x)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left ((measurable_gaussianPDF 0 v).const_mul _), lintegral_const_mul _
    (measurable_gaussianPDF 0 v), lintegral_const_mul _ (measurable_gaussianPDF c v),
    lintegral_gaussianPDF_eq_one 0 hv, lintegral_gaussianPDF_eq_one c hv, mul_one, mul_one,
    ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  -- `F ≤ a²/2`
  have hF : F a ν t ≤ a ^ 2 / 2 := by
    have h := (isLeast_Fobj ha hν ht).2 (mem_image_of_mem (Fobj a ν) ⟨le_refl 0, ht⟩)
    rw [F_eq ha hν ht]
    unfold Fobj at h ⊢
    simpa using h
  have : Real.exp (-a ^ 2 / 2) ≤ Real.exp (-F a ν t) := Real.exp_le_exp.2 (by linarith)
  linarith

/-- The lower Gaussian tail: for `ζ ∼ N(0, v)`, `v ≠ 0`, and `t > 0`,
`P{ζ < -√v t} ≤ e^{-t²/2}`.

Status: proved. -/
theorem osum_gauss_tail {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ} (ht : 0 < t) :
    gaussianReal 0 v {ζ | ζ < -(√(v : ℝ) * t)} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 / 2))) := by
  have hv0 : (0 : ℝ) < v := by positivity
  have h := gaussianReal_abs_tail hv (x := t ^ 2 / 2) (by positivity)
  have e : √(2 * (v : ℝ) * (t ^ 2 / 2)) = √(v : ℝ) * t := by
    rw [show 2 * (v : ℝ) * (t ^ 2 / 2) = (v : ℝ) * t ^ 2 by ring, Real.sqrt_mul hv0.le,
      Real.sqrt_sq ht.le]
  rw [e] at h
  have hsub : {ζ : ℝ | ζ < -(√(v : ℝ) * t)} ⊆ {ζ | √(v : ℝ) * t < |ζ|} := by
    intro ζ hζ
    simp only [mem_ofPred_eq] at hζ ⊢
    have := neg_abs_le ζ
    linarith
  refine (measure_mono hsub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal h

end Gauss

/-! ### Counting -/

section Count

/-- Each group of `𝒫_k` contributes one: `∑_{|O| = k} 1/|𝒢(O)| = |𝒫_k|`. -/
lemma osum_sum_inv_card_group {p : ℕ} {ι : Type*} [DecidableEq ι] {n : ℕ} (θ : Truth n p)
    (g : Finset (Fin p) → ι) (k : ℕ) :
    ∑ O ∈ θ.supp.powersetCard k, (1 : ℝ) / (θ.omitGroup g O).card = θ.numGroups g k := by
  classical
  set s := θ.supp.powersetCard k
  have hgrp : ∀ O ∈ s, θ.omitGroup g O = s.filter fun O' ↦ g O' = g O := by
    intro O hO
    have hk : O.card = k := (Finset.mem_powersetCard.1 hO).2
    unfold Truth.omitGroup
    rw [hk]
  rw [Finset.sum_congr rfl fun O hO ↦ by rw [hgrp O hO]]
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := s.image g)
    (fun O hO ↦ Finset.mem_image_of_mem g hO)]
  unfold Truth.numGroups
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨O0, hO0, rfl⟩ := Finset.mem_image.1 hj
  have hpos : 0 < (s.filter fun O' ↦ g O' = g O0).card :=
    Finset.card_pos.2 ⟨O0, Finset.mem_filter.2 ⟨hO0, rfl⟩⟩
  rw [Finset.sum_congr rfl fun O hO ↦ by
    rw [(Finset.mem_filter.1 hO).2]]
  rw [Finset.sum_const, nsmul_eq_mul]
  have : ((s.filter fun O' ↦ g O' = g O0).card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp
  norm_num

/-- `∑_{k=1}^{K} (k + 1)⁻² ≤ 1`. -/
lemma osum_sum_inv_sq_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 := by
  have h : ∀ K : ℕ, ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 - 1 / ((K : ℝ) + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have : (1 : ℝ) / ((m : ℝ) + 1 + 1) ^ 2 ≤ 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
  have := h K
  have : (0 : ℝ) ≤ 1 / ((K : ℝ) + 1) := by positivity
  linarith

/-- The number of sets `A ⊆ T` with `|A| ≤ k` is at most `(|T| + 1)^k`. -/
lemma osum_card_small_le {α : Type*} [DecidableEq α] (T : Finset α) (k : ℕ) :
    ((T.powerset.filter fun A ↦ A.card ≤ k).card : ℝ) ≤ ((T.card : ℝ) + 1) ^ k := by
  have h1 : (T.powerset.filter fun A ↦ A.card ≤ k).card =
      ∑ i ∈ Finset.range (k + 1), (T.powersetCard i).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨A.card, by omega, h1, rfl⟩
      · rintro ⟨i, hi, h1, rfl⟩; exact ⟨h1, by omega⟩
    · intro i _ j _ hij
      exact Finset.disjoint_left.2 fun A hA hA' ↦ hij ((Finset.mem_powersetCard.1 hA).2.symm.trans
        (Finset.mem_powersetCard.1 hA').2)
  have h2 : ((T.card : ℝ) + 1) ^ k =
      ∑ i ∈ Finset.range (k + 1), (T.card : ℝ) ^ i * (k.choose i : ℕ) := by
    rw [add_pow]; exact Finset.sum_congr rfl fun i _ ↦ by rw [one_pow, mul_one]
  rw [h1, Nat.cast_sum, h2]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Finset.card_powersetCard]
  have hc : ((T.card.choose i : ℕ) : ℝ) ≤ (T.card : ℝ) ^ i := by
    exact_mod_cast Nat.choose_le_pow _ _
  have hk : (1 : ℝ) ≤ (k.choose i : ℕ) := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  calc ((T.card.choose i : ℕ) : ℝ) ≤ (T.card : ℝ) ^ i := hc
    _ ≤ (T.card : ℝ) ^ i * (k.choose i : ℕ) := le_mul_of_one_le_right (by positivity) hk

end Count

/-! ### Elementary inequalities -/

section Ineq

/-- Young's inequality in the form `X d ≤ (e/8) d² + 2X²/e` for `e > 0`. -/
lemma osum_young {X d e : ℝ} (he : 0 < e) : X * d ≤ e / 8 * d ^ 2 + 2 * X ^ 2 / e := by
  have : 0 ≤ (e * d - 4 * X) ^ 2 / (8 * e) := by positivity
  have e1 : (e * d - 4 * X) ^ 2 / (8 * e) = e / 8 * d ^ 2 + 2 * X ^ 2 / e - X * d := by
    field_simp; ring
  linarith

/-- `X/ε ≤ 2X + √(XV)` when `ε = ½` or `ε ≥ √(X/V)`, for `X ≥ 0`, `V > 0`, `ε > 0`. -/
lemma osum_div_eps_le {X V ε : ℝ} (hX : 0 ≤ X) (hV : 0 < V)
    (h : ε = 1 / 2 ∨ √(X / V) ≤ ε) : X / ε ≤ 2 * X + √(X * V) := by
  rcases h with h | h
  · rw [h]; have := Real.sqrt_nonneg (X * V); linarith [show X / (1 / 2) = 2 * X by ring]
  · rcases eq_or_lt_of_le hX with hX0 | hX0
    · rw [← hX0]; simp
    have hs : 0 < √(X / V) := Real.sqrt_pos.2 (div_pos hX0 hV)
    calc X / ε ≤ X / √(X / V) := div_le_div_of_nonneg_left hX hs h
      _ = √(X * V) := by
          rw [div_eq_iff hs.ne', ← Real.sqrt_mul (by positivity)]
          rw [show X * V * (X / V) = X ^ 2 by field_simp, Real.sqrt_sq hX]
      _ ≤ 2 * X + √(X * V) := by linarith

end Ineq

end BayesEIVR
