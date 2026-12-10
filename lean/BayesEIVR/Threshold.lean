import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# The threshold function

Paper: Appendix E, Lemma `appE:lem:T` (Threshold function); the function `thr` is defined in
Section 3 (`sec:conditions`).

For `w > 0`, `ℓ ≥ 0` and `ν > 0`,
`thr(w, ℓ, ν) = (√w + ν √ℓ)²` if `ℓ ≤ ν² w` and `(1 + ν²)(w + ℓ)` otherwise. For `a ≥ 0` and
`t ≥ 0`, `F(a; ν, t) = min_{0 ≤ y ≤ t} {y²/2 + (a - ν y)²/2}`; it is defined here as the infimum
of the objective over `Set.Icc 0 t`, and the minimum is shown to be attained at
`y_a = min {a ν / (1 + ν²), t}`.

The proof of the representation in part (a) goes through the rescaled form
`thr(w, ℓ, ν) = max_{0 ≤ u ≤ √ℓ} (ν u + √(w + ℓ - u²))²` (the substitution `y = √2 u`), which is
also used for the monotonicity and increment bounds of part (d). The derivative in part (b) is
obtained from the two-sided Taylor bound `|F(b) - F(a) - (b - a) F'(a)| ≤ (b - a)²` on
`[0, ∞)`, which is the envelope (Danskin) argument of the paper made quantitative.
-/

open Set Filter Asymptotics Topology

namespace BayesEIVR

/-- The threshold function `thr(w, ℓ, ν)` of Section 3, used for `w > 0`, `ℓ ≥ 0`, `ν > 0`. -/
noncomputable def thr (w ℓ ν : ℝ) : ℝ :=
  if ℓ ≤ ν ^ 2 * w then (√w + ν * √ℓ) ^ 2 else (1 + ν ^ 2) * (w + ℓ)

/-- The objective `y ↦ y²/2 + (a - ν y)²/2` minimized in `F(a; ν, t)`. -/
noncomputable def Fobj (a ν y : ℝ) : ℝ := y ^ 2 / 2 + (a - ν * y) ^ 2 / 2

/-- `F(a; ν, t) = min_{0 ≤ y ≤ t} {y²/2 + (a - ν y)²/2}`, defined as the infimum over
`Set.Icc 0 t`. -/
noncomputable def F (a ν t : ℝ) : ℝ := sInf (Fobj a ν '' Icc 0 t)

/-- The minimizer `y_a = min {a ν / (1 + ν²), t}` of the objective of `F(a; ν, t)`. -/
noncomputable def yF (a ν t : ℝ) : ℝ := min (a * ν / (1 + ν ^ 2)) t

/-- The rescaled representation function `u ↦ ν u + √(w + ℓ - u²)` on `[0, √ℓ]`. -/
noncomputable def thrPhi (w ℓ ν u : ℝ) : ℝ := ν * u + √(w + ℓ - u ^ 2)

/-! ### The rescaled max representation of `thr` -/

section Representation

variable {w ℓ ν : ℝ}

lemma sqrt_add_le_add_sqrt {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : √(A + B) ≤ √A + √B := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)), add_sq,
    Real.sq_sqrt hA, Real.sq_sqrt hB]
  nlinarith [mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]

lemma sq_le_of_mem_Icc_sqrt {ℓ u : ℝ} (hℓ : 0 ≤ ℓ) (hu : u ∈ Icc 0 √ℓ) : u ^ 2 ≤ ℓ := by
  have := pow_le_pow_left₀ hu.1 hu.2 2
  rwa [Real.sq_sqrt hℓ] at this

lemma thrPhi_nonneg (hν : 0 < ν) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ thrPhi w ℓ ν u :=
  add_nonneg (mul_nonneg hν.le hu) (Real.sqrt_nonneg _)

/-- Cauchy–Schwarz: `(ν u + √(w + ℓ - u²))² ≤ (1 + ν²)(w + ℓ)` when `u² ≤ w + ℓ`. -/
lemma thrPhi_sq_le_cs {u : ℝ} (hu : u ^ 2 ≤ w + ℓ) :
    thrPhi w ℓ ν u ^ 2 ≤ (1 + ν ^ 2) * (w + ℓ) := by
  unfold thrPhi
  have hs2 : √(w + ℓ - u ^ 2) ^ 2 = w + ℓ - u ^ 2 := Real.sq_sqrt (by linarith)
  nlinarith [sq_nonneg (ν * √(w + ℓ - u ^ 2) - u)]

lemma thrPhi_sq_le (hw : 0 < w) (hℓ : 0 ≤ ℓ) (hν : 0 < ν) {u : ℝ} (hu : u ∈ Icc 0 √ℓ) :
    thrPhi w ℓ ν u ^ 2 ≤ thr w ℓ ν := by
  have hu2 := sq_le_of_mem_Icc_sqrt hℓ hu
  obtain ⟨hu0, hu1⟩ := hu
  unfold thr
  split_ifs with h
  · unfold thrPhi
    have hs0 : 0 ≤ √(w + ℓ - u ^ 2) := Real.sqrt_nonneg _
    have hs2 : √(w + ℓ - u ^ 2) ^ 2 = w + ℓ - u ^ 2 := Real.sq_sqrt (by linarith)
    have hL0 : 0 ≤ √ℓ := Real.sqrt_nonneg _
    have hW0 : 0 < √w := Real.sqrt_pos.mpr hw
    have hL2 : √ℓ ^ 2 = ℓ := Real.sq_sqrt hℓ
    have hW2 : √w ^ 2 = w := Real.sq_sqrt hw.le
    have hLW : √ℓ ≤ ν * √w := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hsW : √w ≤ √(w + ℓ - u ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hfac : (√(w + ℓ - u ^ 2) - √w) * (√(w + ℓ - u ^ 2) + √w)
        = (√ℓ - u) * (√ℓ + u) := by nlinarith
    have hA : (√ℓ - u) * (√ℓ + u) ≤ (√ℓ - u) * (2 * √ℓ) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hu1)
    have hB : (√ℓ - u) * (2 * √ℓ) ≤ (√ℓ - u) * (ν * (√(w + ℓ - u ^ 2) + √w)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sub_nonneg.2 hu1)
    have key : √(w + ℓ - u ^ 2) - √w ≤ ν * (√ℓ - u) := by
      refine le_of_mul_le_mul_right ?_ (by linarith : 0 < √(w + ℓ - u ^ 2) + √w)
      nlinarith
    have h1 : ν * u + √(w + ℓ - u ^ 2) ≤ √w + ν * √ℓ := by linarith
    exact pow_le_pow_left₀ (add_nonneg (mul_nonneg hν.le hu0) hs0) h1 2
  · exact thrPhi_sq_le_cs (by linarith)

lemma exists_thrPhi_sq_eq (hw : 0 < w) (hℓ : 0 ≤ ℓ) (hν : 0 < ν) :
    ∃ u ∈ Icc 0 √ℓ, thrPhi w ℓ ν u ^ 2 = thr w ℓ ν := by
  unfold thr
  split_ifs with h
  · refine ⟨√ℓ, ⟨Real.sqrt_nonneg _, le_rfl⟩, ?_⟩
    unfold thrPhi
    rw [Real.sq_sqrt hℓ, show w + ℓ - ℓ = w by ring]
    ring
  · replace h := not_le.mp h
    have hk : 0 < 1 + ν ^ 2 := by positivity
    have hr0 : 0 ≤ √((w + ℓ) / (1 + ν ^ 2)) := Real.sqrt_nonneg _
    have hr2 : √((w + ℓ) / (1 + ν ^ 2)) ^ 2 = (w + ℓ) / (1 + ν ^ 2) :=
      Real.sq_sqrt (div_nonneg (by linarith) hk.le)
    have hu2 : (ν * √((w + ℓ) / (1 + ν ^ 2))) ^ 2 ≤ ℓ := by
      rw [mul_pow, hr2, ← mul_div_assoc, div_le_iff₀ hk]
      nlinarith
    refine ⟨ν * √((w + ℓ) / (1 + ν ^ 2)),
      ⟨mul_nonneg hν.le hr0, Real.le_sqrt_of_sq_le hu2⟩, ?_⟩
    unfold thrPhi
    have e1 : w + ℓ - (ν * √((w + ℓ) / (1 + ν ^ 2))) ^ 2 = √((w + ℓ) / (1 + ν ^ 2)) ^ 2 := by
      rw [mul_pow, hr2]
      field_simp
      ring
    rw [e1, Real.sqrt_sq hr0]
    have e2 : (ν * (ν * √((w + ℓ) / (1 + ν ^ 2))) + √((w + ℓ) / (1 + ν ^ 2))) ^ 2
        = (1 + ν ^ 2) ^ 2 * √((w + ℓ) / (1 + ν ^ 2)) ^ 2 := by ring
    rw [e2, hr2]
    field_simp

/-- The paper's representation function, rescaled: `½(ν y + √(2w + 2ℓ - y²))² = φ(y / √2)²`. -/
lemma half_sq_eq_thrPhi_sq (w ℓ ν y : ℝ) :
    (ν * y + √(2 * w + 2 * ℓ - y ^ 2)) ^ 2 / 2 = thrPhi w ℓ ν (y / √2) ^ 2 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : 2 * w + 2 * ℓ - y ^ 2 = 2 * (w + ℓ - (y / √2) ^ 2) := by
    rw [div_pow, h22]
    ring
  rw [e, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  unfold thrPhi
  rw [show ν * (y / √2) + √(w + ℓ - (y / √2) ^ 2)
      = (ν * y + √2 * √(w + ℓ - (y / √2) ^ 2)) / √2 by field_simp]
  rw [div_pow, h22, div_pow, h22]

end Representation

/-! ### Part (a) -/

section PartA

variable {w ℓ ν : ℝ}

/-- `appE:lem:T`(a), the representation
`thr(w, ℓ, ν) = ½ max_{0 ≤ y ≤ √(2ℓ)} (ν y + √(2w + 2ℓ - y²))²`.
Status: proved. -/
theorem thr_isGreatest (hw : 0 < w) (hℓ : 0 ≤ ℓ) (hν : 0 < ν) :
    IsGreatest ((fun y ↦ (ν * y + √(2 * w + 2 * ℓ - y ^ 2)) ^ 2 / 2) '' Icc 0 √(2 * ℓ))
      (thr w ℓ ν) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsl : √(2 * ℓ) = √2 * √ℓ := Real.sqrt_mul (by norm_num) ℓ
  constructor
  · obtain ⟨u, ⟨hu0, hu1⟩, he⟩ := exists_thrPhi_sq_eq hw hℓ hν
    refine ⟨√2 * u, ⟨mul_nonneg h2.le hu0, ?_⟩, ?_⟩
    · rw [hsl]
      exact mul_le_mul_of_nonneg_left hu1 h2.le
    · simp only
      rw [half_sq_eq_thrPhi_sq, mul_div_cancel_left₀ u h2.ne', he]
  · rintro _ ⟨y, ⟨hy0, hy1⟩, rfl⟩
    simp only
    rw [half_sq_eq_thrPhi_sq]
    apply thrPhi_sq_le hw hℓ hν
    refine ⟨div_nonneg hy0 h2.le, ?_⟩
    rw [div_le_iff₀ h2, mul_comm, ← hsl]
    exact hy1

/-- `appE:lem:T`(a), the bounds
`max {w + ℓ, (√w + ν √ℓ)²} ≤ thr(w, ℓ, ν) ≤ min {(1 + ν²)(w + ℓ), (√(w + ℓ) + ν √ℓ)²}`.
Status: proved. -/
theorem thr_bounds (hw : 0 < w) (hℓ : 0 ≤ ℓ) (hν : 0 < ν) :
    max (w + ℓ) ((√w + ν * √ℓ) ^ 2) ≤ thr w ℓ ν ∧
      thr w ℓ ν ≤ min ((1 + ν ^ 2) * (w + ℓ)) ((√(w + ℓ) + ν * √ℓ) ^ 2) := by
  refine ⟨max_le ?_ ?_, ?_⟩
  · have := thrPhi_sq_le hw hℓ hν (u := 0) ⟨le_rfl, Real.sqrt_nonneg ℓ⟩
    unfold thrPhi at this
    rwa [mul_zero, zero_add, show w + ℓ - (0 : ℝ) ^ 2 = w + ℓ by ring,
      Real.sq_sqrt (by linarith)] at this
  · have := thrPhi_sq_le hw hℓ hν (u := √ℓ) ⟨Real.sqrt_nonneg ℓ, le_rfl⟩
    unfold thrPhi at this
    rw [Real.sq_sqrt hℓ, show w + ℓ - ℓ = w by ring] at this
    rw [add_comm]
    exact this
  · obtain ⟨u, hu, he⟩ := exists_thrPhi_sq_eq hw hℓ hν
    have hu2 := sq_le_of_mem_Icc_sqrt hℓ hu
    rw [← he]
    refine le_min (thrPhi_sq_le_cs (by linarith)) ?_
    apply pow_le_pow_left₀ (thrPhi_nonneg hν hu.1)
    unfold thrPhi
    have h1 : ν * u ≤ ν * √ℓ := mul_le_mul_of_nonneg_left hu.2 hν.le
    have h2 : √(w + ℓ - u ^ 2) ≤ √(w + ℓ) := Real.sqrt_le_sqrt (by nlinarith)
    linarith

lemma le_thr (hw : 0 < w) (hℓ : 0 ≤ ℓ) (hν : 0 < ν) : w + ℓ ≤ thr w ℓ ν :=
  (le_max_left _ _).trans (thr_bounds hw hℓ hν).1

lemma sq_le_thr (hw : 0 < w) (hℓ : 0 ≤ ℓ) (hν : 0 < ν) : (√w + ν * √ℓ) ^ 2 ≤ thr w ℓ ν :=
  (le_max_right _ _).trans (thr_bounds hw hℓ hν).1

end PartA

/-! ### Part (b) -/

section PartB

variable {a ν t : ℝ}

lemma Fobj_sub_Fobj_yF (hν : 0 < ν) {y : ℝ} (hy : y ≤ t) :
    (1 + ν ^ 2) / 2 * (y - yF a ν t) ^ 2 ≤ Fobj a ν y - Fobj a ν (yF a ν t) := by
  have hk : 0 < 1 + ν ^ 2 := by positivity
  have hid : ∀ z, Fobj a ν y - Fobj a ν z - (1 + ν ^ 2) / 2 * (y - z) ^ 2
      = (y - z) * ((1 + ν ^ 2) * z - a * ν) := by
    intro z
    unfold Fobj
    ring
  have hc : (1 + ν ^ 2) * (a * ν / (1 + ν ^ 2)) = a * ν := by field_simp
  have : 0 ≤ (y - yF a ν t) * ((1 + ν ^ 2) * yF a ν t - a * ν) := by
    unfold yF
    rcases min_cases (a * ν / (1 + ν ^ 2)) t with ⟨h1, _⟩ | ⟨h1, h2⟩
    · rw [h1, hc]
      simp
    · rw [h1]
      have : (1 + ν ^ 2) * t ≤ a * ν := by
        rw [← hc]
        exact mul_le_mul_of_nonneg_left h2.le hk.le
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  linarith [hid (yF a ν t)]

lemma yF_mem (ha : 0 ≤ a) (hν : 0 < ν) (ht : 0 ≤ t) : yF a ν t ∈ Icc 0 t :=
  ⟨le_min (div_nonneg (mul_nonneg ha hν.le) (by positivity)) ht, min_le_right _ _⟩

lemma isLeast_Fobj (ha : 0 ≤ a) (hν : 0 < ν) (ht : 0 ≤ t) :
    IsLeast (Fobj a ν '' Icc 0 t) (Fobj a ν (yF a ν t)) := by
  refine ⟨mem_image_of_mem _ (yF_mem ha hν ht), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have h1 := Fobj_sub_Fobj_yF (a := a) hν hy.2
  have h2 : 0 ≤ (1 + ν ^ 2) / 2 * (y - yF a ν t) ^ 2 := by positivity
  linarith

lemma F_eq (ha : 0 ≤ a) (hν : 0 < ν) (ht : 0 ≤ t) : F a ν t = Fobj a ν (yF a ν t) :=
  (isLeast_Fobj ha hν ht).csInf_eq

lemma Fobj_eq_explicit (hν : 0 < ν) (a z : ℝ) :
    Fobj a ν z = a ^ 2 / (2 * (1 + ν ^ 2)) + (1 + ν ^ 2) / 2 * (z - a * ν / (1 + ν ^ 2)) ^ 2 := by
  have hk : (1 + ν ^ 2) ≠ 0 := by positivity
  unfold Fobj
  field_simp
  ring

lemma gap_mono (hν : 0 < ν) {a b : ℝ} (hab : a ≤ b) :
    (yF a ν t - a * ν / (1 + ν ^ 2)) ^ 2 ≤ (yF b ν t - b * ν / (1 + ν ^ 2)) ^ 2 := by
  have hc : a * ν / (1 + ν ^ 2) ≤ b * ν / (1 + ν ^ 2) := by
    have := mul_le_mul_of_nonneg_right hab hν.le
    gcongr
  unfold yF
  have h1 : 0 ≤ a * ν / (1 + ν ^ 2) - min (a * ν / (1 + ν ^ 2)) t :=
    sub_nonneg.2 (min_le_left _ _)
  have h2 : a * ν / (1 + ν ^ 2) - min (a * ν / (1 + ν ^ 2)) t
      ≤ b * ν / (1 + ν ^ 2) - min (b * ν / (1 + ν ^ 2)) t := by
    rcases min_cases (a * ν / (1 + ν ^ 2)) t with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;>
    rcases min_cases (b * ν / (1 + ν ^ 2)) t with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
    rw [e1, e2] <;> linarith
  have e : ∀ c m : ℝ, (m - c) ^ 2 = (c - m) ^ 2 := fun _ _ ↦ by ring
  rw [e (a * ν / (1 + ν ^ 2)), e (b * ν / (1 + ν ^ 2))]
  exact pow_le_pow_left₀ h1 h2 2

lemma yF_lip (hν : 0 < ν) (a b : ℝ) :
    (b - a) * (yF b ν t - yF a ν t) ≤ (b - a) ^ 2 * (ν / (1 + ν ^ 2)) := by
  have hk0 : 0 ≤ ν / (1 + ν ^ 2) := by positivity
  have h1 : |yF b ν t - yF a ν t| ≤ |b - a| * (ν / (1 + ν ^ 2)) := by
    unfold yF
    calc |min (b * ν / (1 + ν ^ 2)) t - min (a * ν / (1 + ν ^ 2)) t|
        ≤ max |b * ν / (1 + ν ^ 2) - a * ν / (1 + ν ^ 2)| |t - t| :=
          abs_min_sub_min_le_max _ _ _ _
      _ = |b - a| * (ν / (1 + ν ^ 2)) := by
          rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), mul_div_assoc, mul_div_assoc,
            ← sub_mul, abs_mul, abs_of_nonneg hk0]
  calc (b - a) * (yF b ν t - yF a ν t) ≤ |(b - a) * (yF b ν t - yF a ν t)| := le_abs_self _
    _ = |b - a| * |yF b ν t - yF a ν t| := abs_mul _ _
    _ ≤ |b - a| * (|b - a| * (ν / (1 + ν ^ 2))) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = (b - a) ^ 2 * (ν / (1 + ν ^ 2)) := by
        rw [← mul_assoc, abs_mul_abs_self]
        ring

/-- The quantitative envelope bound `|F(b) - F(a) - (b - a)(a - ν y_a)| ≤ (b - a)²`. -/
lemma F_taylor {b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hν : 0 < ν) (ht : 0 ≤ t) :
    |F b ν t - F a ν t - (b - a) * (a - ν * yF a ν t)| ≤ (b - a) ^ 2 := by
  have hub : Fobj b ν (yF b ν t) ≤ Fobj b ν (yF a ν t) :=
    (isLeast_Fobj hb hν ht).2 (mem_image_of_mem _ (yF_mem ha hν ht))
  have hlb : Fobj a ν (yF a ν t) ≤ Fobj a ν (yF b ν t) :=
    (isLeast_Fobj ha hν ht).2 (mem_image_of_mem _ (yF_mem hb hν ht))
  rw [F_eq ha hν ht, F_eq hb hν ht]
  have e : ∀ y, Fobj b ν y - Fobj a ν y = (b - a) * (a - ν * y) + (b - a) ^ 2 / 2 := by
    intro y
    unfold Fobj
    ring
  have hk : 0 < 1 + ν ^ 2 := by positivity
  have hνk : ν * (ν / (1 + ν ^ 2)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hk]
    nlinarith
  have hlip := yF_lip (t := t) hν a b
  have hlip' : ν * ((b - a) * (yF b ν t - yF a ν t)) ≤ (b - a) ^ 2 := by
    calc ν * ((b - a) * (yF b ν t - yF a ν t)) ≤ ν * ((b - a) ^ 2 * (ν / (1 + ν ^ 2))) :=
          mul_le_mul_of_nonneg_left hlip hν.le
      _ = (b - a) ^ 2 * (ν * (ν / (1 + ν ^ 2))) := by ring
      _ ≤ (b - a) ^ 2 * 1 := mul_le_mul_of_nonneg_left hνk (sq_nonneg _)
      _ = (b - a) ^ 2 := mul_one _
  have ea := e (yF a ν t)
  have eb := e (yF b ν t)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (b - a)]

/-- `appE:lem:T`(b), the minimizer: `y_a = min {a ν / (1 + ν²), t}` attains the minimum defining
`F(a; ν, t)`, and it is the unique minimizer on `[0, t]`.
Status: proved. -/
theorem F_minimizer (ha : 0 ≤ a) (hν : 0 < ν) (ht : 0 ≤ t) :
    IsLeast (Fobj a ν '' Icc 0 t) (F a ν t) ∧ yF a ν t ∈ Icc 0 t ∧
      Fobj a ν (yF a ν t) = F a ν t ∧
      ∀ y ∈ Icc 0 t, Fobj a ν y = F a ν t → y = yF a ν t := by
  refine ⟨F_eq ha hν ht ▸ isLeast_Fobj ha hν ht, yF_mem ha hν ht, (F_eq ha hν ht).symm, ?_⟩
  intro y hy h
  rw [F_eq ha hν ht] at h
  have h1 := Fobj_sub_Fobj_yF (a := a) hν hy.2
  have hk : 0 < (1 + ν ^ 2) / 2 := by positivity
  have h2 : (y - yF a ν t) ^ 2 = 0 := by
    have : (1 + ν ^ 2) / 2 * (y - yF a ν t) ^ 2 ≤ 0 := by linarith
    nlinarith [sq_nonneg (y - yF a ν t)]
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  linarith

/-- `appE:lem:T`(b), the derivative: for every `a ≥ 0`, `F(·; ν, t)` has derivative
`a - ν y_a` at `a` within `[0, ∞)`.
Status: proved. -/
theorem F_hasDerivWithinAt (ha : 0 ≤ a) (hν : 0 < ν) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun a ↦ F a ν t) (a - ν * yF a ν t) (Ici 0) a := by
  rw [hasDerivWithinAt_iff_isLittleO]
  have h1 : (fun b ↦ F b ν t - F a ν t - (b - a) • (a - ν * yF a ν t))
      =O[𝓝[Ici 0] a] (fun b ↦ (b - a) ^ 2) := by
    apply IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin] with b hb
    simp only [smul_eq_mul, Real.norm_eq_abs, one_mul, abs_pow, sq_abs]
    exact F_taylor ha hb hν ht
  have h2 : (fun b ↦ (b - a) ^ 2) =o[𝓝[Ici 0] a] (fun b ↦ b - a) := by
    have h := (isLittleO_pow_sub_sub a one_lt_two).mono (nhdsWithin_le_nhds (s := Ici 0))
    simpa only [Real.norm_eq_abs, sq_abs] using h
  exact h1.trans_isLittleO h2

/-- `appE:lem:T`(b), the derivative at interior points: for `a > 0`, `F(·; ν, t)` has derivative
`a - ν y_a` at `a`.
Status: proved. -/
theorem F_hasDerivAt (ha : 0 < a) (hν : 0 < ν) (ht : 0 ≤ t) :
    HasDerivAt (fun a ↦ F a ν t) (a - ν * yF a ν t) a :=
  (F_hasDerivWithinAt ha.le hν ht).hasDerivAt (Ici_mem_nhds ha)

/-- `appE:lem:T`(b), continuity of the derivative `a ↦ a - ν y_a`.
Status: proved. -/
theorem continuous_F_deriv (ν t : ℝ) : Continuous fun a ↦ a - ν * yF a ν t := by
  unfold yF
  fun_prop

/-- `appE:lem:T`(b): `F(·; ν, t)` is continuously differentiable on `[0, ∞)`.
Status: proved. -/
theorem F_contDiffOn (hν : 0 < ν) (ht : 0 ≤ t) : ContDiffOn ℝ 1 (fun a ↦ F a ν t) (Ici 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun a ha ↦ (F_hasDerivWithinAt ha hν ht).differentiableWithinAt, ?_⟩
  refine (continuous_F_deriv ν t).continuousOn.congr fun a ha ↦ ?_
  exact (F_hasDerivWithinAt ha hν ht).derivWithin (uniqueDiffOn_Ici 0 a ha)

/-- `appE:lem:T`(b), the derivative lower bound `F'(a) = a - ν y_a ≥ a / (1 + ν²)`.
Status: proved. -/
theorem F_deriv_ge (hν : 0 < ν) (a t : ℝ) : a / (1 + ν ^ 2) ≤ a - ν * yF a ν t := by
  have hk : 0 < 1 + ν ^ 2 := by positivity
  have h1 : yF a ν t ≤ a * ν / (1 + ν ^ 2) := min_le_left _ _
  have h2 : ν * yF a ν t ≤ ν * (a * ν / (1 + ν ^ 2)) := mul_le_mul_of_nonneg_left h1 hν.le
  have h3 : a - ν * (a * ν / (1 + ν ^ 2)) = a / (1 + ν ^ 2) := by
    field_simp
    ring
  linarith

/-- The explicit form `F(a) = a² / (2(1 + ν²)) + (1 + ν²)/2 (y_a - a ν / (1 + ν²))²`. -/
lemma F_eq_explicit (ha : 0 ≤ a) (hν : 0 < ν) (ht : 0 ≤ t) :
    F a ν t = a ^ 2 / (2 * (1 + ν ^ 2))
      + (1 + ν ^ 2) / 2 * (yF a ν t - a * ν / (1 + ν ^ 2)) ^ 2 := by
  rw [F_eq ha hν ht, Fobj_eq_explicit hν]

/-- The increment bound `F(b) - F(a) ≥ (b² - a²) / (2(1 + ν²))` for `0 ≤ a ≤ b`. -/
lemma F_sub_ge {b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hν : 0 < ν) (ht : 0 ≤ t) :
    (b ^ 2 - a ^ 2) / (2 * (1 + ν ^ 2)) ≤ F b ν t - F a ν t := by
  rw [F_eq_explicit ha hν ht, F_eq_explicit (ha.trans hab) hν ht]
  have h1 := gap_mono (t := t) hν hab
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 + ν ^ 2) / 2)
  have e : b ^ 2 / (2 * (1 + ν ^ 2)) - a ^ 2 / (2 * (1 + ν ^ 2))
      = (b ^ 2 - a ^ 2) / (2 * (1 + ν ^ 2)) := by ring
  linarith

/-- `appE:lem:T`(b): `F(·; ν, t)` is strictly increasing on `[0, ∞)`.
Status: proved. -/
theorem F_strictMonoOn (hν : 0 < ν) (ht : 0 ≤ t) : StrictMonoOn (fun a ↦ F a ν t) (Ici 0) := by
  intro a ha b _ hab
  have h := F_sub_ge (b := b) ha hab.le hν ht
  have hk : 0 < 2 * (1 + ν ^ 2) := by positivity
  have h2 : 0 < (b ^ 2 - a ^ 2) / (2 * (1 + ν ^ 2)) := by
    apply div_pos _ hk
    have ha' : (0 : ℝ) ≤ a := ha
    nlinarith
  simp only
  linarith

/-- `appE:lem:T`(b): `F(a; ν, t)` is nonincreasing in `t ≥ 0`.
Status: proved. -/
theorem F_antitoneOn (ha : 0 ≤ a) (hν : 0 < ν) : AntitoneOn (fun t ↦ F a ν t) (Ici 0) := by
  intro t ht t' ht' htt
  simp only
  rw [F_eq ha hν ht', F_eq ha hν ht]
  have hm := yF_mem ha hν ht
  exact (isLeast_Fobj ha hν ht').2 (mem_image_of_mem _ ⟨hm.1, hm.2.trans htt⟩)

end PartB

/-! ### Part (c) -/

section PartC

variable {w ℓ ν a : ℝ}

/-- `appE:lem:T`(c): `F(a; ν, √(2ℓ)) ≥ w + ℓ` if and only if `a²/2 ≥ thr(w, ℓ, ν)`.
Status: proved. -/
theorem F_ge_iff (hw : 0 < w) (hℓ : 0 ≤ ℓ) (hν : 0 < ν) (ha : 0 ≤ a) :
    w + ℓ ≤ F a ν √(2 * ℓ) ↔ thr w ℓ ν ≤ a ^ 2 / 2 := by
  have ht : 0 ≤ √(2 * ℓ) := Real.sqrt_nonneg _
  have hG := thr_isGreatest hw hℓ hν
  constructor
  · intro h
    by_contra hlt
    replace hlt := not_le.mp hlt
    obtain ⟨y0, hy0, he⟩ := hG.1
    simp only at he
    have hy2 : y0 ^ 2 ≤ 2 * ℓ := sq_le_of_mem_Icc_sqrt (by linarith) hy0
    have hs0 := Real.sqrt_nonneg (2 * w + 2 * ℓ - y0 ^ 2)
    have hs2 : √(2 * w + 2 * ℓ - y0 ^ 2) ^ 2 = 2 * w + 2 * ℓ - y0 ^ 2 :=
      Real.sq_sqrt (by linarith)
    have ha0 : 0 ≤ ν * y0 + √(2 * w + 2 * ℓ - y0 ^ 2) :=
      add_nonneg (mul_nonneg hν.le hy0.1) hs0
    have hlt' : a < ν * y0 + √(2 * w + 2 * ℓ - y0 ^ 2) := by
      by_contra hc
      replace hc := not_lt.mp hc
      have := pow_le_pow_left₀ ha0 hc 2
      linarith
    have hF0 : F (ν * y0 + √(2 * w + 2 * ℓ - y0 ^ 2)) ν √(2 * ℓ) ≤ w + ℓ := by
      rw [F_eq ha0 hν ht]
      have h1 := (isLeast_Fobj ha0 hν ht).2 (mem_image_of_mem _ hy0)
      have e : Fobj (ν * y0 + √(2 * w + 2 * ℓ - y0 ^ 2)) ν y0 = w + ℓ := by
        unfold Fobj
        rw [add_sub_cancel_left, hs2]
        ring
      linarith
    have := F_strictMonoOn hν ht ha ha0 hlt'
    simp only at this
    linarith
  · intro h
    rw [F_eq ha hν ht]
    have hy := yF_mem ha hν ht
    have hy2 : yF a ν √(2 * ℓ) ^ 2 ≤ 2 * ℓ := sq_le_of_mem_Icc_sqrt (by linarith) hy
    have hle := hG.2 ⟨yF a ν √(2 * ℓ), hy, rfl⟩
    simp only at hle
    have hs0 := Real.sqrt_nonneg (2 * w + 2 * ℓ - yF a ν √(2 * ℓ) ^ 2)
    have hs2 : √(2 * w + 2 * ℓ - yF a ν √(2 * ℓ) ^ 2) ^ 2
        = 2 * w + 2 * ℓ - yF a ν √(2 * ℓ) ^ 2 := Real.sq_sqrt (by linarith)
    have hf0 : 0 ≤ ν * yF a ν √(2 * ℓ) + √(2 * w + 2 * ℓ - yF a ν √(2 * ℓ) ^ 2) :=
      add_nonneg (mul_nonneg hν.le hy.1) hs0
    have h1 : ν * yF a ν √(2 * ℓ) + √(2 * w + 2 * ℓ - yF a ν √(2 * ℓ) ^ 2) ≤ a :=
      (pow_le_pow_iff_left₀ hf0 ha (by norm_num : (2 : ℕ) ≠ 0)).mp (by linarith)
    have h3 := pow_le_pow_left₀ hs0 (by linarith : √(2 * w + 2 * ℓ - yF a ν √(2 * ℓ) ^ 2)
      ≤ a - ν * yF a ν √(2 * ℓ)) 2
    unfold Fobj
    linarith

/-- `appE:lem:T`(c), the increment bound: if `a ≥ a₀ = √(2 thr(w, ℓ, ν))`, then
`F(a; ν, √(2ℓ)) ≥ w + ℓ + (a² - a₀²) / (2(1 + ν²))`.
Status: proved. -/
theorem F_increment (hw : 0 < w) (hℓ : 0 ≤ ℓ) (hν : 0 < ν) (ha : √(2 * thr w ℓ ν) ≤ a) :
    w + ℓ + (a ^ 2 - √(2 * thr w ℓ ν) ^ 2) / (2 * (1 + ν ^ 2)) ≤ F a ν √(2 * ℓ) := by
  have hthr := le_thr hw hℓ hν
  have ha00 : 0 ≤ √(2 * thr w ℓ ν) := Real.sqrt_nonneg _
  have ha0sq : √(2 * thr w ℓ ν) ^ 2 = 2 * thr w ℓ ν := Real.sq_sqrt (by linarith)
  have hF0 : w + ℓ ≤ F (√(2 * thr w ℓ ν)) ν √(2 * ℓ) :=
    (F_ge_iff hw hℓ hν ha00).2 (by rw [ha0sq]; linarith)
  have := F_sub_ge ha00 ha hν (Real.sqrt_nonneg (2 * ℓ))
  linarith

/-- `appE:lem:T`(c): `a₀ = √(2 thr(w, ℓ, ν)) > ν √(2ℓ)`.
Status: proved. -/
theorem lt_sqrt_two_mul_thr (hw : 0 < w) (hℓ : 0 ≤ ℓ) (hν : 0 < ν) :
    ν * √(2 * ℓ) < √(2 * thr w ℓ ν) := by
  have h := Real.le_sqrt_of_sq_le (sq_le_thr hw hℓ hν)
  have hW : 0 < √w := Real.sqrt_pos.2 hw
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [Real.sqrt_mul (by norm_num) ℓ, Real.sqrt_mul (by norm_num) (thr w ℓ ν)]
  have h3 : ν * √ℓ < √(thr w ℓ ν) := by linarith
  have := mul_lt_mul_of_pos_left h3 h2
  linarith

end PartC

/-! ### Part (d) -/

section PartD

variable {w ℓ ν : ℝ}

/-- `appE:lem:T`(d): `thr` is nondecreasing in `w > 0`.
Status: proved. -/
theorem thr_monotoneOn_w (hℓ : 0 ≤ ℓ) (hν : 0 < ν) : MonotoneOn (fun w ↦ thr w ℓ ν) (Ioi 0) := by
  intro w hw w' hw' hww
  obtain ⟨u, hu, he⟩ := exists_thrPhi_sq_eq hw hℓ hν
  simp only
  rw [← he]
  refine le_trans ?_ (thrPhi_sq_le hw' hℓ hν hu)
  apply pow_le_pow_left₀ (thrPhi_nonneg hν hu.1)
  unfold thrPhi
  gcongr

/-- `appE:lem:T`(d): `thr` is nondecreasing in `ℓ ≥ 0`.
Status: proved. -/
theorem thr_monotoneOn_ℓ (hw : 0 < w) (hν : 0 < ν) : MonotoneOn (fun ℓ ↦ thr w ℓ ν) (Ici 0) := by
  intro ℓ hℓ ℓ' hℓ' hll
  obtain ⟨u, hu, he⟩ := exists_thrPhi_sq_eq hw hℓ hν
  simp only
  rw [← he]
  have hu' : u ∈ Icc 0 √ℓ' := ⟨hu.1, hu.2.trans (Real.sqrt_le_sqrt hll)⟩
  refine le_trans ?_ (thrPhi_sq_le hw hℓ' hν hu')
  apply pow_le_pow_left₀ (thrPhi_nonneg hν hu.1)
  unfold thrPhi
  gcongr

/-- `appE:lem:T`(d): `thr` is nondecreasing in `ν > 0`.
Status: proved. -/
theorem thr_monotoneOn_ν (hw : 0 < w) (hℓ : 0 ≤ ℓ) : MonotoneOn (fun ν ↦ thr w ℓ ν) (Ioi 0) := by
  intro ν hν ν' hν' hνν
  obtain ⟨u, hu, he⟩ := exists_thrPhi_sq_eq hw hℓ hν
  simp only
  rw [← he]
  refine le_trans ?_ (thrPhi_sq_le hw hℓ hν' hu)
  apply pow_le_pow_left₀ (thrPhi_nonneg hν hu.1)
  unfold thrPhi
  linarith [mul_le_mul_of_nonneg_right hνν hu.1]

/-- `appE:lem:T`(d), homogeneity: `thr(s w, s ℓ, ν) = s thr(w, ℓ, ν)` for `s > 0`.
Status: proved. -/
theorem thr_smul {s : ℝ} (hs : 0 < s) (w ℓ ν : ℝ) : thr (s * w) (s * ℓ) ν = s * thr w ℓ ν := by
  unfold thr
  have hiff : s * ℓ ≤ ν ^ 2 * (s * w) ↔ ℓ ≤ ν ^ 2 * w := by
    rw [show ν ^ 2 * (s * w) = s * (ν ^ 2 * w) by ring]
    exact mul_le_mul_iff_of_pos_left hs
  split_ifs with h1 h2 h2
  · rw [Real.sqrt_mul hs.le, Real.sqrt_mul hs.le]
    have := Real.sq_sqrt hs.le
    linear_combination (√w + ν * √ℓ) ^ 2 * this
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · ring

/-- `appE:lem:T`(d), the increment bound in `(w, ℓ)`: for `w', x ≥ 0`,
`thr(w + w', ℓ + x, ν)^{1/2} ≤ thr(w, ℓ, ν)^{1/2} + √w' + (1 + ν) √x`.
Status: proved. -/
theorem sqrt_thr_add_le (hw : 0 < w) (hℓ : 0 ≤ ℓ) (hν : 0 < ν) {w' x : ℝ} (hw' : 0 ≤ w')
    (hx : 0 ≤ x) :
    √(thr (w + w') (ℓ + x) ν) ≤ √(thr w ℓ ν) + √w' + (1 + ν) * √x := by
  obtain ⟨u, hu, he⟩ :=
    exists_thrPhi_sq_eq (by linarith : 0 < w + w') (by linarith : 0 ≤ ℓ + x) hν
  have hu2 := sq_le_of_mem_Icc_sqrt (by linarith) hu
  obtain ⟨hu0, hu1⟩ := hu
  rw [← he, Real.sqrt_sq (thrPhi_nonneg hν hu0)]
  have hbound : ∀ v ∈ Icc 0 √ℓ, thrPhi w ℓ ν v ≤ √(thr w ℓ ν) := fun v hv ↦
    Real.le_sqrt_of_sq_le (thrPhi_sq_le hw hℓ hν hv)
  have hx0 := Real.sqrt_nonneg x
  have hw'0 := Real.sqrt_nonneg w'
  have hνx : 0 ≤ ν * √x := mul_nonneg hν.le hx0
  unfold thrPhi
  rcases le_or_gt u √ℓ with h | h
  · have hb := hbound u ⟨hu0, h⟩
    unfold thrPhi at hb
    have hu2' := sq_le_of_mem_Icc_sqrt hℓ ⟨hu0, h⟩
    have hs : √(w + w' + (ℓ + x) - u ^ 2) ≤ √(w + ℓ - u ^ 2) + √w' + √x := by
      rw [show w + w' + (ℓ + x) - u ^ 2 = (w + ℓ - u ^ 2 + w') + x by ring]
      calc √(w + ℓ - u ^ 2 + w' + x) ≤ √(w + ℓ - u ^ 2 + w') + √x :=
            sqrt_add_le_add_sqrt (by linarith) hx
        _ ≤ √(w + ℓ - u ^ 2) + √w' + √x := by
            linarith [sqrt_add_le_add_sqrt (by linarith : 0 ≤ w + ℓ - u ^ 2) hw']
    linarith
  · have hb := hbound √ℓ ⟨Real.sqrt_nonneg _, le_rfl⟩
    unfold thrPhi at hb
    rw [Real.sq_sqrt hℓ, show w + ℓ - ℓ = w by ring] at hb
    have hL := Real.sqrt_nonneg ℓ
    have hu2' : ℓ < u ^ 2 := by
      have := mul_self_lt_mul_self hL h
      rw [Real.mul_self_sqrt hℓ] at this
      nlinarith
    have hu_le : u ≤ √ℓ + √x := hu1.trans (sqrt_add_le_add_sqrt hℓ hx)
    have hs : √(w + w' + (ℓ + x) - u ^ 2) ≤ √w + √w' + √x := by
      refine (Real.sqrt_le_sqrt (by linarith : w + w' + (ℓ + x) - u ^ 2 ≤ w + w' + x)).trans ?_
      calc √(w + w' + x) ≤ √(w + w') + √x := sqrt_add_le_add_sqrt (by linarith) hx
        _ ≤ √w + √w' + √x := by linarith [sqrt_add_le_add_sqrt hw.le hw']
    have := mul_le_mul_of_nonneg_left hu_le hν.le
    nlinarith

/-- `appE:lem:T`(d), the increment bound in `ν`: for `ν' ≥ ν`,
`thr(w, ℓ, ν')^{1/2} ≤ thr(w, ℓ, ν)^{1/2} + (ν' - ν) √ℓ`.
Status: proved. -/
theorem sqrt_thr_nu_le (hw : 0 < w) (hℓ : 0 ≤ ℓ) (hν : 0 < ν) {ν' : ℝ} (hνν : ν ≤ ν') :
    √(thr w ℓ ν') ≤ √(thr w ℓ ν) + (ν' - ν) * √ℓ := by
  have hν' : 0 < ν' := hν.trans_le hνν
  obtain ⟨u, hu, he⟩ := exists_thrPhi_sq_eq hw hℓ hν'
  rw [← he, Real.sqrt_sq (thrPhi_nonneg hν' hu.1)]
  have hb := Real.le_sqrt_of_sq_le (thrPhi_sq_le hw hℓ hν hu)
  have := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.2 hνν)
  unfold thrPhi at hb ⊢
  nlinarith

end PartD

end BayesEIVR
