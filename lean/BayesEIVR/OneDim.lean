import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Second-order bounds for functions of one real variable

Taylor's formula on `[0, 1]` with a bound on the second derivative, in the two directions, and the corresponding
bound on the increment of the first derivative. These are the one-dimensional forms of the Taylor arguments along
segments used throughout Appendix A of the paper.
-/

open Set

namespace BayesEIVR

variable {φ φ' φ'' : ℝ → ℝ}

/-- If `φ'' ≥ K` on `[0, 1]`, then `φ'(1) - φ'(0) ≥ K`. -/
lemma deriv_increment_ge {K : ℝ} (hφ' : ∀ u, HasDerivAt φ' (φ'' u) u)
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, K ≤ φ'' u) : φ' 0 + K ≤ φ' 1 := by
  set g : ℝ → ℝ := fun u ↦ φ' u - K * u
  have hmono : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) ?_ (f' := fun u ↦ φ'' u - K)
      (fun u _ ↦ (((hφ' u).sub ((hasDerivAt_id u).const_mul K)).hasDerivWithinAt).congr_deriv
        (by simp)) ?_
    · exact fun u _ ↦ (((hφ' u).continuousAt.sub (continuousAt_const.mul continuousAt_id))
        ).continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      linarith [hK u (Ioo_subset_Icc_self hu)]
  have := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [g, mul_zero, sub_zero, mul_one] at this
  linarith

/-- If `φ'' ≤ K` on `[0, 1]`, then `φ'(1) - φ'(0) ≤ K`. -/
lemma deriv_increment_le {K : ℝ} (hφ' : ∀ u, HasDerivAt φ' (φ'' u) u)
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, φ'' u ≤ K) : φ' 1 ≤ φ' 0 + K := by
  have := deriv_increment_ge (φ' := fun u ↦ -φ' u) (φ'' := fun u ↦ -φ'' u) (K := -K)
    (fun u ↦ (hφ' u).neg) (fun u hu ↦ by linarith [hK u hu])
  linarith

/-- Taylor's formula with a lower bound on the second derivative:
if `φ'' ≥ K` on `[0, 1]`, then `φ(1) ≥ φ(0) + φ'(0) + K/2`. -/
lemma taylor_lower {K : ℝ} (hφ : ∀ u, HasDerivAt φ (φ' u) u) (hφ' : ∀ u, HasDerivAt φ' (φ'' u) u)
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, K ≤ φ'' u) : φ 0 + φ' 0 + K / 2 ≤ φ 1 := by
  set g : ℝ → ℝ := fun u ↦ φ u - φ' 0 * u - K * u ^ 2 / 2
  have hg' : ∀ u, HasDerivAt g (φ' u - φ' 0 - K * u) u := by
    intro u
    have := ((hφ u).sub ((hasDerivAt_id u).const_mul (φ' 0))).sub
      (((hasDerivAt_pow 2 u).const_mul K).div_const 2)
    convert this using 1
    · funext x; simp only [g, Pi.sub_apply, id]
    · norm_num; ring
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ φ' u - φ' 0 - K * u := by
    intro u hu
    -- `φ'(u) - φ'(0) ≥ K u` by the increment bound on `[0, u]`
    rcases eq_or_lt_of_le hu.1 with h0 | hpos
    · subst h0; simp
    have := deriv_increment_ge (φ' := fun t ↦ φ' (u * t)) (φ'' := fun t ↦ u * φ'' (u * t))
      (K := u * K) (fun t ↦ by
        have := (hφ' (u * t)).comp t ((hasDerivAt_id t).const_mul u)
        rw [mul_one] at this
        rw [mul_comm u]
        exact this)
      (fun t ht ↦ by
        have : u * t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hu.1 ht.1, by nlinarith [ht.2, hu.2]⟩
        exact mul_le_mul_of_nonneg_left (hK _ this) hu.1)
    simp only [mul_zero, mul_one] at this
    linarith
  have hmono : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun u _ ↦ (hg' u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hg' u).hasDerivWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    exact hpos u (Ioo_subset_Icc_self hu)
  have := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [g] at this
  linarith

/-- Taylor's formula with an upper bound on the second derivative:
if `φ'' ≤ K` on `[0, 1]`, then `φ(1) ≤ φ(0) + φ'(0) + K/2`. -/
lemma taylor_upper {K : ℝ} (hφ : ∀ u, HasDerivAt φ (φ' u) u) (hφ' : ∀ u, HasDerivAt φ' (φ'' u) u)
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, φ'' u ≤ K) : φ 1 ≤ φ 0 + φ' 0 + K / 2 := by
  have := taylor_lower (φ := fun u ↦ -φ u) (φ' := fun u ↦ -φ' u) (φ'' := fun u ↦ -φ'' u)
    (K := -K) (fun u ↦ (hφ u).neg) (fun u ↦ (hφ' u).neg) (fun u hu ↦ by linarith [hK u hu])
  linarith

end BayesEIVR
