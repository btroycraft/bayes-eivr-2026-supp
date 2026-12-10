import BayesEIVR.AppA.Derivs
import BayesEIVR.Derivatives

/-!
# The derivative tensors of the criterion

Paper: Appendix A, Lemma `appA:lem:derivs` and the conventions paragraph on operator norms.

The criterion `J_S` is analytic (`contDiff_J`), so its derivative tensors
`D^k J_S(x) = iteratedFDeriv ℝ k J_S x` are symmetric `k`-linear forms. Their diagonal values are
the explicit formulas of Appendix A: `D J_S(x)[h] = ∇J_S(x)ᵀ h`, `D²J_S(x)[h, h] = hᵀ ∇²J_S(x) h`,
`D³J_S(x)[h, h, h] = d3J x h` and `D⁴J_S(x)[h, h, h, h] = d4J x h 0`. With the polarization bound of
`Derivatives.lean`, `appA:lem:derivs`(ii) becomes a bound on the Euclidean operator norm of `D⁴J_S`
(`opBound_four_J`); the paper obtains it with Banach's theorem and constant `c₁`, here the constant
is `(32/3) c₁` with `c₁ = 200`.
-/

open Matrix

namespace BayesEIVR

/-- `λ_max` of a positive semidefinite matrix is nonnegative. -/
lemma lamMax_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : ∀ x, 0 ≤ x ⬝ᵥ (M *ᵥ x)) :
    0 ≤ lamMax M := by
  unfold lamMax
  rcases isEmpty_or_nonempty {x : ι → ℝ // x ≠ 0} with h | ⟨⟨x⟩⟩
  · rw [Real.iSup_of_isEmpty]
  · exact le_trans (div_nonneg (hM x.1) (sqNorm_nonneg _)) (le_ciSup (bddAbove_rayleigh M) x)

lemma contDiff_sqNorm {ι : Type*} [Fintype ι] :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun b : ι → ℝ ↦ sqNorm b) := by
  unfold sqNorm; fun_prop

namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p) (S : Finset (Fin p))

lemma contDiff_v : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun b : S → ℝ ↦ s.v b) := by
  unfold v; exact contDiff_const.add (contDiff_const.mul contDiff_sqNorm)

lemma contDiff_sqNorm_resid :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun b : S → ℝ ↦ sqNorm (s.resid D S b)) := by
  unfold sqNorm resid; fun_prop

/-- The criterion `J_S` is analytic.

Status: proved. -/
theorem contDiff_J (hn : 0 < n) : ContDiff ℝ (⊤ : WithTop ℕ∞) (s.J D S) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := s.σ_pos; have hτ := s.τβ_pos
  have hv := s.contDiff_v S
  unfold J
  refine (((hv.log fun b ↦ (s.v_pos b).ne').div_const 2).add ?_).add ?_
  · exact (s.contDiff_sqNorm_resid D S).div (contDiff_const.mul hv)
      fun b ↦ (mul_pos (by positivity) (s.v_pos b)).ne'
  · exact contDiff_sqNorm.div_const _

/-- `D J_S(x)[h] = ∇J_S(x)ᵀ h`.

Status: proved. -/
theorem iteratedFDeriv_one_J (hn : 0 < n) (x h : S → ℝ) :
    iteratedFDeriv ℝ 1 (s.J D S) x (fun _ ↦ h) = s.grad D S x ⬝ᵥ h := by
  have h1 := hasDerivAt_iteratedFDeriv_diag (s.contDiff_J D S hn) 0 x h 0
  simp only [iteratedFDeriv_zero_apply, zero_smul, add_zero, Nat.reduceAdd] at h1
  have h2 := s.hasDerivAt_J_line D S hn x h 0
  simp only [zero_smul, add_zero] at h2
  exact h1.unique h2

/-- `D²J_S(x)[h, h] = hᵀ ∇²J_S(x) h`, with the Hessian matrix of `appA:eq:hessgen`.

Status: proved. -/
theorem iteratedFDeriv_two_J (hn : 0 < n) (x h : S → ℝ) :
    iteratedFDeriv ℝ 2 (s.J D S) x (fun _ ↦ h) = h ⬝ᵥ (s.hess D S x *ᵥ h) := by
  have h1 := hasDerivAt_iteratedFDeriv_diag (s.contDiff_J D S hn) 1 x h 0
  simp only [s.iteratedFDeriv_one_J D S hn, zero_smul, add_zero, Nat.reduceAdd] at h1
  have h2 := s.hasDerivAt_grad_line D hn x h 0
  simp only [zero_smul, add_zero] at h2
  exact h1.unique h2

/-- The diagonal third derivative along a line, written through the line quadratics based at `x`. -/
lemma iteratedFDeriv_three_J_line (hn : 0 < n) (x h : S → ℝ) (t : ℝ) :
    iteratedFDeriv ℝ 3 (s.J D S) (x + t • h) (fun _ ↦ h) =
      F3q (s.v x) (2 * s.ω * (x ⬝ᵥ h)) (s.ω * sqNorm h) (s.r D S x)
        (2 * ((s.H D S *ᵥ x - s.g D S) ⬝ᵥ h)) (h ⬝ᵥ (s.H D S *ᵥ h)) t := by
  have h1 := hasDerivAt_iteratedFDeriv_diag (s.contDiff_J D S hn) 2 x h t
  simp only [s.iteratedFDeriv_two_J D S hn, Nat.reduceAdd] at h1
  exact h1.unique (s.hasDerivAt_hess_line D S hn x h t)

/-- `D³J_S(x)[h, h, h] = d3J x h`, the third line derivative of `appA:lem:derivs`.

Status: proved. -/
theorem iteratedFDeriv_three_J (hn : 0 < n) (x h : S → ℝ) :
    iteratedFDeriv ℝ 3 (s.J D S) x (fun _ ↦ h) = s.d3J D S x h := by
  have := s.iteratedFDeriv_three_J_line D S hn x h 0
  rwa [zero_smul, add_zero] at this

/-- `D⁴J_S(x)[h, h, h, h] = d4J x h 0`, the fourth line derivative of `appA:lem:derivs`.

Status: proved. -/
theorem iteratedFDeriv_four_J (hn : 0 < n) (x h : S → ℝ) :
    iteratedFDeriv ℝ 4 (s.J D S) x (fun _ ↦ h) = s.d4J D S x h 0 := by
  have h1 := hasDerivAt_iteratedFDeriv_diag (s.contDiff_J D S hn) 3 x h 0
  simp only [s.iteratedFDeriv_three_J_line D S hn, zero_smul, add_zero, Nat.reduceAdd] at h1
  exact h1.unique (s.hasDerivAt_d3_line D S x h 0)

/-- `appA:lem:derivs`(ii) in operator-norm form: `‖D⁴J_S(x)‖_op ≤ (32/3) c₁ (ω/v²)(…)` with
`c₁ = 200`. The paper states the bound with constant `c₁` through Banach's theorem; the factor
`32/3 = 4⁴/4!` is the polarization constant.

Status: proved. -/
theorem opBound_four_J (hn : 0 < n) (x : S → ℝ) :
    OpBound 4 (s.J D S) x (32 / 3 * (200 * s.ω / s.v x ^ 2 *
      (s.ω + lamMax (s.H D S) + |s.κ D S x| + s.v x / (n * s.σ ^ 2 * s.τβ ^ 2)
        + s.ω * Real.sqrt (sqNorm x) * Real.sqrt (sqNorm (s.grad D S x))))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos; have hv := s.v_pos x
  set B := 200 * s.ω / s.v x ^ 2 *
      (s.ω + lamMax (s.H D S) + |s.κ D S x| + s.v x / (n * s.σ ^ 2 * s.τβ ^ 2)
        + s.ω * Real.sqrt (sqNorm x) * Real.sqrt (sqNorm (s.grad D S x))) with hB
  have hB0 : 0 ≤ B := by
    refine mul_nonneg (by positivity) ?_
    have h1 := lamMax_nonneg (s.dot_H_nonneg D S)
    have h2 := abs_nonneg (s.κ D S x)
    have h3 : 0 ≤ s.v x / (n * s.σ ^ 2 * s.τβ ^ 2) := by positivity
    have h4 : 0 ≤ s.ω * Real.sqrt (sqNorm x) * Real.sqrt (sqNorm (s.grad D S x)) := by positivity
    linarith
  have hdiag := diag_bound_of_unit (by norm_num : 0 < 4) (iteratedFDeriv ℝ 4 (s.J D S) x) hB0
    (fun h hh ↦ by rw [s.iteratedFDeriv_four_J D S hn]; exact s.abs_d4J_le D S hn x h hh)
  have := opBound_of_diag (s.contDiff_J D S hn) hB0 hdiag
  have hc : ((4 : ℕ) : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ) = 32 / 3 := by
    norm_num [Nat.factorial]
  rwa [hc] at this

end Scales

end BayesEIVR
