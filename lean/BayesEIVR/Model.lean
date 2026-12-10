import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The model constants

Paper: Section 2 (`sec:model`), the hierarchy `eq:hierarchy`, the integrated likelihood `eq:working` and the
identities `eq:identities`.

The four scales `σ, τ_z, τ_x, τ_β` are fixed, positive and known. Integrating out the latent design gives the
attenuation factor `α = τ_x² / (τ_x² + τ_z²)` and the variance coefficient `ω = τ_x² τ_z² / (τ_x² + τ_z²)`; a
coefficient vector `b` has variance factor `v(b) = 1 + ω ‖b‖²`.

Coefficient vectors are functions `ι → ℝ` on a finite index type (a support). Mathlib's norm on `ι → ℝ` is the
sup norm, so the squared Euclidean norm is the explicit sum `sqNorm b = ∑ i, b i ^ 2`.
-/

namespace BayesEIVR

/-- The fixed, known scales of the model (`eq:hierarchy`). -/
structure Scales where
  /-- Noise standard deviation `σ`. -/
  σ : ℝ
  /-- Measurement-error ratio `τ_z`: the measurement error has standard deviation `τ_z σ`. -/
  τz : ℝ
  /-- Prior ratio `τ_x`: latent design entries are `N(0, τ_x² σ²)`. -/
  τx : ℝ
  /-- Slab ratio `τ_β`: active coefficients are `N(0, σ² τ_β²)`. -/
  τβ : ℝ
  σ_pos : 0 < σ
  τz_pos : 0 < τz
  τx_pos : 0 < τx
  τβ_pos : 0 < τβ

/-- Squared Euclidean norm of a coefficient vector. -/
def sqNorm {ι : Type*} [Fintype ι] (b : ι → ℝ) : ℝ := ∑ i, b i ^ 2

lemma sqNorm_nonneg {ι : Type*} [Fintype ι] (b : ι → ℝ) : 0 ≤ sqNorm b :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (b i)

@[fun_prop]
lemma continuous_sqNorm {ι : Type*} [Fintype ι] : Continuous (sqNorm : (ι → ℝ) → ℝ) := by
  unfold sqNorm; fun_prop

namespace Scales

variable (s : Scales)

/-- The attenuation factor `α = τ_x² / (τ_x² + τ_z²)` (`eq:working`). -/
noncomputable def α : ℝ := s.τx ^ 2 / (s.τx ^ 2 + s.τz ^ 2)

/-- The variance coefficient `ω = τ_x² τ_z² / (τ_x² + τ_z²)` (`eq:working`). -/
noncomputable def ω : ℝ := s.τx ^ 2 * s.τz ^ 2 / (s.τx ^ 2 + s.τz ^ 2)

/-- The variance factor `v(b) = 1 + ω ‖b‖²` (`eq:working`). -/
noncomputable def v {ι : Type*} [Fintype ι] (b : ι → ℝ) : ℝ := 1 + s.ω * sqNorm b

lemma denom_pos : 0 < s.τx ^ 2 + s.τz ^ 2 := by
  have := s.τx_pos; have := s.τz_pos; positivity

lemma α_pos : 0 < s.α := by
  have := s.τx_pos; have := s.denom_pos; unfold α; positivity

lemma α_lt_one : s.α < 1 := by
  have hz : 0 < s.τz ^ 2 := by have := s.τz_pos; positivity
  unfold α
  rw [div_lt_one s.denom_pos]
  linarith

lemma ω_pos : 0 < s.ω := by
  have := s.τx_pos; have := s.τz_pos; have := s.denom_pos; unfold ω; positivity

lemma one_le_v {ι : Type*} [Fintype ι] (b : ι → ℝ) : 1 ≤ s.v b := by
  have := s.ω_pos.le
  have := sqNorm_nonneg b
  unfold v; nlinarith

lemma v_pos {ι : Type*} [Fintype ι] (b : ι → ℝ) : 0 < s.v b :=
  lt_of_lt_of_le one_pos (s.one_le_v b)

/-- The identities `eq:identities`: `α²(τ_x²+τ_z²) = α τ_x²`, `α² τ_z² = α ω` and `ω = (1-α) τ_x²`.

Status: proved. -/
theorem identities :
    s.α ^ 2 * (s.τx ^ 2 + s.τz ^ 2) = s.α * s.τx ^ 2 ∧
    s.α ^ 2 * s.τz ^ 2 = s.α * s.ω ∧
    s.ω = (1 - s.α) * s.τx ^ 2 := by
  have hd := s.denom_pos.ne'
  refine ⟨?_, ?_, ?_⟩ <;> (simp only [α, ω]; field_simp; try ring)

end Scales

end BayesEIVR
