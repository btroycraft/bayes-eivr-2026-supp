import BayesEIVR.Model
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The criterion, the coefficient integrals and the support posterior

Paper: Appendix A, Lemma `appA:lem:posterior` (Exact working posterior), display `appA:eq:criterion`,
and the odds identity `appA:eq:odds`; Section 2, display `eq:posterior`.

For data `(Y, Z)` and a support `S`, the criterion is
`J_S(b) = ½ log v(b) + ‖Y - α Z_S b‖² / (2 n σ² v(b)) + ‖b‖² / (2 n σ² τ_β²)` and the coefficient integral is
`m_S = ∫_{ℝ^{|S|}} exp(-n J_S(b)) db`. The integral is the Bochner integral over `S → ℝ` with Lebesgue measure
(`volume`, the product measure). For `S = ∅` the space `∅ → ℝ` is a point of mass one, so `m_∅ = exp(-n J_∅)`
with `J_∅ = ‖Y‖² / (2 n σ²)`, which is the paper's convention `m_∅ = exp(-‖Y‖²/(2σ²))` when `n ≥ 1`.
-/

open MeasureTheory

namespace BayesEIVR

/-- Observed data: the response `Y ∈ ℝⁿ` and the observed design `Z ∈ ℝ^{n×p}` (`eq:data`). -/
structure Data (n p : ℕ) where
  Y : Fin n → ℝ
  Z : Matrix (Fin n) (Fin p) ℝ

/-- The Gaussian integral over `ℝ^ι`: `∫ exp(-c ‖b‖²) db = (π / c)^{|ι|/2}`. -/
lemma exp_neg_mul_sqNorm_eq_prod {ι : Type*} [Fintype ι] (c : ℝ) (b : ι → ℝ) :
    Real.exp (-c * sqNorm b) = ∏ i, Real.exp (-c * b i ^ 2) := by
  rw [← Real.exp_sum]; congr 1; unfold sqNorm; rw [Finset.mul_sum]

lemma integrable_exp_neg_mul_sqNorm {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    Integrable (fun b : ι → ℝ ↦ Real.exp (-c * sqNorm b)) := by
  have h := Integrable.fintype_prod (f := fun (_ : ι) (x : ℝ) ↦ Real.exp (-c * x ^ 2))
    (μ := fun _ ↦ volume) (fun _ ↦ integrable_exp_neg_mul_sq hc)
  rw [← volume_pi] at h
  simpa only [exp_neg_mul_sqNorm_eq_prod] using h

lemma integral_exp_neg_mul_sqNorm {ι : Type*} [Fintype ι] (c : ℝ) :
    ∫ b : ι → ℝ, Real.exp (-c * sqNorm b) = Real.sqrt (Real.pi / c) ^ Fintype.card ι := by
  simp_rw [exp_neg_mul_sqNorm_eq_prod]
  rw [integral_fintype_prod_volume_eq_prod (fun _ x ↦ Real.exp (-c * x ^ 2))]
  simp_rw [integral_gaussian, Finset.prod_const, Finset.card_univ]

namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p) (S : Finset (Fin p))

/-- The residual `Y - α Z_S b`. -/
noncomputable def resid (b : S → ℝ) : Fin n → ℝ :=
  fun i ↦ D.Y i - s.α * ∑ j : S, D.Z i j * b j

/-- The criterion `J_S` of `appA:eq:criterion`. -/
noncomputable def J (b : S → ℝ) : ℝ :=
  Real.log (s.v b) / 2 + sqNorm (s.resid D S b) / (2 * n * s.σ ^ 2 * s.v b)
    + sqNorm b / (2 * n * s.σ ^ 2 * s.τβ ^ 2)

/-- The coefficient integral `m_S = ∫ exp(-n J_S(b)) db` of `appA:eq:criterion`. -/
noncomputable def m : ℝ := ∫ b : S → ℝ, Real.exp (-(n * s.J D S b))

/-- The per-variable penalty `Λ = log((1-π_n)/π_n) + log(√(2π) σ τ_β)` of `eq:posterior`. -/
noncomputable def Λ (πn : ℝ) : ℝ :=
  Real.log ((1 - πn) / πn) + Real.log (Real.sqrt (2 * Real.pi) * s.σ * s.τβ)

/-- The unnormalized posterior weight `exp(-Λ |S|) m_S` of `eq:posterior`. -/
noncomputable def weight (πn : ℝ) (S : Finset (Fin p)) : ℝ :=
  Real.exp (-(s.Λ πn * S.card)) * s.m D S

/-- The support posterior `Π(S ∣ Y, Z, 𝒞)` under the Bernoulli prior restricted to a finite class `𝒞`
(for `𝒞` the class of all supports, the unrestricted posterior). -/
noncomputable def posterior (πn : ℝ) (𝒞 : Finset (Finset (Fin p))) (S : Finset (Fin p)) : ℝ :=
  if S ∈ 𝒞 then s.weight D πn S / ∑ T ∈ 𝒞, s.weight D πn T else 0

lemma measurable_exp_neg_J : Measurable fun b : S → ℝ ↦ Real.exp (-(n * s.J D S b)) := by
  unfold J v resid sqNorm
  fun_prop

/-- The slab bound behind `appA:lem:posterior`(d): `‖b‖² / (2 σ² τ_β²) ≤ n J_S(b)`. -/
lemma sqNorm_div_le_n_mul_J (hn : 0 < n) (b : S → ℝ) :
    sqNorm b / (2 * s.σ ^ 2 * s.τβ ^ 2) ≤ n * s.J D S b := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos
  have hv := s.v_pos b
  have hlog : 0 ≤ Real.log (s.v b) := Real.log_nonneg (s.one_le_v b)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hres : 0 ≤ sqNorm (s.resid D S b) / (2 * n * s.σ ^ 2 * s.v b) :=
    div_nonneg (sqNorm_nonneg _) (by positivity)
  have hslab : (n : ℝ) * (sqNorm b / (2 * n * s.σ ^ 2 * s.τβ ^ 2)) =
      sqNorm b / (2 * s.σ ^ 2 * s.τβ ^ 2) := by
    field_simp
  unfold J
  nlinarith [mul_nonneg hn'.le hlog, mul_nonneg hn'.le hres]

/-- `appA:lem:posterior`(d): `0 < exp(-n J_S(b)) ≤ exp(-‖b‖²/(2σ²τ_β²))`, hence
`0 < m_S ≤ (2π σ² τ_β²)^{|S|/2}`.

Status: proved. -/
theorem m_pos_and_le (hn : 0 < n) :
    0 < s.m D S ∧ s.m D S ≤ Real.sqrt (2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2) ^ S.card := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos
  set c : ℝ := 1 / (2 * s.σ ^ 2 * s.τβ ^ 2) with hc_def
  have hc : 0 < c := by positivity
  have hg := integrable_exp_neg_mul_sqNorm (ι := S) hc
  have hbound : ∀ b : S → ℝ, Real.exp (-(n * s.J D S b)) ≤ Real.exp (-c * sqNorm b) := by
    intro b
    apply Real.exp_le_exp.mpr
    have := s.sqNorm_div_le_n_mul_J D S hn b
    have : -c * sqNorm b = -(sqNorm b / (2 * s.σ ^ 2 * s.τβ ^ 2)) := by rw [hc_def]; ring
    linarith
  have hf : Integrable fun b : S → ℝ ↦ Real.exp (-(n * s.J D S b)) := by
    refine hg.mono' (s.measurable_exp_neg_J D S).aestronglyMeasurable (ae_of_all _ fun b ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hbound b
  refine ⟨integral_exp_pos hf, ?_⟩
  calc s.m D S ≤ ∫ b : S → ℝ, Real.exp (-c * sqNorm b) :=
        integral_mono hf hg hbound
    _ = Real.sqrt (Real.pi / c) ^ Fintype.card S := integral_exp_neg_mul_sqNorm c
    _ = Real.sqrt (2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2) ^ S.card := by
        rw [Fintype.card_coe, hc_def]; congr 2; field_simp

lemma weight_pos (hn : 0 < n) (πn : ℝ) (S : Finset (Fin p)) : 0 < s.weight D πn S :=
  mul_pos (Real.exp_pos _) (s.m_pos_and_le D S hn).1

/-- The odds identity `appA:eq:odds`: for `S, T ∈ 𝒞`,
`Π(S ∣ Y,Z) / Π(T ∣ Y,Z) = exp(-Λ(|S| - |T|)) m_S / m_T`.

Status: proved. -/
theorem posterior_odds (hn : 0 < n) (πn : ℝ) {𝒞 : Finset (Finset (Fin p))} {S T : Finset (Fin p)}
    (hS : S ∈ 𝒞) (hT : T ∈ 𝒞) :
    s.posterior D πn 𝒞 S / s.posterior D πn 𝒞 T =
      Real.exp (-(s.Λ πn * ((S.card : ℝ) - T.card))) * (s.m D S / s.m D T) := by
  have hsum : 0 < ∑ U ∈ 𝒞, s.weight D πn U :=
    Finset.sum_pos (fun U _ ↦ s.weight_pos D hn πn U) ⟨S, hS⟩
  have hmT := (s.m_pos_and_le D T hn).1
  simp only [posterior, hS, hT, ite_true]
  rw [div_div_div_cancel_right₀ hsum.ne']
  simp only [weight]
  rw [show -(s.Λ πn * ((S.card : ℝ) - T.card)) = -(s.Λ πn * S.card) - -(s.Λ πn * T.card) by ring,
    Real.exp_sub]
  field_simp

end Scales

end BayesEIVR
