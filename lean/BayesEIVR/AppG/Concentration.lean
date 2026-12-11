import BayesEIVR.AppA.NestedAux1
import BayesEIVR.AppB.Tails
import BayesEIVR.Conditions
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Gaussian concentration for Lipschitz functions and Gaussian norms

Paper: Appendix G / Appendix I, Lemma `appG:lem:norms`(a), and the concentration step of
Lemma `appG:lem:norms`(b); plus the outside result on Gaussian concentration for Lipschitz
functions (Tsirelson–Ibragimov–Sudakov / Borell; Vershynin 2012, Proposition 5.34).

## Main results

All declarations live in `BayesEIVR.GaussConc`.

1. **Gaussian concentration for Lipschitz functions** (`gauss_lipschitz_integrable`,
   `gauss_lipschitz_mgf`, `gauss_lipschitz_upper_tail`, `gauss_lipschitz_lower_tail`,
   `gauss_lipschitz_abs_tail`): for `z` distributed as `stdGaussLaw ι`
   (`Measure.pi fun _ : ι ↦ gaussianReal 0 1` on `ι → ℝ`, specializing to `Fin N → ℝ`) and
   `F : (ι → ℝ) → ℝ` satisfying `|F x - F y| ≤ L * √(sqNorm (x - y))` (`L ≥ 0`), `F` is
   integrable, `E[exp(λ (F - E F))] ≤ exp(λ² L² / 2)` for every real `λ`, and for every
   `t ≥ 0`, both `P{F(z) - E F(z) > t}` and `P{F(z) - E F(z) < -t}` are at most
   `exp(-t² / (2 L²))`.
   Proof: apply `BayesEIVR.lc_mgf` to `λ F` on the closed Euclidean balls `eball 0 (n + 1)`
   with potential `V(x) = sqNorm x / 2` (whose second derivative along `h` is `sqNorm h`),
   pass to `n → ∞` by dominated convergence, and deduce the tails by Chernoff's bound.
2. **Lemma `appG:lem:norms`(a)** (`gauss_vec_norm_tail`): for `z ∼ N_P(0, I_P)` and `x ≥ 0`,
   `P{√(sqNorm z) > √P + √(2x)} ≤ exp(-x)`, proved from `chiSq_upper_tail` (`appB:lem:tails`)
   as in the paper.
3. **Concentration step for Lemma `appG:lem:norms`(b)** (`matOpNorm`, `matSMin`,
   `matOpNorm_lipschitz`, `matSMin_lipschitz`, `gaussMat_opNorm_upper_tail`,
   `gaussMat_sMin_lower_tail`, and `gaussMat_opNorm_mgf`, `gaussMat_sMin_mgf`): for an
   `α × β` matrix `A` with independent `N(0, 1)` entries (`gaussMatLaw α β`), both
   `‖A‖_op = sup_{‖u‖=1} √(sqNorm (A u))` (proved equal to `opNormRect A` and
   `√(lamMax (Aᵀ * A))`) and `s_min(A) = inf_{‖u‖=1} √(sqNorm (A u))` (proved equal to
   `√(lamMin (Aᵀ * A))`) are 1-Lipschitz in the Frobenius norm, hence integrable and
   concentrated around their expectations with sub-Gaussian tails `exp(-t² / 2)`.

## Departures

* Gaussian concentration is proved for an arbitrary finite index type `ι` (specializing to
  `Fin N` and `α × β`) and allows `L = 0` (where `-t² / (2 * 0²) = 0` and `exp 0 = 1`).
* `gauss_vec_norm_tail` holds for all `P : ℕ` (including `P = 0`) and `x ≥ 0`.
* `matOpNorm` and `matSMin` are defined for arbitrary finite index types `α, β` (including
  empty ones, where both evaluate to `0`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix

namespace BayesEIVR.GaussConc

/-! ### Product standard normal law and density bridge -/

/-- Product standard normal law `N_ι(0, I)` on `ι → ℝ`. -/
noncomputable abbrev stdGaussLaw (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ gaussianReal 0 1

section DensityBridge

variable {ι : Type*} [Fintype ι]

/-- The standard Gaussian potential `V(x) = ‖x‖² / 2`. -/
private noncomputable def halfSqNorm (x : ι → ℝ) : ℝ := sqNorm x / 2

/-- The normalizing constant `Z = (2π)^{|ι|/2}` of `exp(-‖x‖² / 2)`. -/
private noncomputable def gaussNormConst (ι : Type*) [Fintype ι] : ℝ :=
  √(2 * π) ^ Fintype.card ι

/-- The standard Gaussian density `(2π)^{-|ι|/2} exp(-‖z‖² / 2)`. -/
private noncomputable def gaussDens (z : ι → ℝ) : ℝ :=
  (gaussNormConst ι)⁻¹ * Real.exp (-halfSqNorm z)

private lemma gaussNormConst_pos : 0 < gaussNormConst ι := by
  unfold gaussNormConst; positivity

private lemma exp_neg_halfSqNorm_prod (z : ι → ℝ) :
    Real.exp (-halfSqNorm z) = ∏ i, Real.exp (-(1 / 2) * z i ^ 2) := by
  rw [← Real.exp_sum]
  congr 1
  unfold halfSqNorm sqNorm
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma gaussDens_eq_prod (z : ι → ℝ) :
    gaussDens z = ∏ i, gaussianPDFReal 0 1 (z i) := by
  simp only [gaussDens, gaussNormConst, inv_pow, exp_neg_halfSqNorm_prod, gaussianPDFReal,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, NNReal.coe_one, mul_one,
    sub_zero]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1; ring

private lemma gaussDens_nonneg (z : ι → ℝ) : 0 ≤ gaussDens z := by
  unfold gaussDens
  have := gaussNormConst_pos (ι := ι)
  positivity

private lemma continuous_gaussDens : Continuous (gaussDens (ι := ι)) := by
  unfold gaussDens halfSqNorm; fun_prop

private lemma integrable_exp_neg_halfSqNorm :
    Integrable (fun z : ι → ℝ ↦ Real.exp (-halfSqNorm z)) := by
  have h := integrable_exp_neg_sqNorm_div (ι := ι) one_pos
  convert h using 1
  ext z; unfold halfSqNorm; congr 1; ring

private lemma integral_exp_neg_halfSqNorm :
    ∫ z : ι → ℝ, Real.exp (-halfSqNorm z) = gaussNormConst ι := by
  have h := integral_exp_neg_sqNorm_div (ι := ι) one_pos
  simp only [mul_one] at h
  unfold gaussNormConst
  rw [← h]
  congr 1
  ext z
  unfold halfSqNorm
  congr 1
  ring

private lemma integrable_gaussDens : Integrable (gaussDens (ι := ι)) :=
  integrable_exp_neg_halfSqNorm.const_mul _

/-- The product of standard normal laws equals Lebesgue measure weighted by `gaussDens`. -/
private lemma stdGaussLaw_eq_withDensity :
    stdGaussLaw ι = volume.withDensity (fun z ↦ ENNReal.ofReal (gaussDens z)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hS : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal
    integrable_gaussDens.integrableOn (ae_of_all _ gaussDens_nonneg)]
  simp_rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ setIntegral_nonneg (hs i)
    fun x _ ↦ gaussianPDFReal_nonneg _ _ _]
  congr 1
  rw [← integral_indicator hS]
  have hprod : (univ.pi s).indicator gaussDens =
      fun z : ι → ℝ ↦ ∏ i, (s i).indicator (gaussianPDFReal 0 1) (z i) := by
    ext z
    by_cases hz : z ∈ univ.pi s
    · rw [indicator_of_mem hz, gaussDens_eq_prod]
      exact Finset.prod_congr rfl fun i _ ↦ (indicator_of_mem (hz i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hz]
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [hprod, volume_pi, integral_fintype_prod_eq_prod]
  simp_rw [integral_indicator (hs _)]

private lemma integrable_stdGaussLaw_iff {f : (ι → ℝ) → ℝ} :
    Integrable f (stdGaussLaw ι) ↔ Integrable (fun z ↦ f z * Real.exp (-halfSqNorm z)) := by
  have hm : Measurable fun z : ι → ℝ ↦ ENNReal.ofReal (gaussDens z) :=
    ENNReal.measurable_ofReal.comp continuous_gaussDens.measurable
  have hlt : ∀ᵐ z ∂(volume : Measure (ι → ℝ)), ENNReal.ofReal (gaussDens z) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [stdGaussLaw_eq_withDensity, integrable_withDensity_iff hm hlt]
  have hmul : (fun z ↦ f z * (ENNReal.ofReal (gaussDens z)).toReal) =
      fun z ↦ (gaussNormConst ι)⁻¹ * (f z * Real.exp (-halfSqNorm z)) := by
    ext z
    rw [ENNReal.toReal_ofReal (gaussDens_nonneg z)]
    unfold gaussDens; ring
  rw [hmul, integrable_const_mul_iff
    (isUnit_iff_ne_zero.mpr (inv_ne_zero gaussNormConst_pos.ne'))]

private lemma integral_stdGaussLaw_eq (f : (ι → ℝ) → ℝ) :
    ∫ z, f z ∂stdGaussLaw ι =
      (∫ z, f z * Real.exp (-halfSqNorm z)) / gaussNormConst ι := by
  have hm : Measurable fun z : ι → ℝ ↦ ENNReal.ofReal (gaussDens z) :=
    ENNReal.measurable_ofReal.comp continuous_gaussDens.measurable
  have hlt : ∀ᵐ z ∂(volume : Measure (ι → ℝ)), ENNReal.ofReal (gaussDens z) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [stdGaussLaw_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hm hlt]
  have hpt : (fun z ↦ (ENNReal.ofReal (gaussDens z)).toReal • f z) =
      fun z ↦ (gaussNormConst ι)⁻¹ * (f z * Real.exp (-halfSqNorm z)) := by
    ext z
    rw [smul_eq_mul, ENNReal.toReal_ofReal (gaussDens_nonneg z)]
    unfold gaussDens; ring
  rw [hpt, integral_const_mul, div_eq_inv_mul]

/-! ### Continuity, integrability, and ball-exhaustion limits for Lipschitz functions -/

private lemma sqNorm_le_card_mul_norm_sq (v : ι → ℝ) :
    sqNorm v ≤ Fintype.card ι * ‖v‖ ^ 2 := by
  unfold sqNorm
  calc ∑ i : ι, v i ^ 2 ≤ ∑ _i : ι, ‖v‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : |v i| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
        rw [← sq_abs (v i)]
        exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = Fintype.card ι * ‖v‖ ^ 2 := by simp

/-- Every function Lipschitz for the Euclidean norm is continuous. -/
lemma continuous_of_euclid_lipschitz {F : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, |F x - F y| ≤ L * √(sqNorm (x - y))) : Continuous F := by
  rw [Metric.continuous_iff]
  intro x ε hε
  set c : ℝ := L * √(Fintype.card ι) + 1
  have hc : 0 < c := by positivity
  refine ⟨ε / c, div_pos hε hc, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hy
  have hsq : √(sqNorm (y - x)) ≤ √(Fintype.card ι) * ‖y - x‖ := by
    calc √(sqNorm (y - x)) ≤ √(Fintype.card ι * ‖y - x‖ ^ 2) :=
          Real.sqrt_le_sqrt (sqNorm_le_card_mul_norm_sq (y - x))
      _ = √(Fintype.card ι) * ‖y - x‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have h1 : |F y - F x| ≤ c * ‖y - x‖ := by
    calc |F y - F x| ≤ L * √(sqNorm (y - x)) := hLip y x
      _ ≤ L * (√(Fintype.card ι) * ‖y - x‖) := mul_le_mul_of_nonneg_left hsq hL
      _ = L * √(Fintype.card ι) * ‖y - x‖ := by ring
      _ ≤ c * ‖y - x‖ := by
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h2 : c * ‖y - x‖ < c * (ε / c) := mul_lt_mul_of_pos_left hy hc
  rw [mul_div_cancel₀ _ hc.ne'] at h2
  exact h1.trans_lt h2

private lemma integrable_exp_mul_sqrt_sqNorm (a b : ℝ) :
    Integrable (fun x : ι → ℝ ↦ Real.exp (a + b * √(sqNorm x)) * Real.exp (-halfSqNorm x)) := by
  have hdom : Integrable fun x : ι → ℝ ↦
      Real.exp (a + b ^ 2) * Real.exp (-(sqNorm x) / (2 * 2)) :=
    (integrable_exp_neg_sqNorm_div (by norm_num : (0 : ℝ) < 2)).const_mul _
  refine hdom.mono' (by unfold halfSqNorm; fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  have hsq : b * √(sqNorm x) ≤ b ^ 2 + sqNorm x / 4 := by
    have h0 := sq_nonneg (b - √(sqNorm x) / 2)
    have h2 : √(sqNorm x) ^ 2 = sqNorm x := Real.sq_sqrt (sqNorm_nonneg x)
    nlinarith
  unfold halfSqNorm
  linarith

private lemma abs_le_of_euclid_lipschitz {F : (ι → ℝ) → ℝ} {L : ℝ}
    (hLip : ∀ x y, |F x - F y| ≤ L * √(sqNorm (x - y))) (x : ι → ℝ) :
    |F x| ≤ |F 0| + L * √(sqNorm x) := by
  have h1 := hLip x 0
  rw [sub_zero] at h1
  have h2 : |F x| = |(F x - F 0) + F 0| := by ring_nf
  rw [h2]
  exact (abs_add_le _ _).trans (by linarith)

/-- A Euclidean Lipschitz function is integrable under the standard Gaussian law.

Status: proved. -/
theorem gauss_lipschitz_integrable {F : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, |F x - F y| ≤ L * √(sqNorm (x - y))) :
    Integrable F (stdGaussLaw ι) := by
  rw [integrable_stdGaussLaw_iff]
  have hcont : Continuous F := continuous_of_euclid_lipschitz hL hLip
  refine (integrable_exp_mul_sqrt_sqNorm |F 0| L).mono'
    (by unfold halfSqNorm; fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h1 : |F x| ≤ Real.exp |F x| := by linarith [Real.add_one_le_exp |F x|]
  exact h1.trans (Real.exp_le_exp.mpr (abs_le_of_euclid_lipschitz hLip x))

/-- Every exponential tilt `exp(t * F)` of a Euclidean Lipschitz function is integrable under the
standard Gaussian law.

Status: proved. -/
theorem gauss_lipschitz_integrable_exp {F : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, |F x - F y| ≤ L * √(sqNorm (x - y))) (t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * F x)) (stdGaussLaw ι) := by
  rw [integrable_stdGaussLaw_iff]
  have hcont : Continuous F := continuous_of_euclid_lipschitz hL hLip
  refine (integrable_exp_mul_sqrt_sqNorm (|t| * |F 0|) (|t| * L)).mono'
    (by unfold halfSqNorm; fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  calc t * F x ≤ |t * F x| := le_abs_self _
    _ = |t| * |F x| := abs_mul t (F x)
    _ ≤ |t| * (|F 0| + L * √(sqNorm x)) :=
        mul_le_mul_of_nonneg_left (abs_le_of_euclid_lipschitz hLip x) (abs_nonneg t)
    _ = |t| * |F 0| + |t| * L * √(sqNorm x) := by ring

/-- As the ball radius `n + 1 → ∞`, the truncated integral `lcInt` converges to the full
Gaussian-weighted Lebesgue integral. -/
private lemma tendsto_lcInt_eball {g : (ι → ℝ) → ℝ}
    (hg : Integrable fun x ↦ g x * Real.exp (-halfSqNorm x)) :
    Tendsto (fun n : ℕ ↦ lcInt (eball (0 : ι → ℝ) (n + 1 : ℝ)) halfSqNorm g)
      atTop (𝓝 (∫ x, g x * Real.exp (-halfSqNorm x))) := by
  have hrew : (fun n : ℕ ↦ lcInt (eball (0 : ι → ℝ) (n + 1 : ℝ)) halfSqNorm g) =
      fun n : ℕ ↦ ∫ x, (eball (0 : ι → ℝ) (n + 1 : ℝ)).indicator
        (fun y ↦ g y * Real.exp (-halfSqNorm y)) x := by
    ext n
    exact (integral_indicator (isCompact_eball (0 : ι → ℝ) (n + 1 : ℝ)).measurableSet).symm
  rw [hrew]
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ ‖g x * Real.exp (-halfSqNorm x)‖)
    (fun n ↦ hg.aestronglyMeasurable.indicator (isCompact_eball _ _).measurableSet)
    hg.norm
    (fun n ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self _ _)
    (ae_of_all _ fun x ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge (√(sqNorm x))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hmem : x ∈ eball (0 : ι → ℝ) (n + 1 : ℝ) := by
    rw [mem_eball, sub_zero, sqNorm_le_sq_iff (by positivity)]
    have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  exact (indicator_of_mem hmem fun y ↦ g y * Real.exp (-halfSqNorm y)).symm

/-- As `n → ∞`, `lcMean` on `eball 0 (n + 1)` with potential `‖x‖² / 2` converges to the standard
Gaussian expectation. -/
private lemma tendsto_lcMean_eball {g : (ι → ℝ) → ℝ} (hg : Integrable g (stdGaussLaw ι)) :
    Tendsto (fun n : ℕ ↦ lcMean (eball (0 : ι → ℝ) (n + 1 : ℝ)) halfSqNorm g)
      atTop (𝓝 (∫ x, g x ∂stdGaussLaw ι)) := by
  have hg' : Integrable fun x ↦ g x * Real.exp (-halfSqNorm x) :=
    integrable_stdGaussLaw_iff.mp hg
  have hnum := tendsto_lcInt_eball hg'
  have hden : Tendsto (fun n : ℕ ↦ lcInt (eball (0 : ι → ℝ) (n + 1 : ℝ)) halfSqNorm (fun _ ↦ 1))
      atTop (𝓝 (gaussNormConst ι)) := by
    have h1 := tendsto_lcInt_eball (g := fun _ : ι → ℝ ↦ (1 : ℝ)) (by
      simpa using integrable_exp_neg_halfSqNorm (ι := ι))
    simpa [integral_exp_neg_halfSqNorm] using h1
  rw [integral_stdGaussLaw_eq]
  exact hnum.div hden gaussNormConst_pos.ne'

/-! ### Second derivative of the Gaussian potential -/

private lemma contDiff_halfSqNorm : ContDiff ℝ 2 (halfSqNorm (ι := ι)) := by
  unfold halfSqNorm sqNorm; fun_prop

private lemma iteratedFDeriv_two_halfSqNorm (x h : ι → ℝ) :
    iteratedFDeriv ℝ 2 halfSqNorm x ![h, h] = sqNorm h := by
  have hline : ∀ s : ℝ, halfSqNorm (x + s • h) =
      sqNorm x / 2 + s * (x ⬝ᵥ h) + s ^ 2 / 2 * sqNorm h := fun s ↦ by
    simp only [halfSqNorm, sqNorm_add_smul]; ring
  have hd1 : ∀ s : ℝ, fderiv ℝ halfSqNorm (x + s • h) h = x ⬝ᵥ h + s * sqNorm h := by
    intro s
    have ha := hasDerivAt_comp_line contDiff_halfSqNorm x h s
    have hb : HasDerivAt (fun t : ℝ ↦ halfSqNorm (x + t • h)) (x ⬝ᵥ h + s * sqNorm h) s := by
      have h1 := ((hasDerivAt_id s).mul_const (x ⬝ᵥ h)).const_add (sqNorm x / 2)
      have h2 := ((hasDerivAt_pow 2 s).div_const 2).mul_const (sqNorm h)
      convert h1.add h2 using 1
      · ext t
        simp only [hline, Pi.add_apply, id_eq]
      · simp
    exact ha.unique hb
  have ha2 := hasDerivAt_fderiv_line contDiff_halfSqNorm x h 0
  have hb2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ halfSqNorm (x + s • h) h) (sqNorm h) 0 := by
    simp_rw [hd1]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (sqNorm h)).const_add (x ⬝ᵥ h)
  have heq := ha2.unique hb2
  simpa using heq

/-! ### Gaussian concentration for Lipschitz functions -/

/-- Exponential-moment form of Gaussian concentration for Lipschitz functions
(Tsirelson–Ibragimov–Sudakov / Borell; Vershynin 2012, Proposition 5.34): if `z` has law
`stdGaussLaw ι` (`Measure.pi fun _ : ι ↦ gaussianReal 0 1`) and `F : (ι → ℝ) → ℝ` is
`L`-Lipschitz for the Euclidean norm (`|F x - F y| ≤ L * √(sqNorm (x - y))`, `L ≥ 0`), then for
every `t : ℝ`, `E[exp(t (F(z) - E F(z)))] ≤ exp(t² L² / 2)`. Proved by applying `BayesEIVR.lc_mgf`
to `t F` on Euclidean balls of radius `n + 1` and letting `n → ∞`.

Status: proved. -/
theorem gauss_lipschitz_mgf {F : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, |F x - F y| ≤ L * √(sqNorm (x - y))) (t : ℝ) :
    ∫ z, Real.exp (t * (F z - ∫ y, F y ∂stdGaussLaw ι)) ∂stdGaussLaw ι ≤
      Real.exp (t ^ 2 * L ^ 2 / 2) := by
  classical
  have hF : Continuous F := continuous_of_euclid_lipschitz hL hLip
  have hIntF : Integrable F (stdGaussLaw ι) := gauss_lipschitz_integrable hL hLip
  have hIntE : Integrable (fun x ↦ Real.exp (t * F x)) (stdGaussLaw ι) :=
    gauss_lipschitz_integrable_exp hL hLip t
  set m : ℝ := ∫ y, F y ∂stdGaussLaw ι
  -- Bound on each compact ball `eball 0 (n + 1)` via `lc_mgf`.
  have hball : ∀ n : ℕ,
      Real.exp (-t * lcMean (eball (0 : ι → ℝ) (n + 1 : ℝ)) halfSqNorm F) *
        lcMean (eball (0 : ι → ℝ) (n + 1 : ℝ)) halfSqNorm (fun x ↦ Real.exp (t * F x)) ≤
      Real.exp (t ^ 2 * L ^ 2 / 2) := by
    intro n
    set K : Set (ι → ℝ) := eball 0 (n + 1 : ℝ)
    have hRpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hmgf := lc_mgf (K := K) (V := halfSqNorm) (A := (1 : Matrix ι ι ℝ))
      (isCompact_eball 0 _) (convex_eball 0 _) (volume_eball_pos 0 hRpos)
      contDiff_halfSqNorm
      (fun h ↦ by rw [one_mulVec, ← sqNorm_eq_dot]; exact sqNorm_nonneg h)
      (fun x _ h ↦ by
        rw [one_mulVec, ← sqNorm_eq_dot, iteratedFDeriv_two_halfSqNorm])
      (F := fun x ↦ t * F x) (continuous_const.mul hF) (L := t ^ 2 * L ^ 2) (by positivity)
      (fun x _ y _ ↦ by
        rw [one_mulVec, ← sqNorm_eq_dot]
        have h1 : |t * F x - t * F y| ≤ |t| * L * √(sqNorm (x - y)) := by
          rw [← mul_sub, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hLip x y) (abs_nonneg t)
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (sqNorm_nonneg _)] at h2
        exact h2)
    have hmean : lcMean K halfSqNorm (fun x ↦ t * F x) = t * lcMean K halfSqNorm F :=
      lcMean_const_mul t F
    have hfac : (fun x ↦ Real.exp (t * F x - lcMean K halfSqNorm (fun y ↦ t * F y))) =
        fun x ↦ Real.exp (-t * lcMean K halfSqNorm F) * Real.exp (t * F x) := by
      ext x
      rw [hmean, ← Real.exp_add]
      congr 1; ring
    rw [hfac, lcMean_const_mul] at hmgf
    exact hmgf
  -- Pass to the limit `n → ∞`.
  have hlimM := tendsto_lcMean_eball hIntF
  have hlimE := tendsto_lcMean_eball hIntE
  have hlimExp : Tendsto
      (fun n : ℕ ↦ Real.exp (-t * lcMean (eball (0 : ι → ℝ) (n + 1 : ℝ)) halfSqNorm F))
      atTop (𝓝 (Real.exp (-t * m))) :=
    (Real.continuous_exp.tendsto _).comp (hlimM.const_mul (-t))
  have hlimProd := hlimExp.mul hlimE
  have hle : Real.exp (-t * m) * ∫ z, Real.exp (t * F z) ∂stdGaussLaw ι ≤
      Real.exp (t ^ 2 * L ^ 2 / 2) :=
    le_of_tendsto hlimProd (Eventually.of_forall hball)
  have hrew : (fun z ↦ Real.exp (t * (F z - m))) =
      fun z ↦ Real.exp (-t * m) * Real.exp (t * F z) := by
    ext z; rw [← Real.exp_add]; congr 1; ring
  rw [hrew, integral_const_mul]
  exact hle

/-- Upper tail of Gaussian concentration for Lipschitz functions (non-strict inequality;
Tsirelson–Ibragimov–Sudakov / Borell; Vershynin 2012, Proposition 5.34): for `t ≥ 0`,
`P{F(z) - E F(z) ≥ t} ≤ exp(-t² / (2 L²))`.

Status: proved. -/
theorem gauss_lipschitz_upper_tail_ge {F : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, |F x - F y| ≤ L * √(sqNorm (x - y))) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussLaw ι {z | t ≤ F z - ∫ y, F y ∂stdGaussLaw ι}).toReal ≤
      Real.exp (-t ^ 2 / (2 * L ^ 2)) := by
  rcases hL.eq_or_lt with rfl | hLpos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, div_zero,
      Real.exp_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  · set m : ℝ := ∫ y, F y ∂stdGaussLaw ι
    set s : ℝ := t / L ^ 2
    have hs : 0 ≤ s := by positivity
    have hInt : Integrable (fun z ↦ Real.exp (s * (F z - m))) (stdGaussLaw ι) := by
      have hrew : (fun z ↦ Real.exp (s * (F z - m))) =
          fun z ↦ Real.exp (-s * m) * Real.exp (s * F z) := by
        ext z; rw [← Real.exp_add]; congr 1; ring
      rw [hrew]
      exact (gauss_lipschitz_integrable_exp hLpos.le hLip s).const_mul _
    have hch := measure_ge_le_exp_mul_mgf (μ := stdGaussLaw ι) (X := fun z ↦ F z - m)
      (t := s) t hs hInt
    have hmgf : mgf (fun z ↦ F z - m) (stdGaussLaw ι) s ≤ Real.exp (s ^ 2 * L ^ 2 / 2) :=
      gauss_lipschitz_mgf hLpos.le hLip s
    calc (stdGaussLaw ι {z | t ≤ F z - m}).toReal
        = (stdGaussLaw ι).real {z | t ≤ F z - m} := rfl
      _ ≤ Real.exp (-s * t) * mgf (fun z ↦ F z - m) (stdGaussLaw ι) s := hch
      _ ≤ Real.exp (-s * t) * Real.exp (s ^ 2 * L ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = Real.exp (-t ^ 2 / (2 * L ^ 2)) := by
          rw [← Real.exp_add]
          congr 1
          simp only [s]
          field_simp
          ring

/-- Upper tail of Gaussian concentration for Lipschitz functions
(Tsirelson–Ibragimov–Sudakov / Borell; Vershynin 2012, Proposition 5.34): for `t ≥ 0`,
`P{F(z) - E F(z) > t} ≤ exp(-t² / (2 L²))`.

Status: proved. -/
theorem gauss_lipschitz_upper_tail {F : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, |F x - F y| ≤ L * √(sqNorm (x - y))) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussLaw ι {z | t < F z - ∫ y, F y ∂stdGaussLaw ι}).toReal ≤
      Real.exp (-t ^ 2 / (2 * L ^ 2)) := by
  refine le_trans ?_ (gauss_lipschitz_upper_tail_ge hL hLip ht)
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun z (hz : t < _) ↦ hz.le)

/-- Lower tail of Gaussian concentration for Lipschitz functions
(Tsirelson–Ibragimov–Sudakov / Borell; Vershynin 2012, Proposition 5.34): for `t ≥ 0`,
`P{F(z) - E F(z) < -t} ≤ exp(-t² / (2 L²))`.

Status: proved. -/
theorem gauss_lipschitz_lower_tail {F : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, |F x - F y| ≤ L * √(sqNorm (x - y))) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussLaw ι {z | F z - ∫ y, F y ∂stdGaussLaw ι < -t}).toReal ≤
      Real.exp (-t ^ 2 / (2 * L ^ 2)) := by
  have hLipNeg : ∀ x y, |(-F x) - (-F y)| ≤ L * √(sqNorm (x - y)) := fun x y ↦ by
    have : (-F x) - (-F y) = -(F x - F y) := by ring
    rw [this, abs_neg]
    exact hLip x y
  have hset : {z : ι → ℝ | F z - ∫ y, F y ∂stdGaussLaw ι < -t} =
      {z : ι → ℝ | t < (-F z) - ∫ y, (-F y) ∂stdGaussLaw ι} := by
    ext z
    simp only [mem_ofPred_eq, integral_neg]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact gauss_lipschitz_upper_tail hL hLipNeg ht

/-- Two-sided Gaussian concentration for Lipschitz functions
(Tsirelson–Ibragimov–Sudakov / Borell; Vershynin 2012, Proposition 5.34): for `t ≥ 0`,
`P{|F(z) - E F(z)| > t} ≤ 2 exp(-t² / (2 L²))`.

Status: proved. -/
theorem gauss_lipschitz_abs_tail {F : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, |F x - F y| ≤ L * √(sqNorm (x - y))) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussLaw ι {z | t < |F z - ∫ y, F y ∂stdGaussLaw ι|}).toReal ≤
      2 * Real.exp (-t ^ 2 / (2 * L ^ 2)) := by
  set m : ℝ := ∫ y, F y ∂stdGaussLaw ι
  have hsub : {z : ι → ℝ | t < |F z - m|} ⊆
      {z | t < F z - m} ∪ {z | F z - m < -t} := by
    intro z hz
    simp only [mem_ofPred_eq, mem_union] at hz ⊢
    rcases lt_abs.mp hz with h | h
    · left; exact h
    · right; linarith
  calc (stdGaussLaw ι {z | t < |F z - m|}).toReal
      ≤ (stdGaussLaw ι {z | t < F z - m} + stdGaussLaw ι {z | F z - m < -t}).toReal :=
        ENNReal.toReal_mono (by finiteness) ((measure_mono hsub).trans (measure_union_le _ _))
    _ = (stdGaussLaw ι {z | t < F z - m}).toReal +
          (stdGaussLaw ι {z | F z - m < -t}).toReal :=
        ENNReal.toReal_add (by finiteness) (by finiteness)
    _ ≤ Real.exp (-t ^ 2 / (2 * L ^ 2)) + Real.exp (-t ^ 2 / (2 * L ^ 2)) :=
        add_le_add (gauss_lipschitz_upper_tail hL hLip ht) (gauss_lipschitz_lower_tail hL hLip ht)
    _ = 2 * Real.exp (-t ^ 2 / (2 * L ^ 2)) := by ring

end DensityBridge

/-! ### Lemma `appG:lem:norms`(a): Gaussian vector norm tail -/

/-- Lemma `appG:lem:norms`(a): if `z ∼ N_P(0, I_P)` and `x ≥ 0`, then
`P{√(sqNorm z) > √P + √(2x)} ≤ exp(-x)`. Proved from the Laurent–Massart upper chi-square tail
`chiSq_upper_tail` (`appB:lem:tails`) as in the paper.

Status: proved. -/
theorem gauss_vec_norm_tail (P : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (stdGaussLaw (Fin P) {z | √(P : ℝ) + √(2 * x) < √(sqNorm z)}).toReal ≤ Real.exp (-x) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [neg_zero, Real.exp_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · have hemp : {z : Fin 0 → ℝ | √((0 : ℕ) : ℝ) + √(2 * x) < √(sqNorm z)} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, sqNorm,
        Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero, Nat.cast_zero, zero_add]
      exact Real.sqrt_nonneg _
    rw [hemp, measure_empty, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  have hsub : {z : Fin P → ℝ | √(P : ℝ) + √(2 * x) < √(sqNorm z)} ⊆
      {z : Fin P → ℝ | 2 * √((P : ℝ) * x) + 2 * x < sqNorm z - (P : ℝ)} := by
    intro z hz
    simp only [mem_ofPred_eq] at hz ⊢
    have hsq : (√(P : ℝ) + √(2 * x)) ^ 2 < sqNorm z := by
      have h1 := pow_lt_pow_left₀ hz (by positivity) two_ne_zero
      rwa [Real.sq_sqrt (sqNorm_nonneg z)] at h1
    have hexp : (√(P : ℝ) + √(2 * x)) ^ 2 =
        (P : ℝ) + 2 * √2 * √((P : ℝ) * x) + 2 * x := by
      have hp : √(P : ℝ) ^ 2 = (P : ℝ) := Real.sq_sqrt (Nat.cast_nonneg P)
      have hx2 : √(2 * x) ^ 2 = 2 * x := Real.sq_sqrt (by positivity)
      have hmul : √(P : ℝ) * √(2 * x) = √2 * √((P : ℝ) * x) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg P), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      nlinarith
    have hsqrt2 : (1 : ℝ) ≤ √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hPx : 0 ≤ √((P : ℝ) * x) := Real.sqrt_nonneg _
    nlinarith
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans ?_
  exact chiSq_upper_tail hP hxpos

/-! ### Concentration step for Lemma `appG:lem:norms`(b): matrix singular values -/

section MatrixNorms

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Squared Frobenius norm `‖A‖_F² = ∑ᵢ ∑ⱼ Aᵢⱼ²` of a matrix. -/
def frobSqNorm (A : Matrix α β ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- Operator norm `‖A‖_op = sup_{‖u‖ = 1} √(sqNorm (A u))` of a matrix (`0` if `β` is empty). -/
noncomputable def matOpNorm (A : Matrix α β ℝ) : ℝ :=
  ⨆ u : {u : β → ℝ // sqNorm u = 1}, √(sqNorm (A *ᵥ u.1))

/-- Smallest singular value `s_min(A) = inf_{‖u‖ = 1} √(sqNorm (A u))` of a matrix
(`0` if `β` is empty). -/
noncomputable def matSMin (A : Matrix α β ℝ) : ℝ :=
  ⨅ u : {u : β → ℝ // sqNorm u = 1}, √(sqNorm (A *ᵥ u.1))

lemma frobSqNorm_nonneg (A : Matrix α β ℝ) : 0 ≤ frobSqNorm A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma frobSqNorm_eq_sqNorm_uncurry (A : Matrix α β ℝ) :
    frobSqNorm A = sqNorm (Function.uncurry A) := by
  unfold frobSqNorm sqNorm
  rw [Fintype.sum_prod_type]
  rfl

lemma frobSqNorm_sub_comm (A B : Matrix α β ℝ) :
    frobSqNorm (A - B) = frobSqNorm (B - A) := by
  unfold frobSqNorm
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.sub_apply]; ring

/-- Cauchy–Schwarz for matrix–vector products: `‖A u‖² ≤ ‖A‖_F² ‖u‖²`. -/
lemma sqNorm_mulVec_le_frobSqNorm (A : Matrix α β ℝ) (u : β → ℝ) :
    sqNorm (A *ᵥ u) ≤ frobSqNorm A * sqNorm u := by
  unfold sqNorm frobSqNorm mulVec
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact dot_sq_le (A i) u

/-- `‖A u‖ ≤ ‖A‖_F ‖u‖`. -/
lemma sqrt_sqNorm_mulVec_le (A : Matrix α β ℝ) (u : β → ℝ) :
    √(sqNorm (A *ᵥ u)) ≤ √(frobSqNorm A) * √(sqNorm u) := by
  rw [← Real.sqrt_mul (frobSqNorm_nonneg A)]
  exact Real.sqrt_le_sqrt (sqNorm_mulVec_le_frobSqNorm A u)

lemma bddAbove_matMulVec_unit (A : Matrix α β ℝ) :
    BddAbove (Set.range fun u : {u : β → ℝ // sqNorm u = 1} ↦ √(sqNorm (A *ᵥ u.1))) :=
  ⟨√(frobSqNorm A), by
    rintro _ ⟨u, rfl⟩
    have := sqrt_sqNorm_mulVec_le A u.1
    rwa [u.2, Real.sqrt_one, mul_one] at this⟩

lemma bddBelow_matMulVec_unit (A : Matrix α β ℝ) :
    BddBelow (Set.range fun u : {u : β → ℝ // sqNorm u = 1} ↦ √(sqNorm (A *ᵥ u.1))) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact Real.sqrt_nonneg _⟩

lemma matOpNorm_nonneg (A : Matrix α β ℝ) : 0 ≤ matOpNorm A :=
  Real.iSup_nonneg fun _ ↦ Real.sqrt_nonneg _

lemma matSMin_nonneg (A : Matrix α β ℝ) : 0 ≤ matSMin A :=
  Real.iInf_nonneg fun _ ↦ Real.sqrt_nonneg _

private lemma nonempty_unit_of_nonempty [Nonempty β] :
    Nonempty {u : β → ℝ // sqNorm u = 1} := by
  classical
  obtain ⟨j⟩ := ‹Nonempty β›
  exact ⟨⟨Pi.single j 1, by simp [sqNorm, Pi.single_apply]⟩⟩

/-- `matOpNorm A` agrees with `opNormRect A = sup_{‖x‖ = ‖u‖ = 1} |xᵀ A u|`.

Status: proved. -/
theorem matOpNorm_eq_opNormRect (A : Matrix α β ℝ) : matOpNorm A = opNormRect A := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have hu : IsEmpty {u : β → ℝ // sqNorm u = 1} :=
      ⟨fun u ↦ by
        have h0 : sqNorm u.1 = 0 := by simp [sqNorm]
        linarith [u.2]⟩
    unfold matOpNorm opNormRect
    simp
  rcases isEmpty_or_nonempty α with hα | hα
  · have hx : IsEmpty {x : α → ℝ // sqNorm x = 1} :=
      ⟨fun x ↦ by
        have h0 : sqNorm x.1 = 0 := by simp [sqNorm]
        linarith [x.2]⟩
    have h0 : ∀ u : {u : β → ℝ // sqNorm u = 1}, √(sqNorm (A *ᵥ u.1)) = 0 := fun u ↦ by
      simp [sqNorm]
    unfold matOpNorm opNormRect
    simp [h0]
  have := nonempty_unit_of_nonempty (β := β)
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun u ↦ ?_
    by_cases hAu : A *ᵥ u.1 = 0
    · rw [hAu, show sqNorm (0 : α → ℝ) = 0 by simp [sqNorm], Real.sqrt_zero]
      exact opNormRect_nonneg A
    · have hpos : 0 < sqNorm (A *ᵥ u.1) := sqNorm_pos hAu
      set r := √(sqNorm (A *ᵥ u.1))
      have hr : 0 < r := Real.sqrt_pos.mpr hpos
      set x : α → ℝ := r⁻¹ • (A *ᵥ u.1)
      have hx1 : sqNorm x = 1 := by
        rw [sqNorm_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      have hdot : x ⬝ᵥ (A *ᵥ u.1) = r := by
        rw [smul_dotProduct, ← sqNorm_eq_dot, smul_eq_mul,
          show sqNorm (A *ᵥ u.1) = r ^ 2 from (Real.sq_sqrt hpos.le).symm]
        field_simp
      have hle := abs_dot_le_opNormRect_of_unit A hx1 u.2
      rwa [hdot, abs_of_pos hr] at hle
  · refine opNormRect_le A (matOpNorm_nonneg A) fun x u hx hu ↦ ?_
    calc |x ⬝ᵥ (A *ᵥ u)| ≤ √(sqNorm x) * √(sqNorm (A *ᵥ u)) := abs_dot_le x (A *ᵥ u)
      _ = √(sqNorm (A *ᵥ u)) := by rw [hx, Real.sqrt_one, one_mul]
      _ ≤ matOpNorm A := le_ciSup (bddAbove_matMulVec_unit A) ⟨u, hu⟩

private lemma dot_transpose_mul_self (A : Matrix α β ℝ) (u : β → ℝ) :
    u ⬝ᵥ ((Aᵀ * A) *ᵥ u) = sqNorm (A *ᵥ u) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, sqNorm_eq_dot]

/-- `matSMin A = √(lamMin (Aᵀ * A))`, matching the paper's `λ_min(AᵀA)^{1/2}`.

Status: proved. -/
theorem matSMin_eq_sqrt_lamMin (A : Matrix α β ℝ) :
    matSMin A = √(lamMin (Aᵀ * A)) := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have hu1 : IsEmpty {u : β → ℝ // sqNorm u = 1} :=
      ⟨fun u ↦ by
        have h0 : sqNorm u.1 = 0 := by simp [sqNorm]
        linarith [u.2]⟩
    have hu2 : IsEmpty {u : β → ℝ // u ≠ 0} :=
      ⟨fun u ↦ u.2 (funext fun j ↦ isEmptyElim j)⟩
    unfold matSMin lamMin
    simp
  have := nonempty_unit_of_nonempty (β := β)
  refine le_antisymm ?_ ?_
  · have hsq : matSMin A ^ 2 ≤ lamMin (Aᵀ * A) := by
      refine le_lamMin fun u ↦ ?_
      rw [dot_transpose_mul_self]
      by_cases hu : u = 0
      · subst hu; simp [sqNorm]
      · have hpos : 0 < sqNorm u := sqNorm_pos hu
        set r := √(sqNorm u)
        have hr : 0 < r := Real.sqrt_pos.mpr hpos
        set w : β → ℝ := r⁻¹ • u
        have hw : sqNorm w = 1 := by
          rw [sqNorm_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
        have h1 : matSMin A ≤ √(sqNorm (A *ᵥ w)) :=
          ciInf_le (bddBelow_matMulVec_unit A) ⟨w, hw⟩
        have h2 : matSMin A ^ 2 ≤ sqNorm (A *ᵥ w) := by
          have := pow_le_pow_left₀ (matSMin_nonneg A) h1 2
          rwa [Real.sq_sqrt (sqNorm_nonneg _)] at this
        rw [mulVec_smul, sqNorm_smul, inv_pow, Real.sq_sqrt hpos.le] at h2
        have := mul_le_mul_of_nonneg_right h2 hpos.le
        rwa [mul_comm (sqNorm u)⁻¹, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this
    calc matSMin A = √(matSMin A ^ 2) := (Real.sqrt_sq (matSMin_nonneg A)).symm
      _ ≤ √(lamMin (Aᵀ * A)) := Real.sqrt_le_sqrt hsq
  · refine le_ciInf fun u ↦ ?_
    have h1 := lamMin_mul_le_quad (Aᵀ * A) u.1
    rw [u.2, mul_one, dot_transpose_mul_self] at h1
    exact Real.sqrt_le_sqrt h1

/-- `matOpNorm A = √(lamMax (Aᵀ * A))`.

Status: proved. -/
theorem matOpNorm_eq_sqrt_lamMax (A : Matrix α β ℝ) :
    matOpNorm A = √(lamMax (Aᵀ * A)) := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have hu1 : IsEmpty {u : β → ℝ // sqNorm u = 1} :=
      ⟨fun u ↦ by
        have h0 : sqNorm u.1 = 0 := by simp [sqNorm]
        linarith [u.2]⟩
    have hu2 : IsEmpty {u : β → ℝ // u ≠ 0} :=
      ⟨fun u ↦ u.2 (funext fun j ↦ isEmptyElim j)⟩
    unfold matOpNorm lamMax
    simp
  have := nonempty_unit_of_nonempty (β := β)
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun u ↦ ?_
    have h1 := quad_le_lamMax_mul (Aᵀ * A) u.1
    rw [u.2, mul_one, dot_transpose_mul_self] at h1
    exact Real.sqrt_le_sqrt h1
  · have hsq : lamMax (Aᵀ * A) ≤ matOpNorm A ^ 2 := by
      refine lamMax_le fun u ↦ ?_
      rw [dot_transpose_mul_self]
      by_cases hu : u = 0
      · subst hu; simp [sqNorm]
      · have hpos : 0 < sqNorm u := sqNorm_pos hu
        set r := √(sqNorm u)
        have hr : 0 < r := Real.sqrt_pos.mpr hpos
        set w : β → ℝ := r⁻¹ • u
        have hw : sqNorm w = 1 := by
          rw [sqNorm_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
        have h1 : √(sqNorm (A *ᵥ w)) ≤ matOpNorm A :=
          le_ciSup (bddAbove_matMulVec_unit A) ⟨w, hw⟩
        have h2 : sqNorm (A *ᵥ w) ≤ matOpNorm A ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          rwa [Real.sq_sqrt (sqNorm_nonneg _)] at this
        rw [mulVec_smul, sqNorm_smul, inv_pow, Real.sq_sqrt hpos.le] at h2
        have := mul_le_mul_of_nonneg_right h2 hpos.le
        rwa [mul_comm (sqNorm u)⁻¹, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this
    calc √(lamMax (Aᵀ * A)) ≤ √(matOpNorm A ^ 2) := Real.sqrt_le_sqrt hsq
      _ = matOpNorm A := Real.sqrt_sq (matOpNorm_nonneg A)

/-- The operator norm `matOpNorm` is 1-Lipschitz in the Frobenius norm.

Status: proved. -/
theorem matOpNorm_lipschitz (A B : Matrix α β ℝ) :
    |matOpNorm A - matOpNorm B| ≤ √(frobSqNorm (A - B)) := by
  have hstep : ∀ X Y : Matrix α β ℝ, matOpNorm X ≤ matOpNorm Y + √(frobSqNorm (X - Y)) := by
    intro X Y
    rcases isEmpty_or_nonempty β with hβ | hβ
    · have hu : IsEmpty {u : β → ℝ // sqNorm u = 1} :=
        ⟨fun u ↦ by
          have h0 : sqNorm u.1 = 0 := by simp [sqNorm]
          linarith [u.2]⟩
      unfold matOpNorm
      simp [Real.sqrt_nonneg]
    have := nonempty_unit_of_nonempty (β := β)
    refine ciSup_le fun u ↦ ?_
    have heq : X *ᵥ u.1 = Y *ᵥ u.1 + (X - Y) *ᵥ u.1 := by
      rw [sub_mulVec, add_sub_cancel]
    have htri := sqrt_sqNorm_add_le (Y *ᵥ u.1) ((X - Y) *ᵥ u.1)
    rw [← heq] at htri
    have h1 : √(sqNorm (Y *ᵥ u.1)) ≤ matOpNorm Y :=
      le_ciSup (bddAbove_matMulVec_unit Y) u
    have h2 : √(sqNorm ((X - Y) *ᵥ u.1)) ≤ √(frobSqNorm (X - Y)) := by
      have := sqrt_sqNorm_mulVec_le (X - Y) u.1
      rwa [u.2, Real.sqrt_one, mul_one] at this
    linarith
  rw [abs_le]
  have h1 := hstep A B
  have h2 := hstep B A
  rw [frobSqNorm_sub_comm] at h2
  constructor <;> linarith

/-- The smallest singular value `matSMin` is 1-Lipschitz in the Frobenius norm.

Status: proved. -/
theorem matSMin_lipschitz (A B : Matrix α β ℝ) :
    |matSMin A - matSMin B| ≤ √(frobSqNorm (A - B)) := by
  have hstep : ∀ X Y : Matrix α β ℝ, matSMin X ≤ matSMin Y + √(frobSqNorm (X - Y)) := by
    intro X Y
    rcases isEmpty_or_nonempty β with hβ | hβ
    · have hu : IsEmpty {u : β → ℝ // sqNorm u = 1} :=
        ⟨fun u ↦ by
          have h0 : sqNorm u.1 = 0 := by simp [sqNorm]
          linarith [u.2]⟩
      unfold matSMin
      simp [Real.sqrt_nonneg]
    have := nonempty_unit_of_nonempty (β := β)
    have hle : matSMin X - √(frobSqNorm (X - Y)) ≤ matSMin Y := by
      refine le_ciInf fun u ↦ ?_
      have heq : X *ᵥ u.1 = Y *ᵥ u.1 + (X - Y) *ᵥ u.1 := by
        rw [sub_mulVec, add_sub_cancel]
      have htri := sqrt_sqNorm_add_le (Y *ᵥ u.1) ((X - Y) *ᵥ u.1)
      rw [← heq] at htri
      have h1 : matSMin X ≤ √(sqNorm (X *ᵥ u.1)) :=
        ciInf_le (bddBelow_matMulVec_unit X) u
      have h2 : √(sqNorm ((X - Y) *ᵥ u.1)) ≤ √(frobSqNorm (X - Y)) := by
        have := sqrt_sqNorm_mulVec_le (X - Y) u.1
        rwa [u.2, Real.sqrt_one, mul_one] at this
      linarith
    linarith
  rw [abs_le]
  have h1 := hstep A B
  have h2 := hstep B A
  rw [frobSqNorm_sub_comm] at h2
  constructor <;> linarith

/-! ### Gaussian matrix law and concentration for matrix functionals -/

/-- The law of an `α × β` matrix with independent `N(0, 1)` entries. -/
noncomputable abbrev gaussMatLaw (α β : Type*) [Fintype α] [Fintype β] :
    Measure (Matrix α β ℝ) :=
  Measure.pi fun _ : α ↦ Measure.pi fun _ : β ↦ gaussianReal 0 1

instance instIsProbabilityMeasureGaussMatLaw (α β : Type*) [Fintype α] [Fintype β] :
    IsProbabilityMeasure (gaussMatLaw α β) :=
  inferInstanceAs <|
    IsProbabilityMeasure (Measure.pi fun _ : α ↦ Measure.pi fun _ : β ↦ gaussianReal 0 1)

/-- Measurable equivalence flattening a matrix `Matrix α β ℝ` to a vector `(α × β) → ℝ`. -/
def matUncurryEquiv (α β : Type*) : Matrix α β ℝ ≃ᵐ (α × β → ℝ) where
  toFun := Function.uncurry
  invFun := fun z i j ↦ z (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    Measurable.of_eval fun p : α × β ↦ Matrix.measurable_apply (i := p.1) (j := p.2)
  measurable_invFun := Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)

/-- Flattening an i.i.d. `N(0, 1)` matrix preserves the product standard normal law. -/
lemma measurePreserving_matUncurry (α β : Type*) [Fintype α] [Fintype β] :
    MeasurePreserving (matUncurryEquiv α β) (gaussMatLaw α β) (stdGaussLaw (α × β)) := by
  refine ⟨(matUncurryEquiv α β).measurable, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hS : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  rw [Measure.map_apply (matUncurryEquiv α β).measurable hS]
  have hpre : (matUncurryEquiv α β) ⁻¹' (univ.pi s) =
      univ.pi fun i : α ↦ univ.pi fun j : β ↦ s (i, j) := by
    ext A
    simp only [mem_preimage]
    exact ⟨fun h i _ j _ ↦ h (i, j) (mem_univ _), fun h p _ ↦ h p.1 (mem_univ _) p.2 (mem_univ _)⟩
  rw [hpre]
  change (Measure.pi fun _ : α ↦ Measure.pi fun _ : β ↦ gaussianReal 0 1)
      (univ.pi fun i : α ↦ univ.pi fun j : β ↦ s (i, j)) = _
  rw [Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-- Integrability of a Frobenius-Lipschitz function under `gaussMatLaw α β`.

Status: proved. -/
theorem gaussMat_lipschitz_integrable {F : Matrix α β ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ A B, |F A - F B| ≤ L * √(frobSqNorm (A - B))) :
    Integrable F (gaussMatLaw α β) := by
  set e := matUncurryEquiv α β
  have hmp := measurePreserving_matUncurry α β
  have hLip' : ∀ x y : α × β → ℝ, |F (e.symm x) - F (e.symm y)| ≤ L * √(sqNorm (x - y)) := by
    intro x y
    have h := hLip (e.symm x) (e.symm y)
    rwa [frobSqNorm_eq_sqNorm_uncurry] at h
  have hint := gauss_lipschitz_integrable hL hLip'
  have hcomp : F = (fun x ↦ F (e.symm x)) ∘ e := by ext A; simp [e]
  rw [hcomp]
  exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint

/-- Exponential-moment bound for a Frobenius-Lipschitz function of an i.i.d. `N(0, 1)` matrix.

Status: proved. -/
theorem gaussMat_lipschitz_mgf {F : Matrix α β ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ A B, |F A - F B| ≤ L * √(frobSqNorm (A - B))) (t : ℝ) :
    ∫ A, Real.exp (t * (F A - ∫ B, F B ∂gaussMatLaw α β)) ∂gaussMatLaw α β ≤
      Real.exp (t ^ 2 * L ^ 2 / 2) := by
  set e := matUncurryEquiv α β
  have hmp := measurePreserving_matUncurry α β
  set G : (α × β → ℝ) → ℝ := fun x ↦ F (e.symm x)
  have hLipG : ∀ x y, |G x - G y| ≤ L * √(sqNorm (x - y)) := fun x y ↦ by
    have h := hLip (e.symm x) (e.symm y)
    rwa [frobSqNorm_eq_sqNorm_uncurry] at h
  have hm : ∫ B, F B ∂gaussMatLaw α β = ∫ y, G y ∂stdGaussLaw (α × β) := by
    rw [← hmp.integral_comp' (g := G)]
    rfl
  rw [hm]
  have hI : ∫ A, Real.exp (t * (F A - ∫ y, G y ∂stdGaussLaw (α × β))) ∂gaussMatLaw α β =
      ∫ x, Real.exp (t * (G x - ∫ y, G y ∂stdGaussLaw (α × β))) ∂stdGaussLaw (α × β) := by
    rw [← hmp.integral_comp' (g := fun x ↦ Real.exp (t * (G x - ∫ y, G y ∂stdGaussLaw (α × β))))]
    rfl
  rw [hI]
  exact gauss_lipschitz_mgf hL hLipG t

/-- Upper tail for a Frobenius-Lipschitz function of an i.i.d. `N(0, 1)` matrix.

Status: proved. -/
theorem gaussMat_lipschitz_upper_tail {F : Matrix α β ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ A B, |F A - F B| ≤ L * √(frobSqNorm (A - B))) {t : ℝ} (ht : 0 ≤ t) :
    (gaussMatLaw α β {A | (∫ B, F B ∂gaussMatLaw α β) + t < F A}).toReal ≤
      Real.exp (-t ^ 2 / (2 * L ^ 2)) := by
  set e := matUncurryEquiv α β
  have hmp := measurePreserving_matUncurry α β
  set G : (α × β → ℝ) → ℝ := fun x ↦ F (e.symm x)
  have hLipG : ∀ x y, |G x - G y| ≤ L * √(sqNorm (x - y)) := fun x y ↦ by
    have h := hLip (e.symm x) (e.symm y)
    rwa [frobSqNorm_eq_sqNorm_uncurry] at h
  have hGcont : Continuous G := continuous_of_euclid_lipschitz hL hLipG
  have hm : ∫ B, F B ∂gaussMatLaw α β = ∫ y, G y ∂stdGaussLaw (α × β) := by
    rw [← hmp.integral_comp' (g := G)]
    rfl
  set S : Set (α × β → ℝ) := {x | t < G x - ∫ y, G y ∂stdGaussLaw (α × β)}
  have hSm : MeasurableSet S :=
    measurableSet_lt measurable_const (hGcont.measurable.sub measurable_const)
  have hpre : {A : Matrix α β ℝ | (∫ B, F B ∂gaussMatLaw α β) + t < F A} = e ⁻¹' S := by
    ext A
    simp only [mem_ofPred_eq, mem_preimage, S, hm, G, MeasurableEquiv.symm_apply_apply]
    constructor <;> intro h <;> linarith
  rw [hpre, hmp.measure_preimage hSm.nullMeasurableSet]
  exact gauss_lipschitz_upper_tail hL hLipG ht

/-- Lower tail for a Frobenius-Lipschitz function of an i.i.d. `N(0, 1)` matrix.

Status: proved. -/
theorem gaussMat_lipschitz_lower_tail {F : Matrix α β ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ A B, |F A - F B| ≤ L * √(frobSqNorm (A - B))) {t : ℝ} (ht : 0 ≤ t) :
    (gaussMatLaw α β {A | F A < (∫ B, F B ∂gaussMatLaw α β) - t}).toReal ≤
      Real.exp (-t ^ 2 / (2 * L ^ 2)) := by
  set e := matUncurryEquiv α β
  have hmp := measurePreserving_matUncurry α β
  set G : (α × β → ℝ) → ℝ := fun x ↦ F (e.symm x)
  have hLipG : ∀ x y, |G x - G y| ≤ L * √(sqNorm (x - y)) := fun x y ↦ by
    have h := hLip (e.symm x) (e.symm y)
    rwa [frobSqNorm_eq_sqNorm_uncurry] at h
  have hGcont : Continuous G := continuous_of_euclid_lipschitz hL hLipG
  have hm : ∫ B, F B ∂gaussMatLaw α β = ∫ y, G y ∂stdGaussLaw (α × β) := by
    rw [← hmp.integral_comp' (g := G)]
    rfl
  set S : Set (α × β → ℝ) := {x | G x - ∫ y, G y ∂stdGaussLaw (α × β) < -t}
  have hSm : MeasurableSet S :=
    measurableSet_lt (hGcont.measurable.sub measurable_const) measurable_const
  have hpre : {A : Matrix α β ℝ | F A < (∫ B, F B ∂gaussMatLaw α β) - t} = e ⁻¹' S := by
    ext A
    simp only [mem_ofPred_eq, mem_preimage, S, hm, G, MeasurableEquiv.symm_apply_apply]
    constructor <;> intro h <;> linarith
  rw [hpre, hmp.measure_preimage hSm.nullMeasurableSet]
  exact gauss_lipschitz_lower_tail hL hLipG ht

/-- Integrability of `‖A‖_op` under `gaussMatLaw α β` (concentration step of Lemma
`appG:lem:norms`(b)).

Status: proved. -/
theorem gaussMat_opNorm_integrable :
    Integrable (matOpNorm (α := α) (β := β)) (gaussMatLaw α β) :=
  gaussMat_lipschitz_integrable zero_le_one fun A B ↦ by
    simpa using matOpNorm_lipschitz A B

/-- Integrability of `s_min(A)` under `gaussMatLaw α β` (concentration step of Lemma
`appG:lem:norms`(b)).

Status: proved. -/
theorem gaussMat_sMin_integrable :
    Integrable (matSMin (α := α) (β := β)) (gaussMatLaw α β) :=
  gaussMat_lipschitz_integrable zero_le_one fun A B ↦ by
    simpa using matSMin_lipschitz A B

/-- Exponential-moment bound for `‖A‖_op` under `gaussMatLaw α β` (concentration step of Lemma
`appG:lem:norms`(b)): for all `t : ℝ`, `E[exp(t (‖A‖_op - E‖A‖_op))] ≤ exp(t² / 2)`.

Status: proved. -/
theorem gaussMat_opNorm_mgf (t : ℝ) :
    ∫ A, Real.exp (t * (matOpNorm A - ∫ B, matOpNorm B ∂gaussMatLaw α β)) ∂gaussMatLaw α β ≤
      Real.exp (t ^ 2 / 2) := by
  have h := gaussMat_lipschitz_mgf (α := α) (β := β) (F := matOpNorm) (L := 1)
    zero_le_one (fun A B ↦ by simpa using matOpNorm_lipschitz A B) t
  simpa using h

/-- Exponential-moment bound for `s_min(A)` under `gaussMatLaw α β` (concentration step of Lemma
`appG:lem:norms`(b)): for all `t : ℝ`, `E[exp(t (s_min(A) - E s_min(A)))] ≤ exp(t² / 2)`.

Status: proved. -/
theorem gaussMat_sMin_mgf (t : ℝ) :
    ∫ A, Real.exp (t * (matSMin A - ∫ B, matSMin B ∂gaussMatLaw α β)) ∂gaussMatLaw α β ≤
      Real.exp (t ^ 2 / 2) := by
  have h := gaussMat_lipschitz_mgf (α := α) (β := β) (F := matSMin) (L := 1)
    zero_le_one (fun A B ↦ by simpa using matSMin_lipschitz A B) t
  simpa using h

/-- Concentration step of Lemma `appG:lem:norms`(b) (operator norm; Vershynin 2012,
Proposition 5.34 and proof of Corollary 5.35): for a matrix `A` of independent `N(0, 1)` entries
and every `t ≥ 0`, `P{‖A‖_op > E‖A‖_op + t} ≤ exp(-t² / 2)`.

Status: proved. -/
theorem gaussMat_opNorm_upper_tail {t : ℝ} (ht : 0 ≤ t) :
    (gaussMatLaw α β
      {A | (∫ B, matOpNorm B ∂gaussMatLaw α β) + t < matOpNorm A}).toReal ≤
        Real.exp (-t ^ 2 / 2) := by
  have h := gaussMat_lipschitz_upper_tail (α := α) (β := β) (F := matOpNorm) (L := 1)
    zero_le_one (fun A B ↦ by simpa using matOpNorm_lipschitz A B) ht
  simpa using h

/-- Concentration step of Lemma `appG:lem:norms`(b) (smallest singular value; Vershynin 2012,
Proposition 5.34 and proof of Corollary 5.35): for a matrix `A` of independent `N(0, 1)` entries
and every `t ≥ 0`, `P{s_min(A) < E s_min(A) - t} ≤ exp(-t² / 2)`.

Status: proved. -/
theorem gaussMat_sMin_lower_tail {t : ℝ} (ht : 0 ≤ t) :
    (gaussMatLaw α β
      {A | matSMin A < (∫ B, matSMin B ∂gaussMatLaw α β) - t}).toReal ≤
        Real.exp (-t ^ 2 / 2) := by
  have h := gaussMat_lipschitz_lower_tail (α := α) (β := β) (F := matSMin) (L := 1)
    zero_le_one (fun A B ↦ by simpa using matSMin_lipschitz A B) ht
  simpa using h

/-- Combining `gaussMat_opNorm_upper_tail` with an expectation upper bound `E‖A‖_op ≤ c`
(such as Gordon's bound `√P + √d`) gives `P{‖A‖_op > c + t} ≤ exp(-t² / 2)` for every `t ≥ 0`
(Lemma `appG:lem:norms`(b)).

Status: proved. -/
theorem gaussMat_opNorm_upper_tail_of_mean_le {c t : ℝ}
    (hc : ∫ B, matOpNorm B ∂gaussMatLaw α β ≤ c) (ht : 0 ≤ t) :
    (gaussMatLaw α β {A | c + t < matOpNorm A}).toReal ≤ Real.exp (-t ^ 2 / 2) := by
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun A hA ↦ ?_)).trans
    (gaussMat_opNorm_upper_tail (α := α) (β := β) ht)
  simp only [mem_ofPred_eq] at hA ⊢
  linarith

/-- Combining `gaussMat_sMin_lower_tail` with an expectation lower bound `c ≤ E s_min(A)`
(such as Gordon's bound `√P - √d`) gives `P{s_min(A) < c - t} ≤ exp(-t² / 2)` for every `t ≥ 0`
(Lemma `appG:lem:norms`(b)).

Status: proved. -/
theorem gaussMat_sMin_lower_tail_of_mean_ge {c t : ℝ}
    (hc : c ≤ ∫ B, matSMin B ∂gaussMatLaw α β) (ht : 0 ≤ t) :
    (gaussMatLaw α β {A | matSMin A < c - t}).toReal ≤ Real.exp (-t ^ 2 / 2) := by
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun A hA ↦ ?_)).trans
    (gaussMat_sMin_lower_tail (α := α) (β := β) ht)
  simp only [mem_ofPred_eq] at hA ⊢
  linarith

end MatrixNorms

end BayesEIVR.GaussConc
