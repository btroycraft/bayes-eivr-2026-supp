import BayesEIVR.AppD.SuperAux4
import BayesEIVR.AppD.Super
import BayesEIVR.MeasSelect

/-!
# Size of the realized score bias: a measurable version of the fitted true support

Paper: Appendix D (`app:supermodels`), before Lemma `appD:lem:leak` ("`b̂_{S₀}` (a Borel selection
of the compact minimizer set)") and its proof, which conditions on `(ε, E_{S₀})`.

The chosen minimizer `bhat` is defined by choice and need not be measurable. We define a Borel
measurable global minimizer `leakMin` via the shared dyadic bisection selector `dyadicSelMin`
(`MeasSelect.lean`): `s.leakMin θ S ω := dyadicSelMin (s.J (s.data θ ω) S)`. Then `leakMin` is
measurable (`measurable_leakMin`, from joint continuity `continuous_leakJ`), equals the unique
global minimizer whenever there is one (`leakMin_eq`), and depends on the noise only through `J_S`,
hence only through `(ε, E_S)`. The vector `Z_S{∇²J_S(b)}⁻¹b` at `b = leakMin` is `leakV`,
measurable and a function of `(ε, E_S)` (`measurable_leakV`, `leakV_congr`).
-/

open MeasureTheory Matrix

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ}

/-- The measurable version of `b̂_S`, as a function of the noise.
Used in the proof of Lemma `appD:lem:leak`. -/
noncomputable def leakMin (θ : Truth n p) (S : Finset (Fin p)) (ω : Noise n p) : S → ℝ :=
  dyadicSelMin (s.J (s.data θ ω) S)

/-- The vector `Z_S{∇²J_S(b)}⁻¹b` at `b = leakMin`, as a function of the noise.
Used in the proof of Lemma `appD:lem:leak`. -/
noncomputable def leakV (θ : Truth n p) (S : Finset (Fin p)) (ω : Noise n p) : Fin n → ℝ :=
  fun i ↦ ∑ l : S, (s.data θ ω).Z i l *
    ((s.hess (s.data θ ω) S (s.leakMin θ S ω))⁻¹ *ᵥ s.leakMin θ S ω) l

/-- The empirical criterion `(ω, b) ↦ J_S(b)` is jointly continuous in the noise and `b`. -/
lemma continuous_leakJ (θ : Truth n p) (S : Finset (Fin p)) :
    Continuous (Function.uncurry fun ω : Noise n p ↦ s.J (s.data θ ω) S) := by
  have hv : Continuous fun z : Noise n p × (S → ℝ) ↦ s.v z.2 := by
    unfold Scales.v sqNorm; fun_prop
  have hvne : ∀ z : Noise n p × (S → ℝ), s.v z.2 ≠ 0 := fun z ↦ (s.v_pos z.2).ne'
  have hlog : Continuous fun z : Noise n p × (S → ℝ) ↦ Real.log (s.v z.2) / 2 :=
    (hv.log hvne).div_const 2
  have hres : Continuous fun z : Noise n p × (S → ℝ) ↦
      sqNorm (s.resid (s.data θ z.1) S z.2) / (2 * n * s.σ ^ 2 * s.v z.2) := by
    by_cases hn : n = 0
    · have hzero : (fun z : Noise n p × (S → ℝ) ↦
          sqNorm (s.resid (s.data θ z.1) S z.2) / (2 * n * s.σ ^ 2 * s.v z.2)) =
          fun _ ↦ 0 := by
        funext z; simp [hn]
      rw [hzero]
      exact continuous_const
    · have hnum : Continuous fun z : Noise n p × (S → ℝ) ↦
          sqNorm (s.resid (s.data θ z.1) S z.2) := by
        unfold sqNorm Scales.resid Scales.data; fun_prop
      have hden : Continuous fun z : Noise n p × (S → ℝ) ↦ 2 * (n : ℝ) * s.σ ^ 2 * s.v z.2 :=
        continuous_const.mul hv
      refine hnum.div hden fun z ↦ ?_
      have hσ := s.σ_pos
      have hvz := s.v_pos z.2
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      positivity
  have hslab : Continuous fun z : Noise n p × (S → ℝ) ↦
      sqNorm z.2 / (2 * n * s.σ ^ 2 * s.τβ ^ 2) := by
    unfold sqNorm; fun_prop
  change Continuous fun z : Noise n p × (S → ℝ) ↦
    Real.log (s.v z.2) / 2 +
      sqNorm (s.resid (s.data θ z.1) S z.2) / (2 * n * s.σ ^ 2 * s.v z.2) +
      sqNorm z.2 / (2 * n * s.σ ^ 2 * s.τβ ^ 2)
  exact (hlog.add hres).add hslab

lemma measurable_leakMin (θ : Truth n p) (S : Finset (Fin p)) :
    Measurable (s.leakMin θ S) :=
  measurable_dyadicSelMin (s.continuous_leakJ θ S)

/-- `leakMin` is the unique global minimizer of `J_S` when there is one.

Used in the proof of Lemma `appD:lem:leak`.

Status: proved. -/
theorem leakMin_eq (hn : 0 < n) (θ : Truth n p) (S : Finset (Fin p)) (ω : Noise n p)
    {bh : S → ℝ} (hbh : s.IsMinimizer (s.data θ ω) S bh)
    (huniq : ∀ b, s.IsMinimizer (s.data θ ω) S b → b = bh) : s.leakMin θ S ω = bh :=
  dyadicSelMin_eq_of_unique (s.contDiff_J (s.data θ ω) S hn).continuous hbh huniq

/-- The data enter `J_S` and `∇²J_S` only through `Y` and the columns of `Z` in `S`. -/
lemma leak_data_congr {D D' : Data n p} {S : Finset (Fin p)} (hY : D.Y = D'.Y)
    (hZ : ∀ i (l : S), D.Z i l = D'.Z i l) : s.J D S = s.J D' S ∧ s.hess D S = s.hess D' S := by
  have hZS : D.ZS S = D'.ZS S := by ext i l; exact hZ i l
  have hres : s.resid D S = s.resid D' S := by
    funext b i; simp only [resid, hY, hZ]
  have hH : s.H D S = s.H D' S := by unfold H; rw [hZS]
  have hg : s.g D S = s.g D' S := by unfold g; rw [hZS, hY]
  have hr : s.r D S = s.r D' S := by funext b; unfold r; rw [hres]
  have hκ : s.κ D S = s.κ D' S := by funext b; unfold κ; rw [hr]
  refine ⟨?_, ?_⟩
  · funext b; unfold J; rw [hres]
  · funext b; unfold hess; rw [hH, hg, hκ, hr]

/-- `leakV` depends on the noise only through `ε` and the columns of `E` in `S`. -/
lemma leakV_congr (θ : Truth n p) (S : Finset (Fin p)) {ω ω' : Noise n p} (h1 : ω.1 = ω'.1)
    (h2 : ∀ i (l : S), ω.2 i l = ω'.2 i l) : s.leakV θ S ω = s.leakV θ S ω' := by
  have hY : (s.data θ ω).Y = (s.data θ ω').Y := by
    funext i; simp only [data, h1]
  have hZ : ∀ i (l : S), (s.data θ ω).Z i l = (s.data θ ω').Z i l := by
    intro i l; simp only [data, h2]
  obtain ⟨hJ, hH⟩ := s.leak_data_congr hY hZ
  have hM : s.leakMin θ S ω = s.leakMin θ S ω' := by unfold leakMin; rw [hJ]
  funext i
  simp only [leakV, hZ, hM, hH]

lemma measurable_leakHess (θ : Truth n p) (S : Finset (Fin p)) :
    Measurable (fun z : Noise n p × (S → ℝ) ↦ (s.hess (s.data θ z.1) S z.2 : S → S → ℝ)) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [Scales.hess, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, vecMulVec_apply, Scales.H, Scales.g, Scales.κ, Scales.r, Scales.v,
    Scales.resid, sqNorm, Scales.data, Matrix.mul_apply, Matrix.transpose_apply, Data.ZS,
    mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply]
  fun_prop

/-- The inverse of a measurable family of matrices is measurable (entrywise, through
`M⁻¹ = (det M)⁻¹ adj M`). -/
lemma leak_measurable_inv {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {M : Ω → Matrix ι ι ℝ} (hM : Measurable fun ω ↦ (M ω : ι → ι → ℝ)) (l l' : ι) :
    Measurable fun ω ↦ (M ω)⁻¹ l l' := by
  have hdet : Measurable fun ω ↦ (M ω).det := (continuous_id.matrix_det).measurable.comp hM
  have hadj : Measurable fun ω ↦ ((M ω).adjugate : ι → ι → ℝ) :=
    (continuous_id.matrix_adjugate).measurable.comp hM
  have e : (fun ω ↦ (M ω)⁻¹ l l') = fun ω ↦ ((M ω).det)⁻¹ * (M ω).adjugate l l' := by
    funext ω; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [e]
  exact hdet.inv.mul ((measurable_pi_apply l').comp ((measurable_pi_apply l).comp hadj))

lemma measurable_leakZ (θ : Truth n p) (i : Fin n) (l : Fin p) :
    Measurable fun ω : Noise n p ↦ (s.data θ ω).Z i l := by
  simp only [data]; fun_prop

lemma measurable_leakV (θ : Truth n p) (S : Finset (Fin p)) :
    Measurable (s.leakV θ S) := by
  have hM := s.measurable_leakMin θ S
  have hQ : Measurable (fun ω : Noise n p ↦
      (s.hess (s.data θ ω) S (s.leakMin θ S ω) : S → S → ℝ)) := by
    have h2 := (s.measurable_leakHess θ S).comp (measurable_id.prodMk hM)
    exact h2
  have hinv : ∀ l l' : S, Measurable fun ω ↦ (s.hess (s.data θ ω) S (s.leakMin θ S ω))⁻¹ l l' :=
    leak_measurable_inv (M := fun ω ↦ s.hess (s.data θ ω) S (s.leakMin θ S ω)) hQ
  have hw : ∀ l : S, Measurable fun ω ↦
      ((s.hess (s.data θ ω) S (s.leakMin θ S ω))⁻¹ *ᵥ s.leakMin θ S ω) l := by
    intro l
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun l' _ ↦
      (hinv l l').mul ((measurable_pi_apply l').comp hM)
  refine Measurable.of_eval fun i ↦ ?_
  unfold leakV
  exact Finset.measurable_sum _ fun l _ ↦ (s.measurable_leakZ θ i l).mul (hw l)

end Scales

end BayesEIVR
