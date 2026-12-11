import BayesEIVR.AppI.Profile
import BayesEIVR.AppI.GordonDischarge

/-!
# Appendix I: Design event, measurability, and Fubini transfer for Corollary `cor:gaussian`

Paper: Section 4, Corollary `cor:gaussian` (The Gaussian design; `main.tex`, lines 1416--1427);
Appendix I, Subsection `appI:sec:proof` (`main.tex`, lines 6172--6186 and 6236--6239).

This helper file provides:
* `GaussProblem.betaMin`, `GaussProblem.truth_betaMin`, `GaussProblem.betaMin_nonneg`,
  `GaussProblem.betaMin_sq_eq`: the minimum active coefficient `min_{j ∈ S₀} |β₀ⱼ|` and the
  identity `(min_{j ∈ S₀} |β₀ⱼ|)² = min_{j ∈ S₀} β₀ⱼ²`.
* `continuous_opNormSym`, `continuous_opNormRect`, `measurableSet_designEventMeas`: continuity of
  symmetric and rectangular operator norms and Borel measurability of `designEventMeas`.
* `gaussianEvent`: the Borel design event
  `𝒟_n = designEventMeas s B G n ∩ profileEvent s n (G.β0 n)`, shown equal to
  `designEvent s B G n ∩ profileEvent s n (G.β0 n)` for all large `n` (`gaussianEvent_eq_inter`),
  Borel measurable for every `n` (`measurableSet_gaussianEvent`), and having probability tending to
  `1` under `designLaw` (`gaussianEvent_prob_tendsto`), discharging `GordonBounds` via
  `gordonBounds_holds`.
* `measurable_posterior_joint`, `measurableSet_badJoint`, and
  `tendsto_joint_prob_zero_of_designEvent`: Borel measurability of `Π(S₀ | Y, Z, 𝒞)` as a function
  of `(X₀, ε, E)` (via dominated convergence for the coefficient integrals `m_S`) and the
  Fubini/Tonelli transfer from deterministic design sequences in `𝒟_n` to the joint product law
  `(designLaw s n (G.p n)).prod (noiseLaw n (G.p n))`.

## Departures

* `gaussianEvent` is defined directly with `designEventMeas` (the constructive Borel-selection
  version of `designEvent`) so that it is Borel measurable at every `n`; `gaussianEvent_eq_inter`
  shows that for all large `n` it agrees identically with `designEvent ∩ profileEvent`.
* The near-worst-design transfer to the joint law works directly in `ℝ≥0∞` via `Measure.prod_apply`
  and `sSup` on `ℝ≥0∞`, avoiding conversion to `ℝ` and boundedness side-conditions.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Set

namespace BayesEIVR.AppI

/-! ### Minimum active coefficient on `GaussProblem` -/

section BetaMin

variable (G : GaussProblem)

/-- The smallest active coefficient `min_{j ∈ S₀} |β₀ⱼ|` (`0` when `S₀ = ∅`). -/
noncomputable def GaussProblem.betaMin (n : ℕ) : ℝ :=
  ⨅ j : G.S0 n, |G.β0 n j|

@[simp] lemma GaussProblem.truth_betaMin (n : ℕ) (X : Matrix (Fin n) (Fin (G.p n)) ℝ) :
    (G.truth n X).betaMin = G.betaMin n := rfl

lemma GaussProblem.betaMin_nonneg (n : ℕ) : 0 ≤ G.betaMin n :=
  Real.iInf_nonneg fun _ ↦ abs_nonneg _

/-- `(min_{j ∈ S₀} |β₀ⱼ|)² = min_{j ∈ S₀} β₀ⱼ²` for every `n`. -/
lemma GaussProblem.betaMin_sq_eq (n : ℕ) :
    G.betaMin n ^ 2 = ⨅ j : G.S0 n, G.β0 n j ^ 2 := by
  by_cases h : (G.S0 n).Nonempty
  · have : Nonempty (G.S0 n) := h.to_subtype
    obtain ⟨j₀, -, hj₀⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (G.S0 n)) (fun j ↦ |G.β0 n j|)
        Finset.univ_nonempty
    have hmin1 : G.betaMin n = |G.β0 n j₀| := by
      refine le_antisymm ?_ (le_ciInf fun j ↦ hj₀ j (Finset.mem_univ j))
      exact ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact abs_nonneg _⟩ j₀
    have hmin2 : (⨅ j : G.S0 n, G.β0 n j ^ 2) = G.β0 n j₀ ^ 2 := by
      refine le_antisymm ?_ (le_ciInf fun j ↦ ?_)
      · exact ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact sq_nonneg _⟩ j₀
      · have := pow_le_pow_left₀ (abs_nonneg _) (hj₀ j (Finset.mem_univ j)) 2
        rwa [sq_abs, sq_abs] at this
    rw [hmin1, hmin2, sq_abs]
  · have : IsEmpty (G.S0 n) := ⟨fun j ↦ h ⟨j.1, j.2⟩⟩
    simp [GaussProblem.betaMin]

end BetaMin

/-! ### Continuity of operator norms and Borel measurability of `designEventMeas` -/

section DesignMeas

/-- Coordinate evaluation on `Matrix α β ℝ` is continuous. -/
private lemma continuous_mat_apply {α β : Type*} (i : α) (j : β) :
    Continuous fun M : Matrix α β ℝ ↦ M i j :=
  (continuous_apply j).comp (continuous_apply i : Continuous fun M : α → β → ℝ ↦ M i)

/-- `opNormSym` is continuous on `Matrix ι ι ℝ`. -/
lemma continuous_opNormSym {ι : Type*} [Fintype ι] :
    Continuous (opNormSym : Matrix ι ι ℝ → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro A
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hsum : Tendsto (fun B : Matrix ι ι ℝ ↦ ∑ i : ι, ∑ j : ι, |B i j - A i j|) (𝓝 A) (𝓝 0) := by
    have hc : Continuous fun B : Matrix ι ι ℝ ↦ ∑ i : ι, ∑ j : ι, |B i j - A i j| :=
      continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_mat_apply i j).sub continuous_const).abs
    simpa using hc.tendsto A
  filter_upwards [hsum.eventually (Iio_mem_nhds hε)] with B hB
  rw [Real.dist_eq]
  have h1 : opNormSym B ≤ opNormSym A + opNormSym (B - A) := by
    have h := opNormSym_add_le A (B - A)
    rwa [add_sub_cancel] at h
  have h2 : opNormSym A ≤ opNormSym B + opNormSym (B - A) := by
    have h := opNormSym_add_le B (A - B)
    rw [add_sub_cancel, show A - B = -(B - A) by abel, opNormSym_neg] at h
    exact h
  have habs : |opNormSym B - opNormSym A| ≤ opNormSym (B - A) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hbound : opNormSym (B - A) ≤ ∑ i : ι, ∑ j : ι, |B i j - A i j| :=
    Real.iSup_le (fun x ↦ by
      have := abs_quad_le (B - A) x.1
      rwa [x.2, mul_one] at this)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  exact (habs.trans hbound).trans_lt hB

/-- Subadditivity of `opNormRect`. -/
private lemma opNormRect_add_le {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℝ) :
    opNormRect (A + B) ≤ opNormRect A + opNormRect B := by
  refine opNormRect_le _ (add_nonneg (opNormRect_nonneg A) (opNormRect_nonneg B)) fun x y hx hy ↦ ?_
  rw [add_mulVec, dotProduct_add]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_dot_le_opNormRect_of_unit A hx hy) (abs_dot_le_opNormRect_of_unit B hx hy))

/-- Negation invariance of `opNormRect`. -/
private lemma opNormRect_neg {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    opNormRect (-A) = opNormRect A := by
  unfold opNormRect
  simp only [neg_mulVec, dotProduct_neg, abs_neg]

/-- `opNormRect` is continuous on `Matrix α β ℝ`. -/
lemma continuous_opNormRect {α β : Type*} [Fintype α] [Fintype β] :
    Continuous (opNormRect : Matrix α β ℝ → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro A
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hsum : Tendsto (fun B : Matrix α β ℝ ↦ ∑ i : α, ∑ j : β, |B i j - A i j|) (𝓝 A) (𝓝 0) := by
    have hc : Continuous fun B : Matrix α β ℝ ↦ ∑ i : α, ∑ j : β, |B i j - A i j| :=
      continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_mat_apply i j).sub continuous_const).abs
    simpa using hc.tendsto A
  filter_upwards [hsum.eventually (Iio_mem_nhds hε)] with B hB
  rw [Real.dist_eq]
  have h1 : opNormRect B ≤ opNormRect A + opNormRect (B - A) := by
    have h := opNormRect_add_le A (B - A)
    rwa [add_sub_cancel] at h
  have h2 : opNormRect A ≤ opNormRect B + opNormRect (B - A) := by
    have h := opNormRect_add_le B (A - B)
    rw [add_sub_cancel, show A - B = -(B - A) by abel, opNormRect_neg] at h
    exact h
  have habs : |opNormRect B - opNormRect A| ≤ opNormRect (B - A) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hbound : opNormRect (B - A) ≤ ∑ i : α, ∑ j : β, |B i j - A i j| :=
    opNormRect_le _ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      fun x y hx hy ↦ abs_dot_mulVec_le_sum (B - A) hx hy
  exact (habs.trans hbound).trans_lt hB

/-- Continuity of `X ↦ Gblk s (G.truth n X) U V` in the design matrix `X`. -/
private lemma continuous_Gblk_design (s : Scales) (G : GaussProblem) (n : ℕ)
    (U V : Finset (Fin (G.p n))) :
    Continuous fun X : Matrix (Fin n) (Fin (G.p n)) ℝ ↦ Truth.Gblk s (G.truth n X) U V := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have heq : (fun X : Matrix (Fin n) (Fin (G.p n)) ℝ ↦ Truth.Gblk s (G.truth n X) U V i j) =
      fun X ↦ (1 / ((n : ℝ) * s.σ ^ 2)) * ∑ k : Fin n, X k i.1 * X k j.1 := by
    funext X
    simp [Truth.Gblk, Truth.G, GaussProblem.truth, Matrix.mul_apply]
  rw [heq]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
    (continuous_mat_apply k i.1).mul (continuous_mat_apply k j.1))

/-- `designEventMeas s B G n` is Borel measurable for every `n`. -/
lemma measurableSet_designEventMeas (s : Scales) (B : ℝ) (G : GaussProblem) (n : ℕ) :
    MeasurableSet (designEventMeas s B G n) := by
  have h1 : MeasurableSet {X : Matrix (Fin n) (Fin (G.p n)) ℝ |
      ∀ U : Finset (Fin (G.p n)), U.card ≤ designD G n →
        opNormSym (Truth.Gblk s (G.truth n X) U U - s.τx ^ 2 • (1 : Matrix U U ℝ)) ≤
          designDelta s G n} := by
    have heq : {X : Matrix (Fin n) (Fin (G.p n)) ℝ |
        ∀ U : Finset (Fin (G.p n)), U.card ≤ designD G n →
          opNormSym (Truth.Gblk s (G.truth n X) U U - s.τx ^ 2 • (1 : Matrix U U ℝ)) ≤
            designDelta s G n} =
        ⋂ U : Finset (Fin (G.p n)), ⋂ (_ : U.card ≤ designD G n),
          {X | opNormSym (Truth.Gblk s (G.truth n X) U U - s.τx ^ 2 • (1 : Matrix U U ℝ)) ≤
            designDelta s G n} := by
      ext X; simp
    rw [heq]
    refine MeasurableSet.iInter fun U ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hc : Continuous fun X : Matrix (Fin n) (Fin (G.p n)) ℝ ↦
        opNormSym (Truth.Gblk s (G.truth n X) U U - s.τx ^ 2 • (1 : Matrix U U ℝ)) :=
      continuous_opNormSym.comp ((continuous_Gblk_design s G n U U).sub continuous_const)
    exact measurableSet_le hc.measurable measurable_const
  have h2 : MeasurableSet {X : Matrix (Fin n) (Fin (G.p n)) ℝ |
      opNormSym (Truth.Gblk s (G.truth n X) (G.S0 n) (G.S0 n) -
          s.τx ^ 2 • (1 : Matrix (G.S0 n) (G.S0 n) ℝ)) ≤
        4 * s.τx ^ 2 *
          (√(Real.log (2 * (9 : ℝ) ^ G.s0 n * n) / n) +
            Real.log (2 * (9 : ℝ) ^ G.s0 n * n) / n)} := by
    have hc : Continuous fun X : Matrix (Fin n) (Fin (G.p n)) ℝ ↦
        opNormSym (Truth.Gblk s (G.truth n X) (G.S0 n) (G.S0 n) -
          s.τx ^ 2 • (1 : Matrix (G.S0 n) (G.S0 n) ℝ)) :=
      continuous_opNormSym.comp
        ((continuous_Gblk_design s G n (G.S0 n) (G.S0 n)).sub continuous_const)
    exact measurableSet_le hc.measurable measurable_const
  have h3 : MeasurableSet {X : Matrix (Fin n) (Fin (G.p n)) ℝ |
      ∀ j ∉ G.S0 n, measScoreBias s (G.β0 n) X j ^ 2 ≤
        4 * s.τx ^ 2 * measQStar s (G.β0 n) (colSubmatrix X (G.S0 n)) *
          Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n))} := by
    have heq : {X : Matrix (Fin n) (Fin (G.p n)) ℝ |
        ∀ j ∉ G.S0 n, measScoreBias s (G.β0 n) X j ^ 2 ≤
          4 * s.τx ^ 2 * measQStar s (G.β0 n) (colSubmatrix X (G.S0 n)) *
            Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n))} =
        ⋂ j : Fin (G.p n), ⋂ (_ : j ∉ G.S0 n),
          {X | measScoreBias s (G.β0 n) X j ^ 2 ≤
            4 * s.τx ^ 2 * measQStar s (G.β0 n) (colSubmatrix X (G.S0 n)) *
              Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n))} := by
      ext X; simp
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hL : Measurable fun X : Matrix (Fin n) (Fin (G.p n)) ℝ ↦
        measScoreBias s (G.β0 n) X j ^ 2 :=
      (measurable_measScoreBias s (G.β0 n) j).pow_const 2
    have hR : Measurable fun X : Matrix (Fin n) (Fin (G.p n)) ℝ ↦
        4 * s.τx ^ 2 * measQStar s (G.β0 n) (colSubmatrix X (G.S0 n)) *
          Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) :=
      (((measurable_measQStar s (G.β0 n)).comp (measurable_colSubmatrix (G.S0 n))).const_mul _).mul
        measurable_const
    exact measurableSet_le hL hR
  have h4 : MeasurableSet {X : Matrix (Fin n) (Fin (G.p n)) ℝ |
      ∀ A : Finset (Fin (G.p n)), Disjoint A (G.S0 n) → 1 ≤ A.card → A.card ≤ G.sbar n →
        opNormRect (Truth.Gblk s (G.truth n X) (G.S0 n) A) ^ 2 ≤
          56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * G.ρ n} := by
    have heq : {X : Matrix (Fin n) (Fin (G.p n)) ℝ |
        ∀ A : Finset (Fin (G.p n)), Disjoint A (G.S0 n) → 1 ≤ A.card → A.card ≤ G.sbar n →
          opNormRect (Truth.Gblk s (G.truth n X) (G.S0 n) A) ^ 2 ≤
            56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * G.ρ n} =
        ⋂ A : Finset (Fin (G.p n)), ⋂ (_ : Disjoint A (G.S0 n)),
          ⋂ (_ : 1 ≤ A.card), ⋂ (_ : A.card ≤ G.sbar n),
            {X | opNormRect (Truth.Gblk s (G.truth n X) (G.S0 n) A) ^ 2 ≤
              56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * G.ρ n} := by
      ext X; simp
    rw [heq]
    refine MeasurableSet.iInter fun A ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hc : Continuous fun X : Matrix (Fin n) (Fin (G.p n)) ℝ ↦
        opNormRect (Truth.Gblk s (G.truth n X) (G.S0 n) A) ^ 2 :=
      (continuous_opNormRect.comp (continuous_Gblk_design s G n (G.S0 n) A)).pow 2
    exact measurableSet_le hc.measurable measurable_const
  have h5 : MeasurableSet {X : Matrix (Fin n) (Fin (G.p n)) ℝ |
      s.calErr (G.truth n X) ≤
        11 * s.τx ^ 2 * B *
          √(((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) / n)} := by
    have hc : Continuous fun X : Matrix (Fin n) (Fin (G.p n)) ℝ ↦ s.calErr (G.truth n X) := by
      have heq : (fun X : Matrix (Fin n) (Fin (G.p n)) ℝ ↦ s.calErr (G.truth n X)) =
          fun X ↦ √(sqNorm ((Truth.Gblk s (G.truth n X) (G.S0 n) (G.S0 n) -
            s.τx ^ 2 • (1 : Matrix (G.S0 n) (G.S0 n) ℝ)) *ᵥ restr (G.S0 n) (G.β0 n))) := rfl
      rw [heq]
      refine Real.continuous_sqrt.comp (continuous_sqNorm.comp ?_)
      refine continuous_pi fun i ↦ ?_
      change Continuous fun X : Matrix (Fin n) (Fin (G.p n)) ℝ ↦
        ∑ j : G.S0 n, (Truth.Gblk s (G.truth n X) (G.S0 n) (G.S0 n) -
          s.τx ^ 2 • (1 : Matrix (G.S0 n) (G.S0 n) ℝ)) i j * restr (G.S0 n) (G.β0 n) j
      refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
      exact ((continuous_mat_apply i j).comp
        ((continuous_Gblk_design s G n (G.S0 n) (G.S0 n)).sub continuous_const)).mul
          continuous_const
    exact measurableSet_le hc.measurable measurable_const
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

end DesignMeas

/-! ### The design event `𝒟_n = gaussianEvent s B G n` and its probability -/

section GaussianEvent

/-- The Borel design event `𝒟_n` of Corollary `cor:gaussian` (`main.tex`, line 6173):
the intersection of the Borel design event `designEventMeas` with the score-bias profile event
`profileEvent`. By `gaussianEvent_eq_inter`, it agrees identically with
`designEvent s B G n ∩ profileEvent s n (G.β0 n)` for all large `n`. -/
noncomputable def gaussianEvent (s : Scales) (B : ℝ) (G : GaussProblem) (n : ℕ) :
    Set (Matrix (Fin n) (Fin (G.p n)) ℝ) :=
  designEventMeas s B G n ∩ profileEvent s n (G.β0 n)

/-- `gaussianEvent s B G n` is Borel measurable for every `n`. -/
lemma measurableSet_gaussianEvent (s : Scales) (B : ℝ) (G : GaussProblem) (n : ℕ) :
    MeasurableSet (gaussianEvent s B G n) :=
  (measurableSet_designEventMeas s B G n).inter (measurableSet_profileEvent s n (G.β0 n))

/-- For all large `n`, `gaussianEvent s B G n = designEvent s B G n ∩ profileEvent s n (G.β0 n)`. -/
lemma gaussianEvent_eq_inter {s : Scales} {B CR : ℝ} {G : GaussProblem}
    (hSet : G.Setting) (hC1 : G.C1 B) (hG1 : G.G1 CR) (hG3 : G.G3) :
    ∀ᶠ n in atTop, gaussianEvent s B G n = designEvent s B G n ∩ profileEvent s n (G.β0 n) := by
  filter_upwards [designEvent_eq_meas (s := s) hSet hC1 hG1 hG3] with n heq
  simp only [gaussianEvent, heq]

/-- Elementary bound: `log y ≤ 4 √(√y)` for `y > 0`. -/
private lemma log_le_four_mul_sqrt_sqrt {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 4 * √(√y) := by
  set t := √(√y)
  have ht : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hy)
  have ht4 : t ^ 4 = y := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (√y) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg y)]
      _ = y := Real.sq_sqrt hy.le
  have hlog : Real.log y = 4 * Real.log t := by
    rw [← ht4, Real.log_pow]; push_cast; ring
  have h1 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht
  linarith

/-- Probability bound on `(gaussianEvent s B G n)ᶜ` and `P{X₀ ∈ 𝒟_n} → 1` (`main.tex`, lines
6175--6176), discharging `GordonBounds` via `gordonBounds_holds`. -/
lemma gaussianEvent_prob_tendsto {s : Scales} {B CR : ℝ} {G : GaussProblem}
    (hSet : G.Setting) (hC1 : G.C1 B) (hG1 : G.G1 CR) (hG3 : G.G3) :
    (∀ᶠ n in atTop,
      (designLaw s n (G.p n) (gaussianEvent s B G n)ᶜ).toReal ≤
        5 * (1 / Real.log n + 1 / ((G.p n : ℝ) - G.s0 n)) +
          89 * Real.log (Real.log ((G.p n : ℝ) - G.s0 n)) /
            √(Real.log ((G.p n : ℝ) - G.s0 n))) ∧
    Tendsto (fun n ↦ designLaw s n (G.p n) (gaussianEvent s B G n)ᶜ) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ designLaw s n (G.p n) (gaussianEvent s B G n)) atTop (𝓝 1) := by
  have hp_sub : Tendsto (fun n ↦ (G.p n : ℝ) - G.s0 n) atTop atTop :=
    ((gaussian_rates_a hSet hG1 hG3).1 (fun _ ↦ 0)).1.2
  have hm3 : ∀ᶠ n in atTop, 3 ≤ G.p n - G.s0 n := by
    filter_upwards [hp_sub.eventually_ge_atTop 3, hSet] with n hm ⟨_, h2, h3, _⟩
    have hle : G.s0 n ≤ G.p n := le_of_lt (lt_of_le_of_lt h2 h3)
    have : (3 : ℝ) ≤ ((G.p n - G.s0 n : ℕ) : ℝ) := by rwa [Nat.cast_sub hle]
    exact_mod_cast this
  have hprob_ev : ∀ᶠ n in atTop,
      (designLaw s n (G.p n) (gaussianEvent s B G n)ᶜ).toReal ≤
        5 * (1 / Real.log n + 1 / ((G.p n : ℝ) - G.s0 n)) +
          89 * Real.log (Real.log ((G.p n : ℝ) - G.s0 n)) /
            √(Real.log ((G.p n : ℝ) - G.s0 n)) := by
    filter_upwards [eventually_ge_atTop 1, hm3, gaussianEvent_eq_inter (s := s) hSet hC1 hG1 hG3,
      design_prob gordonBounds_holds (s := s) hSet hC1 hG1 hG3] with n hn h3 heq hdes
    have hprof := scoreBias_profile s (by omega : 0 < n) (G.β0 n) h3
    set μ := designLaw s n (G.p n)
    have hsub : (gaussianEvent s B G n)ᶜ =
        (designEvent s B G n)ᶜ ∪ (profileEvent s n (G.β0 n))ᶜ := by
      rw [heq, Set.compl_inter]
    have hunion : μ (gaussianEvent s B G n)ᶜ ≤
        μ (designEvent s B G n)ᶜ + μ (profileEvent s n (G.β0 n))ᶜ := by
      rw [hsub]; exact measure_union_le _ _
    have htoReal : (μ (gaussianEvent s B G n)ᶜ).toReal ≤
        (μ (designEvent s B G n)ᶜ).toReal + (μ (profileEvent s n (G.β0 n))ᶜ).toReal := by
      have h1 := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)).mpr hunion
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1
    exact htoReal.trans (add_le_add hdes hprof)
  have hrhs : Tendsto (fun n : ℕ ↦
      5 * (1 / Real.log n + 1 / ((G.p n : ℝ) - G.s0 n)) +
        89 * Real.log (Real.log ((G.p n : ℝ) - G.s0 n)) /
          √(Real.log ((G.p n : ℝ) - G.s0 n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n ↦ 1 / ((G.p n : ℝ) - G.s0 n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hp_sub
    have hlogm : Tendsto (fun n ↦ Real.log ((G.p n : ℝ) - G.s0 n)) atTop atTop :=
      Real.tendsto_log_atTop.comp hp_sub
    have h3 : Tendsto (fun n ↦ Real.log (Real.log ((G.p n : ℝ) - G.s0 n)) /
        √(Real.log ((G.p n : ℝ) - G.s0 n))) atTop (𝓝 0) := by
      have h4 : Tendsto (fun n ↦ 4 / √(√(Real.log ((G.p n : ℝ) - G.s0 n)))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hlogm))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
      · filter_upwards [hlogm.eventually_ge_atTop 1] with n hL
        have : 0 ≤ Real.log (Real.log ((G.p n : ℝ) - G.s0 n)) := Real.log_nonneg hL
        positivity
      · filter_upwards [hlogm.eventually_gt_atTop 0] with n hL
        set y := Real.log ((G.p n : ℝ) - G.s0 n)
        have hsy : 0 < √y := Real.sqrt_pos.mpr hL
        have hssy : 0 < √(√y) := Real.sqrt_pos.mpr hsy
        have hmul : √(√y) * √(√y) = √y := Real.mul_self_sqrt hsy.le
        calc Real.log y / √y ≤ (4 * √(√y)) / √y :=
              div_le_div_of_nonneg_right (log_le_four_mul_sqrt_sqrt hL) hsy.le
          _ = 4 / √(√y) := by rw [div_eq_div_iff hsy.ne' hssy.ne']; nlinarith [hmul]
    have h3' : Tendsto (fun n ↦ 89 * Real.log (Real.log ((G.p n : ℝ) - G.s0 n)) /
        √(Real.log ((G.p n : ℝ) - G.s0 n))) atTop (𝓝 0) := by
      simpa [mul_div_assoc] using h3.const_mul (89 : ℝ)
    simpa using ((h1.add h2).const_mul (5 : ℝ)).add h3'
  have hcompl_real : Tendsto (fun n ↦ (designLaw s n (G.p n) (gaussianEvent s B G n)ᶜ).toReal)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hprob_ev
  have hcompl : Tendsto (fun n ↦ designLaw s n (G.p n) (gaussianEvent s B G n)ᶜ)
      atTop (𝓝 0) := by
    have hof : Tendsto (fun n ↦ ENNReal.ofReal
        (designLaw s n (G.p n) (gaussianEvent s B G n)ᶜ).toReal) atTop (𝓝 0) := by
      simpa [ENNReal.ofReal_zero, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hcompl_real
    refine hof.congr fun n ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hprob1 : Tendsto (fun n ↦ designLaw s n (G.p n) (gaussianEvent s B G n)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n ↦ (1 : ENNReal) - designLaw s n (G.p n) (gaussianEvent s B G n)ᶜ)
        atTop (𝓝 (1 - 0)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds hcompl (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    have hm := measurableSet_gaussianEvent s B G n
    have h := prob_compl_eq_one_sub (μ := designLaw s n (G.p n)) hm
    have hle : designLaw s n (G.p n) (gaussianEvent s B G n)ᶜ ≤ 1 := prob_le_one
    rw [h, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  exact ⟨hprob_ev, hcompl, hprob1⟩

end GaussianEvent

/-! ### Measurability of the posterior and Fubini transfer to the joint law -/

section JointTransfer

/-- For fixed `n`, `β0`, `T`, the coefficient integral `m_T(Y, Z)` is a continuous function of
`(X₀, ε, E)`. -/
private lemma continuous_m_joint (s : Scales) {n p : ℕ} (β0 : Fin p → ℝ) (T : Finset (Fin p)) :
    Continuous fun z : Matrix (Fin n) (Fin p) ℝ × Noise n p ↦
      s.m (s.data ⟨z.1, β0⟩ z.2) T := by
  by_cases hn : n = 0
  · subst hn
    have hconst : (fun z : Matrix (Fin 0) (Fin p) ℝ × Noise 0 p ↦
        s.m (s.data ⟨z.1, β0⟩ z.2) T) = fun _ ↦ ∫ _ : T → ℝ, (1 : ℝ) := by
      funext z; simp [Scales.m]
    rw [hconst]
    exact continuous_const
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have : FirstCountableTopology (Matrix (Fin n) (Fin p) ℝ) :=
      inferInstanceAs (FirstCountableTopology (Fin n → Fin p → ℝ))
    set c : ℝ := 1 / (2 * s.σ ^ 2 * s.τβ ^ 2)
    have hc : 0 < c := by have := s.σ_pos; have := s.τβ_pos; positivity
    have hF_cont : ∀ b : T → ℝ, Continuous fun z : Matrix (Fin n) (Fin p) ℝ × Noise n p ↦
        Real.exp (-((n : ℝ) * s.J (s.data ⟨z.1, β0⟩ z.2) T b)) := by
      intro b
      have hY : ∀ i : Fin n, Continuous fun z : Matrix (Fin n) (Fin p) ℝ × Noise n p ↦
          (s.data ⟨z.1, β0⟩ z.2).Y i := fun i ↦ by
        simp only [Scales.data, mulVec, dotProduct]
        exact (continuous_finsetSum Finset.univ fun j _ ↦
          ((continuous_mat_apply i j).comp continuous_fst).mul continuous_const).add
          (continuous_const.mul ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))
      have hZ : ∀ (i : Fin n) (j : Fin p),
          Continuous fun z : Matrix (Fin n) (Fin p) ℝ × Noise n p ↦
            (s.data ⟨z.1, β0⟩ z.2).Z i j := fun i j ↦ by
        simp only [Scales.data]
        have hXij : Continuous fun z : Matrix (Fin n) (Fin p) ℝ × Noise n p ↦ z.1 i j :=
          (continuous_mat_apply i j).comp continuous_fst
        have hEij : Continuous fun z : Matrix (Fin n) (Fin p) ℝ × Noise n p ↦ z.2.2 i j :=
          (continuous_mat_apply i j).comp (continuous_snd.comp continuous_snd)
        exact hXij.add (continuous_const.mul hEij)
      have hres : Continuous fun z : Matrix (Fin n) (Fin p) ℝ × Noise n p ↦
          sqNorm (s.resid (s.data ⟨z.1, β0⟩ z.2) T b) := by
        unfold sqNorm Scales.resid
        refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
        exact ((hY i).sub (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
          (hZ i j.1).mul continuous_const))).pow 2
      unfold Scales.J
      refine Real.continuous_exp.comp (Continuous.neg (continuous_const.mul ?_))
      exact (continuous_const.add (hres.div_const _)).add continuous_const
    refine MeasureTheory.continuous_of_dominated
      (bound := fun b : T → ℝ ↦ Real.exp (-c * sqNorm b)) ?_ ?_
      (integrable_exp_neg_mul_sqNorm (ι := T) hc) (ae_of_all _ fun b ↦ hF_cont b)
    · intro z
      exact (s.measurable_exp_neg_J (s.data ⟨z.1, β0⟩ z.2) T).aestronglyMeasurable
    · intro z
      refine ae_of_all _ fun b ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have h1 := s.sqNorm_div_le_n_mul_J (s.data ⟨z.1, β0⟩ z.2) T hn_pos b
      have h2 : -c * sqNorm b = -(sqNorm b / (2 * s.σ ^ 2 * s.τβ ^ 2)) := by simp only [c]; ring
      linarith

/-- The support posterior `Π(S₀ | Y, Z, 𝒞)` is Borel measurable as a function of `(X₀, ε, E)`. -/
lemma measurable_posterior_joint (s : Scales) (G : GaussProblem) (n : ℕ) :
    Measurable fun z : Matrix (Fin n) (Fin (G.p n)) ℝ × Noise n (G.p n) ↦
      s.posterior (s.data (G.truth n z.1) z.2) (G.πn n)
        (capClass (G.p n) (G.sbar n)) (G.S0 n) := by
  have hw : ∀ T : Finset (Fin (G.p n)),
      Measurable fun z : Matrix (Fin n) (Fin (G.p n)) ℝ × Noise n (G.p n) ↦
        s.weight (s.data (G.truth n z.1) z.2) (G.πn n) T := fun T ↦
    ((continuous_m_joint s (G.β0 n) T).measurable).const_mul _
  unfold Scales.posterior
  by_cases hS : G.S0 n ∈ capClass (G.p n) (G.sbar n)
  · simp only [hS, ↓reduceIte]
    exact (hw (G.S0 n)).div (Finset.measurable_sum _ fun T _ ↦ hw T)
  · simp only [hS, ↓reduceIte]
    exact measurable_const

/-- The joint bad event `{Π(S₀ | Y, Z, 𝒞) < 1 - δ}` is Borel measurable in `(X₀, ε, E)`. -/
lemma measurableSet_badJoint (s : Scales) (G : GaussProblem) (δ : ℝ) (n : ℕ) :
    MeasurableSet {z : Matrix (Fin n) (Fin (G.p n)) ℝ × Noise n (G.p n) |
      s.posterior (s.data (G.truth n z.1) z.2) (G.πn n)
        (capClass (G.p n) (G.sbar n)) (G.S0 n) < 1 - δ} :=
  measurableSet_lt (measurable_posterior_joint s G n) measurable_const

/-- Conditioning on the design (`main.tex`, lines 6177--6186 and 6236--6237): if `𝒟_n` are Borel
design events with `P{X₀ ∉ 𝒟_n} → 0` such that every deterministic design sequence `X` eventually in
`𝒟_n` satisfies `P₀{Π(S₀ | Y, Z, 𝒞) < 1 - δ} → 0`, then under the joint product law of `(X₀, ε, E)`,
`P{Π(S₀ | Y, Z, 𝒞) < 1 - δ} → 0`. -/
theorem tendsto_joint_prob_zero_of_designEvent (s : Scales) (G : GaussProblem)
    (𝒟 : ∀ n, Set (Matrix (Fin n) (Fin (G.p n)) ℝ))
    (h𝒟_meas : ∀ n, MeasurableSet (𝒟 n))
    (h𝒟_compl : Tendsto (fun n ↦ designLaw s n (G.p n) (𝒟 n)ᶜ) atTop (𝓝 0))
    (δ : ℝ)
    (hdet : ∀ X : ∀ n, Matrix (Fin n) (Fin (G.p n)) ℝ,
      (∀ᶠ n in atTop, X n ∈ 𝒟 n) →
      Tendsto (fun n ↦ noiseLaw n (G.p n)
        {ω | s.posterior (s.data ((G.toProblem X).θ n) ω) ((G.toProblem X).πn n)
          (capClass ((G.toProblem X).p n) ((G.toProblem X).sbar n))
          ((G.toProblem X).θ n).supp < 1 - δ}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((designLaw s n (G.p n)).prod (noiseLaw n (G.p n)))
      {z | s.posterior (s.data (G.truth n z.1) z.2) (G.πn n)
        (capClass (G.p n) (G.sbar n)) (G.S0 n) < 1 - δ}) atTop (𝓝 0) := by
  let h : ∀ n, Matrix (Fin n) (Fin (G.p n)) ℝ → ENNReal := fun n x ↦
    noiseLaw n (G.p n) {ω | s.posterior (s.data (G.truth n x) ω) (G.πn n)
      (capClass (G.p n) (G.sbar n)) (G.S0 n) < 1 - δ}
  let S : ℕ → ENNReal := fun n ↦ sSup (h n '' 𝒟 n)
  -- For every `n`, Tonelli gives `P(bad) ≤ P(X₀ ∉ 𝒟_n) + S n`
  have htonelli : ∀ n, ((designLaw s n (G.p n)).prod (noiseLaw n (G.p n)))
      {z | s.posterior (s.data (G.truth n z.1) z.2) (G.πn n)
        (capClass (G.p n) (G.sbar n)) (G.S0 n) < 1 - δ} ≤
      designLaw s n (G.p n) (𝒟 n)ᶜ + S n := by
    intro n
    rw [Measure.prod_apply (measurableSet_badJoint s G δ n)]
    have hpt : ∀ x : Matrix (Fin n) (Fin (G.p n)) ℝ,
        h n x ≤ (𝒟 n)ᶜ.indicator (1 : Matrix (Fin n) (Fin (G.p n)) ℝ → ENNReal) x + S n := by
      intro x
      by_cases hx : x ∈ 𝒟 n
      · exact (le_sSup (Set.mem_image_of_mem (h n) hx)).trans le_add_self
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        exact (prob_le_one (μ := noiseLaw n (G.p n))).trans le_self_add
    calc ∫⁻ x, h n x ∂designLaw s n (G.p n)
        ≤ ∫⁻ x, ((𝒟 n)ᶜ.indicator (1 : Matrix (Fin n) (Fin (G.p n)) ℝ → ENNReal) x + S n)
            ∂designLaw s n (G.p n) :=
          lintegral_mono hpt
      _ = (∫⁻ x, (𝒟 n)ᶜ.indicator (1 : Matrix (Fin n) (Fin (G.p n)) ℝ → ENNReal) x
              ∂designLaw s n (G.p n)) +
            ∫⁻ _, S n ∂designLaw s n (G.p n) :=
          lintegral_add_right _ measurable_const
      _ = designLaw s n (G.p n) (𝒟 n)ᶜ + S n := by
          rw [lintegral_indicator_one (h𝒟_meas n).compl, lintegral_const, measure_univ, mul_one]
  -- Choose a near-worst design sequence `X n ∈ 𝒟 n` whenever `𝒟 n` is nonempty
  have hne : ∀ᶠ n in atTop, (𝒟 n).Nonempty := by
    filter_upwards [h𝒟_compl.eventually (Iio_mem_nhds (zero_lt_one : (0 : ENNReal) < 1))] with n hlt
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Set.compl_empty, measure_univ] at hlt
    exact lt_irrefl 1 hlt
  have hex : ∀ n, ∃ x : Matrix (Fin n) (Fin (G.p n)) ℝ,
      (𝒟 n).Nonempty → x ∈ 𝒟 n ∧ S n ≤ h n x + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    by_cases hne_n : (𝒟 n).Nonempty
    · by_cases hS0 : S n = 0
      · obtain ⟨x, hx⟩ := hne_n
        exact ⟨x, fun _ ↦ ⟨hx, by rw [hS0]; exact zero_le⟩⟩
      · have hS_le1 : S n ≤ 1 :=
          sSup_le fun y hy ↦ by
            rcases hy with ⟨x, _, rfl⟩
            exact prob_le_one
        have hS_ne_top : S n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hS_le1
        have hε_pos : (0 : ENNReal) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
          ENNReal.ofReal_pos.mpr (by positivity)
        have hlt : S n - ENNReal.ofReal (1 / ((n : ℝ) + 1)) < S n :=
          ENNReal.sub_lt_self hS_ne_top hS0 hε_pos.ne'
        obtain ⟨y, ⟨x, hx, rfl⟩, hxy⟩ := lt_sSup_iff.mp hlt
        exact ⟨x, fun _ ↦ ⟨hx, tsub_le_iff_right.mp hxy.le⟩⟩
    · exact ⟨0, fun h ↦ absurd h hne_n⟩
  choose X hX using hex
  have hX_mem : ∀ᶠ n in atTop, X n ∈ 𝒟 n := hne.mono fun n hn ↦ (hX n hn).1
  have hS_le : ∀ᶠ n in atTop, S n ≤ h n (X n) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    hne.mono fun n hn ↦ (hX n hn).2
  have hhX : Tendsto (fun n ↦ h n (X n)) atTop (𝓝 0) := hdet X hX_mem
  have herr : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  have hS_lim : Tendsto S atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hhX.add herr) (Eventually.of_forall fun _ ↦ zero_le) hS_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h𝒟_compl.add hS_lim) (Eventually.of_forall fun _ ↦ zero_le)
    (Eventually.of_forall htonelli)

end JointTransfer

end BayesEIVR.AppI
