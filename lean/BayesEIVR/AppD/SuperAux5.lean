import BayesEIVR.AppD.SuperAux4
import BayesEIVR.AppD.Super

/-!
# Size of the realized score bias: a measurable version of the fitted true support

Paper: Appendix D (`app:supermodels`), before Lemma `appD:lem:leak` ("`b̂_{S₀}` (a Borel selection
of the compact minimizer set)") and its proof, which conditions on `(ε, E_{S₀})`.

The chosen minimizer `bhat` is defined by choice and need not be measurable. The proof of
`appD:lem:leak` only needs a measurable function of the noise that equals `b̂_{S₀}` where the
global minimizer of `J_{S₀}` is unique (on the event `𝓔_L`). It is constructed explicitly:
`leakPt S` enumerates the rational points of `ℝ^S` (`leakPt_dense`), `leakInf` is
`inf_m J_S(q_m)` (equal to `min J_S`, `leakInf_eq`), `leakSel k` is the first `q_m` with
`J_S(q_m) < inf + 1/(k + 1)`, and `leakMin = lim_k leakSel k` (`limUnder`). Then `leakMin` is
measurable (`measurable_leakMin`), equals the unique minimizer (`leakMin_eq`, by compactness of
the sublevel sets, `leak_tendsto`), and depends on the noise only through `J_S`
(`leakMin_congr`), hence only through `(ε, E_S)`. The vector `Z_S{∇²J_S(b)}⁻¹b` at `b = leakMin`
is `leakV`, measurable and a function of `(ε, E_S)` (`measurable_leakV`, `leakV_congr`).
-/

open MeasureTheory Matrix Filter Topology

namespace BayesEIVR

section Enum

variable {p : ℕ}

/-- A surjective enumeration `ℕ → ℚ^S` of the rational points.
Used in the proof of Lemma `appD:lem:leak`. -/
noncomputable def leakEnum (S : Finset (Fin p)) : ℕ → (S → ℚ) :=
  Classical.choose (exists_surjective_nat (S → ℚ))

lemma leakEnum_surj (S : Finset (Fin p)) : Function.Surjective (leakEnum S) :=
  Classical.choose_spec (exists_surjective_nat (S → ℚ))

/-- The rational points `q_m ∈ ℝ^S`.
Used in the proof of Lemma `appD:lem:leak`. -/
noncomputable def leakPt (S : Finset (Fin p)) (m : ℕ) : S → ℝ := fun l ↦ (leakEnum S m l : ℝ)

/-- The rational points are dense in `ℝ^S`. -/
lemma leakPt_dense (S : Finset (Fin p)) : DenseRange (leakPt S) := by
  have h : DenseRange (fun x : S → ℚ ↦ fun l ↦ (x l : ℝ)) :=
    DenseRange.piMap fun _ ↦ Rat.denseRange_cast
  unfold DenseRange at h ⊢
  have e : leakPt S = (fun x : S → ℚ ↦ fun l ↦ (x l : ℝ)) ∘ leakEnum S := rfl
  rw [e, (leakEnum_surj S).range_comp]
  exact h

end Enum

namespace Scales

variable (s : Scales) {n p : ℕ}

/-- `inf_m J_S(q_m) = min J_S` over the dense rational points. -/
lemma leakInf_eq (hn : 0 < n) (D : Data n p) (S : Finset (Fin p)) :
    ⨅ m, s.J D S (leakPt S m) = s.minJ D S := by
  obtain ⟨b0, hb0⟩ := s.exists_minimizer D S hn
  have hJ0 := (s.isMinimizer_iff D S b0).mp hb0
  have hbdd : BddBelow (Set.range fun m ↦ s.J D S (leakPt S m)) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact s.J_nonneg D S _⟩
  refine le_antisymm ?_ (le_ciInf fun m ↦ hJ0 ▸ hb0 _)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hcont := (s.contDiff_J D S hn).continuous
  have hU : IsOpen {b | s.J D S b < s.minJ D S + ε} := isOpen_lt hcont continuous_const
  have hb0U : b0 ∈ {b | s.J D S b < s.minJ D S + ε} := by
    rw [Set.mem_ofPred_eq, hJ0]; linarith
  obtain ⟨m, hm⟩ := (leakPt_dense S).exists_mem_open hU ⟨b0, hb0U⟩
  exact (ciInf_le hbdd m).trans_lt hm

lemma leak_coord_le {ι : Type*} [Fintype ι] (b : ι → ℝ) (l : ι) : |b l| ≤ √(sqNorm b) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ b j ^ 2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ l))

/-- Near-minimizers converge to a unique global minimizer: if `J_S(x_k) < min J_S + 1/(k + 1)`
and `b̂` is the unique global minimizer, then `x_k → b̂`.
Used in the proof of Lemma `appD:lem:leak`. -/
theorem leak_tendsto (hn : 0 < n) (D : Data n p) (S : Finset (Fin p)) {bh : S → ℝ}
    (hbh : s.IsMinimizer D S bh) (huniq : ∀ b, s.IsMinimizer D S b → b = bh)
    {x : ℕ → S → ℝ} (hx : ∀ k : ℕ, s.J D S (x k) < s.minJ D S + 1 / (k + 1)) :
    Tendsto x atTop (𝓝 bh) := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcont := (s.contDiff_J D S hn).continuous
  have hJb := (s.isMinimizer_iff D S bh).mp hbh
  set R2 := 2 * s.σ ^ 2 * s.τβ ^ 2 * (n * (s.minJ D S + 1)) with hR2
  have hsub : ∀ b, s.J D S b ≤ s.minJ D S + 1 → sqNorm b ≤ R2 := by
    intro b hb
    have h1 := s.sqNorm_div_le_n_mul_J D S hn b
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : n * s.J D S b ≤ n * (s.minJ D S + 1) := mul_le_mul_of_nonneg_left hb hn'.le
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * s.σ ^ 2 * s.τβ ^ 2)
    rw [hR2]; linarith
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set K := {b : S → ℝ | sqNorm b ≤ R2 ∧ δ ≤ dist b bh} with hK
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h1 : Continuous fun b : S → ℝ ↦ sqNorm b := by unfold sqNorm; fun_prop
      exact (isClosed_le h1 continuous_const).inter
        (isClosed_le continuous_const (continuous_id.dist continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : S → ℝ)) (r := √R2)).subset ?_
      intro b hb
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun l ↦ ?_
      rw [Real.norm_eq_abs]
      exact (leak_coord_le b l).trans (Real.sqrt_le_sqrt hb.1)
  have hxR : ∀ k, sqNorm (x k) ≤ R2 := by
    intro k
    refine hsub _ (le_of_lt (lt_of_lt_of_le (hx k) ?_))
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨0, fun k _ ↦ ?_⟩
    by_contra h
    have : x k ∈ K := ⟨hxR k, not_lt.mp h⟩
    rw [hKe] at this; exact this
  · obtain ⟨bs, hbsK, hbsmin⟩ := hKc.exists_isMinOn hKne hcont.continuousOn
    have hgt : s.minJ D S < s.J D S bs := by
      refine lt_of_le_of_ne (hJb ▸ hbh bs) fun h ↦ ?_
      have hmin : s.IsMinimizer D S bs := (s.isMinimizer_iff D S bs).mpr h.symm
      have := huniq bs hmin
      have h2 := hbsK.2
      rw [this, dist_self] at h2
      linarith
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    refine ⟨N, fun k hk ↦ ?_⟩
    by_contra h
    have hxK : x k ∈ K := ⟨hxR k, not_lt.mp h⟩
    have h1 := hbsmin hxK
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h3 := hx k
    have h1' : s.J D S bs ≤ s.J D S (x k) := h1
    linarith

end Scales

section Select

variable {p : ℕ} {S : Finset (Fin p)}

lemma leakSelF_exists (F : (S → ℝ) → ℝ) (k : ℕ) :
    ∃ m, F (leakPt S m) < (⨅ m, F (leakPt S m)) + 1 / ((k : ℝ) + 1) :=
  exists_lt_of_ciInf_lt (by have : 0 < 1 / ((k : ℝ) + 1) := by positivity
                            linarith)

/-- The first rational point `q_m` with `F(q_m) < inf_m F(q_m) + 1/(k + 1)`.
Used in the proof of Lemma `appD:lem:leak`. -/
noncomputable def leakSelF (F : (S → ℝ) → ℝ) (k : ℕ) : S → ℝ :=
  leakPt S (@Nat.find _ (fun _ ↦ Classical.propDecidable _) (leakSelF_exists F k))

lemma leakSelF_spec (F : (S → ℝ) → ℝ) (k : ℕ) :
    F (leakSelF F k) < (⨅ m, F (leakPt S m)) + 1 / ((k : ℝ) + 1) :=
  @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) (leakSelF_exists F k)

/-- The limit of the selected near-minimizers (`limUnder`).
Used in the proof of Lemma `appD:lem:leak`. -/
noncomputable def leakMinF (F : (S → ℝ) → ℝ) : S → ℝ := limUnder atTop (leakSelF F)

end Select

namespace Scales

variable (s : Scales) {n p : ℕ}

/-- The measurable version of `b̂_S`, as a function of the noise.
Used in the proof of Lemma `appD:lem:leak`. -/
noncomputable def leakMin (θ : Truth n p) (S : Finset (Fin p)) (ω : Noise n p) : S → ℝ :=
  leakMinF (s.J (s.data θ ω) S)

/-- The vector `Z_S{∇²J_S(b)}⁻¹b` at `b = leakMin`, as a function of the noise.
Used in the proof of Lemma `appD:lem:leak`. -/
noncomputable def leakV (θ : Truth n p) (S : Finset (Fin p)) (ω : Noise n p) : Fin n → ℝ :=
  fun i ↦ ∑ l : S, (s.data θ ω).Z i l *
    ((s.hess (s.data θ ω) S (s.leakMin θ S ω))⁻¹ *ᵥ s.leakMin θ S ω) l

lemma measurable_leakJ (θ : Truth n p) (S : Finset (Fin p)) (b : S → ℝ) :
    Measurable fun ω : Noise n p ↦ s.J (s.data θ ω) S b := by
  unfold Scales.J Scales.v Scales.resid sqNorm Scales.data
  fun_prop

lemma measurable_leakSel (θ : Truth n p) (S : Finset (Fin p)) (k : ℕ) :
    Measurable fun ω : Noise n p ↦ leakSelF (s.J (s.data θ ω) S) k := by
  classical
  have hInf : Measurable fun ω : Noise n p ↦ ⨅ m, s.J (s.data θ ω) S (leakPt S m) :=
    Measurable.iInf fun m ↦ s.measurable_leakJ θ S _
  have hm : ∀ m, MeasurableSet {ω : Noise n p | s.J (s.data θ ω) S (leakPt S m) <
      (⨅ m, s.J (s.data θ ω) S (leakPt S m)) + 1 / ((k : ℝ) + 1)} := fun m ↦
    measurableSet_lt (s.measurable_leakJ θ S _) (hInf.add measurable_const)
  have hf := measurable_find (fun ω ↦ leakSelF_exists (s.J (s.data θ ω) S) k) hm
  have e : (fun ω : Noise n p ↦ leakSelF (s.J (s.data θ ω) S) k) =
      leakPt S ∘ fun ω ↦ Nat.find (leakSelF_exists (s.J (s.data θ ω) S) k) := by
    funext ω
    simp only [leakSelF, Function.comp]
  rw [e]
  exact measurable_from_nat.comp hf

lemma measurable_leakMin (θ : Truth n p) (S : Finset (Fin p)) :
    Measurable (s.leakMin θ S) := by
  have h := StronglyMeasurable.limUnder (l := atTop)
    (fun k ↦ (s.measurable_leakSel θ S k).stronglyMeasurable)
  exact h.measurable

/-- `leakMin` is the unique global minimizer of `J_S` when there is one.

Used in the proof of Lemma `appD:lem:leak`.

Status: proved. -/
theorem leakMin_eq (hn : 0 < n) (θ : Truth n p) (S : Finset (Fin p)) (ω : Noise n p)
    {bh : S → ℝ} (hbh : s.IsMinimizer (s.data θ ω) S bh)
    (huniq : ∀ b, s.IsMinimizer (s.data θ ω) S b → b = bh) : s.leakMin θ S ω = bh := by
  refine Tendsto.limUnder_eq (s.leak_tendsto hn _ S hbh huniq fun k ↦ ?_)
  have := leakSelF_spec (s.J (s.data θ ω) S) k
  rwa [s.leakInf_eq hn] at this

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
