import BayesEIVR.AppA.OmitAux8

/-!
# Tools for the omission comparison, IX: the path integral

Paper: Appendix A, proof of Theorem `appA:thm:omit`: part (b) of the marginal-density
representation (the derivative of `log f_K`), part (d) of the profile path, and the path identity
`appA:eq:path`.

Along `d_t = (1 - t) d̂_S`, `t ↦ f_K(d_t)` is differentiable with
`(d/dt) log f_K(d_t) = n E_{ν_t}[d̂_Sᵀ∇_d J_U(·, d_t)]` (`hasDerivAt_omFK_path`, by differentiation
under the integral over the compact `K`). `path_bound` is `appA:eq:path` with the bound of
`score_bias` inserted: `log f_K(0) - log f_K(d̂_S) ≤ -nΘ_S + B‖d̂_S‖`,
`B = c₃|S|‖d̂_S‖ + c₄|S|‖L̃_O‖ + c₅(|S|²/n)‖H_{OS}‖_op + c₆`.

Departure. The path identity is proved as an inequality through `touch_le` (see `OmitAux8`).
-/

open MeasureTheory Set Filter Topology Matrix

namespace BayesEIVR

namespace Scales

variable {s : Scales} {n p : ℕ} {D : Data n p} {S U : Finset (Fin p)}
  {c : U → ℝ} {r lm lp M3 Bbar Cy Θ : ℝ} {bhU : U → ℝ}

lemma join_path (b : S → ℝ) (dh : Blk S U → ℝ) (t : ℝ) :
    join b ((1 - t) • dh) = join b dh + t • padD S (-dh) := by
  rw [← padD_smul, ← join_add_padD]
  congr 1
  ext j
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  ring

lemma padD_neg (dh : Blk S U → ℝ) : padD S (-dh) = -padD S dh := by
  have := padD_smul (S' := S) (S := U) (-1 : ℝ) dh
  simpa using this

/-- The derivative of the criterion along `d_t = (1 - t) d̂` at fixed `b`. -/
lemma hasDerivAt_J_path (hn : 0 < n) (b : S → ℝ) (dh : Blk S U → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ s.J D U (join b ((1 - τ) • dh)))
      (-(s.grad D U (join b ((1 - t) • dh)) ⬝ᵥ padD S dh)) t := by
  have h1 := s.hasDerivAt_J_line D U hn (join b dh) (padD S (-dh)) t
  simp_rw [← join_path] at h1
  rwa [padD_neg, dotProduct_neg] at h1

lemma continuous_join_path (dh : Blk S U → ℝ) :
    Continuous fun q : ℝ × (S → ℝ) ↦ join q.2 ((1 - q.1) • dh) :=
  continuous_join.comp
    (continuous_snd.prodMk ((continuous_const.sub continuous_fst).smul continuous_const))

/-- Part (b) of the marginal-density representation in the proof of `appA:thm:omit`, along the
path `d_t = (1 - t) d̂`: `(d/dt) f_K(d_t) = n ∫_K e^{-V(b, d_t)} d̂ᵀ∇_d J_U(b, d_t) db`. -/
lemma hasDerivAt_omFK_path (hn : 0 < n) (h : S ⊆ U) {r0 : ℝ} (dh : Blk S U → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ omFK s D h bhU r0 ((1 - t) • dh))
      (n * lcInt (eball (rS h bhU) r0) (s.Vs D U ((1 - t₀) • dh))
        (fun b ↦ s.grad D U (join b ((1 - t₀) • dh)) ⬝ᵥ padD S dh)) t₀ := by
  set K := eball (rS h bhU) r0 with hK
  have hKc : IsCompact K := isCompact_eball _ _
  have hKm := hKc.measurableSet
  set F : ℝ → (S → ℝ) → ℝ := fun t b ↦ Real.exp (-(n * s.J D U (join b ((1 - t) • dh))))
    with hF
  set F' : ℝ → (S → ℝ) → ℝ := fun t b ↦ Real.exp (-(n * s.J D U (join b ((1 - t) • dh))))
    * (n * (s.grad D U (join b ((1 - t) • dh)) ⬝ᵥ padD S dh)) with hF'
  have hjc := continuous_join_path (S := S) (U := U) dh
  have hFc : Continuous fun q : ℝ × (S → ℝ) ↦ F q.1 q.2 :=
    (continuous_const.mul ((s.continuous_J D U hn).comp hjc)).neg.rexp
  have hF'c : Continuous fun q : ℝ × (S → ℝ) ↦ F' q.1 q.2 :=
    hFc.mul (continuous_const.mul
      (((s.continuous_grad D U).comp hjc).dotProduct continuous_const))
  have hFt : ∀ t, Continuous (F t) := fun t ↦
    (continuous_const.mul ((s.continuous_J D U hn).comp (continuous_join_left _))).neg.rexp
  have hF't : ∀ t, Continuous (F' t) := fun t ↦
    (hFt t).mul (continuous_const.mul
      (((s.continuous_grad D U).comp (continuous_join_left _)).dotProduct continuous_const))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hKc).exists_bound_of_continuousOn
    (s := Icc (t₀ - 1) (t₀ + 1) ×ˢ K) hF'c.continuousOn
  have hderiv : ∀ (b : S → ℝ) (t : ℝ), HasDerivAt (fun τ ↦ F τ b) (F' t b) t := by
    intro b t
    have h0 : HasDerivAt (fun τ : ℝ ↦ -((n : ℝ) * s.J D U (join b ((1 - τ) • dh))))
        (-((n : ℝ) * -(s.grad D U (join b ((1 - t) • dh)) ⬝ᵥ padD S dh))) t :=
      ((hasDerivAt_J_path (s := s) (D := D) hn b dh t).const_mul (n : ℝ)).neg
    have h1 := h0.exp
    have e : F' t b = Real.exp (-((n : ℝ) * s.J D U (join b ((1 - t) • dh))))
        * -((n : ℝ) * -(s.grad D U (join b ((1 - t) • dh)) ⬝ᵥ padD S dh)) := by
      simp only [hF']; ring
    rw [e]
    exact h1
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict K)
    (F := F) (F' := F') (x₀ := t₀) (s := Ioo (t₀ - 1) (t₀ + 1)) (bound := fun _ ↦ C)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t ↦ (hFt t).aestronglyMeasurable)
    ((hFt t₀).continuousOn.integrableOn_compact hKc) (hF't t₀).aestronglyMeasurable
    ((ae_restrict_mem hKm).mono fun b hb t ht ↦
      hC (t, b) ⟨Ioo_subset_Icc_self ht, hb⟩)
    ((continuous_const (y := C)).continuousOn.integrableOn_compact hKc)
    (ae_of_all _ fun b t _ ↦ hderiv b t)
  have e1 : (fun t : ℝ ↦ omFK s D h bhU r0 ((1 - t) • dh))
      = fun t ↦ ∫ b in K, F t b := by
    funext t; rw [omFK_eq]
  have e2 : (n : ℝ) * lcInt K (s.Vs D U ((1 - t₀) • dh))
        (fun b ↦ s.grad D U (join b ((1 - t₀) • dh)) ⬝ᵥ padD S dh)
      = ∫ b in K, F' t₀ b := by
    unfold lcInt
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
    simp only [hF', Vs, Js]
    ring
  rw [e1, e2]
  exact key.2

namespace OmitHyp

variable (H : s.OmitHyp D U c r lm lp M3 Bbar Cy Θ bhU)
include H

/-- The path identity `appA:eq:path` of the proof of `appA:thm:omit` with the bound of the step
"Combining the pieces" inserted:
`log f_K(0) - log f_K(d̂_S) ≤ -nΘ_S + {c₃|S|δ + c₄|S|‖L̃_O‖ + c₅(|S|²/n)‖H_{OS}‖_op + c₆}δ`,
`δ = ‖d̂_S‖`. -/
lemma path_bound (hn : 0 < n) (hr : 0 < r) (h : S ⊆ U) {r0 : ℝ} (hr0 : 0 < r0)
    (hr08 : r0 ≤ r / 8) (hlm : 0 < lm) (hlmlp : lm ≤ lp) (hM3 : 0 ≤ M3) (hr01 : r0 ≤ 1)
    (hS : 1 ≤ S.card) (hSn : S.card ≤ n) (hε : M3 * r0 ≤ lm / 3)
    (hχ : 16 * (S.card : ℝ) ≤ n * lp * r0 ^ 2)
    (hT : NestedHyp.Tbd n S.card (lm / 4) lp r0 ≤ 1)
    (hα : omC10 s r lm lp M3 Bbar Cy * S.card ≤ lm / (2 * omVr s r Bbar) * n)
    (hδ : lp / lm * sqNorm (rD S bhU) ≤ (r0 / 4) ^ 2) {bS : S → ℝ}
    (hbS : s.IsMinimizer D S bS)
    (hx1 : sqNorm (pad U bS - bhU) ≤ lp / lm * sqNorm (rD S bhU)) :
    Real.log (omFK s D h bhU r0 0) - Real.log (omFK s D h bhU r0 (rD S bhU))
      ≤ (omitC3 s r lm lp M3 Bbar Cy * S.card * √(sqNorm (rD S bhU))
          + omitC4 s r lm lp M3 Bbar Cy * S.card * √(sqNorm (s.Ltilde D S U bS))
          + omitC5 s r lm lp M3 Bbar Cy * ((S.card : ℝ) ^ 2 / n)
            * opNormRect (blkOS h (s.H D U))
          + omitC6 s r lm lp M3 Bbar Cy) * √(sqNorm (rD S bhU))
        - n * (s.minJ D S - s.minJ D U) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlp : 0 < lp := lt_of_lt_of_le hlm hlmlp
  have h1le : 1 ≤ lp / lm := by rw [le_div_iff₀ hlm]; linarith
  set dh := rD S bhU with hdh
  set δ := √(sqNorm dh) with hδdef
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ2 : δ ^ 2 = sqNorm dh := Real.sq_sqrt (sqNorm_nonneg _)
  set K := eball (rS h bhU) r0 with hK
  have hKc : IsCompact K := isCompact_eball _ _
  have hbU : rS h bhU ∈ K := by
    rw [hK, mem_eball, sub_self]
    have : sqNorm (0 : S → ℝ) = 0 := by simp [sqNorm]
    rw [this]; positivity
  -- consequences of the smallness of `δ`
  have hsq : ∀ {x : ℝ}, 0 ≤ x → x ≤ lp / lm * δ ^ 2 → √x ≤ lp / lm * δ := by
    intro x _ hx
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have e : (lp / lm * δ) ^ 2 = lp / lm * δ ^ 2 + lp / lm * (lp / lm - 1) * δ ^ 2 := by ring
    have h0 : 0 ≤ lp / lm * (lp / lm - 1) * δ ^ 2 := by
      have := sub_nonneg.mpr h1le
      positivity
    linarith
  have hx1' : √(sqNorm (pad U bS - bhU)) ≤ lp / lm * δ :=
    hsq (sqNorm_nonneg _) (by rw [hδ2]; exact hx1)
  have hx1r : √(sqNorm (pad U bS - bhU)) ≤ r / 2 := by
    have h1 : √(sqNorm (pad U bS - bhU)) ≤ r0 / 4 :=
      (sqNorm_le_sq_iff (by linarith)).mp (hx1.trans hδ)
    linarith
  -- the functions of the path
  set φ : ℝ → ℝ := fun t ↦
    sInf ((fun b : S → ℝ ↦ (n : ℝ) * s.J D U (join b ((1 - t) • dh))) '' K) with hφ
  set G : ℝ → ℝ := fun t ↦ Real.log (omFK s D h bhU r0 ((1 - t) • dh)) with hG
  set Bd := (omitC3 s r lm lp M3 Bbar Cy * S.card * δ
      + omitC4 s r lm lp M3 Bbar Cy * S.card * √(sqNorm (s.Ltilde D S U bS))
      + omitC5 s r lm lp M3 Bbar Cy * ((S.card : ℝ) ^ 2 / n) * opNormRect (blkOS h (s.H D U))
      + omitC6 s r lm lp M3 Bbar Cy) * δ with hBd
  have hGd : ∀ t : ℝ, HasDerivAt G
      (n * lcMean K (s.Vs D U ((1 - t) • dh))
        (fun b ↦ s.grad D U (join b ((1 - t) • dh)) ⬝ᵥ padD S dh)) t := by
    intro t
    have h1 := (hasDerivAt_omFK_path (s := s) (D := D) (bhU := bhU) (r0 := r0) hn h dh t).log
      (omFK_pos hn h hr0 _).ne'
    convert h1 using 1
    unfold lcMean omFK
    ring
  have hφc : Continuous φ := by
    have hc : Continuous fun q : ℝ × (S → ℝ) ↦
        (n : ℝ) * s.J D U (join q.2 ((1 - q.1) • dh)) :=
      continuous_const.mul ((s.continuous_J D U hn).comp (continuous_join_path dh))
    exact hKc.continuous_sInf (f := fun (t : ℝ) (b : S → ℝ) ↦
      (n : ℝ) * s.J D U (join b ((1 - t) • dh))) hc
  have hψc : ContinuousOn (fun t ↦ G t + φ t) (Icc 0 1) :=
    ((continuous_iff_continuousAt.mpr fun t ↦ (hGd t).continuousAt).add hφc).continuousOn
  have hbdd : ∀ t : ℝ, BddBelow
      ((fun b : S → ℝ ↦ (n : ℝ) * s.J D U (join b ((1 - t) • dh))) '' K) := fun t ↦
    ⟨0, by rintro _ ⟨b, -, rfl⟩; exact mul_nonneg hn'.le (s.J_nonneg D U _)⟩
  -- the touching argument
  have htouch := touch_le (B := Bd) hψc fun t₀ ht₀ ↦ by
    set d := (1 - t₀) • dh with hd
    have hdd : sqNorm (d - dh) ≤ sqNorm dh := by
      have e : d - dh = (-t₀) • dh := by rw [hd]; module
      rw [e, sqNorm_smul]
      have : (-t₀) ^ 2 ≤ 1 := by nlinarith [ht₀.1, ht₀.2]
      nlinarith [sqNorm_nonneg dh]
    have hdprof : lp / lm * sqNorm (d - dh) ≤ (r0 / 4) ^ 2 :=
      (mul_le_mul_of_nonneg_left hdd (by positivity)).trans hδ
    obtain ⟨bs, P, hmin, hdist⟩ := H.exists_profile hn hr hlm hlmlp h hr0 hr08 hdprof
    have hbsK : bs ∈ K :=
      (sqNorm_le_sq_iff hr0.le).mpr (P.b_near.trans (by linarith))
    have hdδ : √(sqNorm d) ≤ δ := by
      rw [hd, sqrt_sqNorm_smul]
      have : |1 - t₀| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht₀.1, ht₀.2]
      exact mul_le_of_le_one_left hδ0 this
    have hxδ : √(sqNorm (join bs d - bhU)) ≤ lp / lm * δ :=
      hsq (sqNorm_nonneg _) (hdist.trans (by
        rw [hδ2]; exact mul_le_mul_of_nonneg_left hdd (by positivity)))
    have hsb := H.score_bias hn hr h hr0 hr08 P hlm hlp hM3 hr01 hS hSn hε hχ hT hα hdδ hxδ
      hx1r hx1' dh
    refine ⟨fun t ↦ G t + (n : ℝ) * s.J D U (join bs ((1 - t) • dh)),
      n * lcMean K (s.Vs D U d) (fun b ↦ s.grad D U (join b d) ⬝ᵥ padD S dh)
        + n * (-(s.grad D U (join bs d) ⬝ᵥ padD S dh)), ?_, ?_, ?_, ?_⟩
    · have := (abs_le.mp hsb).2
      rw [hBd]
      linarith
    · exact (hGd t₀).add ((hasDerivAt_J_path (s := s) (D := D) hn bs dh t₀).const_mul (n : ℝ))
    · have hleast : IsLeast ((fun b : S → ℝ ↦ (n : ℝ) * s.J D U (join b d)) '' K)
          ((n : ℝ) * s.J D U (join bs d)) :=
        ⟨mem_image_of_mem _ hbsK, by
          rintro _ ⟨b, hb, rfl⟩
          exact mul_le_mul_of_nonneg_left (hmin hb) hn'.le⟩
      change G t₀ + (n : ℝ) * s.J D U (join bs d) = G t₀ + φ t₀
      rw [hφ]
      simp only
      rw [← hd, hleast.csInf_eq]
    · intro t _
      have : φ t ≤ (n : ℝ) * s.J D U (join bs ((1 - t) • dh)) :=
        csInf_le (hbdd t) (mem_image_of_mem _ hbsK)
      linarith
  -- the endpoints
  have hφ1 : (n : ℝ) * s.minJ D S ≤ φ 1 := by
    refine le_csInf ⟨_, mem_image_of_mem _ hbU⟩ ?_
    rintro _ ⟨b, -, rfl⟩
    have e : join b ((1 - (1 : ℝ)) • dh) = pad U b := by
      rw [sub_self, zero_smul]; rfl
    change (n : ℝ) * s.minJ D S ≤ (n : ℝ) * s.J D U (join b ((1 - (1 : ℝ)) • dh))
    rw [e, s.J_pad D h]
    have : s.minJ D S ≤ s.J D S b := by
      rw [← (s.isMinimizer_iff D S bS).mp hbS]; exact hbS b
    exact mul_le_mul_of_nonneg_left this hn'.le
  have hφ0 : φ 0 ≤ (n : ℝ) * s.minJ D U := by
    have h1 : φ 0 ≤ (n : ℝ) * s.J D U (join (rS h bhU) ((1 - (0 : ℝ)) • dh)) :=
      csInf_le (hbdd 0) (mem_image_of_mem _ hbU)
    rwa [sub_zero, one_smul, hdh, join_rS_rD h, H.J_bhU] at h1
  have hG1 : G 1 = Real.log (omFK s D h bhU r0 0) := by
    simp only [hG, sub_self, zero_smul]
  have hG0 : G 0 = Real.log (omFK s D h bhU r0 dh) := by
    simp only [hG, sub_zero, one_smul]
  have htouch' : G 1 + φ 1 ≤ G 0 + φ 0 + Bd := htouch
  rw [hG1, hG0, hBd] at htouch'
  linarith

end OmitHyp

end Scales

end BayesEIVR
