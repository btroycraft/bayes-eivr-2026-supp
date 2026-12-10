import BayesEIVR.AppA.OmitAux7

/-!
# Tools for the omission comparison, VIII: the marginal density and the path integral

Paper: Appendix A, proof of Theorem `appA:thm:omit`: the marginal-density representation (a), the
reduction `appA:eq:split-o` to a path integral, and the path identity `appA:eq:path`.

With `K = {‖b - (b̂_U)_S‖ ≤ r₀}` and `f_K(d) = ∫_K e^{-nJ_U(b, d)} db` (`omFK`; the factor
`e^{n min J_U}` of the paper's `f_K` cancels in every ratio):
* `mS_le`: `m_S ≤ 2 f_K(0)` (the numerator, `f(0) ≤ (1 + T_K) f_K(0)` with `T_K ≤ 1`);
* `mU_ge`: `m_U ≥ f_K(d̂_S) (2π/(nλ₊))^{|O|/2}/2` (the denominator);
* `path_bound`: `log f_K(0) - log f_K(d̂_S) ≤ -nΘ_S + sup_t |⟨𝐛_t, d̂_S⟩|` (`appA:eq:path`);
* `mU_ge_empty`: `m_U ≥ e^{-n min J_U}(2π/(nλ₊))^{|U|/2}/2` (the case `S = ∅`).

Departures. (1) The denominator is bounded without the Hessian of `log f_K`: for fixed `b ∈ K`,
`J_U(b, d̂ + u) ≤ J_U(b, d̂) + uᵀ∇_d J_U(b, d̂) + λ₊‖u‖²/2`, and the linear term is removed by
pairing `u` with `-u` inside the integral over `u` (`gauss_ball_lower`). (2) The path identity is
an inequality: `ψ(t) = log f_K(d_t) + min_{b ∈ K} nJ_U(b, d_t)` is touched from above at `t₀` by
`log f_K(d_t) + nJ_U(b⋆(d_{t₀}), d_t)`, whose derivative at `t₀` is `⟨𝐛_{t₀}, d̂_S⟩`, so
`ψ(1) - ψ(0)` is at most the bound on `⟨𝐛_t, d̂_S⟩` (`touch_le`); no implicit function theorem
and no measurability of `t ↦ b⋆(d_t)` is needed. (3) The off-`K` tail of the numerator uses the
quantity `Toff` of the nested bound with `Θ_min/2` and `r₀`.
-/

open MeasureTheory Set Filter Topology Matrix

namespace BayesEIVR

/-! ### Fubini–Tonelli on a product of two sets -/

section Split

variable {p : ℕ} {S' S : Finset (Fin p)}

/-- The inner integral of the split `b = (b', d)` is integrable (the integrability part of
Fubini–Tonelli for `integral_split`). -/
theorem integrable_split (h : S' ⊆ S) {f : (S → ℝ) → ℝ} (hf : Integrable f) :
    Integrable fun b' : S' → ℝ ↦ ∫ d : Blk S' S → ℝ, f (join b' d) := by
  classical
  set p' : S → Prop := fun j ↦ (j : Fin p) ∈ S'
  have e1 := volume_preserving_piEquivPiSubtypeProd (fun _ : S ↦ ℝ) p'
  have e2 := volume_measurePreserving_piCongrLeft (fun _ : S' ↦ ℝ) (restrictEquiv h)
  set E1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S ↦ ℝ) p'
  set E2 := MeasurableEquiv.piCongrLeft (fun _ : S' ↦ ℝ) (restrictEquiv h)
  have hjoin : ∀ b' d, E1.symm (E2.symm b', d) = join b' d := by
    intro b' d
    funext j
    simp only [E1, E2, join, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    split_ifs with hj
    · simp only [MeasurableEquiv.piCongrLeft, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
        Equiv.piCongrLeft_symm_apply]
      rfl
    · rfl
  have hint : Integrable (fun x : ({j : S // p' j} → ℝ) × (Blk S' S → ℝ) ↦ f (E1.symm x))
      (volume.prod volume) :=
    (e1.symm.integrable_comp_emb E1.symm.measurableEmbedding).mpr hf
  have h1 : Integrable (fun x : {j : S // p' j} → ℝ ↦
      ∫ y : Blk S' S → ℝ, f (E1.symm (x, y))) volume := hint.integral_prod_left
  have h2 := (e2.symm.integrable_comp_emb E2.symm.measurableEmbedding).mpr h1
  refine h2.congr (ae_of_all _ fun b' ↦ ?_)
  simp only [Function.comp_apply, hjoin]

/-- For `f ≥ 0` integrable on `ℝ^S` and measurable sets `A ⊆ ℝ^{S'}`, `B ⊆ ℝ^D`:
`∫_A ∫_B f(b', d) dd db' ≤ ∫ f`, and the inner integral is integrable on `A`. -/
theorem setIntegral_split_le (h : S' ⊆ S) {f : (S → ℝ) → ℝ} (hf : Integrable f)
    (hf0 : ∀ x, 0 ≤ f x) {A : Set (S' → ℝ)} (hA : MeasurableSet A)
    {B : Set (Blk S' S → ℝ)} (hB : MeasurableSet B) :
    IntegrableOn (fun b' : S' → ℝ ↦ ∫ d in B, f (join b' d)) A ∧
      ∫ b' in A, ∫ d in B, f (join b' d) ≤ ∫ x, f x := by
  set E : Set (S → ℝ) := {x | rS h x ∈ A ∧ rD S' x ∈ B} with hE
  have hrD : Continuous (rD S' : (S → ℝ) → Blk S' S → ℝ) :=
    continuous_pi fun j ↦ continuous_apply j.1
  have hEm : MeasurableSet E :=
    ((Scales.continuous_rS h).measurable hA).inter (hrD.measurable hB)
  set g : (S → ℝ) → ℝ := E.indicator f with hg
  have hgi : Integrable g := hf.indicator hEm
  have hgf : ∫ x, g x ≤ ∫ x, f x :=
    integral_mono hgi hf fun x ↦ indicator_le_self' (fun _ _ ↦ hf0 x) x
  have hinner : ∀ b' : S' → ℝ, ∫ d : Blk S' S → ℝ, g (join b' d)
      = A.indicator (fun b' ↦ ∫ d in B, f (join b' d)) b' := by
    intro b'
    by_cases hb : b' ∈ A
    · rw [indicator_of_mem hb, ← integral_indicator hB]
      refine integral_congr_ae (ae_of_all _ fun d ↦ ?_)
      by_cases hd : d ∈ B
      · have : join b' d ∈ E := ⟨by rw [Scales.rS_join h]; exact hb, by rw [rD_join]; exact hd⟩
        simp only [hg, indicator_of_mem this, indicator_of_mem hd]
      · have : join b' d ∉ E := fun hx ↦ hd (by simpa [rD_join] using hx.2)
        simp only [hg, indicator_of_notMem this, indicator_of_notMem hd]
    · rw [indicator_of_notMem hb]
      have : ∀ d : Blk S' S → ℝ, g (join b' d) = 0 := fun d ↦ by
        have : join b' d ∉ E := fun hx ↦ hb (by simpa [Scales.rS_join h] using hx.1)
        simp only [hg, indicator_of_notMem this]
      simp only [this, integral_zero]
  have hint := integrable_split h hgi
  simp_rw [hinner] at hint
  refine ⟨(integrable_indicator_iff hA).mp hint, ?_⟩
  rw [← integral_indicator hA]
  calc ∫ b', A.indicator (fun b' ↦ ∫ d in B, f (join b' d)) b'
      = ∫ b' : S' → ℝ, ∫ d : Blk S' S → ℝ, g (join b' d) := by simp_rw [hinner]
    _ = ∫ x, g x := (integral_split h hgi).symm
    _ ≤ _ := hgf

end Split

namespace Scales

variable {s : Scales} {n p : ℕ} {D : Data n p} {S U : Finset (Fin p)}
  {c : U → ℝ} {r lm lp M3 Bbar Cy Θ : ℝ} {bhU : U → ℝ}

/-- `f_K(d) = ∫_K e^{-nJ_U(b, d)} db` with `K = {‖b - (b̂_U)_S‖ ≤ r₀}` (the paper's `f_K` times
`e^{-n min J_U}`). -/
noncomputable def omFK (s : Scales) (D : Data n p) (h : S ⊆ U) (bhU : U → ℝ) (r0 : ℝ)
    (d : Blk S U → ℝ) : ℝ :=
  lcInt (eball (rS h bhU) r0) (s.Vs D U d) (fun _ ↦ 1)

lemma omFK_pos (hn : 0 < n) (h : S ⊆ U) {r0 : ℝ} (hr0 : 0 < r0) (d : Blk S U → ℝ) :
    0 < omFK s D h bhU r0 d :=
  lcInt_one_pos (isCompact_eball _ _) (volume_eball_pos _ hr0) (s.continuous_Vs D hn d)

lemma omFK_eq (h : S ⊆ U) (r0 : ℝ) (d : Blk S U → ℝ) :
    omFK s D h bhU r0 d
      = ∫ b in eball (rS h bhU) r0, Real.exp (-(n * s.J D U (join b d))) := by
  unfold omFK lcInt
  simp only [one_mul, Vs, Js]

namespace OmitHyp

variable (H : s.OmitHyp D U c r lm lp M3 Bbar Cy Θ bhU)
include H

/-- `min J_T ≤ C_y/2` for every support `T`. -/
lemma minJ_le_Cy' (hn : 0 < n) (T : Finset (Fin p)) : s.minJ D T ≤ Cy / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := s.σ_pos
  have hbdd : BddBelow (Set.range (s.J D T)) := ⟨0, by rintro _ ⟨b, rfl⟩; exact s.J_nonneg D T b⟩
  have h1 : s.minJ D T ≤ s.J D T 0 := ciInf_le hbdd 0
  rw [s.J_zero D T] at h1
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have := H.o3_Y
  linarith

/-- The Gaussian bound far out, for every support `T`: for `‖b‖² > (e^{C_y + 2} - 1)/ω`,
`e^{-n(J_T(b) - min J_T)} ≤ e^{-n} e^{-‖b‖²/(2σ²τ_β²)}`. -/
lemma far_gauss (hn : 0 < n) (T : Finset (Fin p)) {b : T → ℝ}
    (hb : (Real.exp (Cy + 2) - 1) / s.ω < sqNorm b) :
    Real.exp (-(n * (s.J D T b - s.minJ D T)))
      ≤ Real.exp (-(n : ℝ)) * Real.exp (-(sqNorm b) / (2 * (s.σ ^ 2 * s.τβ ^ 2))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hω := s.ω_pos
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 := s.log_v_add_slab_le D T hn b
  have h7 := H.minJ_le_Cy' hn T
  have hv : Real.exp (Cy + 2) < s.v b := by
    rw [Scales.v]
    rw [div_lt_iff₀ hω] at hb
    linarith
  have hlog : Cy + 2 < Real.log (s.v b) := by
    rw [Real.lt_log_iff_exp_lt (s.v_pos _)]; exact hv
  have h8 := mul_le_mul_of_nonneg_left h7 hn'.le
  have h9 := mul_lt_mul_of_pos_left hlog hn'
  have e : -(sqNorm b) / (2 * (s.σ ^ 2 * s.τβ ^ 2))
      = -(sqNorm b / (2 * (s.σ ^ 2 * s.τβ ^ 2))) := by ring
  rw [e]
  nlinarith

/-- The case `S = ∅` of the proof of `appA:thm:omit`:
`m_U ≥ e^{-n min J_U}(2π/(nλ₊))^{|U|/2}/2` when `nλ₊ρ² ≥ 4|U|`, `ρ ≤ r/2`. -/
lemma mU_ge_empty (hn : 0 < n) (hr : 0 < r) (hlp : 0 < lp) (hU : 1 ≤ U.card) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ ≤ r / 2) (hχ : 4 * (U.card : ℝ) ≤ n * lp * ρ ^ 2) :
    Real.exp (-(n * s.minJ D U)) * √(2 * Real.pi / (n * lp)) ^ U.card / 2 ≤ s.m D U := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nonempty U := Finset.Nonempty.to_subtype (Finset.card_pos.mp hU)
  set K₀ := eball bhU ρ with hK₀
  have hK₀c : IsCompact K₀ := isCompact_eball _ _
  have hgauss := gauss_ball_lower_shift (c := n * lp) (ρ := ρ) (by positivity) hρ0
    (by rw [Fintype.card_coe]; linarith) (0 : U → ℝ) bhU
  rw [Fintype.card_coe] at hgauss
  have hfi := s.integrable_exp_neg_J D hn U
  have hcont : Continuous fun b : U → ℝ ↦ Real.exp (-(n * s.minJ D U))
      * Real.exp (-((0 : U → ℝ) ⬝ᵥ (b - bhU)) - n * lp * sqNorm (b - bhU) / 2) := by fun_prop
  have h1 : ∫ b in K₀, Real.exp (-(n * s.minJ D U))
        * Real.exp (-((0 : U → ℝ) ⬝ᵥ (b - bhU)) - n * lp * sqNorm (b - bhU) / 2)
      ≤ ∫ b in K₀, Real.exp (-(n * s.J D U b)) := by
    refine setIntegral_mono_on (hcont.continuousOn.integrableOn_compact hK₀c)
      hfi.integrableOn hK₀c.measurableSet fun b hb ↦ ?_
    have hbr : √(sqNorm (b - bhU)) ≤ ρ := (sqNorm_le_sq_iff hρ0.le).mp hb
    have hup := H.sc_upper hn hr (H.mem_ball (hbr.trans hρ))
    rw [← Real.exp_add, Real.exp_le_exp, zero_dotProduct]
    nlinarith [mul_le_mul_of_nonneg_left hup hn'.le]
  have h2 : ∫ b in K₀, Real.exp (-(n * s.J D U b)) ≤ s.m D U :=
    setIntegral_le_integral hfi (ae_of_all _ fun b ↦ (Real.exp_pos _).le)
  rw [integral_const_mul] at h1
  have h3 := mul_le_mul_of_nonneg_left hgauss (Real.exp_pos (-(n * s.minJ D U))).le
  calc _ = Real.exp (-(n * s.minJ D U)) * (√(2 * Real.pi / (n * lp)) ^ U.card / 2) := by ring
    _ ≤ _ := h3
    _ ≤ _ := h1
    _ ≤ _ := h2

section Pair

variable (hn : 0 < n) (hr : 0 < r) (h : S ⊆ U) {r0 : ℝ} (hr0 : 0 < r0) (hr08 : r0 ≤ r / 8)
include hn hr hr0 hr08

/-- The denominator of the marginal-density representation in the proof of `appA:thm:omit`:
`m_U ≥ f_K(d̂_S)(2π/(nλ₊))^{|O|/2}/2` when `nλ₊r₀² ≥ 4|O|` and `|O| ≥ 1`. -/
lemma mU_ge (hlp : 0 < lp) (hO : S.card < U.card)
    (hχ : 4 * ((U.card - S.card : ℕ) : ℝ) ≤ n * lp * r0 ^ 2) :
    omFK s D h bhU r0 (rD S bhU) * (√(2 * Real.pi / (n * lp)) ^ (U.card - S.card) / 2)
      ≤ s.m D U := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : Fintype.card (Blk S U) = U.card - S.card := Scales.card_Blk h
  have : Nonempty (Blk S U) := by
    rw [← Fintype.card_pos_iff, hcard]; omega
  set K := eball (rS h bhU) r0 with hK
  set B := eball (rD S bhU) r0 with hB
  have hKc : IsCompact K := isCompact_eball _ _
  have hBc : IsCompact B := isCompact_eball _ _
  set q := √(2 * Real.pi / (n * lp)) ^ (U.card - S.card) with hq
  have hfi := s.integrable_exp_neg_J D hn U
  obtain ⟨hint, hle⟩ := setIntegral_split_le h hfi (fun x ↦ (Real.exp_pos _).le)
    hKc.measurableSet hBc.measurableSet
  refine le_trans ?_ hle
  have hVc := s.continuous_Vs D hn (rD S bhU)
  rw [omFK_eq, ← integral_mul_const]
  refine setIntegral_mono_on ?_ hint hKc.measurableSet fun b hb ↦ ?_
  · exact (((continuous_const.mul ((s.continuous_J D U hn).comp
      (continuous_join_left _))).neg.rexp).mul continuous_const).continuousOn.integrableOn_compact
      hKc
  · -- the inner integral over `d`, for fixed `b ∈ K`
    set ℓ : Blk S U → ℝ := (n : ℝ) • rD S (s.grad D U (join b (rD S bhU))) with hℓ
    have hgauss := gauss_ball_lower_shift (c := n * lp) (ρ := r0) (by positivity) hr0
      (by rw [hcard]; exact hχ) ℓ (rD S bhU)
    rw [hcard] at hgauss
    have hx0 : √(sqNorm (join b (rD S bhU) - c)) ≤ r := by
      refine H.mem_ball (H.join_near hr h hb (le_of_eq_of_le ?_ (sq_nonneg (r0 / 4)))
        (by nlinarith))
      rw [sub_self]; simp [sqNorm]
    have hcontd : Continuous fun d : Blk S U → ℝ ↦
        Real.exp (-(n * s.J D U (join b (rD S bhU))))
          * Real.exp (-(ℓ ⬝ᵥ (d - rD S bhU)) - n * lp * sqNorm (d - rD S bhU) / 2) := by
      fun_prop
    have hcontJ : Continuous fun d : Blk S U → ℝ ↦ Real.exp (-(n * s.J D U (join b d))) :=
      (continuous_const.mul ((s.continuous_J D U hn).comp (continuous_join_right b))).neg.rexp
    have h1 : ∫ d in B, Real.exp (-(n * s.J D U (join b (rD S bhU))))
          * Real.exp (-(ℓ ⬝ᵥ (d - rD S bhU)) - n * lp * sqNorm (d - rD S bhU) / 2)
        ≤ ∫ d in B, Real.exp (-(n * s.J D U (join b d))) := by
      refine setIntegral_mono_on (hcontd.continuousOn.integrableOn_compact hBc)
        (hcontJ.continuousOn.integrableOn_compact hBc) hBc.measurableSet fun d hd ↦ ?_
      have hx1 : √(sqNorm (join b d - c)) ≤ r :=
        H.mem_ball (H.join_near hr h hb hd (by nlinarith))
      have hup := H.taylor_upper hn hr hx0 hx1
      have e : join b d - join b (rD S bhU) = padD S (d - rD S bhU) := by
        rw [join_sub, sub_self]; rfl
      rw [e, sqNorm_padD h, dot_padD h] at hup
      rw [← Real.exp_add, Real.exp_le_exp, hℓ, smul_dotProduct, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hup hn'.le]
    rw [integral_const_mul] at h1
    have h3 := mul_le_mul_of_nonneg_left hgauss
      (Real.exp_pos (-(n * s.J D U (join b (rD S bhU))))).le
    exact h3.trans h1

/-- The numerator of the marginal-density representation in the proof of `appA:thm:omit`:
`m_S ≤ 2 f_K(0)` (`f(0) ≤ (1 + T_K) f_K(0)` with `T_K ≤ 1`). -/
lemma mS_le (hlm : 0 < lm) (hlp : 0 < lp) (hS : 1 ≤ S.card)
    (hΘS : s.minJ D S - s.minJ D U ≤ Θ / 2) (hΘ : 0 < Θ)
    (hδ : √(sqNorm (rD S bhU)) ≤ r0 / 4) {bS : S → ℝ} (hbS : s.IsMinimizer D S bS)
    (hbSn : √(sqNorm (bS - rS h bhU)) ≤ r0 / 4)
    (hχ : 16 * (S.card : ℝ) ≤ n * lp * r0 ^ 2)
    (hToff : 2 * Toff s n S.card lm Cy (Θ / 2) r0 ≤ √(2 * Real.pi / (n * lp)) ^ S.card) :
    s.m D S ≤ 2 * omFK s D h bhU r0 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hω := s.ω_pos
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  have hCy := H.Cy_nonneg hn
  set K := eball (rS h bhU) r0 with hK
  have hKc : IsCompact K := isCompact_eball _ _
  have hKm := hKc.measurableSet
  have hJS : s.J D S bS = s.minJ D S := (s.isMinimizer_iff D S bS).mp hbS
  -- the point `(b̂_S, 0)` of the path
  have P : s.OmitPt D h bhU r0 (0 : Blk S U → ℝ) bS :=
    ⟨by rw [zero_sub, sqNorm_neg']; exact hδ, hbSn, fun e ↦ by
      rw [join_zero_right, s.grad_pad_dot_pad D h, s.grad_eq_zero_of_isMinimizer D S hn hbS,
        zero_dotProduct]⟩
  have hZ := H.slice_Z_lower hn hr h hr0 hr08 P hlp hS hχ
  rw [join_zero_right, s.J_pad D h, hJS] at hZ
  have hFK : omFK s D h bhU r0 0 = ∫ b in K, Real.exp (-(n * s.J D S b)) := by
    rw [omFK_eq]
    refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
    simp only [join_zero_right, s.J_pad D h]
  have hfi := s.integrable_exp_neg_J D hn S
  have hsplit := integral_add_compl hKm hfi
  -- off `K`
  have hpin : √(sqNorm (pad U bS - c)) ≤ r :=
    (H.gap hn hr h (by linarith) hbS).1
  have hoff : ∀ b : S → ℝ, b ∉ K → min (Θ / 2) (lm * r0 ^ 2 / 8) ≤ s.J D S b - s.minJ D S := by
    intro b hb
    have hbK : r0 < √(sqNorm (b - rS h bhU)) := by
      rw [← sq_lt_sqNorm_iff hr0.le]; exact not_le.mp hb
    by_cases hin : √(sqNorm (pad U b - c)) ≤ r
    · have h1 := H.taylor_lower hn hr hpin hin
      rw [← pad_sub, s.grad_pad_dot_pad D h, s.grad_eq_zero_of_isMinimizer D S hn hbS,
        zero_dotProduct, sqNorm_pad h, s.J_pad D h, s.J_pad D h, hJS] at h1
      have h2 := sqrt_sqNorm_sub_le' b bS (rS h bhU)
      have h3 : r0 / 2 ≤ √(sqNorm (b - bS)) := by linarith
      have h4 : (r0 / 2) ^ 2 ≤ sqNorm (b - bS) := by
        have := pow_le_pow_left₀ (by positivity) h3 2
        rwa [Real.sq_sqrt (sqNorm_nonneg _)] at this
      refine (min_le_right _ _).trans ?_
      nlinarith
    · have h1 := H.o2_sep _ (not_le.mp hin)
      rw [s.J_pad D h] at h1
      refine (min_le_left _ _).trans ?_
      linarith
  have hR0 : 0 ≤ (Real.exp (Cy + 2) - 1) / s.ω :=
    div_nonneg (by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ Cy + 2)]) hω.le
  have htail : ∫ b in Kᶜ, Real.exp (-(n * s.J D S b))
      ≤ Real.exp (-(n * s.minJ D S)) * Toff s n S.card lm Cy (Θ / 2) r0 := by
    have e : ∀ b : S → ℝ, Real.exp (-(n * s.J D S b))
        = Real.exp (-(n * s.minJ D S)) * Real.exp (-(n * (s.J D S b - s.minJ D S))) := by
      intro b; rw [← Real.exp_add]; congr 1; ring
    simp_rw [e]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := setIntegral_le_ball_add_gauss hKm.compl
      (Φ := fun b ↦ Real.exp (-(n * (s.J D S b - s.minJ D S)))) (fun b ↦ (Real.exp_pos _).le)
      (R := √((Real.exp (Cy + 2) - 1) / s.ω))
      (a := Real.exp (-(n * min (Θ / 2) (lm * r0 ^ 2 / 8))))
      (b := Real.exp (-(n : ℝ))) (c := s.σ ^ 2 * s.τβ ^ 2) (Real.sqrt_nonneg _)
      (Real.exp_pos _).le (Real.exp_pos _).le (by positivity)
      (fun b hb _ ↦ by
        rw [Real.exp_le_exp, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left (hoff b hb) hn'.le)
      (fun b _ hb ↦ by
        rw [Real.sq_sqrt hR0] at hb
        exact H.far_gauss hn S hb)
    rw [Fintype.card_coe] at this
    exact this
  have hm : s.m D S = ∫ b, Real.exp (-(n * s.J D S b)) := rfl
  rw [hm, ← hsplit, ← hFK]
  have h5 : Real.exp (-(n * s.minJ D S)) * Toff s n S.card lm Cy (Θ / 2) r0
      ≤ omFK s D h bhU r0 0 := by
    have h6 := mul_le_mul_of_nonneg_left hToff (Real.exp_pos (-(n * s.minJ D S))).le
    have hZ' : Real.exp (-(n * s.minJ D S)) * √(2 * Real.pi / (n * lp)) ^ S.card / 2
        ≤ omFK s D h bhU r0 0 := hZ
    linarith
  linarith

end Pair

end OmitHyp

end Scales

end BayesEIVR
