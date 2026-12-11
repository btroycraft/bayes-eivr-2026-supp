import BayesEIVR.AppE.SumAux9

/-!
# The omission part of the capped sum: the event `𝓔_𝒫` and the truncated first moment

Paper: Appendix E, proof of Proposition `appE:prop:sum` (main.tex 5587-5680): the event `𝓔_𝒫`,
its probability, the truncated first moment `appE:eq:om-fm` of `R^{om}` on `𝓔_𝒫`, and Markov's
inequality.

Definitions (functions of `u = 𝐮^G ∈ ℝ^{S₀}`, the Gaussian vector of Lemma `appE:lem:decomp`):
the omitted sets `osumOs` (nonempty `O ⊆ S₀`), `ℓ_O` (`osumEll`), `t_𝒫(O) = (2|O|ℓ_O)^{1/2}`
(`osumT`), `𝓔_𝒫` (`osumEP`), `R^{om}` (`osumRom`).

Departures.
- The level is `x` (in the assembly `x = log log n`; the paper uses `min{log n, W^{1/2}}`).
- The truncated first moment uses `osum_gauss_trunc` (constant `2` in place of `2 + at`), so the
  margin needed is only `a_O ≥ {2thr((1 + 2η)W, ℓ_O, ν_O)}^{1/2}`; the increment term of
  `appE:eq:trunc-M` is not used. It is applied to `(1 - ε^{tc})^{1/2}ζ_O`, whose law is
  `N(0, (1 - ε^{tc})ν_O²)` by `law_lin_uG`; `thr` is monotone in `ν`.
- The result is `E[R^{om}1_{𝓔_𝒫}] ≤ 2e^{-ηW}e^{-x}`.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open scoped NNReal ENNReal

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p) {ι : Type*} [DecidableEq ι]

/-- The nonempty subsets of `S₀`. -/
noncomputable def osumOs : Finset (Finset (Fin p)) :=
  (Finset.Icc 1 θ.supp.card).biUnion fun k ↦ θ.supp.powersetCard k

/-- `ℓ_O = {log|𝒢(O)| + log|𝒫_{|O|}| + 2log(|O| + 1) + x}/|O|`. -/
noncomputable def osumEll (g : Finset (Fin p) → ι) (x : ℝ) (O : Finset (Fin p)) : ℝ :=
  (Real.log (θ.omitGroup g O).card + Real.log (θ.numGroups g O.card) +
    2 * Real.log (O.card + 1) + x) / O.card

/-- `t_𝒫(O) = (2|O|ℓ_O)^{1/2}`. -/
noncomputable def osumT (g : Finset (Fin p) → ι) (x : ℝ) (O : Finset (Fin p)) : ℝ :=
  √(2 * O.card * osumEll θ g x O)

/-- The event `𝓔_𝒫`, as a set of values of `𝐮^G`: `ζ_O ≥ -ν_Ot_𝒫(O)` for every nonempty
`O ⊆ S₀`. -/
def osumEP (g : Finset (Fin p) → ι) (x : ℝ) : Set (θ.supp → ℝ) :=
  {u | ∀ O ∈ osumOs θ, -(s.nu θ O * osumT θ g x O) ≤ s.osumWext θ O ⬝ᵥ u}

/-- `R^{om} = ∑_O exp{|O|(1 + η)W - D_O}`, as a function of `𝐮^G`. -/
noncomputable def osumRom (c εG lp W η : ℝ) (u : θ.supp → ℝ) : ℝ :=
  ∑ O ∈ osumOs θ, Real.exp (O.card * (1 + η) * W -
    osumDO c εG lp O.card (s.DeltaO θ O) (s.osumWext θ O ⬝ᵥ u))

variable {s θ}

lemma mem_osumOs {O : Finset (Fin p)} : O ∈ osumOs θ ↔ O ⊆ θ.supp ∧ O.Nonempty := by
  unfold osumOs
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
  constructor
  · rintro ⟨k, ⟨hk1, -⟩, hO, rfl⟩
    exact ⟨hO, Finset.card_pos.1 hk1⟩
  · rintro ⟨hO, hne⟩
    exact ⟨O.card, ⟨Finset.card_pos.2 hne, Finset.card_le_card hO⟩, hO, rfl⟩

/-- The counting identity: `∑_O e^{-|O|ℓ_O} = e^{-x}∑_{k=1}^{|S₀|}(k + 1)⁻² ≤ e^{-x}`. -/
lemma osum_sum_exp_ell (g : Finset (Fin p) → ι) (x : ℝ) :
    ∑ O ∈ osumOs θ, Real.exp (-(O.card * osumEll θ g x O)) ≤ Real.exp (-x) := by
  classical
  have hterm : ∀ O ∈ osumOs θ, Real.exp (-(O.card * osumEll θ g x O)) =
      Real.exp (-x) * (1 / ((O.card : ℝ) + 1) ^ 2) * (1 / (θ.numGroups g O.card : ℝ)) *
        (1 / (θ.omitGroup g O).card) := by
    intro O hO
    obtain ⟨hOS, hne⟩ := mem_osumOs.1 hO
    have hk : (0 : ℝ) < O.card := by exact_mod_cast hne.card_pos
    have hG : (0 : ℝ) < (θ.omitGroup g O).card := by
      exact_mod_cast Truth.one_le_card_omitGroup hOS
    have hP : (0 : ℝ) < θ.numGroups g O.card := by
      have : 0 < θ.numGroups g O.card := by
        unfold Truth.numGroups
        exact Finset.card_pos.2 ⟨g O, Finset.mem_image.2 ⟨O,
          Finset.mem_powersetCard.2 ⟨hOS, rfl⟩, rfl⟩⟩
      exact_mod_cast this
    have e : (O.card : ℝ) * osumEll θ g x O = Real.log (θ.omitGroup g O).card +
        Real.log (θ.numGroups g O.card) + 2 * Real.log (O.card + 1) + x := by
      unfold osumEll; field_simp
    rw [e]
    simp only [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hG, Real.exp_log hP]
    rw [show 2 * Real.log ((O.card : ℝ) + 1) = Real.log (((O.card : ℝ) + 1) ^ 2) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    field_simp
  rw [Finset.sum_congr rfl hterm]
  have hdisj : (↑(Finset.Icc 1 θ.supp.card) : Set ℕ).PairwiseDisjoint
      fun k ↦ θ.supp.powersetCard k := by
    intro i _ j _ hij
    exact Finset.disjoint_left.2 fun A hA hA' ↦ hij ((Finset.mem_powersetCard.1 hA).2.symm.trans
      (Finset.mem_powersetCard.1 hA').2)
  unfold osumOs
  rw [Finset.sum_biUnion hdisj]
  have hk : ∀ k ∈ Finset.Icc 1 θ.supp.card,
      ∑ O ∈ θ.supp.powersetCard k, Real.exp (-x) * (1 / ((O.card : ℝ) + 1) ^ 2) *
        (1 / (θ.numGroups g O.card : ℝ)) * (1 / (θ.omitGroup g O).card) =
      Real.exp (-x) * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k hk
    obtain ⟨hk1, hks⟩ := Finset.mem_Icc.1 hk
    have hP : (0 : ℝ) < θ.numGroups g k := by
      have : 0 < θ.numGroups g k := by
        unfold Truth.numGroups
        obtain ⟨O, hO⟩ := Finset.powersetCard_nonempty.2 hks
        exact Finset.card_pos.2 ⟨g O, Finset.mem_image.2 ⟨O, hO, rfl⟩⟩
      exact_mod_cast this
    rw [Finset.sum_congr rfl fun O hO ↦ by rw [(Finset.mem_powersetCard.1 hO).2]]
    rw [← Finset.mul_sum, osum_sum_inv_card_group θ g k]
    field_simp
  rw [Finset.sum_congr rfl hk, ← Finset.mul_sum]
  have := osum_sum_inv_sq_le θ.supp.card
  have he := (Real.exp_pos (-x)).le
  nlinarith

/-! ### The law of `ζ_O` -/

/-- `w_Oᵀ(H⁻¹Ψ⋆H⁻¹)_{OO}w_O = ν_O²`: `ζ_O ∼ N(0, ν_O²)`. -/
lemma osum_quad_wext (hn : 0 < n) {O : Finset (Fin p)} (hO : O.Nonempty)
    (hΔ : 0 < s.DeltaO θ O) :
    s.osumWext θ O ⬝ᵥ (s.sandwich θ *ᵥ s.osumWext θ O) = s.nuSq θ O := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : (0 : ℝ) < O.card := by exact_mod_cast hO.card_pos
  have hβ : s.betaStarO θ O ≠ 0 := by
    intro h0
    have : s.DeltaO θ O = 0 := by unfold DeltaO; rw [h0]; simp
    linarith
  unfold osumWext
  rw [← quad_blk₁₁, nuSq, if_neg hβ]
  simp only [osumW, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have hc : 0 < 2 * O.card * s.DeltaO θ O / n := by positivity
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le]
  field_simp

/-- `ν_O > 0` under the hypotheses of `appC:thm:identification`. -/
lemma osum_nu_pos {sbar : ℕ} {B κ δ ε₀ r x ε : ℝ} (g : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {O : Finset (Fin p)} (hO : O.Nonempty) (hOS : O ⊆ θ.supp) (hΔ : 0 < s.DeltaO θ O) :
    0 < s.nu θ O := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast g.hn
  have hk : (0 : ℝ) < O.card := by exact_mod_cast hO.card_pos
  obtain ⟨⟨hsw, -⟩, -⟩ := s.sandwich_lemma θ g.hn g.hB g.hκ g.hδ0 g.hδ g.hD1 g.hr g.hε g.hD2
  have hlb := (hsw (s.osumWext θ O)).1
  rw [osum_quad_wext g.hn hO hΔ] at hlb
  have hc0 : 0 < s.α * s.ω / ((1 + s.ω * (B + r) ^ 2) * (s.lamPlus B κ - 1)) ^ 2 := by
    have h1 := s.lamPlus_sub_one_pos B κ g.hκ
    have h2 : 0 < s.α * s.τx ^ 2 := mul_pos s.α_pos (pow_pos s.τx_pos 2)
    have := s.α_pos; have := s.ω_pos
    have : 0 < s.lamPlus B κ - 1 := by linarith
    positivity
  -- `w_O ≠ 0`
  have hS := (s.popHess_transpose θ θ.supp (s.betaStar θ))
  have hββ : s.betaStarO θ O ⬝ᵥ (s.omissionCurv₀ θ O *ᵥ s.betaStarO θ O) =
      2 * O.card * s.DeltaO θ O / n := by unfold DeltaO; field_simp
  have hSβ : s.omissionCurv₀ θ O *ᵥ s.betaStarO θ O ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hββ
    have : 0 < 2 * O.card * s.DeltaO θ O / n := by positivity
    linarith
  have hw : 0 < sqNorm (s.osumWext θ O) := by
    unfold osumWext
    rw [sqNorm_joinP]
    have : sqNorm (0 : {j : θ.supp // ¬(j : Fin p) ∈ O} → ℝ) = 0 := by simp [sqNorm]
    rw [this, add_zero]
    refine sqNorm_pos fun h0 ↦ hSβ ?_
    unfold osumW at h0
    have hc : (√(2 * O.card * s.DeltaO θ O / n))⁻¹ ≠ 0 := by
      have : 0 < √(2 * O.card * s.DeltaO θ O / n) := Real.sqrt_pos.2 (by positivity)
      positivity
    exact (smul_eq_zero.1 h0).resolve_left hc
  unfold nu
  exact Real.sqrt_pos.2 (lt_of_lt_of_le (mul_pos hc0 hw) hlb)

/-- `P₀(𝓔_𝒫ᶜ) ≤ e^{-x}` for `x > 0`. -/
theorem osum_EP_prob (hn : 0 < n) (g : Finset (Fin p) → ι) {x : ℝ} (hx : 0 < x)
    (hpos : ∀ O ∈ osumOs θ, 0 < s.DeltaO θ O ∧ 0 < s.nu θ O) :
    noiseLaw n p {ω | s.uG θ ω ∉ s.osumEP θ g x} ≤ ENNReal.ofReal (Real.exp (-x)) := by
  classical
  have hsub : {ω | s.uG θ ω ∉ s.osumEP θ g x} ⊆
      ⋃ O ∈ osumOs θ, {ω | s.osumWext θ O ⬝ᵥ s.uG θ ω < -(s.nu θ O * osumT θ g x O)} := by
    intro ω hω
    simp only [osumEP, mem_setOf_eq, not_forall, not_le] at hω
    obtain ⟨O, hO, h⟩ := hω
    exact Set.mem_biUnion hO h
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hterm : ∀ O ∈ osumOs θ, noiseLaw n p
      {ω | s.osumWext θ O ⬝ᵥ s.uG θ ω < -(s.nu θ O * osumT θ g x O)} ≤
      ENNReal.ofReal (Real.exp (-(O.card * osumEll θ g x O))) := by
    intro O hO
    obtain ⟨hOS, hne⟩ := mem_osumOs.1 hO
    obtain ⟨hΔ, hν⟩ := hpos O hO
    have hk : (0 : ℝ) < O.card := by exact_mod_cast hne.card_pos
    have hG : (1 : ℝ) ≤ (θ.omitGroup g O).card := by
      exact_mod_cast Truth.one_le_card_omitGroup hOS
    have hP : (1 : ℝ) ≤ θ.numGroups g O.card := by
      have : 0 < θ.numGroups g O.card := by
        unfold Truth.numGroups
        exact Finset.card_pos.2 ⟨g O, Finset.mem_image.2 ⟨O,
          Finset.mem_powersetCard.2 ⟨hOS, rfl⟩, rfl⟩⟩
      exact_mod_cast this
    have hℓ : 0 < O.card * osumEll θ g x O := by
      unfold osumEll
      rw [mul_div_cancel₀ _ hk.ne']
      have := Real.log_nonneg hG; have := Real.log_nonneg hP
      have : 0 ≤ Real.log ((O.card : ℝ) + 1) := Real.log_nonneg (by linarith)
      linarith
    have ht : 0 < osumT θ g x O := Real.sqrt_pos.2 (by linarith)
    have hmeas : Measurable fun ω ↦ s.osumWext θ O ⬝ᵥ s.uG θ ω := by
      simp only [dotProduct]
      exact Finset.measurable_sum _ fun i _ ↦
        measurable_const.mul ((measurable_pi_apply i).comp (s.measurable_uG θ))
    have hnu2 : 0 < s.nuSq θ O := Real.sqrt_pos.1 hν
    set v : ℝ≥0 := (s.osumWext θ O ⬝ᵥ (s.sandwich θ *ᵥ s.osumWext θ O)).toNNReal
    have hv : (v : ℝ) = s.nuSq θ O := by
      simp only [v]; rw [osum_quad_wext hn hne hΔ, Real.coe_toNNReal _ hnu2.le]
    have hv0 : v ≠ 0 := by
      intro h0; have : (v : ℝ) = 0 := by rw [h0]; rfl
      rw [hv] at this; linarith
    have hsv : √(v : ℝ) = s.nu θ O := by rw [hv]; rfl
    have e1 : {ω | s.osumWext θ O ⬝ᵥ s.uG θ ω < -(s.nu θ O * osumT θ g x O)} =
        (fun ω ↦ s.osumWext θ O ⬝ᵥ s.uG θ ω) ⁻¹' Set.Iio (-(√(v : ℝ) * osumT θ g x O)) := by
      rw [hsv]; rfl
    rw [e1, ← Measure.map_apply hmeas measurableSet_Iio, s.law_lin_uG θ hn]
    refine (osum_gauss_tail hv0 ht).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold osumT
    rw [Real.sq_sqrt (by linarith)]
    apply Real.exp_le_exp.2; linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (osum_sum_exp_ell g x)

/-! ### The truncated first moment and Markov's inequality -/

lemma osum_measurable_dot {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    Measurable fun u : κ → ℝ ↦ w ⬝ᵥ u := by
  show Measurable fun u : κ → ℝ ↦ ∑ i, w i * u i
  exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)

lemma measurableSet_osumEP (g : Finset (Fin p) → ι) (x : ℝ) :
    MeasurableSet (s.osumEP θ g x) := by
  have e : s.osumEP θ g x = ⋂ O ∈ osumOs θ,
      {u | -(s.nu θ O * osumT θ g x O) ≤ s.osumWext θ O ⬝ᵥ u} := by
    ext u; simp [osumEP]
  rw [e]
  exact Finset.measurableSet_biInter _ fun O _ ↦ measurableSet_le measurable_const
    (osum_measurable_dot _)

lemma measurable_osumRom (c εG lp W η : ℝ) : Measurable (s.osumRom θ c εG lp W η) := by
  unfold osumRom osumDO
  refine Finset.measurable_sum _ fun O _ ↦ Real.measurable_exp.comp ?_
  refine measurable_const.sub
    (measurable_const.mul ((Measurable.max ?_ measurable_const).pow_const 2))
  exact (measurable_const.add (osum_measurable_dot _)).sub measurable_const

/-- The truncated integrand `z ↦ e^{-(A + z)₊²/2}1{z ≥ -b}` of `appE:eq:trunc-fm`. -/
noncomputable def osumH (A b z : ℝ) : ℝ :=
  (Ici (-b)).indicator (fun z ↦ Real.exp (-(max (A + z) 0) ^ 2 / 2)) z

lemma osumH_nonneg (A b z : ℝ) : 0 ≤ osumH A b z := by
  unfold osumH; exact indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _

lemma measurable_osumH (A b : ℝ) : Measurable fun z ↦ ENNReal.ofReal (osumH A b z) := by
  have hc : Continuous fun z : ℝ ↦ Real.exp (-(max (A + z) 0) ^ 2 / 2) := by fun_prop
  exact ENNReal.measurable_ofReal.comp (hc.measurable.indicator measurableSet_Ici)

variable (s θ) in
/-- `c^{1/2}ζ_O` as a function of the noise. -/
noncomputable def osumZc (c : ℝ) (O : Finset (Fin p)) (ω : Noise n p) : ℝ :=
  (√c • s.osumWext θ O) ⬝ᵥ s.uG θ ω

lemma measurable_osumZc (c : ℝ) (O : Finset (Fin p)) : Measurable (s.osumZc θ c O) :=
  (osum_measurable_dot _).comp (s.measurable_uG θ)

set_option maxHeartbeats 1000000 in
-- the threshold computation
/-- The per-set bound of the truncated first moment: with
`A = c^{1/2}((2|O|Δ_O)^{1/2} - λ^{1/2}ε^G)`
and `t = t_𝒫(O)`, `E[e^{-(A + c^{1/2}ζ_O)₊²/2}1{c^{1/2}ζ_O ≥ -c^{1/2}ν_Ot}] ≤
2e^{-|O|((1 + 2η)W + ℓ_O)}` under the margin. -/
theorem osum_term_bound (hn : 0 < n) (g : Finset (Fin p) → ι) {x c εG lp W η : ℝ}
    (hx : 0 ≤ x) (hc0 : 0 < c) (hc1 : c ≤ 1) (hεG : 0 ≤ εG) (hlp : 0 ≤ lp) (hW : 0 < W)
    (hη : 0 ≤ η) {O : Finset (Fin p)} (hO : O ∈ osumOs θ)
    (hΔ : 0 < s.DeltaO θ O) (hν : 0 < s.nu θ O)
    (hmarg : √(2 * thr ((1 + 2 * η) * W) (osumEll θ g x O) (s.nu θ O)) ≤
      √c * (√(2 * s.DeltaO θ O) - √lp * εG)) :
    ∫⁻ ω, ENNReal.ofReal (osumH (√c * (√(2 * O.card * s.DeltaO θ O) - √lp * εG))
        (√c * s.nu θ O * osumT θ g x O) (s.osumZc θ c O ω)) ∂noiseLaw n p ≤
      ENNReal.ofReal (2 * Real.exp (-(O.card * ((1 + 2 * η) * W) +
        O.card * osumEll θ g x O))) := by
  obtain ⟨hOS, hne⟩ := mem_osumOs.1 hO
  have hsc := Real.sqrt_pos.2 hc0
  have hk1 : (1 : ℝ) ≤ O.card := by exact_mod_cast hne.card_pos
  have hk : (0 : ℝ) < O.card := by linarith
  have hG : (1 : ℝ) ≤ (θ.omitGroup g O).card := by
    exact_mod_cast Truth.one_le_card_omitGroup hOS
  have hP : (1 : ℝ) ≤ θ.numGroups g O.card := by
    have : 0 < θ.numGroups g O.card := by
      unfold Truth.numGroups
      exact Finset.card_pos.2 ⟨g O, Finset.mem_image.2 ⟨O,
        Finset.mem_powersetCard.2 ⟨hOS, rfl⟩, rfl⟩⟩
    exact_mod_cast this
  have hℓ0 : 0 ≤ osumEll θ g x O := by
    unfold osumEll
    have := Real.log_nonneg hG; have := Real.log_nonneg hP
    have : 0 ≤ Real.log ((O.card : ℝ) + 1) := Real.log_nonneg (by linarith)
    positivity
  generalize hℓd : osumEll θ g x O = ℓ at hℓ0 hmarg ⊢
  generalize hAd : √c * (√(2 * O.card * s.DeltaO θ O) - √lp * εG) = A
  generalize hw0d : (1 + 2 * η) * W = w0 at hmarg ⊢
  have hT : osumT θ g x O = √(2 * (O.card * ℓ)) := by rw [← hℓd]; unfold osumT; ring_nf
  rw [hT]
  -- the law of `c^{1/2}ζ_O`
  have hnu2 : 0 < s.nuSq θ O := Real.sqrt_pos.1 hν
  have hv : ((√c • s.osumWext θ O) ⬝ᵥ (s.sandwich θ *ᵥ (√c • s.osumWext θ O))) =
      c * s.nuSq θ O := by
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, osum_quad_wext hn hne hΔ,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt hc0.le]
  generalize hvd : ((√c • s.osumWext θ O) ⬝ᵥ
    (s.sandwich θ *ᵥ (√c • s.osumWext θ O))).toNNReal = v
  have hvr : (v : ℝ) = c * s.nuSq θ O := by
    rw [← hvd, hv]; exact Real.coe_toNNReal _ (by positivity)
  have hv0 : v ≠ 0 := by
    intro h0; have : (v : ℝ) = 0 := by rw [h0]; rfl
    rw [hvr] at this; have := mul_pos hc0 hnu2; linarith
  have hsv : √(v : ℝ) = √c * s.nu θ O := by rw [hvr, Real.sqrt_mul hc0.le]; rfl
  have hlaw : (noiseLaw n p).map (s.osumZc θ c O) = gaussianReal 0 v := by
    rw [← hvd]; exact s.law_lin_uG θ hn _
  rw [← lintegral_map (measurable_osumH _ _) (measurable_osumZc c O), hlaw]
  -- the threshold facts
  have hw0 : 0 < w0 := by rw [← hw0d]; positivity
  have hν' : 0 < √c * s.nu θ O := mul_pos hsc hν
  have hν'ν : √c * s.nu θ O ≤ s.nu θ O := by
    have : √c ≤ 1 := Real.sqrt_le_one.mpr hc1
    nlinarith
  have hsplit : √(2 * O.card * s.DeltaO θ O) = √(O.card : ℝ) * √(2 * s.DeltaO θ O) := by
    rw [show (2 : ℝ) * O.card * s.DeltaO θ O = O.card * (2 * s.DeltaO θ O) by ring,
      Real.sqrt_mul hk.le]
  have hsk1 : 1 ≤ √(O.card : ℝ) := Real.one_le_sqrt.2 hk1
  have hthr0 : 0 ≤ thr w0 ℓ (s.nu θ O) := (le_thr hw0 hℓ0 hν).trans' (by positivity)
  have hm0 : 0 ≤ √c * (√(2 * s.DeltaO θ O) - √lp * εG) := hmarg.trans' (Real.sqrt_nonneg _)
  have hA : √(O.card : ℝ) * (√c * (√(2 * s.DeltaO θ O) - √lp * εG)) ≤ A := by
    rw [← hAd, hsplit]
    have : √lp * εG ≤ √(O.card : ℝ) * (√lp * εG) :=
      le_mul_of_one_le_left (by positivity) hsk1
    have := mul_le_mul_of_nonneg_left this hsc.le
    nlinarith
  have hA0 : 0 ≤ A := hA.trans' (mul_nonneg (Real.sqrt_nonneg _) hm0)
  have hthr : thr (O.card * w0) (O.card * ℓ) (√c * s.nu θ O) ≤ A ^ 2 / 2 := by
    rw [thr_smul hk]
    have k1 : thr w0 ℓ (√c * s.nu θ O) ≤ thr w0 ℓ (s.nu θ O) :=
      thr_mono_ν hw0 hℓ0 hν'.le hν'ν
    have k3 : √(O.card : ℝ) * √(2 * thr w0 ℓ (s.nu θ O)) ≤ A :=
      (mul_le_mul_of_nonneg_left hmarg (Real.sqrt_nonneg _)).trans hA
    have k4 : (√(O.card : ℝ) * √(2 * thr w0 ℓ (s.nu θ O))) ^ 2 ≤ A ^ 2 :=
      pow_le_pow_left₀ (by positivity) k3 2
    rw [mul_pow, Real.sq_sqrt hk.le, Real.sq_sqrt (by positivity)] at k4
    have := mul_le_mul_of_nonneg_left k1 hk.le
    linarith
  have hkℓ : 0 ≤ O.card * ℓ := by positivity
  have htrunc : √c * s.nu θ O * √(2 * (O.card * ℓ)) ≤ A := by
    have := lt_sqrt_two_mul_thr (by positivity : 0 < O.card * w0) hkℓ hν'
    have k : √(2 * thr (O.card * w0) (O.card * ℓ) (√c * s.nu θ O)) ≤ A := by
      rw [← Real.sqrt_sq hA0]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hF : O.card * w0 + O.card * ℓ ≤ F A (√c * s.nu θ O) √(2 * (O.card * ℓ)) :=
    (F_ge_iff (by positivity) hkℓ hν' hA0).2 hthr
  have hgt := osum_gauss_trunc hv0 hA0 (Real.sqrt_nonneg (2 * (O.card * ℓ)))
    (by rw [hsv]; exact htrunc)
  rw [hsv] at hgt
  refine (le_of_eq_of_le ?_ hgt).trans (ENNReal.ofReal_le_ofReal ?_)
  · rfl
  · have := Real.exp_le_exp.2 (neg_le_neg hF)
    linarith

set_option maxHeartbeats 1000000 in
-- the assembly over the omitted sets
/-- The truncated first moment `appE:eq:om-fm`: under the margin
`{2thr((1 + 2η)W, ℓ_O, ν_O)}^{1/2} ≤ c^{1/2}((2Δ_O)^{1/2} - λ^{1/2}ε^G)` for every `O`,
`E₀[R^{om}1_{𝓔_𝒫}] ≤ 2e^{-ηW}e^{-x}`, with `D_O` built with the factor `c ∈ (0, 1]`. -/
theorem osum_Rom_moment (hn : 0 < n) (g : Finset (Fin p) → ι) {x c εG lp W η : ℝ}
    (hx : 0 ≤ x) (hc0 : 0 < c) (hc1 : c ≤ 1) (hεG : 0 ≤ εG) (hlp : 0 ≤ lp) (hW : 0 < W)
    (hη : 0 ≤ η) (hpos : ∀ O ∈ osumOs θ, 0 < s.DeltaO θ O ∧ 0 < s.nu θ O)
    (hmarg : ∀ O ∈ osumOs θ, √(2 * thr ((1 + 2 * η) * W) (osumEll θ g x O) (s.nu θ O)) ≤
      √c * (√(2 * s.DeltaO θ O) - √lp * εG)) :
    ∫⁻ ω, ENNReal.ofReal ((s.uG θ ⁻¹' s.osumEP θ g x).indicator
        (fun ω ↦ s.osumRom θ c εG lp W η (s.uG θ ω)) ω) ∂noiseLaw n p ≤
      ENNReal.ofReal (2 * Real.exp (-(η * W)) * Real.exp (-x)) := by
  classical
  have hsc := Real.sqrt_pos.2 hc0
  -- pointwise domination
  have hpt : ∀ ω, ENNReal.ofReal ((s.uG θ ⁻¹' s.osumEP θ g x).indicator
      (fun ω ↦ s.osumRom θ c εG lp W η (s.uG θ ω)) ω) ≤
      ∑ O ∈ osumOs θ, ENNReal.ofReal (Real.exp (O.card * (1 + η) * W)) *
        ENNReal.ofReal (osumH (√c * (√(2 * O.card * s.DeltaO θ O) - √lp * εG))
          (√c * s.nu θ O * osumT θ g x O) (s.osumZc θ c O ω)) := by
    intro ω
    by_cases hω : s.uG θ ω ∈ s.osumEP θ g x
    · rw [indicator_of_mem (show ω ∈ s.uG θ ⁻¹' s.osumEP θ g x from hω), osumRom,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
      refine Finset.sum_le_sum fun O hO ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hζ : s.osumZc θ c O ω = √c * (s.osumWext θ O ⬝ᵥ s.uG θ ω) := by
        unfold osumZc; rw [smul_dotProduct, smul_eq_mul]
      have hin : s.osumZc θ c O ω ∈ Ici (-(√c * s.nu θ O * osumT θ g x O)) := by
        rw [hζ, mem_Ici]
        have h1 := hω O hO
        have : √c * (-(s.nu θ O * osumT θ g x O)) ≤ √c * (s.osumWext θ O ⬝ᵥ s.uG θ ω) :=
          mul_le_mul_of_nonneg_left h1 hsc.le
        linarith
      unfold osumH
      rw [indicator_of_mem hin, ← Real.exp_add]
      congr 1
      unfold osumDO
      rw [hζ]
      have e1 : max (√c * (√(2 * O.card * s.DeltaO θ O) - √lp * εG) +
          √c * (s.osumWext θ O ⬝ᵥ s.uG θ ω)) 0 =
          √c * max (√(2 * O.card * s.DeltaO θ O) + s.osumWext θ O ⬝ᵥ s.uG θ ω -
            √lp * εG) 0 := by
        rw [mul_max_of_nonneg _ _ hsc.le, mul_zero]
        congr 1; ring
      rw [e1, mul_pow, Real.sq_sqrt hc0.le]
      ring
    · rw [indicator_of_notMem (show ω ∉ s.uG θ ⁻¹' s.osumEP θ g x from hω),
        ENNReal.ofReal_zero]
      exact bot_le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum (f := fun O ω ↦ ENNReal.ofReal (Real.exp (O.card * (1 + η) * W)) *
      ENNReal.ofReal (osumH (√c * (√(2 * O.card * s.DeltaO θ O) - √lp * εG))
          (√c * s.nu θ O * osumT θ g x O) (s.osumZc θ c O ω))) _
    fun O _ ↦ ((measurable_osumH _ _).comp (measurable_osumZc c O)).const_mul _]
  have hterm : ∀ O ∈ osumOs θ, ∫⁻ ω, ENNReal.ofReal (Real.exp (O.card * (1 + η) * W)) *
      ENNReal.ofReal (osumH (√c * (√(2 * O.card * s.DeltaO θ O) - √lp * εG))
          (√c * s.nu θ O * osumT θ g x O) (s.osumZc θ c O ω)) ∂noiseLaw n p ≤
      ENNReal.ofReal (2 * Real.exp (-(η * W)) * Real.exp (-(O.card * osumEll θ g x O))) := by
    intro O hO
    obtain ⟨-, hne⟩ := mem_osumOs.1 hO
    have hk1 : (1 : ℝ) ≤ O.card := by exact_mod_cast hne.card_pos
    rw [lintegral_const_mul (f := fun ω ↦ ENNReal.ofReal
      (osumH (√c * (√(2 * O.card * s.DeltaO θ O) - √lp * εG))
          (√c * s.nu θ O * osumT θ g x O) (s.osumZc θ c O ω))) _
      ((measurable_osumH _ _).comp (measurable_osumZc c O))]
    have hb := osum_term_bound hn g hx hc0 hc1 hεG hlp hW hη hO (hpos O hO).1 (hpos O hO).2
      (hmarg O hO)
    refine (mul_le_mul_of_nonneg_left hb bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have k2 : Real.exp (O.card * (1 + η) * W) *
        Real.exp (-(O.card * ((1 + 2 * η) * W) + O.card * osumEll θ g x O)) ≤
        Real.exp (-(η * W)) * Real.exp (-(O.card * osumEll θ g x O)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have : η * W ≤ O.card * (η * W) := le_mul_of_one_le_left (by positivity) hk1
      nlinarith
    have k3 := Real.exp_pos (O.card * (1 + η) * W)
    have k4 : 0 ≤ Real.exp (-(O.card * ((1 + 2 * η) * W) + O.card * osumEll θ g x O)) :=
      (Real.exp_pos _).le
    nlinarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  apply ENNReal.ofReal_le_ofReal
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (osum_sum_exp_ell g x) (by positivity)

/-- Markov's inequality on `𝓔_𝒫`: `P₀{𝓔_𝒫 ∩ {R^{om} > e^{-ηW/2}}} ≤ 2e^{-ηW/2}`. -/
theorem osum_markov (hn : 0 < n) (g : Finset (Fin p) → ι) {x c εG lp W η : ℝ}
    (hx : 0 ≤ x) (hc0 : 0 < c) (hc1 : c ≤ 1) (hεG : 0 ≤ εG) (hlp : 0 ≤ lp) (hW : 0 < W)
    (hη : 0 ≤ η) (hpos : ∀ O ∈ osumOs θ, 0 < s.DeltaO θ O ∧ 0 < s.nu θ O)
    (hmarg : ∀ O ∈ osumOs θ, √(2 * thr ((1 + 2 * η) * W) (osumEll θ g x O) (s.nu θ O)) ≤
      √c * (√(2 * s.DeltaO θ O) - √lp * εG)) :
    noiseLaw n p {ω | s.uG θ ω ∈ s.osumEP θ g x ∧
      Real.exp (-(η * W / 2)) < s.osumRom θ c εG lp W η (s.uG θ ω)} ≤
      ENNReal.ofReal (2 * Real.exp (-(η * W / 2))) := by
  set f : Noise n p → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal ((s.uG θ ⁻¹' s.osumEP θ g x).indicator
    (fun ω ↦ s.osumRom θ c εG lp W η (s.uG θ ω)) ω)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (((measurable_osumRom c εG lp W η).comp (s.measurable_uG θ)).indicator
      ((measurableSet_osumEP g x).preimage (s.measurable_uG θ)))
  have hsub : {ω | s.uG θ ω ∈ s.osumEP θ g x ∧
      Real.exp (-(η * W / 2)) < s.osumRom θ c εG lp W η (s.uG θ ω)} ⊆
      {ω | ENNReal.ofReal (Real.exp (-(η * W / 2))) ≤ f ω} := by
    intro ω ⟨h1, h2⟩
    simp only [mem_ofPred_eq, f]
    rw [indicator_of_mem (show ω ∈ s.uG θ ⁻¹' s.osumEP θ g x from h1)]
    exact ENNReal.ofReal_le_ofReal h2.le
  have hε : ENNReal.ofReal (Real.exp (-(η * W / 2))) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hf.aemeasurable hε
    ENNReal.ofReal_ne_top).trans ?_)
  have hm := osum_Rom_moment hn g hx hc0 hc1 hεG hlp hW hη hpos hmarg
  refine (ENNReal.div_le_div_right hm _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (Real.exp_pos _)]
  have e : Real.exp (-(η * W / 2)) * Real.exp (-(η * W / 2)) = Real.exp (-(η * W)) := by
    rw [← Real.exp_add]; ring_nf
  have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h0 : 0 ≤ Real.exp (-(η * W)) := (Real.exp_pos _).le
  nlinarith [Real.exp_pos (-(η * W / 2))]

end Scales

end BayesEIVR
