import BayesEIVR.AppD.AddsumAux13

/-!
# The addition sum: the maximal bound and the first moment of the addition sum

Paper: Appendix D (`app:supermodels`), proof of Theorem `appD:thm:addsum`, items
`appD:it:gain-max` (`addMaxEv_prob`) and `appD:it:fm-mean` (`addRfm_mean`).

* `addFirst`: `∑_{|A| = k} E[e^{uX_A}1_𝓕] ≤ {(p - |S₀|)e^{ψ(u)}}^k` in the form used below:
  `e^{-uT_k}{(p - |S₀|)e^{ψ(u)}}^k = e^{-x-k}`.
* `addMaxEv_prob`: `P(addMaxEvᶜ) ≤ e^{-x}`.
* `addRfm`: the first-moment majorant `R^{fm}` of the addition sum, with the per-variable cost
  `c_k` (`addCk`), and `addRfm_mean`: `E R^{fm} ≤ ∑_{k=1}^{s̄} e^{-ka}` with the margin
  `a = addMarg`.
-/

open MeasureTheory Matrix Filter

namespace BayesEIVR

namespace Problem

variable {P : Problem} {s : Scales} {κ B ε₀ r r₃ CF δ : ℝ} {n : ℕ}

/-- `e^{-uT_k}{(p - |S₀|)e^{ψ(u)}}^k = e^{-x - k}` at `u = addU`. -/
lemma addFirst (hP : P.PhiHyp s κ B ε₀ r r₃ CF δ n) {εadd : ℕ → ℝ} (hadd : 0 < εadd n)
    (hfin : P.phiFinite s κ B ε₀ r CF n) (k : ℕ) :
    Real.exp (-(P.addU s κ B ε₀ r CF εadd n * P.addTk s κ B ε₀ r CF εadd n k)) *
      (((P.p n : ℝ) - P.s0 n) * Real.exp (P.psiG s κ B ε₀ r CF n
        (P.addU s κ B ε₀ r CF εadd n))) ^ k = Real.exp (-(gainLevel n + k)) := by
  obtain ⟨hu0, -, -, -⟩ := addU_spec hP hadd hfin
  have hm : (0 : ℝ) < (P.p n : ℝ) - P.s0 n := by
    have h1 : (P.s0 n : ℝ) < P.p n := by exact_mod_cast lt_of_le_of_lt hP.hsbar hP.hp
    linarith
  unfold addTk addXk
  rw [mul_div_cancel₀ _ hu0.ne', mul_pow, ← Real.exp_nat_mul, ← Real.exp_log hm,
    ← Real.exp_nat_mul, Real.exp_log hm, ← Real.exp_add, ← Real.exp_add,
    Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
  congr 1
  ring

/-- `∑_{k ∈ [1, s̄]} e^{-x-k} ≤ e^{-x}`. -/
lemma addGeom_x (m : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.Icc 1 m, Real.exp (-(x + k)) ≤ Real.exp (-x) := by
  have h := addGeom_le m (a := 1) one_pos
  have e : ∀ k : ℕ, Real.exp (-(x + k)) = Real.exp (-x) * Real.exp (-(k * 1)) := by
    intro k; rw [← Real.exp_add]; ring_nf
  simp_rw [e]
  rw [← Finset.mul_sum]
  have h2 : Real.exp (-1) / (1 - Real.exp (-1)) ≤ 1 := by
    have h3 := Real.exp_one_gt_d9
    have h4 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    rw [h4, div_le_one (by
      have : (Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith); linarith)]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have : (1 - (Real.exp 1)⁻¹) * Real.exp 1 = Real.exp 1 - 1 := by field_simp
    linarith
  calc Real.exp (-x) * ∑ k ∈ Finset.Icc 1 m, Real.exp (-(k * 1))
      ≤ Real.exp (-x) * 1 := mul_le_mul_of_nonneg_left (h.trans h2) (Real.exp_pos _).le
    _ = Real.exp (-x) := mul_one _

/-- The maximal bound of the proof of Theorem `appD:thm:addsum` (item `appD:it:gain-max`):
`P(𝓕 ∩ {X_A > T_{|A|}} for some added A) ≤ e^{-x}`, `x = log(e + log n)`. The bound is on the
outer measure.

Status: proved. -/
theorem addMaxEv_prob (hP : P.PhiHyp s κ B ε₀ r r₃ CF δ n) {εadd : ℕ → ℝ} (hadd : 0 < εadd n)
    (hfin : P.phiFinite s κ B ε₀ r CF n) :
    noiseLaw n (P.p n) (P.addMaxEv s κ B ε₀ r CF εadd n)ᶜ ≤
      ENNReal.ofReal (Real.exp (-gainLevel n)) := by
  set u := P.addU s κ B ε₀ r CF εadd n
  obtain ⟨hu0, hu1, -, -⟩ := addU_spec hP hadd hfin
  have hφ : 0 < P.phiG s κ B ε₀ r CF n := (hP.phi_basic hadd hfin).1
  have h2 : 0 < 1 - 2 * u * P.phiG s κ B ε₀ r CF n := by
    have := hu1; rw [lt_div_iff₀ (by positivity)] at this; linarith
  set F : Finset (Fin (P.p n)) → Noise n (P.p n) → ENNReal := fun A ↦
    (P.addFset s κ B ε₀ r n).indicator
      (fun ω ↦ ENNReal.ofReal (Real.exp (u * P.addX s κ B ε₀ r CF n A ω)))
  have hFm : ∀ A, Measurable (F A) := fun A ↦
    (((measurable_addX (s := s) (κ := κ) (B := B) (ε₀ := ε₀) (r := r) (CF := CF)
      A).const_mul u).exp.ennreal_ofReal).indicator measurableSet_addFset
  set T : ℕ → ℝ := fun k ↦ P.addTk s κ B ε₀ r CF εadd n k
  have hsub : (P.addMaxEv s κ B ε₀ r CF εadd n)ᶜ ⊆ ⋃ A ∈ (P.θ n).addSets (P.sbar n),
      {ω | ENNReal.ofReal (Real.exp (u * T A.card)) ≤ F A ω} := by
    intro ω hω
    simp only [addMaxEv, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨A, hA, hF, hlt⟩ := hω
    refine Set.mem_biUnion (Finset.mem_coe.2 hA) ?_
    show ENNReal.ofReal (Real.exp (u * T A.card)) ≤ F A ω
    simp only [F, Set.indicator_of_mem hF]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left hlt.le hu0.le))
  have hA : ∀ A ∈ (P.θ n).addSets (P.sbar n),
      noiseLaw n (P.p n) {ω | ENNReal.ofReal (Real.exp (u * T A.card)) ≤ F A ω} ≤
        ENNReal.ofReal (Real.exp (-(u * T A.card)) * ∏ j ∈ A, P.addY s κ B ε₀ r CF n u j) := by
    intro A hA
    have hc0 : ENNReal.ofReal (Real.exp (u * T A.card)) ≠ 0 := by simp [Real.exp_pos]
    refine (meas_ge_le_lintegral_div (hFm A).aemeasurable hc0 ENNReal.ofReal_ne_top).trans ?_
    have hm := addMGF hP hfin hA hu0 hu1
    have hy0 : 0 ≤ ∏ j ∈ A, P.addY s κ B ε₀ r CF n u j :=
      Finset.prod_nonneg fun j _ ↦ by unfold addY; positivity
    calc (∫⁻ ω, F A ω ∂noiseLaw n (P.p n)) / ENNReal.ofReal (Real.exp (u * T A.card))
        ≤ ENNReal.ofReal (∏ j ∈ A, P.addY s κ B ε₀ r CF n u j) /
            ENNReal.ofReal (Real.exp (u * T A.card)) := by gcongr
      _ = ENNReal.ofReal ((∏ j ∈ A, P.addY s κ B ε₀ r CF n u j) / Real.exp (u * T A.card)) := by
          rw [ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
      _ = _ := by rw [Real.exp_neg, div_eq_mul_inv, mul_comm]
  calc noiseLaw n (P.p n) (P.addMaxEv s κ B ε₀ r CF εadd n)ᶜ
      ≤ noiseLaw n (P.p n) (⋃ A ∈ (P.θ n).addSets (P.sbar n),
          {ω | ENNReal.ofReal (Real.exp (u * T A.card)) ≤ F A ω}) := measure_mono hsub
    _ ≤ ∑ A ∈ (P.θ n).addSets (P.sbar n), noiseLaw n (P.p n)
          {ω | ENNReal.ofReal (Real.exp (u * T A.card)) ≤ F A ω} := measure_biUnion_finset_le _ _
    _ ≤ ∑ A ∈ (P.θ n).addSets (P.sbar n), ENNReal.ofReal
          (Real.exp (-(u * T A.card)) * ∏ j ∈ A, P.addY s κ B ε₀ r CF n u j) :=
        Finset.sum_le_sum hA
    _ = ENNReal.ofReal (∑ A ∈ (P.θ n).addSets (P.sbar n),
          Real.exp (-(u * T A.card)) * ∏ j ∈ A, P.addY s κ B ε₀ r CF n u j) :=
        (ENNReal.ofReal_sum_of_nonneg fun A _ ↦ mul_nonneg (Real.exp_pos _).le
          (Finset.prod_nonneg fun j _ ↦ by unfold addY; positivity)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-gainLevel n)) := by
        apply ENNReal.ofReal_le_ofReal
        refine (addSets_sum_le (P.θ n) (P.sbar n) (fun k ↦ Real.exp (-(u * T k)))
          (fun k ↦ (Real.exp_pos _).le) _ (fun j ↦ by unfold addY; positivity)).trans ?_
        rw [addY_sum hP h2]
        simp_rw [show ∀ k : ℕ, Real.exp (-(u * T k)) * (((P.p n : ℝ) - P.s0 n) *
          Real.exp (P.psiG s κ B ε₀ r CF n u)) ^ k = Real.exp (-(gainLevel n + k)) from
            fun k ↦ addFirst hP hadd hfin k]
        exact addGeom_x _ _

variable (P s)

/-- The per-variable cost of the realized gain:
`e^{gain} = (1 + ε⁻¹)q̄ · 2α²ε_b²{nϑ² + τ_z²(τ_x² + κ)c²}/{2(1 - ε₋)}`, `q̄ = α²/(v₀λ^G)`
(proof of Theorem `appD:thm:addsum`, display `appD:eq:rep`; the paper splits it into a once-paid
part `Υ^{gain}` and a per-variable part). -/
noncomputable def addEgain (κ B ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 + (εadd n)⁻¹) * (s.α ^ 2 / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n)) *
    (2 * s.α ^ 2 * P.epsB s κ B ε₀ n ^ 2 *
      (n * P.ϑ s n ^ 2 + s.τz ^ 2 * (s.τx ^ 2 + κ) * P.addCc n ^ 2)) /
    (2 * (1 - P.epsMinus s κ B ε₀ CF n))

/-- The per-variable cost `ℓ_p = c₄ + (2c₂/ε_add)(|S₀|²/n)L̄²` of the odds bound. -/
noncomputable def addLp (κ B ε₀ r : ℝ) (εadd : ℕ → ℝ) (n : ℕ) : ℝ :=
  s.superC4 B ε₀ r + 2 * s.superC2 B κ ε₀ r / εadd n * ((P.s0 n : ℝ) ^ 2 / n) *
    s.Lbar (P.θ n) (P.sbar n) B κ ε₀ r ^ 2

/-- `W - ½ log(2π) - ℓ_p - (1 + ε_add)e^{gain}`. -/
noncomputable def addWc (κ B ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (n : ℕ) : ℝ :=
  P.W s n - Real.log (2 * Real.pi) / 2 - P.addLp s κ B ε₀ r εadd n
    - (1 + εadd n) * P.addEgain s κ B ε₀ r CF εadd n

/-- The coefficient `c_k = -k(W - ½ log(2π) - ℓ_p - (1 + ε)e^{gain}) + (ℓ_g/2 - u)T_k` of
`R^{fm}`. -/
noncomputable def addCk (κ B ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (n k : ℕ) : ℝ :=
  -(k * P.addWc s κ B ε₀ r CF εadd n) +
    (P.ellG s κ B ε₀ CF εadd n / 2 - P.addU s κ B ε₀ r CF εadd n) *
      P.addTk s κ B ε₀ r CF εadd n k

/-- The first-moment majorant `R^{fm} = ∑_A e^{c_{|A|}}e^{uX_A}1_𝓕` of the addition sum. -/
noncomputable def addRfm (κ B ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (n : ℕ) (ω : Noise n (P.p n)) : ℝ :=
  ∑ A ∈ (P.θ n).addSets (P.sbar n), Real.exp (P.addCk s κ B ε₀ r CF εadd n A.card) *
    (P.addFset s κ B ε₀ r n).indicator
      (fun ω ↦ Real.exp (P.addU s κ B ε₀ r CF εadd n * P.addX s κ B ε₀ r CF n A ω)) ω

/-- The margin `a = W - ½ log(2π) - ℓ_p - (1 + ε)e^{gain} - {(ℓ_g/(2u))(Ξ + ψ) - x - 2}`. -/
noncomputable def addMarg (κ B ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (n : ℕ) : ℝ :=
  P.addWc s κ B ε₀ r CF εadd n - (P.ellG s κ B ε₀ CF εadd n / (2 * P.addU s κ B ε₀ r CF εadd n) *
    (P.Xi n + P.psiG s κ B ε₀ r CF n (P.addU s κ B ε₀ r CF εadd n)) - gainLevel n - 2)

variable {P s}

lemma measurable_addRfm (κ B ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (n : ℕ) :
    Measurable (P.addRfm s κ B ε₀ r CF εadd n) := by
  unfold addRfm
  refine Finset.measurable_sum _ fun A _ ↦ measurable_const.mul ?_
  exact (((measurable_addX (s := s) (κ := κ) (B := B) (ε₀ := ε₀) (r := r) (CF := CF)
    A).const_mul _).exp).indicator measurableSet_addFset

lemma addRfm_nonneg (κ B ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (n : ℕ) (ω : Noise n (P.p n)) :
    0 ≤ P.addRfm s κ B ε₀ r CF εadd n ω := by
  unfold addRfm
  refine Finset.sum_nonneg fun A _ ↦ mul_nonneg (Real.exp_pos _).le ?_
  exact Set.indicator_nonneg (fun ω _ ↦ (Real.exp_pos _).le) ω

/-- The exponent bound of item `appD:it:fm-mean`: `c_k + k log(p - |S₀|) + kψ ≤ -ka`. -/
lemma addCk_le (hP : P.PhiHyp s κ B ε₀ r r₃ CF δ n) {εadd : ℕ → ℝ} (hadd : 0 < εadd n)
    (hfin : P.phiFinite s κ B ε₀ r CF n) {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (P.addCk s κ B ε₀ r CF εadd n k) * (((P.p n : ℝ) - P.s0 n) *
      Real.exp (P.psiG s κ B ε₀ r CF n (P.addU s κ B ε₀ r CF εadd n))) ^ k ≤
        Real.exp (-(k * P.addMarg s κ B ε₀ r CF εadd n)) := by
  set u := P.addU s κ B ε₀ r CF εadd n
  obtain ⟨hu0, hu1, hu2, -⟩ := addU_spec hP hadd hfin
  have hψ := (hP.phi_basic hadd hfin).2.1 u hu0 hu1
  have hm : (0 : ℝ) < (P.p n : ℝ) - P.s0 n := by
    have h1 : (P.s0 n : ℝ) < P.p n := by exact_mod_cast lt_of_le_of_lt hP.hsbar hP.hp
    linarith
  have hx0 : 0 ≤ gainLevel n := by
    unfold gainLevel
    have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hP.hn)
    exact Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set ℓ := Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
  have hℓ : ℓ = 1 + Real.log ((P.p n : ℝ) - P.s0 n) := by
    simp only [ℓ]; rw [Real.log_mul (Real.exp_pos 1).ne' hm.ne', Real.log_exp]
  have hΞ : P.Xi n = ℓ + gainLevel n + 2 := rfl
  set L := P.ellG s κ B ε₀ CF εadd n / (2 * u)
  have hL1 : 1 ≤ L := by
    simp only [L]; rw [le_div_iff₀ (by positivity)]; linarith
  rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_log hm, ← Real.exp_nat_mul,
    ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hTk : (P.ellG s κ B ε₀ CF εadd n / 2 - u) * P.addTk s κ B ε₀ r CF εadd n k =
      (L - 1) * (P.addXk n k + k * P.psiG s κ B ε₀ r CF n u) := by
    have hu' : P.addU s κ B ε₀ r CF εadd n ≠ 0 := hu0.ne'
    simp only [addTk, L, u]
    field_simp
  have hxk : P.addXk n k ≤ k * P.Xi n := by
    unfold addXk; rw [hΞ]
    have : gainLevel n ≤ k * gainLevel n := le_mul_of_one_le_left hx0 hk'
    nlinarith
  have h1 : (L - 1) * (P.addXk n k + k * P.psiG s κ B ε₀ r CF n u) ≤
      (L - 1) * (k * P.Xi n + k * P.psiG s κ B ε₀ r CF n u) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  unfold addCk addMarg
  rw [hTk]
  rw [hΞ] at h1 ⊢
  nlinarith

/-- The first moment of the addition sum (item `appD:it:fm-mean`): if `a ≥ 1`,
`E R^{fm} ≤ 1.6e^{-a}`.

Status: proved. -/
theorem addRfm_mean (hP : P.PhiHyp s κ B ε₀ r r₃ CF δ n) {εadd : ℕ → ℝ} (hadd : 0 < εadd n)
    (hfin : P.phiFinite s κ B ε₀ r CF n) (ha : 1 ≤ P.addMarg s κ B ε₀ r CF εadd n) :
    ∫⁻ ω, ENNReal.ofReal (P.addRfm s κ B ε₀ r CF εadd n ω) ∂noiseLaw n (P.p n) ≤
      ENNReal.ofReal (1.6 * Real.exp (-P.addMarg s κ B ε₀ r CF εadd n)) := by
  set u := P.addU s κ B ε₀ r CF εadd n
  obtain ⟨hu0, hu1, -, -⟩ := addU_spec hP hadd hfin
  have hφ : 0 < P.phiG s κ B ε₀ r CF n := (hP.phi_basic hadd hfin).1
  have h2 : 0 < 1 - 2 * u * P.phiG s κ B ε₀ r CF n := by
    have := hu1; rw [lt_div_iff₀ (by positivity)] at this; linarith
  set F : Finset (Fin (P.p n)) → Noise n (P.p n) → ENNReal := fun A ↦
    (P.addFset s κ B ε₀ r n).indicator
      (fun ω ↦ ENNReal.ofReal (Real.exp (u * P.addX s κ B ε₀ r CF n A ω)))
  have hFm : ∀ A, Measurable (F A) := fun A ↦
    (((measurable_addX (s := s) (κ := κ) (B := B) (ε₀ := ε₀) (r := r) (CF := CF)
      A).const_mul u).exp.ennreal_ofReal).indicator measurableSet_addFset
  have hpt : ∀ ω, ENNReal.ofReal (P.addRfm s κ B ε₀ r CF εadd n ω) =
      ∑ A ∈ (P.θ n).addSets (P.sbar n),
        ENNReal.ofReal (Real.exp (P.addCk s κ B ε₀ r CF εadd n A.card)) * F A ω := by
    intro ω
    unfold addRfm
    rw [ENNReal.ofReal_sum_of_nonneg fun A _ ↦ mul_nonneg (Real.exp_pos _).le
      (Set.indicator_nonneg (fun ω _ ↦ (Real.exp_pos _).le) ω)]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    by_cases hω : ω ∈ P.addFset s κ B ε₀ r n
    · simp only [F, Set.indicator_of_mem hω]; rfl
    · simp only [F, Set.indicator_of_notMem hω, ENNReal.ofReal_zero]
  simp_rw [hpt]
  rw [lintegral_finsetSum _ fun A _ ↦ (hFm A).const_mul _]
  simp_rw [lintegral_const_mul _ (hFm _)]
  have hy0 : ∀ A : Finset (Fin (P.p n)), 0 ≤ ∏ j ∈ A, P.addY s κ B ε₀ r CF n u j :=
    fun A ↦ Finset.prod_nonneg fun j _ ↦ by unfold addY; positivity
  calc ∑ A ∈ (P.θ n).addSets (P.sbar n), ENNReal.ofReal
        (Real.exp (P.addCk s κ B ε₀ r CF εadd n A.card)) * ∫⁻ ω, F A ω ∂noiseLaw n (P.p n)
      ≤ ∑ A ∈ (P.θ n).addSets (P.sbar n), ENNReal.ofReal
        (Real.exp (P.addCk s κ B ε₀ r CF εadd n A.card)) *
          ENNReal.ofReal (∏ j ∈ A, P.addY s κ B ε₀ r CF n u j) :=
        Finset.sum_le_sum fun A hA ↦ by gcongr; exact addMGF hP hfin hA hu0 hu1
    _ = ENNReal.ofReal (∑ A ∈ (P.θ n).addSets (P.sbar n),
          Real.exp (P.addCk s κ B ε₀ r CF εadd n A.card) *
            ∏ j ∈ A, P.addY s κ B ε₀ r CF n u j) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun A _ ↦ mul_nonneg (Real.exp_pos _).le (hy0 A)]
        exact Finset.sum_congr rfl fun A _ ↦ (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
    _ ≤ ENNReal.ofReal (1.6 * Real.exp (-P.addMarg s κ B ε₀ r CF εadd n)) := by
        apply ENNReal.ofReal_le_ofReal
        refine (addSets_sum_le (P.θ n) (P.sbar n)
          (fun k ↦ Real.exp (P.addCk s κ B ε₀ r CF εadd n k)) (fun k ↦ (Real.exp_pos _).le) _
          (fun j ↦ by unfold addY; positivity)).trans ?_
        rw [addY_sum hP h2]
        set a := P.addMarg s κ B ε₀ r CF εadd n
        have ha0 : 0 < a := by linarith
        refine (Finset.sum_le_sum fun k hk ↦ addCk_le hP hadd hfin
          (Finset.mem_Icc.1 hk).1).trans ?_
        refine (addGeom_le _ ha0).trans ?_
        have he : Real.exp (-a) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
        have he1 : Real.exp (-1) < 0.375 := by
          have := Real.exp_one_gt_d9
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
          linarith
        have hpos : 0 < 1 - Real.exp (-a) := by linarith
        rw [div_le_iff₀ hpos]
        have := Real.exp_pos (-a)
        nlinarith

end Problem

end BayesEIVR
