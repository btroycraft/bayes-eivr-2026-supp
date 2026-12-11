import BayesEIVR.AppD.AddsumAux12

/-!
# The addition sum: the order `u`, the first moment and the maximal bound

Paper: Appendix D (`app:supermodels`), proof of Theorem `appD:thm:addsum`: the choice of the
order `u = u^{fm}` from the infimum defining `φ`, the first-moment bound `appD:eq:first-moment`
and the maximal bound (item `appD:it:gain-max`).

* `Problem.addU`: an order `u` with `0 < u < 1/(2φ^G)`, `u ≤ ℓ_g/2` and
  `(ℓ_g/(2u))(1 + ψ(u)/Ξ) ≤ φ + 1/Ξ` (`addU_spec`).
* `addY_sum`: `∑_{j ∉ S₀} y_j = (p - |S₀|)e^{ψ(u)}`.
* `addSets_sum_le`: `∑_{A} f(|A|)∏_{j ∈ A} y_j ≤ ∑_{k=1}^{s̄} f(k)(∑_{j ∉ S₀} y_j)^k` (the count of
  `appD:eq:first-moment`, without Maclaurin's inequality).
* `addXk`: `x_k = x + k log{e(p - |S₀|)}`, `x = log(e + log n)` (the paper's `x_k` with
  `log binom(p - |S₀|, k)` replaced by its bound `k log{e(p - |S₀|)}` and `log{π²(k + 1)²/6}`
  by `0`;
  `∑_k e^{-x_k}(p - |S₀|)^k ≤ e^{-x}` still holds); `addTk = (x_k + kψ(u))/u`.
* `addMaxEv`, `addMaxEv_prob`: `P{𝓕 ∩ {X_A > T_{|A|}} for some A} ≤ e^{-x}` (item
  `appD:it:gain-max`).
-/

open MeasureTheory Matrix Filter

namespace BayesEIVR

namespace Problem

variable (P : Problem) (s : Scales)

/-- The requirements on the order `u` of the first-moment bound (proof of Theorem
`appD:thm:addsum`): `0 < u < 1/(2φ^G)`, `u ≤ ℓ_g/2` and `(ℓ_g/(2u))(1 + ψ(u)/Ξ) ≤ φ + 1/Ξ`. -/
def addUspec (κ B ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (n : ℕ) (u : ℝ) : Prop :=
  0 < u ∧ u < 1 / (2 * P.phiG s κ B ε₀ r CF n) ∧ u ≤ P.ellG s κ B ε₀ CF εadd n / 2 ∧
    P.ellG s κ B ε₀ CF εadd n / (2 * u) * (1 + P.psiG s κ B ε₀ r CF n u / P.Xi n) ≤
      P.gainExp s κ B ε₀ r CF εadd n + 1 / P.Xi n

open Classical in
/-- The order `u = u^{fm}` of the first-moment bound, chosen by `addUspec` (`1` if there is no
such `u`, which does not occur under the standing assumptions, `addU_spec`). -/
noncomputable def addU (κ B ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (n : ℕ) : ℝ :=
  if h : ∃ u, P.addUspec s κ B ε₀ r CF εadd n u then h.choose else 1

/-- `x_k = x + k log{e(p - |S₀|)}` with `x = log(e + log n)`. -/
noncomputable def addXk (n k : ℕ) : ℝ :=
  gainLevel n + k * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))

/-- `T_k = (x_k + kψ(u))/u` at `u = addU`. -/
noncomputable def addTk (κ B ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (n k : ℕ) : ℝ :=
  (P.addXk n k + k * P.psiG s κ B ε₀ r CF n (P.addU s κ B ε₀ r CF εadd n)) /
    P.addU s κ B ε₀ r CF εadd n

/-- The maximal event of item `appD:it:gain-max`: `X_A ≤ T_{|A|}` on `𝓕`, for every added set. -/
def addMaxEv (κ B ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (n : ℕ) : Set (Noise n (P.p n)) :=
  {ω | ∀ A ∈ (P.θ n).addSets (P.sbar n), ω ∈ P.addFset s κ B ε₀ r n →
    P.addX s κ B ε₀ r CF n A ω ≤ P.addTk s κ B ε₀ r CF εadd n A.card}

variable {P s} {κ B ε₀ r r₃ CF δ : ℝ} {n : ℕ}

/-- The order `u` exists: the infimum defining `φ` is approached within `1/Ξ`. -/
lemma addU_spec (hP : P.PhiHyp s κ B ε₀ r r₃ CF δ n) {εadd : ℕ → ℝ} (hadd : 0 < εadd n)
    (hfin : P.phiFinite s κ B ε₀ r CF n) :
    P.addUspec s κ B ε₀ r CF εadd n (P.addU s κ B ε₀ r CF εadd n) := by
  obtain ⟨-, -, hne, hge, -⟩ := hP.phi_basic hadd hfin
  have hΞ : 0 < P.Xi n := by
    have h1 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hP.hn)
    have h2 : 0 ≤ Real.log (Real.exp 1 + Real.log n) :=
      Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
    unfold Xi; linarith [hP.hL]
  have hlt : P.gainExp s κ B ε₀ r CF εadd n < P.gainExp s κ B ε₀ r CF εadd n + 1 / P.Xi n :=
    lt_add_of_pos_right _ (by positivity)
  obtain ⟨x, hx, hxlt⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨u, hu0, hu1, hu2, rfl⟩ := hx
  have hex : ∃ u, P.addUspec s κ B ε₀ r CF εadd n u := ⟨u, hu0, hu1, hu2, hxlt.le⟩
  unfold addU
  rw [dif_pos hex]
  exact hex.choose_spec

/-- `∑_{j ∉ S₀} y_j = (p - |S₀|)e^{ψ(u)}` for `0 < u < 1/(2φ^G)`. -/
lemma addY_sum (hP : P.PhiHyp s κ B ε₀ r r₃ CF δ n) {u : ℝ}
    (h2 : 0 < 1 - 2 * u * P.phiG s κ B ε₀ r CF n) :
    ∑ j ∈ (P.θ n).suppᶜ, P.addY s κ B ε₀ r CF n u j =
      ((P.p n : ℝ) - P.s0 n) * Real.exp (P.psiG s κ B ε₀ r CF n u) := by
  have hcard := P.card_compl_supp n
  have hm : (0 : ℝ) < (P.p n : ℝ) - P.s0 n := by
    have h1 : (P.s0 n : ℝ) < P.p n := by exact_mod_cast lt_of_le_of_lt hP.hsbar hP.hp
    linarith
  have hne : ((P.θ n).suppᶜ).Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < ((P.θ n).suppᶜ.card : ℕ) := by rw [hcard]; exact hm
    exact_mod_cast this
  unfold psiG addY
  have hS : 0 < 1 / ((P.p n : ℝ) - P.s0 n) * ∑ j ∈ (P.θ n).suppᶜ,
      Real.exp (u * s.α ^ 2 * s.scoreBias (P.θ n) j ^ 2 /
        (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n
          * (1 - 2 * u * P.phiG s κ B ε₀ r CF n))) := by
    refine mul_pos (by positivity) (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) hne)
  rw [Real.exp_sub, Real.exp_log hS, show (1 / 2 : ℝ) * Real.log (1 - 2 * u *
    P.phiG s κ B ε₀ r CF n) = Real.log (√(1 - 2 * u * P.phiG s κ B ε₀ r CF n)) by
      rw [Real.log_sqrt h2.le]; ring, Real.exp_log (Real.sqrt_pos.2 h2), ← Finset.sum_div]
  field_simp

/-- The count of the first-moment bound: for `f ≥ 0` and `y ≥ 0`,
`∑_{A added} f(|A|)∏_{j ∈ A} y_j ≤ ∑_{k = 1}^{s̄} f(k)(∑_{j ∉ S₀} y_j)^k`. -/
lemma addSets_sum_le {p : ℕ} (θ : Truth n p) (sbar : ℕ) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (y : Fin p → ℝ) (hy : ∀ j, 0 ≤ y j) :
    ∑ A ∈ θ.addSets sbar, f A.card * ∏ j ∈ A, y j ≤
      ∑ k ∈ Finset.Icc 1 sbar, f k * (∑ j ∈ θ.suppᶜ, y j) ^ k := by
  have hmaps : ∀ A ∈ θ.addSets sbar, A.card ∈ Finset.Icc 1 sbar := by
    intro A hA
    obtain ⟨-, h1, h2⟩ := Truth.mem_addSets.1 hA
    exact Finset.mem_Icc.2 ⟨h1, h2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have e : ∀ A ∈ (θ.addSets sbar).filter (fun A ↦ A.card = k),
      f A.card * ∏ j ∈ A, y j = f k * ∏ j ∈ A, y j := by
    intro A hA; rw [(Finset.mem_filter.1 hA).2]
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hf k)
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := θ.suppᶜ.powersetCard k)
    (fun A hA ↦ ?_) fun A _ _ ↦ Finset.prod_nonneg fun j _ ↦ hy j) ?_
  · obtain ⟨hA, hk⟩ := Finset.mem_filter.1 hA
    obtain ⟨hsub, -, -⟩ := Truth.mem_addSets.1 hA
    exact Finset.mem_powersetCard.2 ⟨hsub, hk⟩
  · exact addSum_powersetCard_le _ y (fun j _ ↦ hy j) k

/-- `∑_{k ∈ [1, m]} e^{-ka} ≤ e^{-a}/(1 - e^{-a})` for `a > 0`. -/
lemma addGeom_le (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∑ k ∈ Finset.Icc 1 m, Real.exp (-(k * a)) ≤ Real.exp (-a) / (1 - Real.exp (-a)) := by
  have hr0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hr1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have e : ∀ k : ℕ, Real.exp (-(k * a)) = Real.exp (-a) ^ k := by
    intro k; rw [← Real.exp_nat_mul]; ring_nf
  simp_rw [e]
  have h := geom_sum_Ico_le_of_lt_one (m := 1) (n := m + 1) hr0 hr1
  rw [pow_one] at h
  have hI : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := rfl
  rw [hI]; exact h

end Problem

end BayesEIVR
