import BayesEIVR.AppE.CountAux1

/-!
# Supports with omissions: groups of weak coordinates, the slack condition and size bounds

Paper: Appendix E, Corollary `appE:cor:group` (A group of weak coordinates), subsection "The slack
condition" with Proposition `appE:prop:window` (The slack condition), and Lemma `appE:lem:size`
(Size bounds under the coherence condition). Corollary `appE:cor:count` (Counting form of the
omission rate) and the definitions of groupings are in `AppE/CountAux1.lean` (`Problem.count`).

Results: `Scales.group_fixed`, `Problem.group` (Corollary `appE:cor:group`) and
`Scales.groupHyp_single_iff` (its case `K = {j}`); `Problem.window_a`, `Problem.window_b`
(Proposition `appE:prop:window`, with the slack `Problem.windowEps`); `Truth.crossCorr_le`,
`Truth.coherence_le` (under D1, `ϑ, ϑ₀ ≤ τ_x² + κ`), `Problem.size_a`, `Problem.size_b`
(Lemma `appE:lem:size`).

Departures.
- Corollary `appE:cor:group`: the hypothesis at one `n` is `Scales.GroupHypAt`, and the grouping
  is the labeling `O ↦ decide (O ⊆ K)`, whose two fibers among the `k`-subsets of `S₀` are the
  `k`-subsets of `K` and the other `k`-subsets. The standing assumptions are not used and are
  omitted; `W > 0` for all large `n` is assumed, since `thr(w, ·, ·)` is used only for `w > 0`
  (it is monotone in `ℓ` only there). The slack only needs `ε ≥ 0`. `K ⊆ S₀` is assumed for all
  large `n`; `K ≠ ∅` is not used. The case `K = {j}` is the equivalence
  `Scales.groupHyp_single_iff` at one `n` with `w ≥ 0`.
- Proposition `appE:prop:window`: of the standing assumptions only A1 (in (a), for `ρ ≥ 0`) and
  A1, A2 (in (b), for Lemma `appB:lem:orders`(a)) are used. In (b) the slack is
  `windowEps = min{½, max{(ϑ² + ρ)^{1/2}, {(|S₀| + s̄) log(en)/n}^{1/3}}}` when the maximum is
  positive and `½` otherwise, so that it lies in `(0, ½]` for every `n` (condition `Slack`); for
  all large `n` it is the paper's expression. The cube root is `Real.rpow · (1/3)`.
- Lemma `appE:lem:size`: "`W ≥ c log{e(p - |S₀|)}` for all large `n`" is an eventual
  hypothesis; `ϑ₀ = 0` in (b) is assumed for all large `n`. In (b), D1 is not used. The
  constant bounds of (a) are `ϑ, ϑ₀ ≤ τ_x² + κ` (`Truth.crossCorr_le`, `Truth.coherence_le`),
  proved by polarization from the upper Loewner bound of D1 and `G ⪰ 0`.
-/

open Filter Topology Asymptotics Matrix

namespace BayesEIVR

/-! ### Corollary `appE:cor:group` -/

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- The hypothesis of Corollary `appE:cor:group` at one `n`, with `w` in place of `W`: for every
nonempty `O ⊆ S₀`, `Δ_O ≥ (1 + ε) thr(w, |O|⁻¹ log C(|K|, |O|), ν_O)` if `O ⊆ K` and
`Δ_O ≥ (1 + ε) thr(w, |O|⁻¹ log C(|S₀|, |O|), ν_O)` otherwise. -/
def GroupHypAt (w ε : ℝ) (K : Finset (Fin p)) : Prop :=
  ∀ O : Finset (Fin p), O.Nonempty → O ⊆ θ.supp →
    (O ⊆ K → (1 + ε) * thr w (Real.log (K.card.choose O.card) / O.card) (s.nu θ O) ≤
      s.DeltaO θ O) ∧
    (¬ O ⊆ K → (1 + ε) * thr w (Real.log (θ.supp.card.choose O.card) / O.card) (s.nu θ O) ≤
      s.DeltaO θ O)

/-- For `O ⊆ K ⊆ S₀`, the group of `O` under the labeling `O' ↦ [O' ⊆ K]` is the family of
`|O|`-subsets of `K`. -/
lemma omitGroup_subset {K O : Finset (Fin p)} (hKS : K ⊆ θ.supp) (hOK : O ⊆ K) :
    θ.omitGroup (fun O' ↦ decide (O' ⊆ K)) O = K.powersetCard O.card := by
  ext X
  simp only [Truth.omitGroup, Finset.mem_filter, Finset.mem_powersetCard, hOK, decide_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨-, hc⟩, hX⟩; exact ⟨hX, hc⟩
  · rintro ⟨hX, hc⟩; exact ⟨⟨hX.trans hKS, hc⟩, hX⟩

/-- Corollary `appE:cor:group` at one `n`, with `w > 0` in place of `W` and `ε ≥ 0`: if
`K ⊆ S₀` and the hypothesis `GroupHypAt` holds, then the grouping by `O ↦ [O ⊆ K]` satisfies
the grouped omission rate `appE:eq:grouped` with `ε`, and it has at most two groups of each size,
so `max_k log |𝒫_k| ≤ log 2`.

Status: proved. -/
theorem group_fixed {w ε : ℝ} (hw : 0 < w) (hε : 0 ≤ ε) {K : Finset (Fin p)}
    (hKS : K ⊆ θ.supp) (h : s.GroupHypAt θ w ε K) :
    s.GroupedAt θ w ε (fun O ↦ decide (O ⊆ K)) ∧
      (∀ k, θ.numGroups (fun O ↦ decide (O ⊆ K)) k ≤ 2) ∧
      θ.maxLogGroups (fun O ↦ decide (O ⊆ K)) ≤ Real.log 2 := by
  have hnum : ∀ k, θ.numGroups (fun O ↦ decide (O ⊆ K)) k ≤ 2 := fun k ↦
    (Finset.card_le_univ _).trans_eq (by simp)
  refine ⟨fun O hO hOS ↦ ?_, hnum, ?_⟩
  · by_cases hOK : O ⊆ K
    · rw [omitGroup_subset θ hKS hOK, Finset.card_powersetCard]
      exact (h O hO hOS).1 hOK
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) ((h O hO hOS).2 hOK)
      obtain ⟨h0, h1, -⟩ := Truth.log_card_omitGroup_bounds
        (g := fun O ↦ decide (O ⊆ K)) hO hOS
      exact thr_mono_ℓ hw (Real.sqrt_nonneg _) h0 h1
  · have := Truth.maxLogGroups_le hnum
    simpa using this

/-- `thr(w, 0, ν) = w` for `w ≥ 0`. -/
lemma thr_zero_ell {w : ℝ} (hw : 0 ≤ w) (ν : ℝ) : thr w 0 ν = w := by
  unfold thr
  split_ifs with h
  · rw [Real.sqrt_zero, mul_zero, add_zero, Real.sq_sqrt hw]
  · exact absurd (by positivity) h

/-- Corollary `appE:cor:group`, the case `K = {j}` at one `n` with `w ≥ 0`: the hypothesis asks
`Δ_{{j}} ≥ (1 + ε)w` and the uniform form `eq:C2-unif` for every other nonempty `O ⊆ S₀`.

Status: proved. -/
theorem groupHyp_single_iff {w ε : ℝ} (hw : 0 ≤ w) {j : Fin p} (hj : j ∈ θ.supp) :
    s.GroupHypAt θ w ε {j} ↔
      (1 + ε) * w ≤ s.DeltaO θ {j} ∧
        ∀ O : Finset (Fin p), O.Nonempty → O ⊆ θ.supp → O ≠ {j} →
          (1 + ε) * thr w (Real.log (θ.supp.card.choose O.card) / O.card) (s.nu θ O) ≤
            s.DeltaO θ O := by
  have hsing : Real.log (({j} : Finset (Fin p)).card.choose ({j} : Finset (Fin p)).card) /
      ({j} : Finset (Fin p)).card = 0 := by simp
  have hsub : ∀ O : Finset (Fin p), O.Nonempty → (O ⊆ {j} ↔ O = {j}) := fun O hO ↦
    hO.subset_singleton_iff
  constructor
  · intro h
    refine ⟨?_, fun O hO hOS hne ↦ (h O hO hOS).2 fun hs ↦ hne ((hsub O hO).1 hs)⟩
    have := (h {j} (Finset.singleton_nonempty j) (Finset.singleton_subset_iff.mpr hj)).1
      subset_rfl
    rwa [hsing, thr_zero_ell hw] at this
  · rintro ⟨h1, h2⟩ O hO hOS
    refine ⟨fun hs ↦ ?_, fun hs ↦ h2 O hO hOS fun he ↦ hs (he ▸ subset_rfl)⟩
    obtain rfl := (hsub O hO).1 hs
    rwa [hsing, thr_zero_ell hw]

end Scales

namespace Problem

variable (P : Problem) (s : Scales)

/-- Corollary `appE:cor:group` (A group of weak coordinates) for a problem sequence. Let `K` be
a deterministic set with `K ⊆ S₀` for all large `n`, let `ε ≥ 0` be fixed (the paper's
`ε ∈ (0, 1]`), assume `W > 0` for all large `n`, and suppose that for all large `n` every
nonempty `O ⊆ S₀` satisfies `Δ_O ≥ (1 + ε) thr(W, |O|⁻¹ log C(|K|, |O|), ν_O)` if `O ⊆ K` and
`Δ_O ≥ (1 + ε) thr(W, |O|⁻¹ log C(|S₀|, |O|), ν_O)` otherwise (`GroupHypAt`). Then the grouping
whose groups of size `k` are the `k`-subsets of `K` and the other `k`-subsets of `S₀` satisfies
the grouped omission rate `appE:eq:grouped` with `ε` for all large `n`, and
`|𝒫_k| ≤ 2`, `max_k log |𝒫_k| ≤ log 2` for every `n`.

Status: proved. -/
theorem group (K : ∀ n, Finset (Fin (P.p n))) {ε : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ᶠ n in atTop, 0 < P.W s n) (hKS : ∀ᶠ n in atTop, K n ⊆ (P.θ n).supp)
    (h : ∀ᶠ n in atTop, s.GroupHypAt (P.θ n) (P.W s n) ε (K n)) :
    (∀ᶠ n in atTop, s.GroupedAt (P.θ n) (P.W s n) ε (fun O ↦ decide (O ⊆ K n))) ∧
      ∀ n, (∀ k, (P.θ n).numGroups (fun O ↦ decide (O ⊆ K n)) k ≤ 2) ∧
        (P.θ n).maxLogGroups (fun O ↦ decide (O ⊆ K n)) ≤ Real.log 2 := by
  have hnum : ∀ n k, (P.θ n).numGroups (fun O ↦ decide (O ⊆ K n)) k ≤ 2 := fun n k ↦
    (Finset.card_le_univ _).trans_eq (by simp)
  refine ⟨?_, fun n ↦ ⟨hnum n, by simpa using Truth.maxLogGroups_le (hnum n)⟩⟩
  filter_upwards [hW, hKS, h] with n hw hK hn
  exact (s.group_fixed (P.θ n) hw hε hK hn).1

/-! ### Proposition `appE:prop:window` -/

lemma eventually_ρ_nonneg' (hA1 : P.A1) : ∀ᶠ n in atTop, 0 ≤ P.ρ n := by
  filter_upwards [eventually_orders hA1] with n hn0
  obtain ⟨hL, -, -, -, hlog, -, -, hn⟩ := hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := mul_ρ hn (P := P)
  have : 0 ≤ (n : ℝ) * P.ρ n := by
    rw [h]
    have : (0 : ℝ) ≤ P.sbar n := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ P.s0 n := Nat.cast_nonneg _
    positivity
  exact (mul_nonneg_iff_of_pos_left hn').mp this

lemma ϑ_nonneg (n : ℕ) : 0 ≤ P.ϑ s n :=
  Real.iSup_nonneg fun _ ↦ opNormRect_nonneg _

lemma ϑ₀_nonneg (n : ℕ) : 0 ≤ P.ϑ₀ s n :=
  Real.iSup_nonneg fun _ ↦ Real.sqrt_nonneg _

/-- Proposition `appE:prop:window`(a). Assume A1. If a deterministic `ε_add ∈ (0, ½]` satisfies
the second half of B4, `(ϑ² + ρ)/ε_add → 0`, then `ϑ → 0`; more precisely `ϑ² = o(ε_add)`.

Status: proved. -/
theorem window_a (hA1 : P.A1) {εadd : ℕ → ℝ} (hS : Slack εadd)
    (h : Tendsto (fun n ↦ (P.ϑ s n ^ 2 + P.ρ n) / εadd n) atTop (𝓝 0)) :
    Tendsto (P.ϑ s) atTop (𝓝 0) ∧ (fun n ↦ P.ϑ s n ^ 2) =o[atTop] εadd := by
  have hρ := P.eventually_ρ_nonneg' hA1
  have hq : Tendsto (fun n ↦ P.ϑ s n ^ 2 / εadd n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
    · exact Eventually.of_forall fun n ↦ div_nonneg (sq_nonneg _) (hS n).1.le
    · filter_upwards [hρ] with n hn
      exact div_le_div_of_nonneg_right (by linarith) (hS n).1.le
  have ho : (fun n ↦ P.ϑ s n ^ 2) =o[atTop] εadd :=
    (isLittleO_iff_tendsto' (Eventually.of_forall fun n h0 ↦ absurd h0 (hS n).1.ne')).2 hq
  refine ⟨?_, ho⟩
  have hsq : Tendsto (fun n ↦ P.ϑ s n ^ 2) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n ↦ P.ϑ s n ^ 2 / εadd n / 2) atTop (𝓝 0) := by
      simpa using hq.div_const 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun n ↦ sq_nonneg _) fun n ↦ ?_
    obtain ⟨h0, h1⟩ := hS n
    rw [div_div, le_div_iff₀ (by positivity)]
    have := sq_nonneg (P.ϑ s n)
    nlinarith
  have := hsq.sqrt
  simp only [Real.sqrt_zero] at this
  refine this.congr fun n ↦ ?_
  exact Real.sqrt_sq (P.ϑ_nonneg s n)

/-- The quantity `max{(ϑ² + ρ)^{1/2}, {(|S₀| + s̄) log(en)/n}^{1/3}}` of
Proposition `appE:prop:window`(b). -/
noncomputable def windowMax (n : ℕ) : ℝ :=
  max √(P.ϑ s n ^ 2 + P.ρ n)
    ((((P.s0 n : ℝ) + P.sbar n) * Real.log (Real.exp 1 * n) / n) ^ (1 / 3 : ℝ))

/-- The slack `ε_add = min{½, max{(ϑ² + ρ)^{1/2}, {(|S₀| + s̄) log(en)/n}^{1/3}}}` of
Proposition `appE:prop:window`(b), set to `½` when the maximum is not positive. -/
noncomputable def windowEps (n : ℕ) : ℝ :=
  if 0 < P.windowMax s n then min (1 / 2) (P.windowMax s n) else 1 / 2

/-- Proposition `appE:prop:window`(b). Assume A1 and A2. If `ϑ → 0`, then `ϑ² + ρ → 0`, and the
slack `ε_add = windowEps`, which for all large `n` equals
`min{½, max{(ϑ² + ρ)^{1/2}, {(|S₀| + s̄) log(en)/n}^{1/3}}}`, lies in `(0, ½]`, satisfies B4
and tends to zero.

Status: proved. -/
theorem window_b (hA1 : P.A1) (hA2 : P.A2) (hϑ : Tendsto (P.ϑ s) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.ϑ s n ^ 2 + P.ρ n) atTop (𝓝 0) ∧ Slack (P.windowEps s) ∧
      P.B4 s (P.windowEps s) ∧ Tendsto (P.windowEps s) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, P.windowEps s n = min (1 / 2) (P.windowMax s n) := by
  obtain ⟨hρ, hx, -⟩ := orders_a hA1 hA2
  set x : ℕ → ℝ := fun n ↦ ((P.s0 n : ℝ) + P.sbar n) * Real.log (Real.exp 1 * n) / n
    with hxdef
  have ha : Tendsto (fun n ↦ P.ϑ s n ^ 2 + P.ρ n) atTop (𝓝 0) := by
    simpa using (hϑ.pow 2).add hρ
  have hsa : Tendsto (fun n ↦ √(P.ϑ s n ^ 2 + P.ρ n)) atTop (𝓝 0) := by
    simpa using ha.sqrt
  have ht : Tendsto (fun n ↦ x n ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    have := hx.rpow_const (p := 1 / 3) (Or.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at this
  have hm : Tendsto (P.windowMax s) atTop (𝓝 0) := by
    exact hsa.max ht
  have hρ0 := P.eventually_ρ_nonneg' hA1
  -- eventually `x > 0`, so the maximum is positive
  have hxpos : ∀ᶠ n in atTop, 0 < x n := by
    filter_upwards [eventually_orders hA1] with n hn0
    obtain ⟨-, -, -, -, hlog, hs, -, hn⟩ := hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs' : (1 : ℝ) ≤ P.s0 n := by exact_mod_cast hs
    have hl : 0 < Real.log (Real.exp 1 * n) := by
      rw [Real.log_mul (Real.exp_ne_zero 1) hn'.ne', Real.log_exp]; linarith
    have : (0 : ℝ) ≤ P.sbar n := Nat.cast_nonneg _
    simp only [hxdef]
    positivity
  have hmpos : ∀ᶠ n in atTop, 0 < x n ^ (1 / 3 : ℝ) ∧ 0 < P.windowMax s n := by
    filter_upwards [hxpos] with n hn
    have := Real.rpow_pos_of_pos hn (1 / 3)
    exact ⟨this, lt_of_lt_of_le this (le_max_right _ _)⟩
  have heq : ∀ᶠ n in atTop, P.windowEps s n = min (1 / 2) (P.windowMax s n) := by
    filter_upwards [hmpos] with n hn
    unfold windowEps
    split_ifs with h
    · rfl
    · exact absurd hn.2 h
  have hhalf : ∀ᶠ n in atTop, P.windowMax s n ≤ 1 / 2 :=
    hm.eventually (ge_mem_nhds (by norm_num))
  have heq' : ∀ᶠ n in atTop, P.windowEps s n = P.windowMax s n := by
    filter_upwards [heq, hhalf] with n h1 h2
    rw [h1, min_eq_right h2]
  have hslack : Slack (P.windowEps s) := fun n ↦ by
    unfold windowEps
    split_ifs with h
    · exact ⟨lt_min (by norm_num) h, min_le_left _ _⟩
    · norm_num
  refine ⟨ha, hslack, ⟨?_, ?_⟩, hm.congr' (heq'.mono fun n h ↦ h.symm), heq⟩
  · -- the first half of B4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · exact Eventually.of_forall fun n ↦ by
        have := (hslack n).1
        have : (0 : ℝ) ≤ P.s0 n + P.sbar n := by positivity
        have hl : 0 ≤ Real.log (Real.exp 1 * n) := by
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · simp [h0]
          · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
            exact Real.log_nonneg (by nlinarith [Real.add_one_le_exp (1 : ℝ)])
        positivity
    · filter_upwards [heq', hxpos, hmpos] with n he hxp hmp
      have hx0 := hxp.le
      set t := x n ^ (1 / 3 : ℝ) with htdef
      have ht3 : t ^ 3 = x n := by
        rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
      have htm : t ≤ P.windowEps s n := by rw [he]; exact le_max_right _ _
      have hε : 0 < P.windowEps s n := (hslack n).1
      rw [← div_div]
      change x n / P.windowEps s n ^ 2 ≤ t
      rw [div_le_iff₀ (by positivity), ← ht3]
      have : t ^ 2 ≤ P.windowEps s n ^ 2 := pow_le_pow_left₀ hmp.1.le htm 2
      nlinarith [hmp.1]
  · -- the second half of B4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsa ?_ ?_
    · filter_upwards [hρ0] with n hn
      exact div_nonneg (by positivity) (hslack n).1.le
    · filter_upwards [heq', hρ0] with n he hn
      have ha0 : 0 ≤ P.ϑ s n ^ 2 + P.ρ n := by positivity
      have hsm : √(P.ϑ s n ^ 2 + P.ρ n) ≤ P.windowEps s n := by rw [he]; exact le_max_left _ _
      rw [div_le_iff₀ (hslack n).1]
      have := Real.mul_self_sqrt ha0
      nlinarith [Real.sqrt_nonneg (P.ϑ s n ^ 2 + P.ρ n)]

end Problem

/-! ### Lemma `appE:lem:size` -/

namespace Truth

variable {n p : ℕ} (s : Scales) (θ : Truth n p)

/-- Polarization: if `vᵀGv ≤ c‖v‖²` for every `v` vanishing off `U`, then
`2|xᵀGy| ≤ c(‖x‖² + ‖y‖²)` for all `x, y` vanishing off `U` (as `G ⪰ 0`). -/
lemma two_abs_dot_G_le {U : Finset (Fin p)} {c : ℝ} (hc : 0 ≤ c)
    (hU : ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) → v ⬝ᵥ (θ.G s *ᵥ v) ≤ c * sqNorm v)
    {x y : Fin p → ℝ} (hx : ∀ j ∉ U, x j = 0) (hy : ∀ j ∉ U, y j = 0) :
    2 * |x ⬝ᵥ (θ.G s *ᵥ y)| ≤ c * (sqNorm x + sqNorm y) := by
  have hsym : y ⬝ᵥ (θ.G s *ᵥ x) = x ⬝ᵥ (θ.G s *ᵥ y) := dot_mulVec_symm' (θ.G_transpose s) x y
  have hp := hU (x + y) fun j hj ↦ by simp [hx j hj, hy j hj]
  have hm := hU (x - y) fun j hj ↦ by simp [hx j hj, hy j hj]
  have hp0 := θ.dot_G_nonneg s (x + y)
  have hm0 := θ.dot_G_nonneg s (x - y)
  have ep : (x + y) ⬝ᵥ (θ.G s *ᵥ (x + y)) =
      x ⬝ᵥ (θ.G s *ᵥ x) + 2 * x ⬝ᵥ (θ.G s *ᵥ y) + y ⬝ᵥ (θ.G s *ᵥ y) := by
    simp only [mulVec_add, dotProduct_add, add_dotProduct]; rw [hsym]; ring
  have em : (x - y) ⬝ᵥ (θ.G s *ᵥ (x - y)) =
      x ⬝ᵥ (θ.G s *ᵥ x) - 2 * x ⬝ᵥ (θ.G s *ᵥ y) + y ⬝ᵥ (θ.G s *ᵥ y) := by
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct]; rw [hsym]; ring
  have hn : sqNorm (x + y) + sqNorm (x - y) = 2 * sqNorm x + 2 * sqNorm y := by
    simp only [sqNorm, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 := mul_nonneg hc (sqNorm_nonneg (x + y))
  have h2 := mul_nonneg hc (sqNorm_nonneg (x - y))
  have h3 : c * sqNorm (x + y) + c * sqNorm (x - y) = 2 * (c * sqNorm x) + 2 * (c * sqNorm y) := by
    rw [← mul_add, hn]; ring
  rw [mul_add]
  rcases abs_cases (x ⬝ᵥ (θ.G s *ᵥ y)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- Under the upper Loewner bound of D1 on `𝒰`, `ϑ ≤ τ_x² + κ` (any `c ≥ 0` in place of
`τ_x² + κ`): `G_{S₀, U \ S₀}` is a block of `G_U`. -/
lemma crossCorr_le {sbar : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      v ⬝ᵥ (θ.G s *ᵥ v) ≤ c * sqNorm v) :
    θ.crossCorr s sbar ≤ c := by
  refine Real.iSup_le (fun U ↦ opNormRect_le _ hc fun x y hx hy ↦ ?_) hc
  have hUS : θ.supp ⊆ U.1 := (mem_calU.1 U.2).1
  have e : x ⬝ᵥ (θ.Gblk s θ.supp (U.1 \ θ.supp) *ᵥ y) =
      extZero x ⬝ᵥ (θ.G s *ᵥ extZero y) := by
    rw [extZero_dotProduct]
    congr 1
    funext i
    exact submatrix_mulVec (θ.G s) y i
  have h := two_abs_dot_G_le s θ hc (hD1 U.1 U.2) (x := extZero x) (y := extZero y)
    (fun j hj ↦ extZero_of_not_mem x fun h ↦ hj (hUS h))
    (fun j hj ↦ extZero_of_not_mem y fun h ↦ hj (Finset.mem_sdiff.1 h).1)
  rw [sqNorm_extZero, sqNorm_extZero, hx, hy] at h
  rw [e]
  linarith

/-- Under the upper Loewner bound of D1 on `S₀`, `ϑ₀ ≤ τ_x² + κ` (any `c ≥ 0` in place of
`τ_x² + κ`): `G_{j, S₀ \ {j}}` is part of a row of `G_{S₀}`. -/
lemma coherence_le {c : ℝ} (hc : 0 ≤ c)
    (hS : ∀ v : Fin p → ℝ, (∀ j ∉ θ.supp, v j = 0) → v ⬝ᵥ (θ.G s *ᵥ v) ≤ c * sqNorm v) :
    θ.coherence s ≤ c := by
  refine Real.iSup_le (fun j ↦ ?_) hc
  set t := ∑ i ∈ θ.supp.erase j, θ.G s j i ^ 2 with ht
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set u : Fin p → ℝ := fun i ↦ if i ∈ θ.supp.erase j then θ.G s j i else 0 with hu
  set e : Fin p → ℝ := Pi.single (j : Fin p) √t with he
  have hu0 : ∀ i ∉ θ.supp, u i = 0 := fun i hi ↦ by
    simp [hu, Finset.mem_erase, hi]
  have he0 : ∀ i ∉ θ.supp, e i = 0 := fun i hi ↦ by
    have : i ≠ (j : Fin p) := fun h ↦ hi (h ▸ j.2)
    simp [he, this]
  have hGu : (θ.G s *ᵥ u) j = t := by
    simp only [mulVec, dotProduct, hu, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ht]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsu : sqNorm u = t := by
    simp only [sqNorm, hu, ite_pow, zero_pow two_ne_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hse : sqNorm e = t := by
    simp only [sqNorm, he]
    rw [Finset.sum_eq_single (j : Fin p) (fun i _ hi ↦ by simp [hi])
      (by simp)]
    simp [Real.sq_sqrt ht0]
  have h := two_abs_dot_G_le s θ hc hS he0 hu0
  rw [he, single_dotProduct, hGu, hsu, ← he, hse, abs_of_nonneg (by positivity)] at h
  rcases ht0.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_right (by linarith) hpos
  · rw [← hzero, Real.sqrt_zero]; exact hc

end Truth

/-- A bound `|f| ≤ C g` with `C ≥ 0` for all large `n` gives `f = O(g)`. -/
lemma isBigO_of_abs_le {f g : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ n in atTop, |f n| ≤ C * g n) : f =O[atTop] g :=
  IsBigO.of_bound C (h.mono fun n hn ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hn.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC))

/-- The real inequality behind the third bound of `appE:lem:size`(b): with `N = n`, `a = s̄`,
`u = |S₀| + log n`, `L = log(e(p - |S₀|))`, `t = ϑ²` and `Nρ = u + aL`. -/
lemma size_b3_aux {N a u L ρ V c C t : ℝ} (hN : 0 < N) (ha : 0 ≤ a) (haN : a ≤ N)
    (hL : 0 ≤ L) (hc : 0 < c) (hLV : c * L ≤ V) (hρ : N * ρ = u + a * L) (ht0 : 0 ≤ t)
    (ht : t ≤ C * ρ) :
    a ^ 2 * (t ^ 2 + ρ ^ 2) ≤
      2 * (C ^ 2 + 1) * (1 + 1 / c) * (N * (u ^ 2 / N) + a ^ 4 * L * (V / N ^ 2)) := by
  have hN2 : 0 < N ^ 2 := by positivity
  have hV : 0 ≤ V := le_trans (by positivity) hLV
  have ht2 : t ^ 2 ≤ C ^ 2 * ρ ^ 2 := by
    have := pow_le_pow_left₀ ht0 ht 2
    rwa [mul_pow] at this
  have h1 : a ^ 2 * (t ^ 2 + ρ ^ 2) ≤ (C ^ 2 + 1) * (a ^ 2 * ρ ^ 2) := by
    have := mul_le_mul_of_nonneg_left ht2 (sq_nonneg a)
    nlinarith
  have hρ2 : a ^ 2 * ρ ^ 2 * N ^ 2 = a ^ 2 * (u + a * L) ^ 2 := by
    rw [← hρ]; ring
  have h2 : a ^ 2 * ρ ^ 2 ≤ 2 * (a ^ 2 * u ^ 2 / N ^ 2) + 2 * (a ^ 4 * L ^ 2 / N ^ 2) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, le_div_iff₀ hN2, hρ2]
    nlinarith [sq_nonneg (a * u - a * a * L)]
  have h3 : a ^ 2 * u ^ 2 / N ^ 2 ≤ N * (u ^ 2 / N) := by
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hN.ne', div_le_iff₀ hN2]
    have : a ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ ha haN 2
    nlinarith [sq_nonneg u]
  have h4 : a ^ 4 * L ^ 2 / N ^ 2 ≤ 1 / c * (a ^ 4 * L * (V / N ^ 2)) := by
    rw [show 1 / c * (a ^ 4 * L * (V / N ^ 2)) = a ^ 4 * L * (V / c) / N ^ 2 by
      field_simp]
    refine div_le_div_of_nonneg_right ?_ hN2.le
    have : L ≤ V / c := by rw [le_div_iff₀ hc]; linarith
    have ha4 : 0 ≤ a ^ 4 * L := by positivity
    nlinarith
  have hX : 0 ≤ N * (u ^ 2 / N) := by positivity
  have hY : 0 ≤ a ^ 4 * L * (V / N ^ 2) := by positivity
  have hc1 : 0 ≤ 1 / c := by positivity
  have hC : 0 ≤ C ^ 2 + 1 := by positivity
  calc a ^ 2 * (t ^ 2 + ρ ^ 2) ≤ (C ^ 2 + 1) * (a ^ 2 * ρ ^ 2) := h1
    _ ≤ (C ^ 2 + 1) * (2 * (N * (u ^ 2 / N)) + 2 * (1 / c * (a ^ 4 * L * (V / N ^ 2)))) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
    _ ≤ (C ^ 2 + 1) * (2 * (1 + 1 / c) * (N * (u ^ 2 / N) + a ^ 4 * L * (V / N ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        nlinarith [mul_nonneg hc1 hX]
    _ = 2 * (C ^ 2 + 1) * (1 + 1 / c) * (N * (u ^ 2 / N) + a ^ 4 * L * (V / N ^ 2)) := by ring

namespace Problem

variable (P : Problem) (s : Scales)

/-- The inequalities of A1 and Lemma `appB:lem:orders`(a) used in `appE:lem:size`, for all large
`n`: with `L = log(e(p - |S₀|))`, `1 ≤ n`, `1 ≤ |S₀| ≤ n`, `s̄ ≤ n`, `1 ≤ L ≤ n`, `0 ≤ ρ ≤ 1`,
`0 ≤ log n`, `|S₀| + log n ≤ n` and `nρ = |S₀| + log n + s̄L`. -/
lemma size_facts (hA1 : P.A1) (hA2 : P.A2) : ∀ᶠ n : ℕ in atTop,
    (1 : ℝ) ≤ n ∧ (1 : ℝ) ≤ P.s0 n ∧ (P.s0 n : ℝ) ≤ n ∧ (P.sbar n : ℝ) ≤ n ∧
    1 ≤ Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ∧
    Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ n ∧
    0 ≤ P.ρ n ∧ P.ρ n ≤ 1 ∧ 0 ≤ Real.log n ∧ (P.s0 n : ℝ) + Real.log n ≤ n ∧
    (n : ℝ) * P.ρ n = P.s0 n + Real.log n +
      P.sbar n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) := by
  obtain ⟨hρ, -, hev3⟩ := orders_a hA1 hA2
  filter_upwards [eventually_orders hA1, hA1.1, hev3, hρ.eventually (gt_mem_nhds one_pos),
    P.eventually_ρ_nonneg' hA1] with n h1 h2 h3 h4 h5
  obtain ⟨hL, -, -, -, hlog, hs, -, hn⟩ := h1
  obtain ⟨-, -, -, h24⟩ := h2
  obtain ⟨h31, -, h33⟩ := h3
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hρn : (n : ℝ) * P.ρ n ≤ n := by nlinarith
  have hs0 : (P.s0 n : ℝ) ≤ n := by
    have : P.s0 n ≤ n := by omega
    exact_mod_cast this
  have hsb : (P.sbar n : ℝ) ≤ n := by
    have : P.sbar n ≤ n := by omega
    exact_mod_cast this
  exact ⟨hn', by exact_mod_cast hs, hs0, hsb, hL, by linarith, h5, h4.le, hlog, by linarith,
    mul_ρ hn⟩

/-- Lemma `appE:lem:size`(a) (Size bounds under the coherence condition). Assume A1, A2 and D1,
and `W ≥ c log{e(p - |S₀|)}` for a fixed `c > 0` and all large `n`. If
`s̄² = o[n log{e(p - |S₀|)}]`, then E3 holds.

Status: proved. -/
theorem size_a (hA1 : P.A1) (hA2 : P.A2) {κ : ℝ} {δD : ℕ → ℝ} (hD1 : P.D1 s κ δD) {c : ℝ}
    (hc : 0 < c)
    (hW : ∀ᶠ n in atTop, c * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ P.W s n)
    (h : (fun n ↦ (P.sbar n : ℝ) ^ 2) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) :
    P.E3 s := by
  set L : ℕ → ℝ := fun n ↦ Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) with hLdef
  set V : ℕ → ℝ := fun n ↦ P.W s n + Real.log (P.s0 n) with hVdef
  have hκ := hD1.1
  have hc' : 0 ≤ s.τx ^ 2 + κ := by have := sq_nonneg s.τx; linarith
  have hfac := P.size_facts hA1 hA2
  have hVL : ∀ᶠ n in atTop, c * L n ≤ V n ∧ c ≤ V n := by
    filter_upwards [hfac, hW] with n hf hw
    obtain ⟨-, hs, -, -, hL, -⟩ := hf
    have : 0 ≤ Real.log (P.s0 n) := Real.log_nonneg hs
    have hcL : c ≤ c * L n := by nlinarith
    exact ⟨by simp only [hVdef] at hw ⊢; linarith, by simp only [hVdef] at hw ⊢; linarith⟩
  have hbnd : ∀ᶠ n in atTop, P.ϑ s n ≤ s.τx ^ 2 + κ ∧ P.ϑ₀ s n ≤ s.τx ^ 2 + κ := by
    filter_upwards [hD1.2] with n hn
    obtain ⟨-, -, hU⟩ := hn
    exact ⟨Truth.crossCorr_le s _ hc' fun U hU' v hv ↦ (hU U hU' v hv).2,
      Truth.coherence_le s _ hc' fun v hv ↦ (hU _ ((P.θ n).supp_mem_calU _) v hv).2⟩
  have hO1 : (fun n : ℕ ↦ (n : ℝ) * L n) =O[atTop] fun n : ℕ ↦ (n : ℝ) * V n := by
    refine isBigO_of_abs_le (C := 1 / c) (by positivity) ?_
    filter_upwards [hfac, hVL] with n hf hv
    obtain ⟨hn, -, -, -, hL, -⟩ := hf
    rw [abs_of_nonneg (by simp only [hLdef] at hL ⊢; positivity), div_mul_eq_mul_div, one_mul,
      le_div_iff₀ hc]
    nlinarith [hv.1]
  have hO2 : (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) * L n)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 * V n := by
    refine isBigO_of_abs_le (C := 1 / c) (by positivity) ?_
    filter_upwards [hfac, hVL] with n hf hv
    obtain ⟨hn, -, -, -, hL, -⟩ := hf
    rw [abs_of_nonneg (by simp only [hLdef] at hL ⊢; positivity), div_mul_eq_mul_div, one_mul,
      le_div_iff₀ hc]
    have := mul_le_mul_of_nonneg_left hv.1 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
    nlinarith
  have hO3 : (fun n : ℕ ↦ (n : ℝ) * L n * ((n : ℝ) * L n)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 3 * V n := by
    refine isBigO_of_abs_le (C := 1 / c) (by positivity) ?_
    filter_upwards [hfac, hVL] with n hf hv
    obtain ⟨hn, -, -, -, hL, hLn, -⟩ := hf
    simp only [hLdef] at hL hLn ⊢
    rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
    have h1 : (n : ℝ) * L n * ((n : ℝ) * L n) ≤ (n : ℝ) ^ 3 * L n := by
      have := mul_le_mul_of_nonneg_left hLn (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * L n)
      simp only [hLdef] at this ⊢
      nlinarith
    have := mul_le_mul_of_nonneg_left hv.1 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
    nlinarith
  have hsV := h.trans_isBigO hO1
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (isBigO_of_abs_le (C := (s.τx ^ 2 + κ) ^ 2) (sq_nonneg _) ?_).trans_isLittleO hsV
    filter_upwards [hbnd] with n hb
    have h0 := P.ϑ₀_nonneg s n
    rw [abs_of_nonneg (by positivity)]
    have := pow_le_pow_left₀ h0 hb.2 2
    nlinarith [sq_nonneg (P.sbar n : ℝ)]
  · have hg : (fun n : ℕ ↦ (n : ℝ) * (P.sbar n : ℝ) ^ 2) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) * L n) :=
      (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO h
    refine (isBigO_of_abs_le (C := 1) zero_le_one ?_).trans_isLittleO (hg.trans_isBigO hO2)
    filter_upwards [hfac] with n hf
    obtain ⟨-, -, hs0, -⟩ := hf
    rw [abs_of_nonneg (by positivity), one_mul, mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_left hs0 (sq_nonneg _)
  · refine (isBigO_of_abs_le (C := (s.τx ^ 2 + κ) ^ 4 + 1) (by positivity) ?_).trans_isLittleO
      hsV
    filter_upwards [hbnd, hfac] with n hb hf
    obtain ⟨-, -, -, -, -, -, hρ0, hρ1, -⟩ := hf
    have h0 := P.ϑ_nonneg s n
    rw [abs_of_nonneg (by positivity)]
    have h4 := pow_le_pow_left₀ h0 hb.1 4
    have h5 : P.ρ n ^ 2 ≤ 1 := by nlinarith
    have hs2 := sq_nonneg (P.sbar n : ℝ)
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h4 h5) hs2]
  · refine (isBigO_of_abs_le (C := (s.τx ^ 2 + κ) ^ 2 + 1) (by positivity) ?_).trans_isLittleO
      ((h.mul h).trans_isBigO hO3)
    filter_upwards [hbnd, hfac] with n hb hf
    obtain ⟨-, -, -, -, -, -, hρ0, hρ1, -⟩ := hf
    have h0 := P.ϑ_nonneg s n
    rw [abs_of_nonneg (by positivity)]
    have h2 := pow_le_pow_left₀ h0 hb.1 2
    have hs4 : 0 ≤ (P.sbar n : ℝ) ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_left (add_le_add h2 hρ1) hs4
    nlinarith

/-- Lemma `appE:lem:size`(b) (Size bounds under the coherence condition). Assume A1 and A2, and
`W ≥ c log{e(p - |S₀|)}` for a fixed `c > 0` and all large `n`. If B2 holds, `ϑ₀ = 0` and
`ϑ² ≤ Cρ` for all large `n`, and `s̄⁴ log{e(p - |S₀|)} = o(n³)`, then E3 holds.

Status: proved. -/
theorem size_b (hA1 : P.A1) (hA2 : P.A2) {c : ℝ} (hc : 0 < c)
    (hW : ∀ᶠ n in atTop, c * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ P.W s n)
    (hB2 : P.B2 s) (hϑ0 : ∀ᶠ n in atTop, P.ϑ₀ s n = 0) {C : ℝ}
    (hϑ : ∀ᶠ n in atTop, P.ϑ s n ^ 2 ≤ C * P.ρ n)
    (h : (fun n ↦ (P.sbar n : ℝ) ^ 4 * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ 3) :
    P.E3 s := by
  set L : ℕ → ℝ := fun n ↦ Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) with hLdef
  set V : ℕ → ℝ := fun n ↦ P.W s n + Real.log (P.s0 n) with hVdef
  have hfac := P.size_facts hA1 hA2
  have hVL : ∀ᶠ n in atTop, c * L n ≤ V n ∧ c ≤ V n ∧ P.W s n ≤ V n ∧ 0 ≤ P.W s n := by
    filter_upwards [hfac, hW] with n hf hw
    obtain ⟨-, hs, -, -, hL, -⟩ := hf
    have : 0 ≤ Real.log (P.s0 n) := Real.log_nonneg hs
    have hcL : c ≤ c * L n := by nlinarith
    simp only [hVdef, hLdef] at hw hcL ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- comparison functions
  have hOW1 : (fun n : ℕ ↦ (n : ℝ) * P.W s n) =O[atTop] fun n : ℕ ↦ (n : ℝ) * V n := by
    refine isBigO_of_abs_le (C := 1) zero_le_one ?_
    filter_upwards [hVL] with n hv
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hv.2.2.2), one_mul]
    exact mul_le_mul_of_nonneg_left hv.2.2.1 (Nat.cast_nonneg _)
  have hOW2 : (fun n : ℕ ↦ (n : ℝ) ^ 2 * P.W s n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 * V n := by
    refine isBigO_of_abs_le (C := 1) zero_le_one ?_
    filter_upwards [hVL] with n hv
    rw [abs_of_nonneg (mul_nonneg (by positivity) hv.2.2.2), one_mul]
    exact mul_le_mul_of_nonneg_left hv.2.2.1 (by positivity)
  have hOc3 : (fun n : ℕ ↦ (n : ℝ) ^ 3) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 3 * V n := by
    refine isBigO_of_abs_le (C := 1 / c) (by positivity) ?_
    filter_upwards [hVL] with n hv
    rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
    have := mul_le_mul_of_nonneg_left hv.2.1 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
    linarith
  have hOn : (fun n : ℕ ↦ (n : ℝ) ^ 3 * (1 / (n : ℝ))) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 * V n := by
    refine isBigO_of_abs_le (C := 1 / c) (by positivity) ?_
    filter_upwards [hVL, hfac] with n hv hf
    obtain ⟨hn, -⟩ := hf
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [show (n : ℝ) ^ 3 * (1 / (n : ℝ)) = (n : ℝ) ^ 2 by field_simp,
      abs_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
    have := mul_le_mul_of_nonneg_left hv.2.1 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
    linarith
  have hOn3 : (fun n : ℕ ↦ (n : ℝ) ^ 3 * (V n / (n : ℝ) ^ 2)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * V n := by
    refine isBigO_of_abs_le (C := 1) zero_le_one ?_
    filter_upwards [hVL, hfac] with n hv hf
    obtain ⟨hn, -⟩ := hf
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hV0 : 0 ≤ V n := by linarith [hv.2.1]
    rw [show (n : ℝ) ^ 3 * (V n / (n : ℝ) ^ 2) = (n : ℝ) * V n by field_simp,
      abs_of_nonneg (by positivity), one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `ϑ₀ = 0`
    refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [hϑ0] with n h0
    simp [h0]
  · -- `s̄²|S₀| ≤ ½(s̄⁴L/n + n²·(|S₀| + log n)²/n)`
    have h1 : (fun n ↦ (P.sbar n : ℝ) ^ 4 * L n * (1 / (n : ℝ))) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ 2 * V n :=
      (h.mul_isBigO (isBigO_refl (fun n : ℕ ↦ 1 / (n : ℝ)) atTop)).trans_isBigO hOn
    have h2 : (fun n : ℕ ↦ (n : ℝ) ^ 2 * (((P.s0 n : ℝ) + Real.log n) ^ 2 / n)) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ 2 * V n :=
      ((isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop).mul_isLittleO hB2).trans_isBigO hOW2
    refine (isBigO_of_abs_le (C := 1 / 2) (by norm_num) ?_).trans_isLittleO (h1.add h2)
    filter_upwards [hfac] with n hf
    obtain ⟨hn, hs, -, -, hL, -, -, -, hlog, -⟩ := hf
    simp only [hLdef] at hL ⊢
    have hn0 : (0 : ℝ) < n := by linarith
    set a := (P.sbar n : ℝ) ^ 2
    set b := (P.s0 n : ℝ)
    have ha0 : 0 ≤ a := by positivity
    rw [abs_of_nonneg (by positivity)]
    have hamgm : a ^ 2 / n + n * b ^ 2 - 2 * (a * b) = (a - n * b) ^ 2 / n := by
      field_simp; ring
    have hq : 0 ≤ (a - n * b) ^ 2 / n := by positivity
    have e4 : (P.sbar n : ℝ) ^ 4 = a ^ 2 := by simp only [a]; ring
    have hA : a ^ 2 / n ≤ (P.sbar n : ℝ) ^ 4 * L n * (1 / (n : ℝ)) := by
      rw [e4, mul_one_div]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg a]) hn0.le
    have hB : (n : ℝ) * b ^ 2 ≤ (n : ℝ) ^ 2 * ((b + Real.log n) ^ 2 / n) := by
      rw [show (n : ℝ) ^ 2 * ((b + Real.log n) ^ 2 / n) = n * (b + Real.log n) ^ 2 by
        field_simp]
      refine mul_le_mul_of_nonneg_left ?_ hn0.le
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    change a * b ≤ 1 / 2 * ((P.sbar n : ℝ) ^ 4 * L n * (1 / (n : ℝ)) +
      (n : ℝ) ^ 2 * ((b + Real.log n) ^ 2 / n))
    linarith
  · -- `s̄²(ϑ⁴ + ρ²)`, through `size_b3_aux`
    have h3a : (fun n : ℕ ↦ (n : ℝ) * (((P.s0 n : ℝ) + Real.log n) ^ 2 / n)) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) * V n :=
      ((isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO hB2).trans_isBigO hOW1
    have h3b : (fun n ↦ (P.sbar n : ℝ) ^ 4 * L n * (V n / (n : ℝ) ^ 2)) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) * V n :=
      (h.mul_isBigO (isBigO_refl (fun n : ℕ ↦ V n / (n : ℝ) ^ 2) atTop)).trans_isBigO hOn3
    refine (isBigO_of_abs_le (C := 2 * (C ^ 2 + 1) * (1 + 1 / c)) (by positivity)
      ?_).trans_isLittleO (h3a.add h3b)
    filter_upwards [hfac, hVL, hϑ] with n hf hv hϑn
    obtain ⟨hn, hs, -, hsb, hL, -, hρ0, -, hlog, -, hmul⟩ := hf
    simp only [hLdef] at hL hmul ⊢
    have h0 := P.ϑ_nonneg s n
    rw [abs_of_nonneg (by positivity)]
    have key := size_b3_aux (N := n) (a := P.sbar n) (u := P.s0 n + Real.log n)
      (L := L n) (ρ := P.ρ n) (V := V n) (c := c) (C := C) (t := P.ϑ s n ^ 2)
      (by linarith) (Nat.cast_nonneg _) hsb (by linarith) hc hv.1
      (by rw [hmul]) (sq_nonneg _) hϑn
    calc (P.sbar n : ℝ) ^ 2 * (P.ϑ s n ^ 4 + P.ρ n ^ 2)
        = (P.sbar n : ℝ) ^ 2 * ((P.ϑ s n ^ 2) ^ 2 + P.ρ n ^ 2) := by ring
      _ ≤ _ := key
  · -- `s̄⁴(ϑ² + ρ) ≤ (|C| + 1)s̄⁴L`
    refine (isBigO_of_abs_le (C := |C| + 1) (by positivity) ?_).trans_isLittleO
      (h.trans_isBigO hOc3)
    filter_upwards [hfac, hϑ] with n hf hϑn
    obtain ⟨-, -, -, -, hL, -, hρ0, hρ1, -⟩ := hf
    rw [abs_of_nonneg (by positivity)]
    have hCρ : C * P.ρ n ≤ |C| * P.ρ n := mul_le_mul_of_nonneg_right (le_abs_self C) hρ0
    have hs4 : 0 ≤ (P.sbar n : ℝ) ^ 4 := by positivity
    have hsum : P.ϑ s n ^ 2 + P.ρ n ≤ (|C| + 1) * L n := by
      have := abs_nonneg C
      nlinarith
    have := mul_le_mul_of_nonneg_left hsum hs4
    linarith

end Problem

end BayesEIVR
