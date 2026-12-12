import BayesEIVR.AppC.Sandwich
import BayesEIVR.AppB.Orders

/-!
# Groupings of the omitted sets and the counting form of the omission rate

Paper: Appendix E, subsection "Threshold function", the paragraph after Lemma `appE:lem:T`
(groupings, display `appE:eq:grouped`) and Corollary `appE:cor:count` (Counting form of the
omission rate).

Representation. A grouping `𝒫 = (𝒫₁, …, 𝒫_{|S₀|})` is given by a labeling
`g : Finset (Fin p) → ι` (any type `ι` with decidable equality): `𝒫_k` is the partition of the
`k`-subsets of `S₀` into the nonempty fibers of `g`. Every partition arises in this way, and
conversely. The group of `O` is `𝒢(O) = {O' ⊆ S₀ : |O'| = |O|, g(O') = g(O)}`
(`Truth.omitGroup`), the number of groups is `|𝒫_k| = |g({k-subsets of S₀})|`
(`Truth.numGroups`), and `max_k log |𝒫_k|` is `Truth.maxLogGroups`, the maximum over
`0 ≤ k ≤ |S₀|` (the term `k = 0` is `log 1 = 0`, and every term is `≥ 0`, so this is the
paper's maximum over `1 ≤ k ≤ |S₀|` when `S₀ ≠ ∅`). The grouped omission rate
`appE:eq:grouped` at one `n`, with `w` in place of `W`, is `Scales.GroupedAt`. For a problem
sequence the grouping is a labeling at every `n`; it depends on `n` only (not on the data), so it
is deterministic.

Results: `Scales.groupedAt_const_iff` (the trivial grouping gives the uniform form
`eq:C2-unif`), `le_thr_of_nonneg`, `thr_add_nu_le`, `Scales.count_fixed` and `Problem.count`
(Corollary `appE:cor:count`).

Departures.
- Corollary `appE:cor:count` is proved with a different, explicit grouping: the gaps are binned
  on the arithmetic grid `Δ_O/W ∈ [1 + iδ, 1 + (i+1)δ)` and the variance ratios on the grid
  `ν_O ∈ [jδ, (j+1)δ)`, with `δ = ε/16`, and all sets with `Δ_O ≥ (1 + Iδ)W`, where
  `I = ⌈72C/ε⌉` and `C = propC2C` is the constant of Proposition `prop:C2`, form one top bin
  (`Scales.countLabel`). Sets in the top bin satisfy the grouped rate for any grouping, because
  `thr(W, ℓ, ν_O) ≤ (1 + ν_O²)(W + log|S₀|) ≤ 3CW`. Thus the number of groups is bounded by the
  explicit constant `N = (I + 1)(⌊16√C/ε⌋ + 1)` (`Scales.countN`), which depends only on `ε` and
  the fixed constants; this is stronger than the paper's `log |𝒫_k| ≤ log log n + O_ε(1)`,
  which is also stated. The lower bound `ν_O ≥ C₁` of the paper's proof is not needed (the ratio
  grid is arithmetic).
- Only the hypotheses that are used are assumed: A1, C1, D1, D2 (with `ε₀ > 0` and the radius
  condition, for Lemma `appC:lem:sandwich`), `Λ ≥ 0` and C2; A2, D3 and E1 are not assumed. The
  fixed-`n` form `Scales.count_fixed` needs only `w > 0`, `log |S₀| ≤ 2w` (which follows from
  `|S₀| ≤ n` and `Λ ≥ 0`) and C2 at that `n`.
- `Problem.count` gives the grouping explicitly (`Problem.countGrouping`) rather than as an
  existential; the bound on `|𝒫_k|` holds for all large `n`.
-/

open Filter Topology Asymptotics Matrix

namespace BayesEIVR

/-! ### Groupings -/

namespace Truth

variable {n p : ℕ} (θ : Truth n p) {ι : Type*} [DecidableEq ι]

/-- The group `𝒢(O)` of `O` under the grouping given by the labeling `g`: the sets
`O' ⊆ S₀` with `|O'| = |O|` and the same label as `O` (paragraph before `appE:eq:grouped`). -/
noncomputable def omitGroup (g : Finset (Fin p) → ι) (O : Finset (Fin p)) :
    Finset (Finset (Fin p)) :=
  (θ.supp.powersetCard O.card).filter fun O' ↦ g O' = g O

/-- The number `|𝒫_k|` of groups of `k`-subsets of `S₀` under the labeling `g`. -/
noncomputable def numGroups (g : Finset (Fin p) → ι) (k : ℕ) : ℕ :=
  ((θ.supp.powersetCard k).image g).card

/-- `max_k log |𝒫_k|`, the maximum over `0 ≤ k ≤ |S₀|`. -/
noncomputable def maxLogGroups (g : Finset (Fin p) → ι) : ℝ :=
  (Finset.range (θ.supp.card + 1)).sup' Finset.nonempty_range_add_one
    fun k ↦ Real.log (θ.numGroups g k)

variable {θ}

lemma mem_omitGroup_self {g : Finset (Fin p) → ι} {O : Finset (Fin p)} (hO : O ⊆ θ.supp) :
    O ∈ θ.omitGroup g O :=
  Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hO, rfl⟩, rfl⟩

lemma one_le_card_omitGroup {g : Finset (Fin p) → ι} {O : Finset (Fin p)} (hO : O ⊆ θ.supp) :
    1 ≤ (θ.omitGroup g O).card :=
  Finset.card_pos.mpr ⟨O, mem_omitGroup_self hO⟩

lemma card_omitGroup_le (g : Finset (Fin p) → ι) (O : Finset (Fin p)) :
    (θ.omitGroup g O).card ≤ θ.supp.card.choose O.card :=
  (Finset.card_filter_le _ _).trans (Finset.card_powersetCard _ _).le

/-- `0 ≤ |O|⁻¹ log |𝒢(O)| ≤ |O|⁻¹ log C(|S₀|, |O|) ≤ log |S₀|` for nonempty `O ⊆ S₀`. -/
lemma log_card_omitGroup_bounds {g : Finset (Fin p) → ι} {O : Finset (Fin p)}
    (hO : O.Nonempty) (hOS : O ⊆ θ.supp) :
    0 ≤ Real.log (θ.omitGroup g O).card / O.card ∧
      Real.log (θ.omitGroup g O).card / O.card ≤
        Real.log (θ.supp.card.choose O.card) / O.card ∧
      Real.log (θ.supp.card.choose O.card) / O.card ≤ Real.log θ.supp.card := by
  have hc : (0 : ℝ) < O.card := by exact_mod_cast hO.card_pos
  have h1 : (1 : ℝ) ≤ (θ.omitGroup g O).card := by exact_mod_cast one_le_card_omitGroup hOS
  have h2 : ((θ.omitGroup g O).card : ℝ) ≤ θ.supp.card.choose O.card := by
    exact_mod_cast card_omitGroup_le g O
  have h3 : ((θ.supp.card.choose O.card : ℕ) : ℝ) ≤ (θ.supp.card : ℝ) ^ O.card := by
    exact_mod_cast Nat.choose_le_pow _ _
  refine ⟨div_nonneg (Real.log_nonneg h1) hc.le,
    div_le_div_of_nonneg_right (Real.log_le_log (by linarith) h2) hc.le, ?_⟩
  rw [div_le_iff₀ hc]
  calc Real.log (θ.supp.card.choose O.card) ≤ Real.log ((θ.supp.card : ℝ) ^ O.card) :=
        Real.log_le_log (by linarith) h3
    _ = Real.log θ.supp.card * O.card := by rw [Real.log_pow]; ring

lemma maxLogGroups_nonneg (g : Finset (Fin p) → ι) : 0 ≤ θ.maxLogGroups g :=
  (Real.log_natCast_nonneg _).trans
    (Finset.le_sup' (fun k ↦ Real.log (θ.numGroups g k)) (Finset.mem_range.mpr (Nat.succ_pos _)))

/-- A bound `|𝒫_k| ≤ N` for every `k` gives `max_k log |𝒫_k| ≤ log N`. -/
lemma maxLogGroups_le {g : Finset (Fin p) → ι} {N : ℕ} (h : ∀ k, θ.numGroups g k ≤ N) :
    θ.maxLogGroups g ≤ Real.log N := by
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  rcases Nat.eq_zero_or_pos (θ.numGroups g k) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast h k)

end Truth

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p) {ι : Type*} [DecidableEq ι]

/-- The grouped omission rate `appE:eq:grouped` at one `n`, with slack `ε` and `w` in place of
`W`, for the grouping given by the labeling `g`: for every nonempty `O ⊆ S₀`,
`Δ_O ≥ (1 + ε) thr(w, |O|⁻¹ log |𝒢(O)|, ν_O)`. -/
def GroupedAt (w ε : ℝ) (g : Finset (Fin p) → ι) : Prop :=
  ∀ O : Finset (Fin p), O.Nonempty → O ⊆ θ.supp →
    (1 + ε) * thr w (Real.log (θ.omitGroup g O).card / O.card) (s.nu θ O) ≤ s.DeltaO θ O

/-- The trivial grouping (one group of all `k`-subsets for each `k`) has
`|𝒢(O)| = C(|S₀|, |O|)`, and for it the grouped omission rate `appE:eq:grouped` is the uniform
form `eq:C2-unif` of C2 (the paragraph before `appE:cor:count`).

Status: proved. -/
theorem groupedAt_const_iff (w ε : ℝ) :
    s.GroupedAt θ w ε (fun _ ↦ ()) ↔ s.C2unifAt θ w ε := by
  have h : ∀ O : Finset (Fin p), (θ.omitGroup (fun _ ↦ ()) O).card =
      θ.supp.card.choose O.card := fun O ↦ by
    simp [Truth.omitGroup, Finset.card_powersetCard]
  simp only [GroupedAt, C2unifAt, h]

end Scales

/-! ### Two properties of `thr` for `ν ≥ 0` -/

section ThrAux

variable {w ℓ ν : ℝ}

/-- `thr(w, ℓ, ν) ≥ w + ℓ` for `ν ≥ 0`. -/
lemma le_thr_of_nonneg (hw : 0 < w) (hℓ : 0 ≤ ℓ) (hν : 0 ≤ ν) : w + ℓ ≤ thr w ℓ ν := by
  rcases hν.lt_or_eq with h | h
  · exact le_thr hw hℓ h
  · subst h; rw [thr_zero_nu hw hℓ]

/-- `thr(w, ℓ, ν + η) ≤ (1 + η)² thr(w, ℓ, ν)` for `ν, η ≥ 0` (an additive form of the scaling
bound in the proof of `appE:cor:count`). -/
lemma thr_add_nu_le (hw : 0 < w) (hℓ : 0 ≤ ℓ) (hν : 0 ≤ ν) {η : ℝ} (hη : 0 ≤ η) :
    thr w ℓ (ν + η) ≤ (1 + η) ^ 2 * thr w ℓ ν := by
  have hT := le_thr_of_nonneg hw hℓ hν
  have hT0 : 0 ≤ thr w ℓ ν := by linarith
  have hsl : √ℓ ≤ √(thr w ℓ ν) := Real.sqrt_le_sqrt (by linarith)
  have key : √(thr w ℓ (ν + η)) ≤ √(thr w ℓ ν) + η * √ℓ := by
    rcases hν.lt_or_eq with h | h
    · have := sqrt_thr_nu_le hw hℓ h (le_add_of_nonneg_right hη)
      rwa [add_sub_cancel_left] at this
    · subst h
      rw [zero_add, thr_zero_nu hw hℓ]
      rcases hη.lt_or_eq with h' | h'
      · have hb := (le_min_iff.mp (thr_bounds hw hℓ h').2).2
        calc √(thr w ℓ η) ≤ √((√(w + ℓ) + η * √ℓ) ^ 2) := Real.sqrt_le_sqrt hb
          _ = √(w + ℓ) + η * √ℓ := Real.sqrt_sq (by positivity)
      · subst h'; rw [thr_zero_nu hw hℓ]; simp
  have hTν : 0 ≤ thr w ℓ (ν + η) := by
    linarith [le_thr_of_nonneg hw hℓ (add_nonneg hν hη)]
  have h2 : √(thr w ℓ (ν + η)) ≤ (1 + η) * √(thr w ℓ ν) := by
    nlinarith [mul_le_mul_of_nonneg_left hsl hη]
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  rwa [Real.sq_sqrt hTν, mul_pow, Real.sq_sqrt hT0] at h3

/-- `(1 + ε/2)(1 + ε/16)³ ≤ 1 + ε` for `0 ≤ ε ≤ 1`. -/
lemma count_poly {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (1 + ε / 2) * (1 + ε / 16) ^ 3 ≤ 1 + ε := by
  have h2 : ε ^ 2 ≤ ε := by nlinarith
  have h3 : ε ^ 3 ≤ ε := by nlinarith
  have h4 : ε ^ 4 ≤ ε := by nlinarith
  nlinarith

end ThrAux

/-! ### Corollary `appE:cor:count` -/

namespace Scales

variable (s : Scales)

/-- The number `I = ⌈72C/ε⌉` of gap bins below the top bin in Corollary `appE:cor:count`, with
`C = propC2C` the constant of Proposition `prop:C2`. -/
noncomputable def countI (B κ ε₀ r ε : ℝ) : ℕ := ⌈72 * s.propC2C B κ ε₀ r / ε⌉₊

/-- The largest ratio bin `J = ⌊√C/(ε/16)⌋` in Corollary `appE:cor:count`. -/
noncomputable def countJ (B κ ε₀ r ε : ℝ) : ℕ := ⌊√(s.propC2C B κ ε₀ r) / (ε / 16)⌋₊

/-- The bound `N = (I + 1)(J + 1)` on the number of groups in Corollary `appE:cor:count`; it
depends only on `ε` and the fixed constants. -/
noncomputable def countN (B κ ε₀ r ε : ℝ) : ℕ :=
  (s.countI B κ ε₀ r ε + 1) * (s.countJ B κ ε₀ r ε + 1)

lemma one_le_propC2C {B κ ε₀ r : ℝ} (hκ : 0 ≤ κ) (hε₀ : 0 < ε₀) : 1 ≤ s.propC2C B κ ε₀ r := by
  have hc1 := s.sandwichC1_nonneg (B := B) (r := r) hκ
  have := s.ω_pos
  have := s.α_pos
  have := s.τx_pos
  unfold propC2C
  have : 0 ≤ 2 * (1 + s.ω * B ^ 2) * s.sandwichC1 B κ r / (ε₀ * s.α * s.τx ^ 2) := by
    positivity
  linarith

variable {n p : ℕ} (θ : Truth n p)

/-- The label `(i, j)` of `O` in the grouping of Corollary `appE:cor:count`, with `δ = ε/16`:
`i = min{I, ⌊(Δ_O/w - 1)/δ⌋}` and `j = ⌊ν_O/δ⌋`. -/
noncomputable def countLabel (w B κ ε₀ r ε : ℝ) (O : Finset (Fin p)) : ℕ × ℕ :=
  (min (s.countI B κ ε₀ r ε) ⌊(s.DeltaO θ O / w - 1) / (ε / 16)⌋₊, ⌊s.nu θ O / (ε / 16)⌋₊)

/-- Under the hypotheses of `identification`: `0 ≤ ν_O`, `1 + ν_O² ≤ C` and `ν_O ≤ √C` for every
nonempty `O`, with `C = propC2C` (Lemma `appC:lem:sandwich`(b) and D2). -/
lemma nu_count_bounds (hn : 0 < n) {sbar : ℕ} {B κ δ ε₀ r : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hr : s.RadiusCond B r) (hε₀ : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r)
    (O : Finset (Fin p)) (hO : O.Nonempty) :
    0 ≤ s.nu θ O ∧ 1 + s.nu θ O ^ 2 ≤ s.propC2C B κ ε₀ r ∧
      s.nu θ O ≤ √(s.propC2C B κ ε₀ r) := by
  obtain ⟨-, ⟨hνO, hνc⟩, hν0, -⟩ := s.sandwich_lemma θ hn hB hκ hδ0 hδ hD1 hr hε₀ hD2
  have hα := s.α_pos
  have hω := s.ω_pos
  have hτ := s.τx_pos
  have hc1 := s.sandwichC1_nonneg (B := B) (r := r) hκ
  have hden : 0 < ε₀ * (s.α * s.τx ^ 2) / (2 * (1 + s.ω * B ^ 2)) := by positivity
  have hbar : s.nuBarSq θ ≤ s.propC2C B κ ε₀ r - 1 := by
    have h1 : s.sandwichC1 B κ r / s.lamD θ B κ δ r ≤
        s.sandwichC1 B κ r / (ε₀ * (s.α * s.τx ^ 2) / (2 * (1 + s.ω * B ^ 2))) :=
      div_le_div_of_nonneg_left hc1 hden hD2.2.1
    have e : s.sandwichC1 B κ r / (ε₀ * (s.α * s.τx ^ 2) / (2 * (1 + s.ω * B ^ 2))) =
        2 * (1 + s.ω * B ^ 2) * s.sandwichC1 B κ r / (ε₀ * s.α * s.τx ^ 2) := by
      field_simp
    rw [propC2C]
    linarith
  have h0 : 0 ≤ s.nu θ O := Real.sqrt_nonneg _
  have hle : s.nu θ O ≤ √(s.nuBarSq θ) := hνO O hO
  have hsq : s.nu θ O ^ 2 ≤ s.nuBarSq θ := by
    have := pow_le_pow_left₀ h0 hle 2
    rwa [Real.sq_sqrt hν0] at this
  refine ⟨h0, by linarith, hle.trans (Real.sqrt_le_sqrt (by linarith))⟩

/-- Corollary `appE:cor:count` at a fixed `n ≥ 1`, under the hypotheses of `identification`
(C1, D1, the radius condition, `ε₀ > 0`, D2), with `w > 0` in place of `W` and
`log |S₀| ≤ 2w`: if C2 holds at this `n` with `ε ∈ (0, 1]`, then the grouping `countLabel`
satisfies the grouped omission rate `appE:eq:grouped` with `ε/2` in place of `ε`, and
`|𝒫_k| ≤ N = countN` for every `k`.

Status: proved. -/
theorem count_fixed (hn : 0 < n) {sbar : ℕ} {B κ δ ε₀ r : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hr : s.RadiusCond B r) (hε₀ : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r)
    {w ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : 0 < w) (hlog : Real.log θ.supp.card ≤ 2 * w)
    (hC2 : s.C2At θ w ε) :
    s.GroupedAt θ w (ε / 2) (s.countLabel θ w B κ ε₀ r ε) ∧
      ∀ k, θ.numGroups (s.countLabel θ w B κ ε₀ r ε) k ≤ s.countN B κ ε₀ r ε := by
  have hν := s.nu_count_bounds θ hn hB hκ hδ0 hδ hD1 hr hε₀ hD2
  have hC1 := s.one_le_propC2C (B := B) (r := r) hκ hε₀
  set C := s.propC2C B κ ε₀ r with hCdef
  set I := s.countI B κ ε₀ r ε with hIdef
  set g := s.countLabel θ w B κ ε₀ r ε with hgdef
  have hd0 : 0 < ε / 16 := by positivity
  -- every gap is at least `w`
  have hgap : ∀ O : Finset (Fin p), O.Nonempty → O ⊆ θ.supp → w ≤ s.DeltaO θ O := by
    intro O hO hOS
    have h := hC2 O hO hOS
    have hl : 0 ≤ Real.log (s.omitCount θ O) / O.card :=
      div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    have ht := le_thr_of_nonneg hw hl (hν O hO).1
    nlinarith
  refine ⟨fun O hO hOS ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨hl0, -, hl2⟩ := Truth.log_card_omitGroup_bounds (g := g) hO hOS
    have hl2' : Real.log (θ.omitGroup g O).card / O.card ≤ Real.log θ.supp.card := by
      obtain ⟨-, h1, h2⟩ := Truth.log_card_omitGroup_bounds (g := g) hO hOS
      exact h1.trans h2
    clear hl2
    set ℓG := Real.log (θ.omitGroup g O).card / O.card with hℓG
    obtain ⟨hνO0, hνOC, -⟩ := hν O hO
    have hΔO := hgap O hO hOS
    have hx0 : 0 ≤ (s.DeltaO θ O / w - 1) / (ε / 16) :=
      div_nonneg (by rw [sub_nonneg, le_div_iff₀ hw]; linarith) hd0.le
    by_cases htop : I ≤ ⌊(s.DeltaO θ O / w - 1) / (ε / 16)⌋₊
    · -- the top bin: the rate holds for any grouping
      have hI : (I : ℝ) ≤ (s.DeltaO θ O / w - 1) / (ε / 16) := (Nat.le_floor_iff hx0).mp htop
      have hIC : 72 * C / ε ≤ I := Nat.le_ceil _
      rw [div_le_iff₀ hε] at hIC
      rw [le_div_iff₀ hd0, le_sub_iff_add_le, le_div_iff₀ hw] at hI
      have hthr : thr w ℓG (s.nu θ O) ≤ C * (3 * w) := by
        refine (thr_le_one_add hw hl0 hνO0).trans ?_
        exact mul_le_mul hνOC (by linarith) (by linarith) (by linarith)
      have hT0 : 0 ≤ thr w ℓG (s.nu θ O) := by linarith [le_thr_of_nonneg hw hl0 hνO0]
      have h1 : (1 + ε / 2) * thr w ℓG (s.nu θ O) ≤ 3 / 2 * (C * (3 * w)) :=
        mul_le_mul (by linarith) hthr hT0 (by norm_num)
      nlinarith
    · rw [not_le] at htop
      obtain ⟨O', hO'G, hmax⟩ :=
        (θ.omitGroup g O).exists_max_image (s.DeltaO θ) ⟨O, Truth.mem_omitGroup_self hOS⟩
      obtain ⟨hO'P, hgO'⟩ := Finset.mem_filter.mp hO'G
      obtain ⟨hO'S, hO'c⟩ := Finset.mem_powersetCard.mp hO'P
      have hO'ne : O'.Nonempty := Finset.card_pos.mp (hO'c ▸ hO.card_pos)
      obtain ⟨hν'0, -, -⟩ := hν O' hO'ne
      have hΔO' := hgap O' hO'ne hO'S
      simp only [hgdef, countLabel, Prod.mk.injEq] at hgO'
      obtain ⟨hl1', hl2'⟩ := hgO'
      rw [min_eq_right htop.le] at hl1'
      have hfl : ⌊(s.DeltaO θ O' / w - 1) / (ε / 16)⌋₊ =
          ⌊(s.DeltaO θ O / w - 1) / (ε / 16)⌋₊ := by
        rcases le_total I ⌊(s.DeltaO θ O' / w - 1) / (ε / 16)⌋₊ with h | h
        · rw [min_eq_left h] at hl1'; omega
        · rwa [min_eq_right h] at hl1'
      -- the gaps of `O` and `O'` are within the factor `1 + δ`
      have hΔ' : s.DeltaO θ O' ≤ (1 + ε / 16) * s.DeltaO θ O := by
        have h1 := Nat.lt_floor_add_one ((s.DeltaO θ O' / w - 1) / (ε / 16))
        have h2 := Nat.floor_le hx0
        rw [hfl] at h1
        have h3 : (s.DeltaO θ O' / w - 1) / (ε / 16) < (s.DeltaO θ O / w - 1) / (ε / 16) + 1 :=
          by linarith
        rw [div_add_one hd0.ne', div_lt_div_iff_of_pos_right hd0] at h3
        have h4 : s.DeltaO θ O' / w < (s.DeltaO θ O + ε / 16 * w) / w := by
          rw [add_div, mul_div_assoc, div_self hw.ne', mul_one]; linarith
        rw [div_lt_div_iff_of_pos_right hw] at h4
        nlinarith
      -- the ratios of `O` and `O'` are within `δ`
      have hνlt : s.nu θ O ≤ s.nu θ O' + ε / 16 := by
        have h1 := Nat.lt_floor_add_one (s.nu θ O / (ε / 16))
        have h2 := Nat.floor_le (div_nonneg hν'0 hd0.le)
        rw [← hl2'] at h1
        have h3 : s.nu θ O / (ε / 16) < s.nu θ O' / (ε / 16) + 1 := by linarith
        rw [div_add_one hd0.ne', div_lt_div_iff_of_pos_right hd0] at h3
        linarith
      -- the group entropy is at most the count entropy of `O'`
      have hℓ' : ℓG ≤ Real.log (s.omitCount θ O') / O'.card := by
        have hsub : θ.omitGroup g O ⊆ (θ.supp.powersetCard O'.card).filter
            fun O'' ↦ s.DeltaO θ O'' ≤ s.DeltaO θ O' := by
          intro X hX
          refine Finset.mem_filter.mpr ⟨?_, hmax X hX⟩
          rw [hO'c]
          exact (Finset.mem_filter.mp hX).1
        have hcard : (θ.omitGroup g O).card ≤ s.omitCount θ O' := Finset.card_le_card hsub
        have h1 : (1 : ℝ) ≤ (θ.omitGroup g O).card := by
          exact_mod_cast Truth.one_le_card_omitGroup hOS
        rw [hℓG, hO'c]
        exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by exact_mod_cast hcard))
          (Nat.cast_nonneg _)
      have hl'0 : 0 ≤ Real.log (s.omitCount θ O') / O'.card := hl0.trans hℓ'
      have hC2' := hC2 O' hO'ne hO'S
      set T' := thr w (Real.log (s.omitCount θ O') / O'.card) (s.nu θ O')
      have hT'0 : 0 ≤ T' := by linarith [le_thr_of_nonneg hw hl'0 hν'0]
      have h1 : thr w ℓG (s.nu θ O) ≤ thr w ℓG (s.nu θ O' + ε / 16) :=
        thr_mono_ν hw hl0 hνO0 hνlt
      have h2 : thr w ℓG (s.nu θ O' + ε / 16) ≤ (1 + ε / 16) ^ 2 * thr w ℓG (s.nu θ O') :=
        thr_add_nu_le hw hl0 hν'0 hd0.le
      have h3 : thr w ℓG (s.nu θ O') ≤ T' := thr_mono_ℓ hw hν'0 hl0 hℓ'
      have hchain : thr w ℓG (s.nu θ O) ≤ (1 + ε / 16) ^ 2 * T' :=
        h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      have hpoly := count_poly hε.le hε1
      have hk : (1 + ε) * ((1 + ε / 2) * ((1 + ε / 16) ^ 2 * T')) ≤ (1 + ε) * s.DeltaO θ O := by
        have e1 : (1 + ε) * ((1 + ε / 2) * ((1 + ε / 16) ^ 2 * T')) =
            (1 + ε / 2) * (1 + ε / 16) ^ 2 * ((1 + ε) * T') := by ring
        have hA : 0 ≤ (1 + ε / 2) * (1 + ε / 16) ^ 2 := by positivity
        calc (1 + ε) * ((1 + ε / 2) * ((1 + ε / 16) ^ 2 * T'))
            = (1 + ε / 2) * (1 + ε / 16) ^ 2 * ((1 + ε) * T') := e1
          _ ≤ (1 + ε / 2) * (1 + ε / 16) ^ 2 * ((1 + ε / 16) * s.DeltaO θ O) :=
            mul_le_mul_of_nonneg_left (hC2'.trans hΔ') hA
          _ = (1 + ε / 2) * (1 + ε / 16) ^ 3 * s.DeltaO θ O := by ring
          _ ≤ (1 + ε) * s.DeltaO θ O :=
            mul_le_mul_of_nonneg_right hpoly (by linarith)
      have hk' := le_of_mul_le_mul_left hk (by linarith : (0 : ℝ) < 1 + ε)
      exact (mul_le_mul_of_nonneg_left hchain (by linarith)).trans hk'
  · unfold Truth.numGroups
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Finset.powersetCard_zero, Finset.image_singleton, Finset.card_singleton]
      exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    · have hsub : (θ.supp.powersetCard k).image g ⊆
          Finset.range (I + 1) ×ˢ Finset.range (s.countJ B κ ε₀ r ε + 1) := by
        intro x hx
        obtain ⟨O, hOP, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨-, hOc⟩ := Finset.mem_powersetCard.mp hOP
        have hO : O.Nonempty := Finset.card_pos.mp (hOc ▸ hk)
        obtain ⟨-, -, hνC⟩ := hν O hO
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)),
          Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
        exact Nat.floor_le_floor (div_le_div_of_nonneg_right hνC hd0.le)
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_product, Finset.card_range, Finset.card_range]
      rfl

end Scales

namespace Problem

variable (P : Problem) (s : Scales)

/-- The grouping of Corollary `appE:cor:count` for a problem sequence: at each `n` the labeling
`countLabel` with `w = W`. It depends only on population quantities, so it is deterministic. -/
noncomputable def countGrouping (B κ ε₀ r ε : ℝ) (n : ℕ) : Finset (Fin (P.p n)) → ℕ × ℕ :=
  s.countLabel (P.θ n) (P.W s n) B κ ε₀ r ε

/-- Corollary `appE:cor:count` (Counting form of the omission rate). Assume A1, C1, D1, D2 (with
`ε₀ > 0` and the radius condition `appC:eq:radius`), `Λ ≥ 0` for all large `n`, and C2 with its
fixed `ε ∈ (0, 1]`. Then the grouping `countGrouping` satisfies, for all large `n`, the grouped
omission rate `appE:eq:grouped` with `ε/2` in place of `ε`, and `|𝒫_k| ≤ N` for every `k`, where
`N = countN` depends only on `ε` and the fixed constants. Consequently, for all large `n`,
`max_k log |𝒫_k| ≤ log log n + log N`, and `max_k log |𝒫_k| = o(W)`.

Status: proved. -/
theorem count {B κ ε₀ r ε : ℝ} {δD : ℕ → ℝ} (hA1 : P.A1) (hC1 : P.C1 B)
    (hε₀ : 0 < ε₀) (hr : s.RadiusCond B r) (hD1 : P.D1 s κ δD)
    (hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r)
    (hΛ : ∀ᶠ n in atTop, 0 ≤ s.Λ (P.πn n)) (hC2 : P.C2 s ε) :
    (∀ᶠ n in atTop, s.GroupedAt (P.θ n) (P.W s n) (ε / 2) (P.countGrouping s B κ ε₀ r ε n) ∧
      ∀ k, (P.θ n).numGroups (P.countGrouping s B κ ε₀ r ε n) k ≤ s.countN B κ ε₀ r ε) ∧
    (∀ᶠ n in atTop, (P.θ n).maxLogGroups (P.countGrouping s B κ ε₀ r ε n) ≤
      Real.log (Real.log n) + Real.log (s.countN B κ ε₀ r ε)) ∧
    (fun n ↦ (P.θ n).maxLogGroups (P.countGrouping s B κ ε₀ r ε n)) =o[atTop] P.W s := by
  obtain ⟨hκ, hD1'⟩ := hD1
  obtain ⟨hε, hε1, hC2ev⟩ := hC2
  have hmain : ∀ᶠ n in atTop,
      s.GroupedAt (P.θ n) (P.W s n) (ε / 2) (P.countGrouping s B κ ε₀ r ε n) ∧
        ∀ k, (P.θ n).numGroups (P.countGrouping s B κ ε₀ r ε n) k ≤ s.countN B κ ε₀ r ε := by
    filter_upwards [hA1.1, hC1, hD1', hD2, hΛ, hC2ev, eventually_ge_atTop 2]
      with n hA hB hD hD2n hΛn hC2n hn2
    obtain ⟨h1, -, -, h4⟩ := hA
    have hn : 0 < n := by omega
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    have hw : 0 < P.W s n := by unfold W; linarith
    have hs1 : 1 ≤ (P.θ n).supp.card := h1
    have hsn : (P.θ n).supp.card ≤ n := by
      have : P.s0 n ≤ n := by omega
      exact this
    have hs1' : (1 : ℝ) ≤ (P.θ n).supp.card := by exact_mod_cast hs1
    have hsn' : ((P.θ n).supp.card : ℝ) ≤ n := by exact_mod_cast hsn
    have hlog : Real.log (P.θ n).supp.card ≤ 2 * P.W s n := by
      refine (Real.log_le_log (by linarith) hsn').trans ?_
      unfold W; linarith
    exact s.count_fixed (P.θ n) hn hB hκ hD.1 hD.2.1.le hD.2.2 hr hε₀ hD2n hε hε1 hw hlog hC2n
  refine ⟨hmain, ?_, ?_⟩
  · filter_upwards [hmain, eventually_ge_atTop 3] with n h hn3
    have he : Real.exp 1 ≤ n := by
      have := Real.exp_one_lt_d9
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    have h1 : 1 ≤ Real.log n := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
    have := Truth.maxLogGroups_le h.2
    linarith [Real.log_nonneg h1]
  · have hWt : Tendsto (P.W s) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ ((Real.tendsto_log_atTop.comp
        tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num : (0 : ℝ) < 2))
      filter_upwards [hΛ] with n h
      simp only [Function.comp_apply, W]
      linarith
    have hO : (fun n ↦ (P.θ n).maxLogGroups (P.countGrouping s B κ ε₀ r ε n)) =O[atTop]
        (fun _ ↦ (1 : ℝ)) := by
      refine IsBigO.of_bound (Real.log (s.countN B κ ε₀ r ε)) ?_
      filter_upwards [hmain] with n h
      rw [Real.norm_eq_abs, abs_of_nonneg (Truth.maxLogGroups_nonneg _), norm_one, mul_one]
      exact Truth.maxLogGroups_le h.2
    exact hO.trans_isLittleO (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp hWt)))

end Problem

end BayesEIVR
