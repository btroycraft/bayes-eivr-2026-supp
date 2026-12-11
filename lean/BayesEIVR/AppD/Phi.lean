import BayesEIVR.AppD.Score
import BayesEIVR.AppD.PhiAux1

/-!
# The gain exponent

Paper: Appendix D (`app:supermodels`), subsection "The score bias and the gain exponent":
Definition `appD:def:phi` (Gain exponent), Lemma `appD:lem:orders` (Orders of the tolerances) and
Corollary `appD:cor:phibound` (An explicit bound on the gain exponent); Section 3
(`sec:conditions`), the extreme eigenvalues `g⁻`, `g⁺` of the inactive Gram blocks and the ratio of
score variance to working curvature. The real-variable inequalities are in `AppD/PhiAux1.lean`.

## Definitions

For a sequence of problems `P`, scales `s` and the fixed numbers `κ` (D1), `B` (C1), `ε₀`, `r`
(Condition `cond:calibration`), `C_F` (E1) and a slack sequence `ε_add`:
`g⁻`, `g⁺` are `Problem.gMinus`, `Problem.gPlus`; `ε_res` is `Problem.epsRes`; `ε₋` is
`Problem.epsMinus`; `ε_ϑ` is `Problem.epsTheta`; `λ^G` is `Problem.lamG`; the ratio in `φ^G` at
`g` is `Problem.gainRatio` (denominator `Problem.gainDen`, and
`max{1, v(β⋆) - 2ω(B + r)ε_b}` is `Problem.vZero`); `φ^G` is `Problem.phiG`; `ψ(u)` is
`Problem.psiG`; `ℓ_g` is `Problem.ellG`; `Ξ` is `Problem.Xi`; the gain exponent `φ` is
`Problem.gainExp` (real) and `Problem.gainExpE` (extended); the ratio of Section 3 and of the
corollary is `Problem.varRatio`; `max_{j∉S₀} L_j²` is `Problem.maxLsq`.

## Results

- Lemma `appD:lem:orders`: (a) `phi_orders_a`, (b) `phi_orders_b`, (c) `phi_orders_c`,
  (d) `phi_orders_d`, (e) `phi_orders_e` (with `eventually_phiFinite`, `PhiHyp.phi_basic`),
  (f) `phi_orders_f`. (The names `orders_a`, … are those of Lemma `appB:lem:orders`.)
- Corollary `appD:cor:phibound`: `phibound` (explicit constants), `phibound_ereal`,
  `exists_phibound` (constants quantified before the sequence of problems); at a fixed `n`:
  `PhiHyp.phibound_core`, `PhiHyp.phibound_c2`.
- The standing assumptions of Appendix D at a fixed `n` are bundled in `Problem.PhiHyp`, which
  holds for all large `n` (`eventually_phiHyp`).

## Conventions and departures

- **The value `∞`.** `gainExp` is the real number `sInf gainSet`, the infimum of Definition
  `appD:def:phi`; the condition `ε₋ ≤ ½` and `λ^G ≥ λ₋` is the predicate `phiFinite`, and
  `gainExpE : EReal` equals `gainExp` when `phiFinite` holds and `⊤` otherwise, as in the paper.
  Results about `φ` are stated for `gainExp` at `n` with `phiFinite` (where the set of values is
  nonempty and bounded below by `1`, so that `sInf` is the infimum), and for `gainExpE`. A
  condition on the limit such as B3 should require `phiFinite` for all large `n` (or use
  `gainExpE`).
- **`g⁻` and `g⁺`.** They are the infimum and the supremum of the Rayleigh quotients
  `vᵀGv/‖v‖²` over the nonzero `v ∈ ℝ^p` that vanish on `S₀` and have at most `s̄` nonzero
  coordinates (`Truth.inactiveRayleigh`). `gMinus_le_lamMin_block` and `inactiveRayleigh_block`
  identify them with the smallest `λ_min(G_{AA})` and the largest `λ_max(G_{AA})` over
  `A ⊆ S₀ᶜ`, `1 ≤ |A| ≤ s̄`. When there is no such block (`p = |S₀|` or `s̄ = 0`) both are `0`;
  under A1 this does not occur for large `n`.
- **Sums over `j ∉ S₀`** are sums over the finite set `S₀ᶜ`, and `p - |S₀|` is the real number
  `(p : ℝ) - |S₀|`, as in `Problem.E1`.
- **Constants.** `ε_res` uses the explicit `c₁ = fitC1` of Lemma `appB:lem:fit`. Every "`≲`" has an
  explicit constant depending only on the scales and on `κ, B, ε₀, r, C_F`: `ordC` (Lemma
  `appB:lem:orders`(b), reproved as `orders_b_explicit` because `orders_b` only asserts that a
  constant exists), `epsResC`, `epsMinusC`, `epsThetaC` for part (a), `2 + (1-ε₀)ατ_x²/ω` for
  part (d), `6` for `Ξ ≲ log(np)` in part (f), and `c₁ = phiC1`, `c₂ = phiC2` for the corollary.
  They are larger than the constants that the paper's proof would give: in the corollary the
  denominators are bounded below by `λ₋` (the paper uses `½ε₀ατ_x²`), and
  `t ≤ α²C_F/(2λ₋)`.
- **Lemma `appD:lem:orders`.** "For all large `n`" is `∀ᶠ n in atTop`. Part (b) is pure algebra
  and holds at every `n` with `λ^G > 0`; "monotone" is `MonotoneOn ∨ AntitoneOn`, and "`φ^G` is
  the maximum over `g⁻ ≤ g ≤ g⁺`" is `IsGreatest`. In part (c) the consequence under E2 is stated
  as `λ^G ≥ ½ε₀ατ_x²` and `½ε₀ατ_x² ≥ λ₋`. In part (e), "`0 < φ^G < ∞`" is `0 < phiG` (a real
  number), and "`1 ≤ φ < ∞`" is: `gainSet` is nonempty, all its elements are at least `1`,
  `1 ≤ gainExp`, `1 ≤ gainExpE ≠ ⊤`. Part (f) uses only A1.
- **Corollary `appD:cor:phibound`.** The proof does not use the convexity of `ψ` or the
  intermediate display `appD:eq:phib`: the point `u' = min{(1 - θ)/(2φ^G), ℓ_g/2}` is inserted in
  the infimum directly (see `AppD/PhiAux1.lean`). The statement is that of the paper. `C_F ≥ 0`
  is derived from E1 and A1.
-/

open Matrix Filter Topology

namespace BayesEIVR

/-! ### The extreme eigenvalues of the inactive Gram blocks -/

namespace Truth

variable {n p : ℕ} (s : Scales) (θ : Truth n p)

/-- The Rayleigh quotients `vᵀGv/‖v‖²` of the nonzero vectors `v` that vanish on `S₀` and have at
most `s̄` nonzero coordinates: the Rayleigh quotients of the inactive Gram blocks `G_{AA}`,
`A ⊆ S₀ᶜ`, `1 ≤ |A| ≤ s̄` (Section 3, `sec:conditions`). -/
def inactiveRayleigh (sbar : ℕ) : Set ℝ :=
  {x | ∃ v : Fin p → ℝ, v ≠ 0 ∧ (∀ j ∈ θ.supp, v j = 0) ∧
    (Finset.univ.filter (v · ≠ 0)).card ≤ sbar ∧ x = v ⬝ᵥ (θ.G s *ᵥ v) / sqNorm v}

/-- `g⁻`, the smallest eigenvalue of the inactive Gram blocks `G_{AA}`, `A ⊆ S₀ᶜ`, `1 ≤ |A| ≤ s̄`
(Section 3, `sec:conditions`): the infimum of their Rayleigh quotients. It is `0` when there is
no such block
(`p = |S₀|` or `s̄ = 0`). -/
noncomputable def gMinus (sbar : ℕ) : ℝ := sInf (θ.inactiveRayleigh s sbar)

/-- `g⁺`, the largest eigenvalue of the inactive Gram blocks `G_{AA}`, `A ⊆ S₀ᶜ`, `1 ≤ |A| ≤ s̄`
(Section 3, `sec:conditions`): the supremum of their Rayleigh quotients. It is `0` when there is
no such block
(`p = |S₀|` or `s̄ = 0`). -/
noncomputable def gPlus (sbar : ℕ) : ℝ := sSup (θ.inactiveRayleigh s sbar)

lemma inactiveRayleigh_abs_le (sbar : ℕ) {x : ℝ} (hx : x ∈ θ.inactiveRayleigh s sbar) :
    |x| ≤ ∑ i, ∑ j, |θ.G s i j| := by
  obtain ⟨v, hv, -, -, rfl⟩ := hx
  exact rayleigh_abs_le (θ.G s) ⟨v, hv⟩

lemma inactiveRayleigh_bddBelow (sbar : ℕ) : BddBelow (θ.inactiveRayleigh s sbar) :=
  ⟨-(∑ i, ∑ j, |θ.G s i j|), fun _ hx ↦ neg_le_of_abs_le (θ.inactiveRayleigh_abs_le s sbar hx)⟩

lemma inactiveRayleigh_bddAbove (sbar : ℕ) : BddAbove (θ.inactiveRayleigh s sbar) :=
  ⟨∑ i, ∑ j, |θ.G s i j|, fun _ hx ↦ le_of_abs_le (θ.inactiveRayleigh_abs_le s sbar hx)⟩

lemma inactiveRayleigh_nonneg (sbar : ℕ) {x : ℝ} (hx : x ∈ θ.inactiveRayleigh s sbar) :
    0 ≤ x := by
  obtain ⟨v, -, -, -, rfl⟩ := hx
  exact div_nonneg (θ.dot_G_nonneg s v) (sqNorm_nonneg v)

/-- There is an inactive block when `s̄ ≥ 1` and `|S₀| < p`. -/
lemma inactiveRayleigh_nonempty {sbar : ℕ} (hsbar : 1 ≤ sbar) (hp : θ.supp.card < p) :
    (θ.inactiveRayleigh s sbar).Nonempty := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, j ∉ θ.supp := by
    by_contra h
    push Not at h
    have : θ.supp = Finset.univ := Finset.eq_univ_iff_forall.mpr h
    rw [this, Finset.card_univ, Fintype.card_fin] at hp
    exact lt_irrefl _ hp
  refine ⟨_, Pi.single j 1, ?_, fun k hk ↦ ?_, ?_, rfl⟩
  · intro h
    have := congrFun h j
    simp at this
  · have : k ≠ j := fun e ↦ hj (e ▸ hk)
    simp [this]
  · have : Finset.univ.filter (fun k ↦ (Pi.single j (1 : ℝ) : Fin p → ℝ) k ≠ 0) = {j} := by
      ext k; simp [Pi.single_apply]
    rw [this, Finset.card_singleton]; exact hsbar

/-- `g⁻ ≥ 0`, since `G ⪰ 0`. -/
lemma gMinus_nonneg (sbar : ℕ) : 0 ≤ θ.gMinus s sbar :=
  Real.sInf_nonneg fun _ hx ↦ θ.inactiveRayleigh_nonneg s sbar hx

/-- `g⁻ ≤ g⁺` (both are `0` when there is no inactive block). -/
lemma gMinus_le_gPlus (sbar : ℕ) : θ.gMinus s sbar ≤ θ.gPlus s sbar := by
  rcases (θ.inactiveRayleigh s sbar).eq_empty_or_nonempty with h | h
  · simp [gMinus, gPlus, h]
  · exact Real.sInf_le_sSup _ (θ.inactiveRayleigh_bddBelow s sbar)
      (θ.inactiveRayleigh_bddAbove s sbar)

/-- `g⁻‖v‖² ≤ vᵀGv ≤ g⁺‖v‖²` for `v` vanishing on `S₀` with at most `s̄` nonzero coordinates. -/
lemma gMinus_mul_le_quad {sbar : ℕ} {v : Fin p → ℝ} (hv : ∀ j ∈ θ.supp, v j = 0)
    (hc : (Finset.univ.filter (v · ≠ 0)).card ≤ sbar) :
    θ.gMinus s sbar * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
      v ⬝ᵥ (θ.G s *ᵥ v) ≤ θ.gPlus s sbar * sqNorm v := by
  by_cases h0 : v = 0
  · subst h0; simp [sqNorm]
  have hpos := sqNorm_pos h0
  have hmem : v ⬝ᵥ (θ.G s *ᵥ v) / sqNorm v ∈ θ.inactiveRayleigh s sbar := ⟨v, h0, hv, hc, rfl⟩
  constructor
  · rw [← le_div_iff₀ hpos]
    exact csInf_le (θ.inactiveRayleigh_bddBelow s sbar) hmem
  · rw [← div_le_iff₀ hpos]
    exact le_csSup (θ.inactiveRayleigh_bddAbove s sbar) hmem

/-- Under D1 on `𝒰` (at a fixed `n`), every Rayleigh quotient of an inactive block lies in
`[τ_x² - δ_D, τ_x² + κ]`. -/
lemma inactiveRayleigh_D1 {sbar : ℕ} {κ δ : ℝ}
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    {x : ℝ} (hx : x ∈ θ.inactiveRayleigh s sbar) : s.τx ^ 2 - δ ≤ x ∧ x ≤ s.τx ^ 2 + κ := by
  classical
  obtain ⟨v, hv0, hv, hc, rfl⟩ := hx
  have hpos := sqNorm_pos hv0
  set A := Finset.univ.filter (v · ≠ 0) with hA
  have hU : θ.supp ∪ A ∈ θ.calU sbar := by
    refine Truth.mem_calU.mpr ⟨Finset.subset_union_left, le_trans (Finset.card_le_card ?_) hc⟩
    intro k hk
    simp only [Finset.mem_sdiff, Finset.mem_union] at hk
    rcases hk.1 with h | h
    · exact (hk.2 h).elim
    · exact h
  have hoff : ∀ j ∉ θ.supp ∪ A, v j = 0 := by
    intro j hj
    by_contra h
    exact hj (Finset.mem_union_right _ (by simp [hA, h]))
  obtain ⟨h1, h2⟩ := hD1 _ hU v hoff
  exact ⟨by rw [le_div_iff₀ hpos]; exact h1, by rw [div_le_iff₀ hpos]; exact h2⟩

/-- `τ_x² - δ_D ≤ g⁻ ≤ g⁺ ≤ τ_x² + κ` under D1, when `s̄ ≥ 1` and `|S₀| < p` (Appendix D, before
Definition `appD:def:phi`). -/
lemma gMinus_gPlus_D1 {sbar : ℕ} {κ δ : ℝ} (hsbar : 1 ≤ sbar) (hp : θ.supp.card < p)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v) :
    s.τx ^ 2 - δ ≤ θ.gMinus s sbar ∧ θ.gPlus s sbar ≤ s.τx ^ 2 + κ :=
  ⟨le_csInf (θ.inactiveRayleigh_nonempty s hsbar hp)
      fun _ hx ↦ (θ.inactiveRayleigh_D1 s hD1 hx).1,
    csSup_le (θ.inactiveRayleigh_nonempty s hsbar hp)
      fun _ hx ↦ (θ.inactiveRayleigh_D1 s hD1 hx).2⟩

/-- Every Rayleigh quotient of an inactive block `G_{AA}`, `A ⊆ S₀ᶜ`, `|A| ≤ s̄`, belongs to
`inactiveRayleigh`. -/
lemma block_rayleigh_mem {sbar : ℕ} {A : Finset (Fin p)} (hA : Disjoint A θ.supp)
    (hc : A.card ≤ sbar) {x : A → ℝ} (hx : x ≠ 0) :
    x ⬝ᵥ (θ.Gblk s A A *ᵥ x) / sqNorm x ∈ θ.inactiveRayleigh s sbar := by
  classical
  refine ⟨extZero x, fun h ↦ hx ?_, fun j hj ↦ ?_, ?_, ?_⟩
  · rw [← restr_extZero x, h]; rfl
  · exact extZero_of_not_mem x (Finset.disjoint_right.mp hA hj)
  · refine le_trans (Finset.card_le_card fun j hj ↦ ?_) hc
    by_contra hjA
    exact (Finset.mem_filter.mp hj).2 (extZero_of_not_mem x hjA)
  · have h := quad_restr (θ.G s) (U := A) (x := extZero x)
      (fun j hj ↦ extZero_of_not_mem x hj)
    rw [restr_extZero] at h
    rw [sqNorm_extZero, ← h]; rfl

/-- `g⁻ ≤ λ_min(G_{AA})` and `λ_max(G_{AA}) ≤ g⁺` for every `A ⊆ S₀ᶜ` with `1 ≤ |A| ≤ s̄`
(Section 3, `sec:conditions`: `g⁻` and `g⁺` are the extreme eigenvalues of the inactive Gram
blocks).

Status: proved. -/
theorem gMinus_le_lamMin_block {sbar : ℕ} {A : Finset (Fin p)} (hA : Disjoint A θ.supp)
    (hA1 : 1 ≤ A.card) (hc : A.card ≤ sbar) :
    θ.gMinus s sbar ≤ lamMin (θ.Gblk s A A) ∧ lamMax (θ.Gblk s A A) ≤ θ.gPlus s sbar := by
  have hne : A.Nonempty := Finset.card_pos.mp hA1
  have : Nonempty {x : A → ℝ // x ≠ 0} := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h ⟨a, ha⟩)⟩⟩
  exact ⟨le_ciInf fun x ↦ csInf_le (θ.inactiveRayleigh_bddBelow s sbar)
      (θ.block_rayleigh_mem s hA hc x.2),
    ciSup_le fun x ↦ le_csSup (θ.inactiveRayleigh_bddAbove s sbar)
      (θ.block_rayleigh_mem s hA hc x.2)⟩

/-- Every element of `inactiveRayleigh` lies between `λ_min(G_{AA})` and `λ_max(G_{AA})` for
some `A ⊆ S₀ᶜ` with `1 ≤ |A| ≤ s̄`. With `gMinus_le_lamMin_block`, `g⁻` is the smallest
`λ_min(G_{AA})` and `g⁺` the largest `λ_max(G_{AA})` over these blocks (Section 3,
`sec:conditions`).

Status: proved. -/
theorem inactiveRayleigh_block {sbar : ℕ} {x : ℝ} (hx : x ∈ θ.inactiveRayleigh s sbar) :
    ∃ A : Finset (Fin p), Disjoint A θ.supp ∧ 1 ≤ A.card ∧ A.card ≤ sbar ∧
      lamMin (θ.Gblk s A A) ≤ x ∧ x ≤ lamMax (θ.Gblk s A A) := by
  classical
  obtain ⟨v, hv0, hv, hc, rfl⟩ := hx
  set A := Finset.univ.filter (v · ≠ 0) with hAdef
  have hoff : ∀ j ∉ A, v j = 0 := by
    intro j hj
    by_contra h
    exact hj (by simp [hAdef, h])
  have hpos := sqNorm_pos hv0
  have hq := quad_restr (θ.G s) hoff
  have hsq : sqNorm (restr A v) = sqNorm v := sqNorm_restr hoff
  have hA1 : 1 ≤ A.card := by
    rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
    intro h
    exact hv0 (funext fun j ↦ hoff j (by rw [h]; exact Finset.notMem_empty j))
  refine ⟨A, Finset.disjoint_left.mpr fun j hj hjs ↦ (Finset.mem_filter.mp hj).2 (hv j hjs),
    hA1, hc, ?_, ?_⟩
  · rw [le_div_iff₀ hpos, ← hq, ← hsq]
    exact lamMin_mul_le_quad _ _
  · rw [div_le_iff₀ hpos, ← hq, ← hsq]
    exact quad_le_lamMax_mul _ _

end Truth

/-! ### Definition `appD:def:phi` -/

namespace Scales

variable (s : Scales)

/-- The explicit constant of Lemma `appB:lem:orders`(b):
`48(1 + 2ω^{1/2}/λ₋){1 + (τ_x² + κ)^{1/2}(B + τ_z⁻¹)}`. -/
noncomputable def ordC (κ B ε₀ : ℝ) : ℝ :=
  (1 + 2 * √s.ω / s.lamMinus ε₀ B) * (48 * (1 + √(s.τx ^ 2 + κ) * (B + s.τz⁻¹)))

/-- The constant of the bracket in `ε₋` (Lemma `appD:lem:orders`(a)):
`αC_F^{1/2} + (2ω^{1/2} + λ₊)C`, `C = ordC`. -/
noncomputable def bracketC (κ B ε₀ CF : ℝ) : ℝ :=
  s.α * √CF + (2 * √s.ω + s.lamPlus B κ) * s.ordC κ B ε₀

/-- The constant of `ε₋ ≤ C ρ^{1/2}` in Lemma `appD:lem:orders`(a): `(M₃/λ₋²) bracketC`. -/
noncomputable def epsMinusC (κ B ε₀ CF : ℝ) : ℝ :=
  s.M3 B κ / s.lamMinus ε₀ B ^ 2 * s.bracketC κ B ε₀ CF

/-- The constant of `ε_ϑ ≤ C(ϑ² + ρ)` in Lemma `appD:lem:orders`(a):
`(3/λ₋){α⁴ + ω²ordC² + (2ω(B + r) bracketC)²}`. -/
noncomputable def epsThetaC (κ B ε₀ r CF : ℝ) : ℝ :=
  3 / s.lamMinus ε₀ B * (s.α ^ 4 + s.ω ^ 2 * s.ordC κ B ε₀ ^ 2
    + (2 * s.ω * (B + r) * s.bracketC κ B ε₀ CF) ^ 2)

/-- The constant of `ε_res ≤ C ρ^{1/2}` (Lemma `appB:lem:fit`): `(1 + c₁) ordC`, `c₁ = fitC1`. -/
noncomputable def epsResC (κ B ε₀ r : ℝ) : ℝ := (1 + s.fitC1 B κ r) * s.ordC κ B ε₀

end Scales

namespace Problem

variable (P : Problem) (s : Scales)

/-- `ε_res = e₀(log n) + c₁ε_b` of Lemma `appB:lem:fit`, with the explicit `c₁ = fitC1 B κ r`. -/
noncomputable def epsRes (κ B ε₀ r : ℝ) (n : ℕ) : ℝ :=
  s.tol (P.θ n) κ B (Real.log n) 0 + s.fitC1 B κ r * P.epsB s κ B ε₀ n

/-- `g⁻` at `n` (Section 3, `sec:conditions`; Definition `appD:def:phi`). -/
noncomputable def gMinus (n : ℕ) : ℝ := (P.θ n).gMinus s (P.sbar n)

/-- `g⁺` at `n` (Section 3, `sec:conditions`; Definition `appD:def:phi`). -/
noncomputable def gPlus (n : ℕ) : ℝ := (P.θ n).gPlus s (P.sbar n)

/-- The tolerance `ε₋ = (M₃/λ₋²)[α{C_F s̄ log{e(p - |S₀|)}/n}^{1/2} + 2ω^{1/2}ε_mom + λ₊ε_b]` of
Definition `appD:def:phi`. -/
noncomputable def epsMinus (κ B ε₀ CF : ℝ) (n : ℕ) : ℝ :=
  s.M3 B κ / s.lamMinus ε₀ B ^ 2 *
    (s.α * √(CF * P.sbar n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) / n)
      + 2 * √s.ω * P.epsMom s κ B n + s.lamPlus B κ * P.epsB s κ B ε₀ n)

/-- The tolerance `ε_ϑ = λ₋⁻¹{α²ϑ + ωε_mom + 2ω(B + r)λ₋²ε₋/M₃}²` of Definition
`appD:def:phi`. -/
noncomputable def epsTheta (κ B ε₀ r CF : ℝ) (n : ℕ) : ℝ :=
  1 / s.lamMinus ε₀ B * (s.α ^ 2 * P.ϑ s n + s.ω * P.epsMom s κ B n
    + 2 * s.ω * (B + r) * s.lamMinus ε₀ B ^ 2 * P.epsMinus s κ B ε₀ CF n / s.M3 B κ) ^ 2

/-- The denominator of the ratio in `φ^G` at `g` (Definition `appD:def:phi`):
`α²g + αω + ω{(1-α)ω‖β⋆‖² - q⋆}/v(β⋆) - ωε_res - ωε_mom - ε_ϑ`. -/
noncomputable def gainDen (κ B ε₀ r CF : ℝ) (n : ℕ) (g : ℝ) : ℝ :=
  s.α ^ 2 * g + s.α * s.ω
    + s.ω * ((1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n)) - s.qStar (P.θ n)) /
      s.v (s.betaStar (P.θ n))
    - s.ω * P.epsRes s κ B ε₀ r n - s.ω * P.epsMom s κ B n - P.epsTheta s κ B ε₀ r CF n

/-- `λ^G = α²g⁻ + αω + ω{(1-α)ω‖β⋆‖² - q⋆}/v(β⋆) - ωε_res - ωε_mom - ε_ϑ` of Definition
`appD:def:phi`. -/
noncomputable def lamG (κ B ε₀ r CF : ℝ) (n : ℕ) : ℝ :=
  s.α ^ 2 * P.gMinus s n + s.α * s.ω
    + s.ω * ((1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n)) - s.qStar (P.θ n)) /
      s.v (s.betaStar (P.θ n))
    - s.ω * P.epsRes s κ B ε₀ r n - s.ω * P.epsMom s κ B n - P.epsTheta s κ B ε₀ r CF n

/-- `max{1, v(β⋆) - 2ω(B + r)ε_b}`, the lower bound on `v(b̂_{S₀})` of Lemma `appB:lem:fit` that
enters Definition `appD:def:phi` (the paper's `v₀` in the proof of `appD:cor:phibound`). -/
noncomputable def vZero (κ B ε₀ r : ℝ) (n : ℕ) : ℝ :=
  max 1 (s.v (s.betaStar (P.θ n)) - 2 * s.ω * (B + r) * P.epsB s κ B ε₀ n)

/-- The ratio in the definition of `φ^G` at `g` (Definition `appD:def:phi`): numerator
`αω{(1 + αω‖β⋆‖² + q⋆)/v(β⋆) + ε_res} + α²(1 + αω‖β⋆‖²)g/max{1, v(β⋆) - 2ω(B + r)ε_b}`,
denominator `gainDen`. -/
noncomputable def gainRatio (κ B ε₀ r CF : ℝ) (n : ℕ) (g : ℝ) : ℝ :=
  (s.α * s.ω * ((1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) /
        s.v (s.betaStar (P.θ n)) + P.epsRes s κ B ε₀ r n)
      + s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))) * g / P.vZero s κ B ε₀ r n) /
    P.gainDen s κ B ε₀ r CF n g

/-- `φ^G`, the maximum of the ratio over `g ∈ {g⁻, g⁺}` (Definition `appD:def:phi`). -/
noncomputable def phiG (κ B ε₀ r CF : ℝ) (n : ℕ) : ℝ :=
  max (P.gainRatio s κ B ε₀ r CF n (P.gMinus s n)) (P.gainRatio s κ B ε₀ r CF n (P.gPlus s n))

/-- `ψ(u) = log{(p - |S₀|)⁻¹ ∑_{j∉S₀} exp(uα²L_j²/[max{1, v(β⋆) - 2ω(B + r)ε_b} λ^G
(1 - 2uφ^G)])} - ½ log(1 - 2uφ^G)` of Definition `appD:def:phi` (used for
`0 < u < 1/(2φ^G)`). -/
noncomputable def psiG (κ B ε₀ r CF : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  Real.log (1 / ((P.p n : ℝ) - P.s0 n) * ∑ j ∈ (P.θ n).suppᶜ,
      Real.exp (u * s.α ^ 2 * s.scoreBias (P.θ n) j ^ 2 /
        (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n
          * (1 - 2 * u * P.phiG s κ B ε₀ r CF n))))
    - 1 / 2 * Real.log (1 - 2 * u * P.phiG s κ B ε₀ r CF n)

/-- The gain coefficient `ℓ_g = (1 + ε_add)²/(1 - ε₋)` of Definition `appD:def:phi`. -/
noncomputable def ellG (κ B ε₀ CF : ℝ) (εadd : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 + εadd n) ^ 2 / (1 - P.epsMinus s κ B ε₀ CF n)

/-- `Ξ = log{e(p - |S₀|)} + log(e + log n) + 2`, the denominator in the definition of `φ`
(Lemma `appD:lem:orders`(f)). -/
noncomputable def Xi (n : ℕ) : ℝ :=
  Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) + Real.log (Real.exp 1 + Real.log n) + 2

/-- The set of values `(ℓ_g/(2u))(1 + ψ(u)/Ξ)`, `0 < u < 1/(2φ^G)`, `u ≤ ℓ_g/2`, whose infimum is
the gain exponent (Definition `appD:def:phi`). -/
def gainSet (κ B ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  {x | ∃ u : ℝ, 0 < u ∧ u < 1 / (2 * P.phiG s κ B ε₀ r CF n) ∧
    u ≤ P.ellG s κ B ε₀ CF εadd n / 2 ∧
    x = P.ellG s κ B ε₀ CF εadd n / (2 * u) * (1 + P.psiG s κ B ε₀ r CF n u / P.Xi n)}

/-- The condition `ε₋ ≤ ½` and `λ^G ≥ λ₋` of Definition `appD:def:phi`, under which the gain
exponent is finite. -/
def phiFinite (κ B ε₀ r CF : ℝ) (n : ℕ) : Prop :=
  P.epsMinus s κ B ε₀ CF n ≤ 1 / 2 ∧ s.lamMinus ε₀ B ≤ P.lamG s κ B ε₀ r CF n

/-- The gain exponent `φ` of Definition `appD:def:phi`, as a real number: the infimum of
`gainSet`. It is the paper's `φ` at every `n` with `phiFinite`; at the other `n` the paper puts
`φ = ∞`, and this real number is not used (see `gainExpE`). -/
noncomputable def gainExp (κ B ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (n : ℕ) : ℝ :=
  sInf (P.gainSet s κ B ε₀ r CF εadd n)

open Classical in
/-- The gain exponent `φ` of Definition `appD:def:phi` with values in `[-∞, ∞]`: `gainExp` at
every `n` with `ε₋ ≤ ½` and `λ^G ≥ λ₋`, and `∞` at every other `n`. -/
noncomputable def gainExpE (κ B ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (n : ℕ) : EReal :=
  if P.phiFinite s κ B ε₀ r CF n then (P.gainExp s κ B ε₀ r CF εadd n : EReal) else ⊤

/-- The ratio of score variance to working curvature at `g` (Section 3 and Corollary
`appD:cor:phibound`):
`[αω(1 + αω‖β⋆‖² + q⋆) + α²(1 + αω‖β⋆‖²)g]/[v(β⋆)(α²g + αω) + ω{(1-α)ω‖β⋆‖² - q⋆}]`. -/
noncomputable def varRatio (n : ℕ) (g : ℝ) : ℝ :=
  (s.α * s.ω * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n))
      + s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))) * g) /
    (s.v (s.betaStar (P.θ n)) * (s.α ^ 2 * g + s.α * s.ω)
      + s.ω * ((1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n)) - s.qStar (P.θ n)))

/-- `max_{j∉S₀} L_j²` of Corollary `appD:cor:phibound` (`0` when `S₀ᶜ = ∅`). -/
noncomputable def maxLsq (n : ℕ) : ℝ :=
  ⨆ j : {j : Fin (P.p n) // j ∉ (P.θ n).supp}, s.scoreBias (P.θ n) j ^ 2

lemma gainDen_gMinus (κ B ε₀ r CF : ℝ) (n : ℕ) :
    P.gainDen s κ B ε₀ r CF n (P.gMinus s n) = P.lamG s κ B ε₀ r CF n := rfl

lemma gainExpE_of_finite {κ B ε₀ r CF : ℝ} {εadd : ℕ → ℝ} {n : ℕ}
    (h : P.phiFinite s κ B ε₀ r CF n) :
    P.gainExpE s κ B ε₀ r CF εadd n = (P.gainExp s κ B ε₀ r CF εadd n : EReal) := by
  simp [gainExpE, h]

lemma gainExpE_of_not_finite {κ B ε₀ r CF : ℝ} {εadd : ℕ → ℝ} {n : ℕ}
    (h : ¬ P.phiFinite s κ B ε₀ r CF n) : P.gainExpE s κ B ε₀ r CF εadd n = ⊤ := by
  simp [gainExpE, h]

lemma gainExpE_ne_top_iff {κ B ε₀ r CF : ℝ} {εadd : ℕ → ℝ} {n : ℕ} :
    P.gainExpE s κ B ε₀ r CF εadd n ≠ ⊤ ↔ P.phiFinite s κ B ε₀ r CF n := by
  by_cases h : P.phiFinite s κ B ε₀ r CF n
  · simp [gainExpE, h]
  · simp [gainExpE, h]

lemma sq_scoreBias_le_maxLsq {n : ℕ} {j : Fin (P.p n)} (hj : j ∉ (P.θ n).supp) :
    s.scoreBias (P.θ n) j ^ 2 ≤ P.maxLsq s n :=
  le_ciSup (f := fun j : {j : Fin (P.p n) // j ∉ (P.θ n).supp} ↦ s.scoreBias (P.θ n) j ^ 2)
    (Finite.bddAbove_range _) ⟨j, hj⟩

lemma maxLsq_nonneg (n : ℕ) : 0 ≤ P.maxLsq s n := Real.iSup_nonneg fun _ ↦ sq_nonneg _

lemma maxLsq_le {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j ∉ (P.θ n).supp, s.scoreBias (P.θ n) j ^ 2 ≤ c) : P.maxLsq s n ≤ c :=
  Real.iSup_le (fun j ↦ h j.1 j.2) hc

end Problem

/-! ### The standing assumptions at a fixed `n` -/

namespace Problem

variable {P : Problem} {s : Scales}

/-- Lemma `appB:lem:orders`(b) with its explicit constant `C = ordC`: under A1 and A2, for all
large `n`, the tolerances `e₀(log n)`, `ε_mom`, `ε_b` are nonnegative,
`e₀(log n) + ε_b ≤ C{(|S₀| + log n)/n}^{1/2} ≤ Cρ^{1/2}` and `ε_mom ≤ Cρ^{1/2}`.

Status: proved. -/
theorem orders_b_explicit (hA1 : P.A1) (hA2 : P.A2) {ε₀ κ B : ℝ} (hε : 0 < ε₀) (hB : 0 ≤ B) :
    ∀ᶠ n in atTop,
      (0 ≤ s.tol (P.θ n) κ B (Real.log n) 0 ∧ 0 ≤ P.epsMom s κ B n ∧
        0 ≤ P.epsB s κ B ε₀ n) ∧
      (s.tol (P.θ n) κ B (Real.log n) 0 + P.epsB s κ B ε₀ n ≤
          s.ordC κ B ε₀ * √((P.s0 n + Real.log n) / n) ∧
        √((P.s0 n + Real.log n) / n) ≤ √(P.ρ n) ∧
        P.epsMom s κ B n ≤ s.ordC κ B ε₀ * √(P.ρ n)) := by
  obtain ⟨hρ, -, hle⟩ := orders_a hA1 hA2
  have hev := eventually_orders hA1
  have hev2 : ∀ᶠ n in atTop, P.ρ n ≤ 1 / 4 :=
    hρ.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hz := s.τz_pos
  have hlam := s.lamMinus_pos hε B
  set M0 := 48 * (1 + √(s.τx ^ 2 + κ) * (B + s.τz⁻¹)) with hM0
  have hM0 : 0 ≤ M0 := by positivity
  set c := 2 * √s.ω / s.lamMinus ε₀ B with hc_def
  have hc : 0 ≤ c := by positivity
  have hCdef : s.ordC κ B ε₀ = (1 + c) * M0 := rfl
  rw [hCdef]
  set C := (1 + c) * M0
  have hC : 0 ≤ C := by positivity
  have hCM : M0 ≤ C := by nlinarith
  filter_upwards [hev, hle, hev2] with n h1 h2 h3
  obtain ⟨hL, -, -, -, hlog, -, -, hn⟩ := h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (P.s0 n + Real.log n) / n ≤ P.ρ n := by
    rw [div_le_iff₀ hn', mul_comm]; exact h2.1
  have hu : ∀ k ≤ P.sbar n, 0 ≤ (P.θ n).uval (Real.log n) k / n ∧
      (P.θ n).uval (Real.log n) k / n ≤ 4 * P.ρ n := fun k hk ↦ uval_div_le hn hL hlog hk
  have hu0 : (P.θ n).uval (Real.log n) 0 / n = 4 * ((P.s0 n + Real.log n) / n) := by
    simp only [Truth.uval, s0, Nat.cast_zero, zero_mul, add_zero]; ring
  have he0 : s.tol (P.θ n) κ B (Real.log n) 0 ≤ M0 * √((P.s0 n + Real.log n) / n) :=
    s.tol_le (P.θ n) hB (hu 0 (Nat.zero_le _)).1 hu0.le (by linarith)
  have he0' := s.tol_nonneg (P.θ n) (κ := κ) hB (hu 0 (Nat.zero_le _)).1
  have hb : P.epsB s κ B ε₀ n = c * s.tol (P.θ n) κ B (Real.log n) 0 := by
    simp only [epsB, c]; ring
  have hU : ∀ U ∈ (P.θ n).calU (P.sbar n),
      s.tol (P.θ n) κ B (Real.log n) (U \ (P.θ n).supp).card ≤ C * √(P.ρ n) := by
    intro U hU
    have hk := (Truth.mem_calU.1 hU).2
    have := s.tol_le (P.θ n) (κ := κ) hB (hu _ hk).1 (hu _ hk).2 (by linarith)
    exact this.trans (mul_le_mul_of_nonneg_right hCM (Real.sqrt_nonneg _))
  have hmom0 : s.tol (P.θ n) κ B (Real.log n) 0 ≤ P.epsMom s κ B n := by
    have := Finset.le_sup' (fun U ↦ s.tol (P.θ n) κ B (Real.log n) (U \ (P.θ n).supp).card)
      ((P.θ n).supp_mem_calU (P.sbar n))
    simp only [Finset.sdiff_self, Finset.card_empty] at this
    exact this
  refine ⟨⟨he0', he0'.trans hmom0, ?_⟩, ?_, Real.sqrt_le_sqrt hr, Finset.sup'_le _ _ hU⟩
  · rw [hb]; positivity
  · rw [hb]
    calc s.tol (P.θ n) κ B (Real.log n) 0 + c * s.tol (P.θ n) κ B (Real.log n) 0
        = (1 + c) * s.tol (P.θ n) κ B (Real.log n) 0 := by ring
      _ ≤ (1 + c) * (M0 * √((P.s0 n + Real.log n) / n)) := by gcongr
      _ = C * √((P.s0 n + Real.log n) / n) := by ring

/-- The standing assumptions of Appendix D (`app:supermodels`: A1, A2, C1, Condition
`cond:calibration`, E1) at a fixed `n`, with the requirements that "for all large `n`" absorbs:
the inequalities of A1, C1, D1–D3 and E1 at `n`, `log{e(p - |S₀|)} ≥ 1`, `ρ ≤ 1`,
`s̄ log{e(p - |S₀|)} ≤ nρ`, and the bounds of Lemma `appB:lem:orders`(b) on the tolerances with
the constant `ordC`. -/
structure PhiHyp (P : Problem) (s : Scales) (κ B ε₀ r r₃ CF δ : ℝ) (n : ℕ) : Prop where
  hn : 1 ≤ n
  hs0 : 1 ≤ P.s0 n
  hsbar : P.s0 n ≤ P.sbar n
  hp : P.sbar n < P.p n
  hB : √(sqNorm (P.θ n).β0) ≤ B
  hκ : 0 ≤ κ
  hδ0 : 0 ≤ δ
  hδ : δ ≤ s.τx ^ 2
  hD1 : ∀ U ∈ (P.θ n).calU (P.sbar n), ∀ v : Fin (P.p n) → ℝ, (∀ j ∉ U, v j = 0) →
    (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ ((P.θ n).G s *ᵥ v) ∧
      v ⬝ᵥ ((P.θ n).G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v
  hr : s.RadiusCond B r
  hε : 0 < ε₀
  hε1 : ε₀ < 1
  hD2 : s.D2 (P.θ n) B κ ε₀ δ r
  hD3 : s.D3 (P.θ n) B κ ε₀ δ r r₃
  hCF : 0 ≤ CF
  hE1 : ∀ j ∉ (P.θ n).supp, s.scoreBias (P.θ n) j ^ 2 ≤
    CF * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
  hL : 1 ≤ Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
  hρ1 : P.ρ n ≤ 1
  hsL : P.sbar n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ n * P.ρ n
  htol0 : 0 ≤ s.tol (P.θ n) κ B (Real.log n) 0
  hmom0 : 0 ≤ P.epsMom s κ B n
  hb0 : 0 ≤ P.epsB s κ B ε₀ n
  hb : s.tol (P.θ n) κ B (Real.log n) 0 + P.epsB s κ B ε₀ n ≤ s.ordC κ B ε₀ * √(P.ρ n)
  hmom : P.epsMom s κ B n ≤ s.ordC κ B ε₀ * √(P.ρ n)

/-- The standing assumptions of Appendix D give `PhiHyp` for all large `n`.

Status: proved. -/
theorem eventually_phiHyp (hA1 : P.A1) (hA2 : P.A2) {B κ ε₀ r r₃ CF : ℝ} {δD : ℕ → ℝ}
    (hC1 : P.C1 B) (hCal : P.Calibration s B κ ε₀ r r₃ δD) (hE1 : P.E1 s CF) :
    ∀ᶠ n in atTop, P.PhiHyp s κ B ε₀ r r₃ CF (δD n) n := by
  obtain ⟨hε, hε1, hr, -, hD1, hD23⟩ := hCal
  obtain ⟨n0, hn0⟩ := hC1.exists
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hn0
  obtain ⟨hρ, -, hle⟩ := orders_a hA1 hA2
  have hρ1 : ∀ᶠ n in atTop, P.ρ n ≤ 1 := hρ.eventually (Iic_mem_nhds one_pos)
  filter_upwards [eventually_orders hA1, hA1.1, hC1, hD1.2, hD23, hE1, hρ1, hle,
    orders_b_explicit (s := s) hA1 hA2 (κ := κ) hε hB0] with n ho hA hB hD hD23n hE hρn hlen hbn
  obtain ⟨hL, -, -, -, -, hs1, hsb, hn⟩ := ho
  obtain ⟨hδ0, hδ, hD1n⟩ := hD
  obtain ⟨⟨t0, m0, b0⟩, hb, hsq, hmom⟩ := hbn
  have hCF : 0 ≤ CF := by
    classical
    have hp : (P.θ n).supp.card < P.p n := by
      have := hA.2.2.1; unfold s0 at hsb; omega
    obtain ⟨j, hj⟩ : ∃ j, j ∉ (P.θ n).supp := by
      by_contra h
      push Not at h
      have : (P.θ n).supp = Finset.univ := Finset.eq_univ_iff_forall.mpr h
      rw [this, Finset.card_univ, Fintype.card_fin] at hp
      exact lt_irrefl _ hp
    have := (sq_nonneg _).trans (hE j hj)
    by_contra hc
    push Not at hc
    nlinarith
  have hC0 : 0 ≤ s.ordC κ B ε₀ := by
    have := s.lamMinus_pos hε B; have := s.τz_pos
    unfold Scales.ordC; positivity
  exact ⟨hn, hs1, hsb, hA.2.2.1, hB, hD1.1, hδ0, hδ.le, hD1n, hr, hε, hε1, hD23n.1, hD23n.2,
    hCF, hE, hL, hρn, hlen.2.1, t0, m0, b0,
    hb.trans (mul_le_mul_of_nonneg_left hsq hC0), hmom⟩

end Problem

namespace Problem

variable {P : Problem} {s : Scales} {κ B ε₀ r r₃ CF δ : ℝ} {n : ℕ}

namespace PhiHyp

lemma B_nonneg (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 ≤ B := (Real.sqrt_nonneg _).trans h.hB

lemma lam_pos (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 < s.lamMinus ε₀ B :=
  s.lamMinus_pos h.hε B

lemma ordC_nonneg (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 ≤ s.ordC κ B ε₀ := by
  have := h.lam_pos; have := s.τz_pos; have := h.B_nonneg
  unfold Scales.ordC; positivity

lemma M3_pos (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 < s.M3 B κ := by
  have := s.matchedC1_pos B; have := s.mismatchC1_nonneg (B := B) h.hκ
  unfold Scales.M3 Scales.idC2; linarith

lemma lamPlus_nonneg (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 ≤ s.lamPlus B κ := by
  have := s.matchedC1_pos B; have := h.hκ; have := s.α_pos; have := s.ω_pos
  have := s.σ_pos; have := s.τβ_pos; have := s.τx_pos
  unfold Scales.lamPlus; positivity

lemma fitC1_nonneg (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 ≤ s.fitC1 B κ r :=
  s.fitC1_nonneg h.B_nonneg h.hκ h.hr.1.le

lemma n_pos (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : (0 : ℝ) < n := by exact_mod_cast h.hn

lemma rho_nonneg (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 ≤ P.ρ n := by
  have h1 : (0 : ℝ) ≤ P.sbar n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [h.hL])
  have h2 := h1.trans h.hsL
  by_contra hc
  push Not at hc
  nlinarith [h.n_pos]

lemma rho_le_sqrt (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : P.ρ n ≤ √(P.ρ n) := by
  have h0 := h.rho_nonneg
  have h1 : √(P.ρ n) ≤ 1 := Real.sqrt_le_one.mpr h.hρ1
  calc P.ρ n = √(P.ρ n) * √(P.ρ n) := (Real.mul_self_sqrt h0).symm
    _ ≤ √(P.ρ n) * 1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = √(P.ρ n) := mul_one _

lemma epsB_le (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) :
    P.epsB s κ B ε₀ n ≤ s.ordC κ B ε₀ * √(P.ρ n) := by linarith [h.hb, h.htol0]

lemma tol0_le (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) :
    s.tol (P.θ n) κ B (Real.log n) 0 ≤ s.ordC κ B ε₀ * √(P.ρ n) := by linarith [h.hb, h.hb0]

lemma epsRes_nonneg (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 ≤ P.epsRes s κ B ε₀ r n :=
  add_nonneg h.htol0 (mul_nonneg h.fitC1_nonneg h.hb0)

/-- `ε_res ≤ (1 + c₁) ordC ρ^{1/2}` (Lemma `appB:lem:fit`, `ε_res ≲ ε_b`, with Lemma
`appB:lem:orders`(b)). -/
lemma epsRes_le (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) :
    P.epsRes s κ B ε₀ r n ≤ s.epsResC κ B ε₀ r * √(P.ρ n) := by
  have hf := h.fitC1_nonneg
  have h1 := h.epsB_le
  have h2 := h.tol0_le
  have h3 := mul_le_mul_of_nonneg_left h1 hf
  unfold epsRes Scales.epsResC
  nlinarith

/-- The bracket of `ε₋` is nonnegative and at most `bracketC ρ^{1/2}`. -/
lemma bracket_le (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) :
    0 ≤ s.α * √(CF * P.sbar n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) / n)
        + 2 * √s.ω * P.epsMom s κ B n + s.lamPlus B κ * P.epsB s κ B ε₀ n ∧
      s.α * √(CF * P.sbar n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) / n)
        + 2 * √s.ω * P.epsMom s κ B n + s.lamPlus B κ * P.epsB s κ B ε₀ n ≤
        s.bracketC κ B ε₀ CF * √(P.ρ n) := by
  have hα := s.α_pos
  have hlp := h.lamPlus_nonneg
  have hsω : 0 ≤ √s.ω := Real.sqrt_nonneg _
  have h1 : √(CF * P.sbar n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) / n) ≤
      √CF * √(P.ρ n) := by
    rw [← Real.sqrt_mul h.hCF]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h.hCF
    rw [div_le_iff₀ h.n_pos, mul_comm (P.ρ n)]
    exact h.hsL
  have h2 := mul_le_mul_of_nonneg_left h1 hα.le
  have h3 := mul_le_mul_of_nonneg_left h.hmom (by positivity : (0 : ℝ) ≤ 2 * √s.ω)
  have h4 := mul_le_mul_of_nonneg_left h.epsB_le hlp
  constructor
  · have := h.hmom0; have := h.hb0
    positivity
  · unfold Scales.bracketC
    nlinarith

lemma epsMinus_nonneg (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 ≤ P.epsMinus s κ B ε₀ CF n :=
  mul_nonneg (div_nonneg h.M3_pos.le (sq_nonneg _)) h.bracket_le.1

/-- Lemma `appD:lem:orders`(a) at a fixed `n`: `ε₋ ≤ epsMinusC ρ^{1/2}`. -/
lemma epsMinus_le (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) :
    P.epsMinus s κ B ε₀ CF n ≤ s.epsMinusC κ B ε₀ CF * √(P.ρ n) := by
  unfold epsMinus Scales.epsMinusC
  calc _ ≤ s.M3 B κ / s.lamMinus ε₀ B ^ 2 * (s.bracketC κ B ε₀ CF * √(P.ρ n)) :=
        mul_le_mul_of_nonneg_left h.bracket_le.2 (div_nonneg h.M3_pos.le (sq_nonneg _))
    _ = _ := by ring

end PhiHyp

/-- `ϑ ≥ 0`. -/
lemma theta_nonneg (P : Problem) (s : Scales) (n : ℕ) : 0 ≤ P.ϑ s n :=
  Real.iSup_nonneg fun _ ↦ opNormRect_nonneg _

/-- `q⋆ ≥ 0`, since `G ⪰ 0`. -/
lemma qStar_nonneg (P : Problem) (s : Scales) (n : ℕ) : 0 ≤ s.qStar (P.θ n) := by
  set x := restr (P.θ n).supp (P.θ n).β0 - s.α • s.betaStar (P.θ n)
  have h := quad_restr ((P.θ n).G s) (U := (P.θ n).supp) (x := extZero x)
    (fun j hj ↦ extZero_of_not_mem x hj)
  rw [restr_extZero] at h
  have : s.qStar (P.θ n) = extZero x ⬝ᵥ ((P.θ n).G s *ᵥ extZero x) := h
  rw [this]
  exact (P.θ n).dot_G_nonneg s _

namespace PhiHyp

/-- Lemma `appD:lem:orders`(a) at a fixed `n`:
`α⁴ϑ²/λ₋ ≤ ε_ϑ ≤ epsThetaC (ϑ² + ρ)`. -/
lemma epsTheta_bounds (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) :
    s.α ^ 4 * P.ϑ s n ^ 2 / s.lamMinus ε₀ B ≤ P.epsTheta s κ B ε₀ r CF n ∧
      P.epsTheta s κ B ε₀ r CF n ≤ s.epsThetaC κ B ε₀ r CF * (P.ϑ s n ^ 2 + P.ρ n) := by
  have hlam := h.lam_pos
  have hM := h.M3_pos
  have hα := s.α_pos
  have hω := s.ω_pos
  have hϑ := P.theta_nonneg s n
  have hBr : 0 ≤ B + r := add_nonneg h.B_nonneg h.hr.1.le
  have hρ := h.rho_nonneg
  obtain ⟨hbr0, hbr⟩ := h.bracket_le
  set br := s.α * √(CF * P.sbar n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) / n)
    + 2 * √s.ω * P.epsMom s κ B n + s.lamPlus B κ * P.epsB s κ B ε₀ n with hbrdef
  have hY : 2 * s.ω * (B + r) * s.lamMinus ε₀ B ^ 2 * P.epsMinus s κ B ε₀ CF n / s.M3 B κ =
      2 * s.ω * (B + r) * br := by
    unfold epsMinus
    rw [← hbrdef]
    field_simp
  have hsr : √(P.ρ n) ^ 2 = P.ρ n := Real.sq_sqrt hρ
  set a := s.α ^ 2 * P.ϑ s n with ha
  set b := s.ω * P.epsMom s κ B n with hb
  set c := 2 * s.ω * (B + r) * br with hc
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := mul_nonneg hω.le h.hmom0
  have hc0 : 0 ≤ c := by positivity
  have hb1 : b ≤ s.ω * s.ordC κ B ε₀ * √(P.ρ n) := by
    rw [hb, mul_assoc]; exact mul_le_mul_of_nonneg_left h.hmom hω.le
  have hc1 : c ≤ 2 * s.ω * (B + r) * s.bracketC κ B ε₀ CF * √(P.ρ n) := by
    rw [hc, mul_assoc (2 * s.ω * (B + r))]
    exact mul_le_mul_of_nonneg_left hbr (by positivity)
  have he : P.epsTheta s κ B ε₀ r CF n = 1 / s.lamMinus ε₀ B * (a + b + c) ^ 2 := by
    unfold epsTheta; rw [hY]
  rw [he]
  constructor
  · rw [div_eq_mul_one_div, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : s.α ^ 4 * P.ϑ s n ^ 2 = a ^ 2 := by rw [ha]; ring
    rw [this]
    exact pow_le_pow_left₀ ha0 (by linarith) 2
  · have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
    have hb2 : b ^ 2 ≤ s.ω ^ 2 * s.ordC κ B ε₀ ^ 2 * P.ρ n :=
      calc b ^ 2 ≤ (s.ω * s.ordC κ B ε₀ * √(P.ρ n)) ^ 2 := pow_le_pow_left₀ hb0 hb1 2
        _ = s.ω ^ 2 * s.ordC κ B ε₀ ^ 2 * P.ρ n := by rw [mul_pow, mul_pow, hsr]
    have hc2 : c ^ 2 ≤ (2 * s.ω * (B + r) * s.bracketC κ B ε₀ CF) ^ 2 * P.ρ n :=
      calc c ^ 2 ≤ (2 * s.ω * (B + r) * s.bracketC κ B ε₀ CF * √(P.ρ n)) ^ 2 :=
            pow_le_pow_left₀ hc0 hc1 2
        _ = (2 * s.ω * (B + r) * s.bracketC κ B ε₀ CF) ^ 2 * P.ρ n := by rw [mul_pow, hsr]
    have ha2 : a ^ 2 = s.α ^ 4 * P.ϑ s n ^ 2 := by rw [ha]; ring
    have hϑ2 : 0 ≤ P.ϑ s n ^ 2 := sq_nonneg _
    have hk1 : 0 ≤ s.ω ^ 2 * s.ordC κ B ε₀ ^ 2 := by positivity
    have hk2 : 0 ≤ (2 * s.ω * (B + r) * s.bracketC κ B ε₀ CF) ^ 2 := sq_nonneg _
    have hk0 : 0 ≤ s.α ^ 4 := by positivity
    have t1 := mul_nonneg hk1 hϑ2
    have t2 := mul_nonneg hk2 hϑ2
    have t3 := mul_nonneg hk0 hρ
    have hsum : a ^ 2 + b ^ 2 + c ^ 2 ≤ (s.α ^ 4 + s.ω ^ 2 * s.ordC κ B ε₀ ^ 2
        + (2 * s.ω * (B + r) * s.bracketC κ B ε₀ CF) ^ 2) * (P.ϑ s n ^ 2 + P.ρ n) :=
      calc a ^ 2 + b ^ 2 + c ^ 2 ≤ s.α ^ 4 * (P.ϑ s n ^ 2 + P.ρ n)
            + s.ω ^ 2 * s.ordC κ B ε₀ ^ 2 * (P.ϑ s n ^ 2 + P.ρ n)
            + (2 * s.ω * (B + r) * s.bracketC κ B ε₀ CF) ^ 2 * (P.ϑ s n ^ 2 + P.ρ n) := by
            rw [ha2]; linarith
        _ = _ := by ring
    unfold Scales.epsThetaC
    calc 1 / s.lamMinus ε₀ B * (a + b + c) ^ 2
        ≤ 1 / s.lamMinus ε₀ B * (3 * ((s.α ^ 4 + s.ω ^ 2 * s.ordC κ B ε₀ ^ 2
          + (2 * s.ω * (B + r) * s.bracketC κ B ε₀ CF) ^ 2) * (P.ϑ s n ^ 2 + P.ρ n))) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
          linarith
      _ = _ := by ring

lemma epsTheta_nonneg (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) :
    0 ≤ P.epsTheta s κ B ε₀ r CF n :=
  mul_nonneg (by have := h.lam_pos; positivity) (sq_nonneg _)

lemma supp_card_lt (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : (P.θ n).supp.card < P.p n := by
  have := h.hsbar; have := h.hp; unfold s0 at *; omega

/-- `τ_x² - δ_D ≤ g⁻ ≤ g⁺ ≤ τ_x² + κ` (Appendix D, before Definition `appD:def:phi`). -/
lemma gbounds (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) :
    s.τx ^ 2 - δ ≤ P.gMinus s n ∧ P.gPlus s n ≤ s.τx ^ 2 + κ :=
  (P.θ n).gMinus_gPlus_D1 s (h.hs0.trans h.hsbar) h.supp_card_lt h.hD1

/-- The consequences of Lemma `appC:lem:varcurv` used in Appendix D. -/
lemma star (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) :
    ε₀ * (s.α * s.τx ^ 2) ≤ s.α ^ 2 * (s.τx ^ 2 - δ) + s.α * s.ω
      + s.ω * ((1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n)) - s.qStar (P.θ n)) /
        s.v (s.betaStar (P.θ n)) ∧
    (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) / s.v (s.betaStar (P.θ n)) ≤
      1 + ((1 - ε₀) * (s.α * s.τx ^ 2) - s.α ^ 2 * δ) / s.ω :=
  (s.varcurv_star (P.θ n) h.hn h.hB h.hκ h.hδ0 h.hδ h.hD1 h.hr h.hε h.hD2 h.hD3).2

/-- `‖β⋆‖ ≤ B + h_D ≤ B + r`. -/
lemma sqNorm_betaStar_le (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) :
    sqNorm (s.betaStar (P.θ n)) ≤ (B + r) ^ 2 := by
  obtain ⟨⟨-, -, hdist, hDr⟩, -, -⟩ :=
    s.identification (P.θ n) h.hn h.hB h.hκ h.hδ0 h.hδ h.hD1 h.hr h.hε h.hD2
  have h1 := sqrt_sqNorm_add_le (restr (P.θ n).supp (P.θ n).β0)
    (s.betaStar (P.θ n) - restr (P.θ n).supp (P.θ n).β0)
  rw [add_sub_cancel] at h1
  have h2 : sqNorm (restr (P.θ n).supp (P.θ n).β0) = sqNorm (P.θ n).β0 :=
    sqNorm_restr ((P.θ n).β0_zero_off (subset_refl _))
  rw [h2] at h1
  refine Scales.sqNorm_le_of_sqrt_le' ?_
  linarith [h.hB, h.hr.1]

/-- Lemma `appD:lem:orders`(c) at a fixed `n`:
`λ^G ≥ ε₀ατ_x² - ωε_res - ωε_mom - ε_ϑ`. -/
lemma lamG_ge (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) :
    ε₀ * (s.α * s.τx ^ 2) - s.ω * P.epsRes s κ B ε₀ r n - s.ω * P.epsMom s κ B n
      - P.epsTheta s κ B ε₀ r CF n ≤ P.lamG s κ B ε₀ r CF n := by
  have h1 := h.star.1
  have h2 := h.gbounds.1
  have hα2 : 0 ≤ s.α ^ 2 := sq_nonneg _
  unfold lamG
  nlinarith [mul_le_mul_of_nonneg_left h2 hα2]

/-- Lemma `appD:lem:orders`(d) at a fixed `n`:
`1 ≤ max{1, v(β⋆) - 2ω(B + r)ε_b} ≤ v(β⋆) ≤ 1 + ω(B + r)²`. -/
lemma vZero_bounds (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) :
    1 ≤ P.vZero s κ B ε₀ r n ∧ P.vZero s κ B ε₀ r n ≤ s.v (s.betaStar (P.θ n)) ∧
      s.v (s.betaStar (P.θ n)) ≤ 1 + s.ω * (B + r) ^ 2 := by
  have hω := s.ω_pos
  have hBr : 0 ≤ B + r := add_nonneg h.B_nonneg h.hr.1.le
  refine ⟨le_max_left _ _, max_le (s.one_le_v _) ?_, ?_⟩
  · have : 0 ≤ 2 * s.ω * (B + r) * P.epsB s κ B ε₀ n :=
      mul_nonneg (by positivity) h.hb0
    linarith
  · unfold Scales.v
    nlinarith [h.sqNorm_betaStar_le]

/-- Lemma `appD:lem:orders`(d) at a fixed `n`:
`(1 + αω‖β⋆‖² + q⋆)/v(β⋆) ≤ 1 + (1 - ε₀)ατ_x²/ω`, and the ratio is positive. -/
lemma resRatio_bounds (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) :
    0 < (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) /
        s.v (s.betaStar (P.θ n)) ∧
      (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) /
        s.v (s.betaStar (P.θ n)) ≤ 1 + (1 - ε₀) * (s.α * s.τx ^ 2) / s.ω := by
  have hω := s.ω_pos
  have hα := s.α_pos
  have hq := P.qStar_nonneg s n
  have hb := sqNorm_nonneg (s.betaStar (P.θ n))
  refine ⟨div_pos (by positivity) (s.v_pos _), h.star.2.trans ?_⟩
  have : ((1 - ε₀) * (s.α * s.τx ^ 2) - s.α ^ 2 * δ) / s.ω ≤
      (1 - ε₀) * (s.α * s.τx ^ 2) / s.ω :=
    div_le_div_of_nonneg_right (by nlinarith [h.hδ0, sq_nonneg s.α]) hω.le
  linarith

end PhiHyp

end Problem

/-! ### Lemma `appD:lem:orders` -/

namespace Problem

variable {P : Problem} {s : Scales} {κ B ε₀ r r₃ CF : ℝ} {δD : ℕ → ℝ}

lemma tendsto_sqrt_zero {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n ↦ √(f n)) atTop (𝓝 0) := by
  have := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at this
  exact this

/-- Under A1, A2 and E2, `aρ^{1/2} + b(ϑ² + ρ) → 0` for all constants `a`, `b`. -/
lemma tendsto_tolerance (hA1 : P.A1) (hA2 : P.A2) (hE2 : P.E2 s) (a b : ℝ) :
    Tendsto (fun n ↦ a * √(P.ρ n) + b * (P.ϑ s n ^ 2 + P.ρ n)) atTop (𝓝 0) := by
  have hρ := (orders_a hA1 hA2).1
  have hsq : Tendsto (fun n ↦ √(P.ρ n)) atTop (𝓝 0) := tendsto_sqrt_zero hρ
  have h2 : Tendsto (fun n ↦ P.ϑ s n ^ 2) atTop (𝓝 0) := by simpa using hE2.pow 2
  simpa using (hsq.const_mul a).add ((h2.add hρ).const_mul b)

/-- Lemma `appD:lem:orders`(a). Under the standing assumptions of Appendix D (A1, A2, C1,
Condition `cond:calibration`, E1), for all large `n`: `ε₋ ≤ C₋ρ^{1/2}` and
`α⁴ϑ²/λ₋ ≤ ε_ϑ ≤ C_ϑ(ϑ² + ρ)`, with the explicit constants `C₋ = epsMinusC`, `C_ϑ = epsThetaC`.
Thus `ε₋ → 0`, and `ε_ϑ → 0` if and only if `ϑ → 0`.

Status: proved. -/
theorem phi_orders_a (hA1 : P.A1) (hA2 : P.A2) (hC1 : P.C1 B)
    (hCal : P.Calibration s B κ ε₀ r r₃ δD) (hE1 : P.E1 s CF) :
    (∀ᶠ n in atTop, P.epsMinus s κ B ε₀ CF n ≤ s.epsMinusC κ B ε₀ CF * √(P.ρ n) ∧
      s.α ^ 4 * P.ϑ s n ^ 2 / s.lamMinus ε₀ B ≤ P.epsTheta s κ B ε₀ r CF n ∧
      P.epsTheta s κ B ε₀ r CF n ≤ s.epsThetaC κ B ε₀ r CF * (P.ϑ s n ^ 2 + P.ρ n)) ∧
    Tendsto (P.epsMinus s κ B ε₀ CF) atTop (𝓝 0) ∧
    (Tendsto (P.epsTheta s κ B ε₀ r CF) atTop (𝓝 0) ↔ Tendsto (P.ϑ s) atTop (𝓝 0)) := by
  have hH := eventually_phiHyp hA1 hA2 hC1 hCal hE1
  have hlam := s.lamMinus_pos hCal.1 B
  have hα := s.α_pos
  have hρ := (orders_a hA1 hA2).1
  have hsq : Tendsto (fun n ↦ √(P.ρ n)) atTop (𝓝 0) := tendsto_sqrt_zero hρ
  refine ⟨hH.mono fun n h ↦ ⟨h.epsMinus_le, h.epsTheta_bounds⟩, ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hsq.const_mul (s.epsMinusC κ B ε₀ CF))
      (hH.mono fun n h ↦ h.epsMinus_nonneg) (hH.mono fun n h ↦ h.epsMinus_le)
  · intro hϑ
    have h1 : Tendsto (fun n ↦ s.α ^ 4 * P.ϑ s n ^ 2 / s.lamMinus ε₀ B) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hϑ
        (Eventually.of_forall fun n ↦ by positivity)
        (hH.mono fun n h ↦ h.epsTheta_bounds.1)
    have h2 : Tendsto (fun n ↦ P.ϑ s n ^ 2) atTop (𝓝 0) := by
      have := h1.const_mul (s.lamMinus ε₀ B / s.α ^ 4)
      rw [mul_zero] at this
      refine this.congr fun n ↦ ?_
      field_simp
    have h3 : Tendsto (fun n ↦ √(P.ϑ s n ^ 2)) atTop (𝓝 0) := tendsto_sqrt_zero h2
    exact h3.congr fun n ↦ Real.sqrt_sq (P.theta_nonneg s n)
  · intro hϑ
    have := tendsto_tolerance hA1 hA2 hϑ 0 (s.epsThetaC κ B ε₀ r CF)
    simp only [zero_mul, zero_add] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this
      (hH.mono fun n h ↦ h.epsTheta_nonneg) (hH.mono fun n h ↦ h.epsTheta_bounds.2)

/-- For `g ≥ g⁻` the denominator of the ratio in `φ^G` is at least `λ^G`
(Lemma `appD:lem:orders`(b)). -/
lemma lamG_le_gainDen (P : Problem) (s : Scales) (κ B ε₀ r CF : ℝ) (n : ℕ) {g : ℝ}
    (hg : P.gMinus s n ≤ g) : P.lamG s κ B ε₀ r CF n ≤ P.gainDen s κ B ε₀ r CF n g := by
  have := mul_le_mul_of_nonneg_left hg (sq_nonneg s.α)
  unfold lamG gainDen
  linarith

/-- The ratio in `φ^G` as a ratio of affine functions of `g`. -/
lemma gainRatio_eq (P : Problem) (s : Scales) (κ B ε₀ r CF : ℝ) (n : ℕ) (g : ℝ) :
    P.gainRatio s κ B ε₀ r CF n g =
      (s.α * s.ω * ((1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) /
          s.v (s.betaStar (P.θ n)) + P.epsRes s κ B ε₀ r n)
        + s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))) / P.vZero s κ B ε₀ r n * g) /
      (P.gainDen s κ B ε₀ r CF n 0 + s.α ^ 2 * g) := by
  unfold gainRatio
  congr 1
  · ring
  · unfold gainDen; ring

/-- Lemma `appD:lem:orders`(b), at any `n`. If `λ^G > 0`, then the denominator of the ratio in the
definition of `φ^G` is at least `λ^G` for `g ≥ g⁻`, the ratio is monotone in `g` on `[g⁻, g⁺]`,
and `φ^G` is its maximum over `g⁻ ≤ g ≤ g⁺`.

Status: proved. -/
theorem phi_orders_b (P : Problem) (s : Scales) (κ B ε₀ r CF : ℝ) (n : ℕ)
    (hlam : 0 < P.lamG s κ B ε₀ r CF n) :
    (∀ g, P.gMinus s n ≤ g → P.lamG s κ B ε₀ r CF n ≤ P.gainDen s κ B ε₀ r CF n g) ∧
    (MonotoneOn (P.gainRatio s κ B ε₀ r CF n) (Set.Icc (P.gMinus s n) (P.gPlus s n)) ∨
      AntitoneOn (P.gainRatio s κ B ε₀ r CF n) (Set.Icc (P.gMinus s n) (P.gPlus s n))) ∧
    IsGreatest (P.gainRatio s κ B ε₀ r CF n '' Set.Icc (P.gMinus s n) (P.gPlus s n))
      (P.phiG s κ B ε₀ r CF n) := by
  have hle : P.gMinus s n ≤ P.gPlus s n := (P.θ n).gMinus_le_gPlus s (P.sbar n)
  have hfun : P.gainRatio s κ B ε₀ r CF n = fun g ↦
      (s.α * s.ω * ((1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) /
          s.v (s.betaStar (P.θ n)) + P.epsRes s κ B ε₀ r n)
        + s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))) / P.vZero s κ B ε₀ r n * g) /
      (P.gainDen s κ B ε₀ r CF n 0 + s.α ^ 2 * g) := funext (P.gainRatio_eq s κ B ε₀ r CF n)
  have h0 : 0 < P.gainDen s κ B ε₀ r CF n 0 + s.α ^ 2 * P.gMinus s n := by
    have : P.gainDen s κ B ε₀ r CF n 0 + s.α ^ 2 * P.gMinus s n = P.lamG s κ B ε₀ r CF n := by
      unfold gainDen lamG; ring
    rw [this]; exact hlam
  refine ⟨fun g hg ↦ P.lamG_le_gainDen s κ B ε₀ r CF n hg, ?_, ?_, ?_⟩
  · rw [hfun]
    rcases affine_ratio_monotoneOn_or_antitoneOn
      (a := s.α * s.ω * ((1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) /
          s.v (s.betaStar (P.θ n)) + P.epsRes s κ B ε₀ r n))
      (b := s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))) / P.vZero s κ B ε₀ r n)
      (sq_nonneg s.α) h0 with h | h
    · exact Or.inl (h.mono Set.Icc_subset_Ici_self)
    · exact Or.inr (h.mono Set.Icc_subset_Ici_self)
  · unfold phiG
    rcases max_choice (P.gainRatio s κ B ε₀ r CF n (P.gMinus s n))
      (P.gainRatio s κ B ε₀ r CF n (P.gPlus s n)) with h | h
    · rw [h]; exact ⟨_, ⟨le_rfl, hle⟩, rfl⟩
    · rw [h]; exact ⟨_, ⟨hle, le_rfl⟩, rfl⟩
  · rintro _ ⟨g, ⟨hg0, hg1⟩, rfl⟩
    unfold phiG
    rw [hfun]
    exact affine_ratio_le_max (sq_nonneg s.α) h0 hg0 hg1

/-- Lemma `appD:lem:orders`(c). Under the standing assumptions, for all large `n`,
`λ^G ≥ ε₀ατ_x² - ωε_res - ωε_mom - ε_ϑ`; and under E2, for all large `n`,
`λ^G ≥ ½ε₀ατ_x² ≥ λ₋`.

Status: proved. -/
theorem phi_orders_c (hA1 : P.A1) (hA2 : P.A2) (hC1 : P.C1 B)
    (hCal : P.Calibration s B κ ε₀ r r₃ δD) (hE1 : P.E1 s CF) :
    (∀ᶠ n in atTop, ε₀ * (s.α * s.τx ^ 2) - s.ω * P.epsRes s κ B ε₀ r n
      - s.ω * P.epsMom s κ B n - P.epsTheta s κ B ε₀ r CF n ≤ P.lamG s κ B ε₀ r CF n) ∧
    (P.E2 s → ∀ᶠ n in atTop, 1 / 2 * (ε₀ * (s.α * s.τx ^ 2)) ≤ P.lamG s κ B ε₀ r CF n ∧
      s.lamMinus ε₀ B ≤ 1 / 2 * (ε₀ * (s.α * s.τx ^ 2))) := by
  have hH := eventually_phiHyp hA1 hA2 hC1 hCal hE1
  refine ⟨hH.mono fun n h ↦ h.lamG_ge, fun hE2 ↦ ?_⟩
  have hω := s.ω_pos
  have hc : 0 < 1 / 2 * (ε₀ * (s.α * s.τx ^ 2)) := by
    have := hCal.1; have := s.α_pos; have := s.τx_pos; positivity
  have hsmall := (tendsto_tolerance hA1 hA2 hE2
    (s.ω * (s.epsResC κ B ε₀ r + s.ordC κ B ε₀)) (s.epsThetaC κ B ε₀ r CF)).eventually
      (Iic_mem_nhds hc)
  filter_upwards [hH, hsmall] with n h hs
  have h1 := h.lamG_ge
  have h2 := mul_le_mul_of_nonneg_left h.epsRes_le hω.le
  have h3 := mul_le_mul_of_nonneg_left h.hmom hω.le
  have h4 := h.epsTheta_bounds.2
  refine ⟨by nlinarith, ?_⟩
  have hB2 : 0 ≤ s.ω * B ^ 2 := by positivity
  have hpos : 0 < ε₀ * (s.α * s.τx ^ 2) := by linarith
  unfold Scales.lamMinus
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hpos.le hB2]

/-- Lemma `appD:lem:orders`(d). Under the standing assumptions, for all large `n`:
`(1 + αω‖β⋆‖² + q⋆)/v(β⋆) ≤ 1 + {(1-ε₀)ατ_x² - α²δ_D}/ω`,
`(1 + αω‖β⋆‖² + q⋆)/v(β⋆) + ε_res ≤ C` with the explicit `C = 2 + (1-ε₀)ατ_x²/ω`, and
`1 ≤ max{1, v(β⋆) - 2ω(B + r)ε_b} ≤ v(β⋆) ≤ 1 + ω(B + r)²`.

Status: proved. -/
theorem phi_orders_d (hA1 : P.A1) (hA2 : P.A2) (hC1 : P.C1 B)
    (hCal : P.Calibration s B κ ε₀ r r₃ δD) (hE1 : P.E1 s CF) :
    ∀ᶠ n in atTop,
      (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) /
          s.v (s.betaStar (P.θ n)) ≤
        1 + ((1 - ε₀) * (s.α * s.τx ^ 2) - s.α ^ 2 * δD n) / s.ω ∧
      (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) /
          s.v (s.betaStar (P.θ n)) + P.epsRes s κ B ε₀ r n ≤
        2 + (1 - ε₀) * (s.α * s.τx ^ 2) / s.ω ∧
      1 ≤ P.vZero s κ B ε₀ r n ∧ P.vZero s κ B ε₀ r n ≤ s.v (s.betaStar (P.θ n)) ∧
      s.v (s.betaStar (P.θ n)) ≤ 1 + s.ω * (B + r) ^ 2 := by
  have hH := eventually_phiHyp hA1 hA2 hC1 hCal hE1
  have hρ := (orders_a hA1 hA2).1
  have hsq : Tendsto (fun n ↦ s.epsResC κ B ε₀ r * √(P.ρ n)) atTop (𝓝 0) := by
    simpa using (tendsto_sqrt_zero hρ).const_mul (s.epsResC κ B ε₀ r)
  filter_upwards [hH, hsq.eventually (Iic_mem_nhds one_pos)] with n h hs
  have := h.epsRes_le
  exact ⟨h.star.2, by linarith [h.resRatio_bounds.2], h.vZero_bounds⟩

/-- `(p - |S₀| : ℝ)` is the number of inactive columns. -/
lemma card_compl_supp (P : Problem) (n : ℕ) :
    (((P.θ n).suppᶜ.card : ℕ) : ℝ) = (P.p n : ℝ) - P.s0 n := by
  rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub, s0]
  exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])

/-- Lemma `appD:lem:orders`(e), second claim, at a fixed `n`. Under the standing assumptions at
`n` (`PhiHyp`), with `ε_add > 0`: if `ε₋ ≤ ½` and `λ^G ≥ λ₋`, then `0 < φ^G`, `ψ(u) ≥ 0` for
`0 < u < 1/(2φ^G)`, the set of values in the definition of `φ` is nonempty and bounded below by
`1`, and `1 ≤ φ`; in particular `φ` is a finite real number.

Status: proved. -/
theorem PhiHyp.phi_basic {δ : ℝ} {n : ℕ} (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) {εadd : ℕ → ℝ}
    (hadd : 0 < εadd n) (hfin : P.phiFinite s κ B ε₀ r CF n) :
    0 < P.phiG s κ B ε₀ r CF n ∧
    (∀ u, 0 < u → u < 1 / (2 * P.phiG s κ B ε₀ r CF n) → 0 ≤ P.psiG s κ B ε₀ r CF n u) ∧
    (P.gainSet s κ B ε₀ r CF εadd n).Nonempty ∧
    (∀ x ∈ P.gainSet s κ B ε₀ r CF εadd n, 1 ≤ x) ∧
    1 ≤ P.gainExp s κ B ε₀ r CF εadd n := by
  obtain ⟨he, hlamG⟩ := hfin
  have hlam := h.lam_pos
  have hlG : 0 < P.lamG s κ B ε₀ r CF n := lt_of_lt_of_le hlam hlamG
  have hα := s.α_pos
  have hω := s.ω_pos
  obtain ⟨hv01, -, -⟩ := h.vZero_bounds
  have hv0 : 0 < P.vZero s κ B ε₀ r n := by linarith
  have hg0 : 0 ≤ P.gMinus s n := (P.θ n).gMinus_nonneg s (P.sbar n)
  have hres := h.epsRes_nonneg
  have hR := h.resRatio_bounds.1
  have hb2 := sqNorm_nonneg (s.betaStar (P.θ n))
  -- `0 < φ^G`
  have hφ : 0 < P.phiG s κ B ε₀ r CF n := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    unfold gainRatio
    rw [P.gainDen_gMinus s]
    refine div_pos ?_ hlG
    have h1 : 0 < s.α * s.ω * ((1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) /
        s.v (s.betaStar (P.θ n)) + P.epsRes s κ B ε₀ r n) := by positivity
    have h2 : 0 ≤ s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))) * P.gMinus s n /
        P.vZero s κ B ε₀ r n := by positivity
    linarith
  -- `ψ ≥ 0`
  have hcard := P.card_compl_supp n
  have hm : (0 : ℝ) < (P.p n : ℝ) - P.s0 n := by
    have h1 : (P.s0 n : ℝ) < P.p n := by exact_mod_cast lt_of_le_of_lt h.hsbar h.hp
    linarith
  have hne : ((P.θ n).suppᶜ).Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < ((P.θ n).suppᶜ.card : ℕ) := by rw [hcard]; exact hm
    exact_mod_cast this
  have hψ : ∀ u, 0 < u → u < 1 / (2 * P.phiG s κ B ε₀ r CF n) →
      0 ≤ P.psiG s κ B ε₀ r CF n u := by
    intro u hu0 hu1
    have hθ : 0 < 1 - 2 * u * P.phiG s κ B ε₀ r CF n := by
      rw [lt_div_iff₀ (by positivity)] at hu1; linarith
    have hθ1 : 1 - 2 * u * P.phiG s κ B ε₀ r CF n ≤ 1 := by
      have : 0 ≤ 2 * u * P.phiG s κ B ε₀ r CF n := by positivity
      linarith
    unfold psiG
    rw [← hcard]
    have h1 := log_avg_exp_nonneg (P.θ n).suppᶜ hne
      (fun j ↦ u * s.α ^ 2 * s.scoreBias (P.θ n) j ^ 2 /
        (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n
          * (1 - 2 * u * P.phiG s κ B ε₀ r CF n))) (fun j _ ↦ by positivity)
    have h2 := Real.log_nonpos hθ.le hθ1
    linarith
  -- the gain coefficient and `Ξ`
  have hℓ : 0 < P.ellG s κ B ε₀ CF εadd n := by
    unfold ellG
    exact div_pos (by positivity) (by linarith)
  have hΞ : 0 < P.Xi n := by
    have h1 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h.hn)
    have h2 : 0 ≤ Real.log (Real.exp 1 + Real.log n) :=
      Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
    unfold Xi; linarith [h.hL]
  have hge : ∀ x ∈ P.gainSet s κ B ε₀ r CF εadd n, 1 ≤ x := by
    rintro x ⟨u, hu0, hu1, hu2, rfl⟩
    have h1 : 1 ≤ P.ellG s κ B ε₀ CF εadd n / (2 * u) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : 1 ≤ 1 + P.psiG s κ B ε₀ r CF n u / P.Xi n := by
      have := div_nonneg (hψ u hu0 hu1) hΞ.le
      linarith
    nlinarith
  have hnon : (P.gainSet s κ B ε₀ r CF εadd n).Nonempty := by
    refine ⟨_, min (1 / (4 * P.phiG s κ B ε₀ r CF n)) (P.ellG s κ B ε₀ CF εadd n / 2),
      lt_min (by positivity) (by positivity), ?_, min_le_right _ _, rfl⟩
    refine lt_of_le_of_lt (min_le_left _ _) ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact ⟨hφ, hψ, hnon, hge, le_csInf hnon hge⟩

/-- Under the hypotheses of `PhiHyp.phi_basic`, the extended gain exponent is finite and at least
one (Lemma `appD:lem:orders`(e): `1 ≤ φ < ∞`).

Status: proved. -/
theorem PhiHyp.gainExpE_bounds {δ : ℝ} {n : ℕ} (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n)
    {εadd : ℕ → ℝ} (hadd : 0 < εadd n) (hfin : P.phiFinite s κ B ε₀ r CF n) :
    1 ≤ P.gainExpE s κ B ε₀ r CF εadd n ∧ P.gainExpE s κ B ε₀ r CF εadd n ≠ ⊤ := by
  refine ⟨?_, (P.gainExpE_ne_top_iff s).mpr hfin⟩
  rw [P.gainExpE_of_finite s hfin]
  exact_mod_cast (h.phi_basic hadd hfin).2.2.2.2

/-- Under A1, A2, the standing assumptions and E2, `ε₋ ≤ ½` and `λ^G ≥ λ₋` for all large `n`
(Lemma `appD:lem:orders`(e), first claim).

Status: proved. -/
theorem eventually_phiFinite (hA1 : P.A1) (hA2 : P.A2) (hC1 : P.C1 B)
    (hCal : P.Calibration s B κ ε₀ r r₃ δD) (hE1 : P.E1 s CF) (hE2 : P.E2 s) :
    ∀ᶠ n in atTop, P.phiFinite s κ B ε₀ r CF n := by
  have h1 := (phi_orders_a hA1 hA2 hC1 hCal hE1).2.1
  have h2 := (phi_orders_c hA1 hA2 hC1 hCal hE1).2 hE2
  filter_upwards [h1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), h2] with n a b
  exact ⟨a, b.2.trans b.1⟩

/-- Lemma `appD:lem:orders`(e). Under the standing assumptions of Appendix D and a slack sequence
`ε_add ∈ (0, ½]`: under E2, `ε₋ ≤ ½` and `λ^G ≥ λ₋` for all large `n`; and for all large `n`, if
`ε₋ ≤ ½` and `λ^G ≥ λ₋`, then `0 < φ^G < ∞`, `ψ ≥ 0` on `(0, 1/(2φ^G))` and `1 ≤ φ < ∞` (the
infimum in the definition of `φ` is over a nonempty set of numbers that are at least one).

Status: proved. -/
theorem phi_orders_e (hA1 : P.A1) (hA2 : P.A2) (hC1 : P.C1 B)
    (hCal : P.Calibration s B κ ε₀ r r₃ δD) (hE1 : P.E1 s CF) {εadd : ℕ → ℝ}
    (hadd : Slack εadd) :
    (P.E2 s → ∀ᶠ n in atTop, P.phiFinite s κ B ε₀ r CF n) ∧
    ∀ᶠ n in atTop, P.phiFinite s κ B ε₀ r CF n →
      0 < P.phiG s κ B ε₀ r CF n ∧
      (∀ u, 0 < u → u < 1 / (2 * P.phiG s κ B ε₀ r CF n) → 0 ≤ P.psiG s κ B ε₀ r CF n u) ∧
      (P.gainSet s κ B ε₀ r CF εadd n).Nonempty ∧
      (∀ x ∈ P.gainSet s κ B ε₀ r CF εadd n, 1 ≤ x) ∧
      1 ≤ P.gainExp s κ B ε₀ r CF εadd n ∧
      1 ≤ P.gainExpE s κ B ε₀ r CF εadd n ∧ P.gainExpE s κ B ε₀ r CF εadd n ≠ ⊤ := by
  refine ⟨eventually_phiFinite hA1 hA2 hC1 hCal hE1, ?_⟩
  filter_upwards [eventually_phiHyp hA1 hA2 hC1 hCal hE1] with n h hfin
  obtain ⟨a, b, c, d, e⟩ := h.phi_basic (hadd n).1 hfin
  exact ⟨a, b, c, d, e, h.gainExpE_bounds (hadd n).1 hfin⟩

/-- Lemma `appD:lem:orders`(f). Under A1, for all large `n`, with
`Ξ = log{e(p - |S₀|)} + log(e + log n) + 2`: `log{e(p - |S₀|)} ≥ e`,
`max[log{e(p - |S₀|)}, log{(p - |S₀|) log n}] ≤ Ξ ≤ log{(p - |S₀|) log n} + 5`, and
`Ξ ≤ log(np) + 5 ≤ 6 log(np)`.

Status: proved. -/
theorem phi_orders_f (hA1 : P.A1) :
    ∀ᶠ n in atTop,
      Real.exp 1 ≤ Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ∧
      max (Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)))
        (Real.log (((P.p n : ℝ) - P.s0 n) * Real.log n)) ≤ P.Xi n ∧
      P.Xi n ≤ Real.log (((P.p n : ℝ) - P.s0 n) * Real.log n) + 5 ∧
      P.Xi n ≤ Real.log (n * P.p n) + 5 ∧
      Real.log (n * P.p n) + 5 ≤ 6 * Real.log (n * P.p n) := by
  filter_upwards [hA1.2.eventually_ge_atTop (Real.exp (Real.exp 1)), eventually_ge_atTop 3]
    with n hm hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he := Real.exp_pos 1
  have hm1 : (1 : ℝ) ≤ (P.p n : ℝ) - P.s0 n :=
    (Real.one_le_exp he.le).trans hm
  have hlog : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hmp : (P.p n : ℝ) - P.s0 n ≤ P.p n := by
    have : (0 : ℝ) ≤ P.s0 n := Nat.cast_nonneg _
    linarith
  obtain ⟨a, b⟩ := Xi_bounds hm1 hlog
  obtain ⟨c, d⟩ := Xi_le_log hm1 hmp hn3 hlog
  refine ⟨?_, a, b, c, d⟩
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : (P.p n : ℝ) - P.s0 n ≤ Real.exp 1 * ((P.p n : ℝ) - P.s0 n) := by
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  linarith

end Problem

/-! ### Corollary `appD:cor:phibound` -/

namespace Scales

variable (s : Scales)

/-- A bound on the numerators of the ratios in `φ^G` and in the variance ratio:
`αω{2 + (1-ε₀)ατ_x²/ω} + α²{1 + αω(B + r)²}(τ_x² + κ)` (proof of `appD:cor:phibound`). -/
noncomputable def numC (κ B ε₀ r : ℝ) : ℝ :=
  s.α * s.ω * (2 + (1 - ε₀) * (s.α * s.τx ^ 2) / s.ω)
    + s.α ^ 2 * (1 + s.α * s.ω * (B + r) ^ 2) * (s.τx ^ 2 + κ)

/-- The bound `numC/λ₋` on `φ^G` and on the variance ratio (proof of `appD:cor:phibound`). -/
noncomputable def phiGC (κ B ε₀ r : ℝ) : ℝ := s.numC κ B ε₀ r / s.lamMinus ε₀ B

/-- The constant of the difference of the numerators (proof of `appD:cor:phibound`):
`αω epsResC + 2α²ω(B + r){1 + αω(B + r)²}(τ_x² + κ) ordC`. -/
noncomputable def dNC (κ B ε₀ r : ℝ) : ℝ :=
  s.α * s.ω * s.epsResC κ B ε₀ r
    + 2 * s.α ^ 2 * s.ω * (B + r) * (1 + s.α * s.ω * (B + r) ^ 2) * (s.τx ^ 2 + κ)
      * s.ordC κ B ε₀

/-- The constant of `ωε_res + ωε_mom + ε_ϑ ≤ C(ρ^{1/2} + ϑ²)` (proof of `appD:cor:phibound`):
`ω(epsResC + ordC) + epsThetaC`. -/
noncomputable def phiEtaC (κ B ε₀ r CF : ℝ) : ℝ :=
  s.ω * (s.epsResC κ B ε₀ r + s.ordC κ B ε₀) + s.epsThetaC κ B ε₀ r CF

/-- The constant `c₁` of Corollary `appD:cor:phibound`, in closed form. -/
noncomputable def phiC1 (κ B ε₀ r CF : ℝ) : ℝ :=
  9 / 4 * (s.dNC κ B ε₀ r / s.lamMinus ε₀ B
      + s.numC κ B ε₀ r * s.phiEtaC κ B ε₀ r CF / s.lamMinus ε₀ B ^ 2)
    + 9 / 2 * s.phiGC κ B ε₀ r * s.epsMinusC κ B ε₀ CF
    + (2 * max 1 (9 / 2 * s.phiGC κ B ε₀ r)
        + 9 / 2 * max 1 (2 * √(s.α ^ 2 * CF / (2 * s.lamMinus ε₀ B))))
      * √(s.α ^ 2 / (2 * s.lamMinus ε₀ B))
    + 3 * max 1 (9 / 2 * s.phiGC κ B ε₀ r)

/-- The constant `c₂` of Corollary `appD:cor:phibound`, in closed form:
`max{1, (9/4) phiGC} + c₁(C_F^{1/2} + 3)`. -/
noncomputable def phiC2 (κ B ε₀ r CF : ℝ) : ℝ :=
  max 1 (9 / 4 * s.phiGC κ B ε₀ r) + s.phiC1 κ B ε₀ r CF * (√CF + 3)

end Scales

namespace Problem

variable {P : Problem} {s : Scales} {κ B ε₀ r r₃ CF δ : ℝ} {n : ℕ}

namespace PhiHyp

lemma Br_nonneg (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 ≤ B + r :=
  add_nonneg h.B_nonneg h.hr.1.le

lemma epsResC_nonneg (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 ≤ s.epsResC κ B ε₀ r :=
  mul_nonneg (by linarith [h.fitC1_nonneg]) h.ordC_nonneg

lemma bracketC_nonneg (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 ≤ s.bracketC κ B ε₀ CF := by
  have := s.α_pos; have := h.lamPlus_nonneg; have := h.ordC_nonneg
  unfold Scales.bracketC; positivity

lemma epsMinusC_nonneg (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 ≤ s.epsMinusC κ B ε₀ CF :=
  mul_nonneg (div_nonneg h.M3_pos.le (sq_nonneg _)) h.bracketC_nonneg

lemma epsThetaC_nonneg (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 ≤ s.epsThetaC κ B ε₀ r CF := by
  have := h.lam_pos; have := s.α_pos
  unfold Scales.epsThetaC; positivity

lemma numC_nonneg (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 ≤ s.numC κ B ε₀ r := by
  have := s.α_pos; have := s.ω_pos; have := h.hκ; have := s.τx_pos
  have : 0 ≤ 1 - ε₀ := by linarith [h.hε1]
  unfold Scales.numC; positivity

lemma phiGC_nonneg (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 ≤ s.phiGC κ B ε₀ r :=
  div_nonneg h.numC_nonneg h.lam_pos.le

lemma dNC_nonneg (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 ≤ s.dNC κ B ε₀ r := by
  have := s.α_pos; have := s.ω_pos; have := h.hκ; have := s.τx_pos
  have := h.epsResC_nonneg; have := h.ordC_nonneg; have := h.Br_nonneg
  unfold Scales.dNC; positivity

lemma phiEtaC_nonneg (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 ≤ s.phiEtaC κ B ε₀ r CF := by
  have := s.ω_pos; have := h.epsResC_nonneg; have := h.ordC_nonneg
  have := h.epsThetaC_nonneg
  unfold Scales.phiEtaC; positivity

lemma phiC1_nonneg (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) : 0 ≤ s.phiC1 κ B ε₀ r CF := by
  have := h.lam_pos; have := h.dNC_nonneg; have := h.numC_nonneg; have := h.phiEtaC_nonneg
  have := h.phiGC_nonneg; have := h.epsMinusC_nonneg
  unfold Scales.phiC1; positivity

/-- Removal of the tolerances from the ratio in `φ^G` (proof of `appD:cor:phibound`): for
`g⁻ ≤ g ≤ g⁺`, at an `n` with `ε₋ ≤ ½`, `λ^G ≥ λ₋` and `ε_res ≤ 1`, the ratio `f(g)` of
`φ^G` and the variance ratio `f⋆(g)` satisfy
`f(g) ≤ f⋆(g) + dNC ρ^{1/2}/λ₋ + numC phiEtaC (ρ^{1/2} + ϑ²)/λ₋²`, and `0 ≤ f(g) ≤ phiGC`,
`f⋆(g) ≤ phiGC`. -/
lemma ratio_compare (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) (hfin : P.phiFinite s κ B ε₀ r CF n)
    (hres1 : P.epsRes s κ B ε₀ r n ≤ 1) {g : ℝ} (hg0 : P.gMinus s n ≤ g)
    (hg1 : g ≤ P.gPlus s n) :
    P.gainRatio s κ B ε₀ r CF n g ≤ P.varRatio s n g
        + s.dNC κ B ε₀ r * √(P.ρ n) / s.lamMinus ε₀ B
        + s.numC κ B ε₀ r * (s.phiEtaC κ B ε₀ r CF * (√(P.ρ n) + P.ϑ s n ^ 2)) /
          s.lamMinus ε₀ B ^ 2 ∧
      0 ≤ P.gainRatio s κ B ε₀ r CF n g ∧
      P.gainRatio s κ B ε₀ r CF n g ≤ s.phiGC κ B ε₀ r ∧
      P.varRatio s n g ≤ s.phiGC κ B ε₀ r := by
  have hα := s.α_pos
  have hω := s.ω_pos
  have hlam := h.lam_pos
  have hκ := h.hκ
  have hτ : 0 < s.τx ^ 2 := pow_pos s.τx_pos 2
  have hBr := h.Br_nonneg
  have hε1 : 0 ≤ 1 - ε₀ := by linarith [h.hε1]
  have hDge : s.lamMinus ε₀ B ≤ P.gainDen s κ B ε₀ r CF n g :=
    hfin.2.trans (P.lamG_le_gainDen s κ B ε₀ r CF n hg0)
  have hDdef : P.gainDen s κ B ε₀ r CF n g = s.α ^ 2 * g + s.α * s.ω
      + s.ω * ((1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n)) - s.qStar (P.θ n)) /
        s.v (s.betaStar (P.θ n))
      - s.ω * P.epsRes s κ B ε₀ r n - s.ω * P.epsMom s κ B n - P.epsTheta s κ B ε₀ r CF n :=
    rfl
  have hgnn : 0 ≤ g := ((P.θ n).gMinus_nonneg s (P.sbar n)).trans hg0
  have hgG : g ≤ s.τx ^ 2 + κ := hg1.trans h.gbounds.2
  obtain ⟨hv01, hv0v, hvle⟩ := h.vZero_bounds
  have hv0ge : s.v (s.betaStar (P.θ n)) - 2 * s.ω * (B + r) * P.epsB s κ B ε₀ n ≤
      P.vZero s κ B ε₀ r n := le_max_right _ _
  obtain ⟨hR0, hRle⟩ := h.resRatio_bounds
  have hβ2 := h.sqNorm_betaStar_le
  have hβ20 := sqNorm_nonneg (s.betaStar (P.θ n))
  have hq0 := P.qStar_nonneg s n
  have hres0 := h.epsRes_nonneg
  have hresle := h.epsRes_le
  have hmom0 := h.hmom0
  have hmomle := h.hmom
  have hb0 := h.hb0
  have hble := h.epsB_le
  have hϑ0 := h.epsTheta_nonneg
  have hϑle := h.epsTheta_bounds.2
  have hρs := h.rho_le_sqrt
  have hsρ : 0 ≤ √(P.ρ n) := Real.sqrt_nonneg _
  have hϑ2 : 0 ≤ P.ϑ s n ^ 2 := sq_nonneg _
  have hRC := h.epsResC_nonneg
  have hOC := h.ordC_nonneg
  have hTC := h.epsThetaC_nonneg
  have hNC := h.numC_nonneg
  have hv1 := s.one_le_v (s.betaStar (P.θ n))
  unfold gainRatio varRatio
  rw [hDdef] at hDge
  rw [hDdef]
  generalize sqNorm (s.betaStar (P.θ n)) = β2 at *
  generalize s.v (s.betaStar (P.θ n)) = v at *
  generalize s.qStar (P.θ n) = q at *
  generalize P.vZero s κ B ε₀ r n = v0 at *
  generalize P.epsRes s κ B ε₀ r n = εr at *
  generalize P.epsMom s κ B n = εm at *
  generalize P.epsTheta s κ B ε₀ r CF n = εϑ at *
  generalize P.epsB s κ B ε₀ n = εb at *
  generalize √(P.ρ n) = sρ at *
  generalize P.ϑ s n ^ 2 = ϑ2 at *
  have hv0pos : 0 < v0 := by linarith
  have hvpos : 0 < v := by linarith
  set R := (1 + s.α * s.ω * β2 + q) / v with hRdef
  set K := 1 + s.α * s.ω * (B + r) ^ 2 with hK
  have hK1 : 1 + s.α * s.ω * β2 ≤ K := by
    rw [hK]; nlinarith [mul_pos hα hω]
  have hK0 : 0 < 1 + s.α * s.ω * β2 := by positivity
  set N := s.α * s.ω * (R + εr) + s.α ^ 2 * (1 + s.α * s.ω * β2) * g / v0 with hN
  set N' := s.α * s.ω * R + s.α ^ 2 * (1 + s.α * s.ω * β2) * g / v with hN'
  set D := s.α ^ 2 * g + s.α * s.ω + s.ω * ((1 - s.α) * s.ω * β2 - q) / v - s.ω * εr
    - s.ω * εm - εϑ with hD
  set D' := s.α ^ 2 * g + s.α * s.ω + s.ω * ((1 - s.α) * s.ω * β2 - q) / v with hD'
  set eta := s.ω * εr + s.ω * εm + εϑ with heta
  have hDD' : D' = D + eta := by rw [hD, hD', heta]; ring
  have heta0 : 0 ≤ eta := by positivity
  have hD0 : 0 < D := lt_of_lt_of_le hlam hDge
  have hD'0 : 0 < D' := by rw [hDD']; linarith
  -- the variance ratio is `N'/D'`
  have hvar : (s.α * s.ω * (1 + s.α * s.ω * β2 + q) + s.α ^ 2 * (1 + s.α * s.ω * β2) * g) /
      (v * (s.α ^ 2 * g + s.α * s.ω) + s.ω * ((1 - s.α) * s.ω * β2 - q)) = N' / D' := by
    have e1 : s.α * s.ω * (1 + s.α * s.ω * β2 + q) + s.α ^ 2 * (1 + s.α * s.ω * β2) * g =
        v * N' := by rw [hN', hRdef]; field_simp
    have e2 : v * (s.α ^ 2 * g + s.α * s.ω) + s.ω * ((1 - s.α) * s.ω * β2 - q) = v * D' := by
      rw [hD']; field_simp
    rw [e1, e2, mul_div_mul_left _ _ hvpos.ne']
  rw [hvar]
  -- bounds on the numerators
  have hgv : g / v ≤ g := div_le_self hgnn hv1
  have hgv0 : g / v0 ≤ g := div_le_self hgnn hv01
  have hKG : 0 ≤ K * (s.τx ^ 2 + κ) := by positivity
  have hterm : ∀ w : ℝ, 0 ≤ w → w ≤ g →
      s.α ^ 2 * (1 + s.α * s.ω * β2) * w ≤ s.α ^ 2 * (K * (s.τx ^ 2 + κ)) := by
    intro w hw0 hw
    have : (1 + s.α * s.ω * β2) * w ≤ K * (s.τx ^ 2 + κ) :=
      mul_le_mul hK1 (hw.trans hgG) hw0 (by positivity)
    exact (mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left this (sq_nonneg _))
  have hNle : N ≤ s.numC κ B ε₀ r := by
    have h1 := hterm (g / v0) (by positivity) hgv0
    have h2 : s.α * s.ω * (R + εr) ≤ s.α * s.ω * (2 + (1 - ε₀) * (s.α * s.τx ^ 2) / s.ω) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hN, mul_div_assoc]
    unfold Scales.numC
    rw [← hK]
    linarith
  have hN'le : N' ≤ s.numC κ B ε₀ r := by
    have h1 := hterm (g / v) (by positivity) hgv
    have h2 : s.α * s.ω * R ≤ s.α * s.ω * (2 + (1 - ε₀) * (s.α * s.τx ^ 2) / s.ω) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hN', mul_div_assoc]
    unfold Scales.numC
    rw [← hK]
    linarith
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  -- the difference of the numerators
  have hw : 1 / v0 - 1 / v ≤ 2 * s.ω * (B + r) * εb := by
    have e : 1 / v0 - 1 / v = (v - v0) / (v0 * v) := by field_simp
    rw [e]
    have h1 : (v - v0) / (v0 * v) ≤ v - v0 :=
      div_le_self (by linarith) (one_le_mul_of_one_le_of_one_le hv01 hv1)
    linarith
  have hw0 : 0 ≤ 1 / v0 - 1 / v := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hv0pos hv0v
  have hdN : N - N' ≤ s.dNC κ B ε₀ r * sρ := by
    have e : N - N' = s.α * s.ω * εr
        + s.α ^ 2 * ((1 + s.α * s.ω * β2) * g) * (1 / v0 - 1 / v) := by
      rw [hN, hN']; ring
    have h1 : s.α * s.ω * εr ≤ s.α * s.ω * (s.epsResC κ B ε₀ r * sρ) :=
      mul_le_mul_of_nonneg_left hresle (by positivity)
    have h2 : (1 + s.α * s.ω * β2) * g ≤ K * (s.τx ^ 2 + κ) :=
      mul_le_mul hK1 hgG hgnn (by positivity)
    have h3 : 1 / v0 - 1 / v ≤ 2 * s.ω * (B + r) * (s.ordC κ B ε₀ * sρ) :=
      hw.trans (mul_le_mul_of_nonneg_left hble (by positivity))
    have h4 : (1 + s.α * s.ω * β2) * g * (1 / v0 - 1 / v) ≤
        K * (s.τx ^ 2 + κ) * (2 * s.ω * (B + r) * (s.ordC κ B ε₀ * sρ)) :=
      mul_le_mul h2 h3 hw0 hKG
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg s.α)
    rw [e]
    unfold Scales.dNC
    rw [← hK]
    calc s.α * s.ω * εr + s.α ^ 2 * ((1 + s.α * s.ω * β2) * g) * (1 / v0 - 1 / v)
        ≤ s.α * s.ω * (s.epsResC κ B ε₀ r * sρ) + s.α ^ 2 * (K * (s.τx ^ 2 + κ)
          * (2 * s.ω * (B + r) * (s.ordC κ B ε₀ * sρ))) := by
          rw [mul_assoc (s.α ^ 2)]; linarith
      _ = _ := by ring
  have hdN0 : 0 ≤ s.dNC κ B ε₀ r * sρ := mul_nonneg h.dNC_nonneg hsρ
  have hetale : eta ≤ s.phiEtaC κ B ε₀ r CF * (sρ + ϑ2) := by
    have h1 := mul_le_mul_of_nonneg_left hresle hω.le
    have h2 := mul_le_mul_of_nonneg_left hmomle hω.le
    have h3 : s.epsThetaC κ B ε₀ r CF * (ϑ2 + P.ρ n) ≤ s.epsThetaC κ B ε₀ r CF * (ϑ2 + sρ) :=
      mul_le_mul_of_nonneg_left (by linarith) hTC
    have h4 : 0 ≤ s.ω * (s.epsResC κ B ε₀ r + s.ordC κ B ε₀) * ϑ2 := by positivity
    rw [heta]
    unfold Scales.phiEtaC
    linarith
  have hmain := ratio_perturb hlam hDge hDD' heta0 hdN hdN0 hN'le hNC
  have hlast : s.numC κ B ε₀ r * eta / s.lamMinus ε₀ B ^ 2 ≤
      s.numC κ B ε₀ r * (s.phiEtaC κ B ε₀ r CF * (sρ + ϑ2)) / s.lamMinus ε₀ B ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hetale hNC) (sq_nonneg _)
  refine ⟨by linarith, div_nonneg hN0 hD0.le, ?_, ?_⟩
  · exact div_le_div₀ hNC hNle hlam hDge
  · exact div_le_div₀ hNC hN'le hlam (by rw [hDD']; linarith)

/-- Corollary `appD:cor:phibound` at a fixed `n`. Under the standing assumptions at `n`
(`PhiHyp`), with `ε_add ∈ (0, ½]`, `ε₋ ≤ ½`, `λ^G ≥ λ₋`, `ε_res ≤ 1` and
`log{e(p - |S₀|)} ≥ e`, the gain exponent satisfies the displayed bound with `c₁ = phiC1`.

Status: proved. -/
theorem phibound_core (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) {εadd : ℕ → ℝ}
    (hadd : 0 < εadd n ∧ εadd n ≤ 1 / 2) (hfin : P.phiFinite s κ B ε₀ r CF n)
    (hres1 : P.epsRes s κ B ε₀ r n ≤ 1)
    (hLe : Real.exp 1 ≤ Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) :
    P.gainExp s κ B ε₀ r CF εadd n ≤
      max 1 ((1 + εadd n) ^ 2 * max (P.varRatio s n (P.gMinus s n))
        (P.varRatio s n (P.gPlus s n)))
      + s.phiC1 κ B ε₀ r CF *
        (√(P.maxLsq s n / Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)))
          + Real.log (Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) /
            Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
          + √(P.ρ n) + P.ϑ s n ^ 2) := by
  obtain ⟨hφ, -, -, hge, -⟩ := h.phi_basic hadd.1 hfin
  obtain ⟨he, hlamG⟩ := hfin
  have hfin : P.phiFinite s κ B ε₀ r CF n := ⟨he, hlamG⟩
  have hlam := h.lam_pos
  have hα := s.α_pos
  have he0 := h.epsMinus_nonneg
  have hele := h.epsMinus_le
  have hle : P.gMinus s n ≤ P.gPlus s n := (P.θ n).gMinus_le_gPlus s (P.sbar n)
  obtain ⟨c1, -, c3, c4⟩ := h.ratio_compare hfin hres1 le_rfl hle
  obtain ⟨d1, -, d3, d4⟩ := h.ratio_compare hfin hres1 hle le_rfl
  obtain ⟨hv01, -, -⟩ := h.vZero_bounds
  have hCF := h.hCF
  have hmax0 := P.maxLsq_nonneg s n
  have hsρ : 0 ≤ √(P.ρ n) := Real.sqrt_nonneg _
  have hϑ2 : 0 ≤ P.ϑ s n ^ 2 := sq_nonneg _
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h.hn)
  have hloge : 0 ≤ Real.log (Real.exp 1 + Real.log n) :=
    Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hXi : P.Xi n = Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
      + Real.log (Real.exp 1 + Real.log n) + 2 := rfl
  have hmaxle : P.maxLsq s n ≤ CF * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) :=
    P.maxLsq_le s (mul_nonneg hCF (by linarith [h.hL])) h.hE1
  have hLj : ∀ j ∈ (P.θ n).suppᶜ, s.scoreBias (P.θ n) j ^ 2 ≤ P.maxLsq s n := fun j hj ↦
    P.sq_scoreBias_le_maxLsq s (Finset.mem_compl.mp hj)
  have hcard := P.card_compl_supp n
  have hm : (0 : ℝ) < (P.p n : ℝ) - P.s0 n := by
    have h1 : (P.s0 n : ℝ) < P.p n := by exact_mod_cast lt_of_le_of_lt h.hsbar h.hp
    linarith
  have hne : ((P.θ n).suppᶜ).Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < ((P.θ n).suppᶜ.card : ℕ) := by rw [hcard]; exact hm
    exact_mod_cast this
  have hC1def : s.phiC1 κ B ε₀ r CF =
      9 / 4 * (s.dNC κ B ε₀ r / s.lamMinus ε₀ B
        + s.numC κ B ε₀ r * s.phiEtaC κ B ε₀ r CF / s.lamMinus ε₀ B ^ 2)
      + 9 / 2 * s.phiGC κ B ε₀ r * s.epsMinusC κ B ε₀ CF
      + (2 * max 1 (9 / 2 * s.phiGC κ B ε₀ r)
          + 9 / 2 * max 1 (2 * √(s.α ^ 2 * CF / (2 * s.lamMinus ε₀ B))))
        * √(s.α ^ 2 / (2 * s.lamMinus ε₀ B))
      + 3 * max 1 (9 / 2 * s.phiGC κ B ε₀ r) := rfl
  have hdN0 := h.dNC_nonneg
  have hnum0 := h.numC_nonneg
  have heta0 := h.phiEtaC_nonneg
  have hphiGC0 := h.phiGC_nonneg
  have hemC0 := h.epsMinusC_nonneg
  have hφdef : P.phiG s κ B ε₀ r CF n = max (P.gainRatio s κ B ε₀ r CF n (P.gMinus s n))
      (P.gainRatio s κ B ε₀ r CF n (P.gPlus s n)) := rfl
  have hℓdef : P.ellG s κ B ε₀ CF εadd n =
      (1 + εadd n) ^ 2 / (1 - P.epsMinus s κ B ε₀ CF n) := rfl
  -- the infimum is at most the value at `u'`
  have hmem : ∀ u : ℝ, 0 < u → u < 1 / (2 * P.phiG s κ B ε₀ r CF n) →
      u ≤ P.ellG s κ B ε₀ CF εadd n / 2 →
      P.gainExp s κ B ε₀ r CF εadd n ≤
        P.ellG s κ B ε₀ CF εadd n / (2 * u) * (1 + P.psiG s κ B ε₀ r CF n u / P.Xi n) :=
    fun u h1 h2 h3 ↦ csInf_le ⟨1, hge⟩ ⟨u, h1, h2, h3, rfl⟩
  -- the bound on `ψ`
  have hψle : ∀ u : ℝ, 0 < u → 0 < 1 - 2 * u * P.phiG s κ B ε₀ r CF n →
      P.psiG s κ B ε₀ r CF n u ≤
        u * s.α ^ 2 * P.maxLsq s n / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n
          * (1 - 2 * u * P.phiG s κ B ε₀ r CF n))
        + 1 / 2 * Real.log (1 / (1 - 2 * u * P.phiG s κ B ε₀ r CF n)) := by
    intro u hu hθ
    have hden : 0 < P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n
        * (1 - 2 * u * P.phiG s κ B ε₀ r CF n) :=
      mul_pos (mul_pos (by linarith) (lt_of_lt_of_le hlam hlamG)) hθ
    have h1 := log_avg_exp_le (P.θ n).suppᶜ hne
      (fun j ↦ u * s.α ^ 2 * s.scoreBias (P.θ n) j ^ 2 /
        (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n
          * (1 - 2 * u * P.phiG s κ B ε₀ r CF n)))
      (M := u * s.α ^ 2 * P.maxLsq s n / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n
          * (1 - 2 * u * P.phiG s κ B ε₀ r CF n)))
      (fun j hj ↦ div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hLj j hj) (by positivity)) hden.le)
    rw [hcard] at h1
    have h2 : Real.log (1 / (1 - 2 * u * P.phiG s κ B ε₀ r CF n)) =
        -Real.log (1 - 2 * u * P.phiG s κ B ε₀ r CF n) := by
      rw [one_div, Real.log_inv]
    unfold psiG
    rw [h2]
    linarith
  generalize P.maxLsq s n = mL at *
  generalize P.vZero s κ B ε₀ r n = v0 at *
  generalize P.lamG s κ B ε₀ r CF n = lG at *
  generalize P.epsMinus s κ B ε₀ CF n = em at *
  generalize P.varRatio s n (P.gMinus s n) = F1 at *
  generalize P.varRatio s n (P.gPlus s n) = F2 at *
  generalize P.gainRatio s κ B ε₀ r CF n (P.gMinus s n) = f1 at *
  generalize P.gainRatio s κ B ε₀ r CF n (P.gPlus s n) = f2 at *
  generalize P.phiG s κ B ε₀ r CF n = φ at *
  generalize P.ellG s κ B ε₀ CF εadd n = ℓ at *
  generalize Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) = L at *
  generalize Real.log (Real.exp 1 + Real.log n) = L2 at *
  generalize P.Xi n = Ξ at *
  generalize √(P.ρ n) = sρ at *
  generalize P.ϑ s n ^ 2 = ϑ2 at *
  generalize P.gainExp s κ B ε₀ r CF εadd n = φn at *
  generalize s.phiC1 κ B ε₀ r CF = c₁ at *
  generalize s.dNC κ B ε₀ r = dNC at *
  generalize s.numC κ B ε₀ r = numC at *
  generalize s.phiEtaC κ B ε₀ r CF = phiEtaC at *
  generalize s.phiGC κ B ε₀ r = φb at *
  generalize s.epsMinusC κ B ε₀ CF = emC at *
  generalize s.lamMinus ε₀ B = lam at *
  generalize εadd n = ea at *
  generalize s.α = α at *
  subst hφdef hℓdef hXi hC1def
  clear h hLj hne hcard hm hge hle hlogn
  have hL0 : 0 < L := by linarith [Real.exp_pos 1]
  have hLΞ : L ≤ L + L2 + 2 := by linarith
  have hΞe : Real.exp 1 ≤ L + L2 + 2 := hLe.trans hLΞ
  have hΞ0 : 0 < L + L2 + 2 := by linarith
  have hlG : 0 < lG := lt_of_lt_of_le hlam hlamG
  have hv0 : 0 < v0 := by linarith
  -- the gain coefficient
  have hem1 : 0 < 1 - em := by linarith
  have hea0 : 0 < 1 + ea := by linarith [hadd.1]
  have hℓ0 : 0 < (1 + ea) ^ 2 / (1 - em) := div_pos (by positivity) hem1
  have hℓle : (1 + ea) ^ 2 / (1 - em) ≤ (1 + ea) ^ 2 * (1 + 2 * em) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (one_div_one_sub_le he0 he) (sq_nonneg _)
  have ha2 : (1 + ea) ^ 2 ≤ 9 / 4 := by
    have := pow_le_pow_left₀ hea0.le (by linarith [hadd.2] : 1 + ea ≤ 3 / 2) 2
    norm_num at this
    exact this
  have hℓ92 : (1 + ea) ^ 2 / (1 - em) ≤ 9 / 2 := by
    refine hℓle.trans ?_
    have := mul_le_mul ha2 (by linarith : 1 + 2 * em ≤ 2) (by linarith) (by norm_num)
    linarith
  -- the parameter `t`
  set t := α ^ 2 * mL / (2 * v0 * lG * (L + L2 + 2)) with ht
  have ht0 : 0 ≤ t := by positivity
  have htτ : t ≤ α ^ 2 / (2 * lam) * (mL / L) := by
    have e : α ^ 2 / (2 * lam) * (mL / L) = α ^ 2 * mL / (2 * lam * L) := by field_simp
    rw [e, ht]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have h1 : lam * L ≤ lG * (L + L2 + 2) := mul_le_mul hlamG hLΞ hL0.le hlG.le
    have h2 : lam * L ≤ v0 * (lG * (L + L2 + 2)) :=
      h1.trans (le_mul_of_one_le_left (mul_pos hlG hΞ0).le hv01)
    linarith
  have hτ0 : 0 ≤ mL / L := div_nonneg hmax0 hL0.le
  have hτCF : mL / L ≤ CF := by rw [div_le_iff₀ hL0]; exact hmaxle
  have hk0 : 0 ≤ α ^ 2 / (2 * lam) := by positivity
  have htT : t ≤ α ^ 2 * CF / (2 * lam) := by
    refine htτ.trans ?_
    have := mul_le_mul_of_nonneg_left hτCF hk0
    calc α ^ 2 / (2 * lam) * (mL / L) ≤ α ^ 2 / (2 * lam) * CF := this
      _ = α ^ 2 * CF / (2 * lam) := by ring
  have hst : √t ≤ √(α ^ 2 / (2 * lam)) * √(mL / L) := by
    rw [← Real.sqrt_mul hk0]; exact Real.sqrt_le_sqrt htτ
  -- the evaluation point
  obtain ⟨hθ0, hθ1, -, -, -⟩ := theta_choice ht0 htT hΞe
  set θ := min (1 / 2) (max (√t) (L + L2 + 2)⁻¹) with hθ
  set u' := min ((1 - θ) / (2 * max f1 f2)) ((1 + ea) ^ 2 / (1 - em) / 2) with hu'
  have hu0 : 0 < u' := lt_min (div_pos (by linarith) (by positivity)) (by positivity)
  have hu1 : u' < 1 / (2 * max f1 f2) :=
    lt_of_le_of_lt (min_le_left _ _)
      (div_lt_div_of_pos_right (by linarith) (by positivity))
  have hθ' : 0 < 1 - 2 * u' * max f1 f2 := by
    rw [lt_div_iff₀ (by positivity)] at hu1; linarith
  have hψ := hψle u' hu0 hθ'
  have hψ' : u' * α ^ 2 * mL / (v0 * lG * (1 - 2 * u' * max f1 f2)) =
      2 * u' * (L + L2 + 2) * t / (1 - 2 * u' * max f1 f2) := by
    rw [ht]; field_simp
  rw [hψ'] at hψ
  have hval := value_le hℓ0 hφ hΞ0 ht0 hθ0 (by linarith) hψ
  have hfinal := value_final hℓ0 hφ ht0 htT hΞe
  have hstep1 := (hmem u' hu0 hu1 (min_le_right _ _)).trans (hval.trans hfinal)
  -- the three terms
  set Φ := max 1 ((1 + ea) ^ 2 / (1 - em) * max f1 f2) with hΦ
  have hφb : max f1 f2 ≤ φb := max_le c3 d3
  set Δ := dNC * sρ / lam + numC * (phiEtaC * (sρ + ϑ2)) / lam ^ 2 with hΔ
  have hΔ0 : 0 ≤ Δ := by positivity
  have hφF : max f1 f2 ≤ max F1 F2 + Δ :=
    max_le (by linarith [le_max_left F1 F2]) (by linarith [le_max_right F1 F2])
  have hΦle := max_one_mul_le (a := 1 + ea) (by linarith [hadd.1]) (by linarith [hadd.2])
    hℓle he0 hφ.le hφF hΔ0 hφb
  have hΦb : Φ ≤ max 1 (9 / 2 * φb) := by
    refine max_le (le_max_left _ _) (le_max_of_le_right ?_)
    exact mul_le_mul hℓ92 hφb hφ.le (by norm_num)
  have hΦ1 : 1 ≤ Φ := le_max_left _ _
  have hPb1 : (1 : ℝ) ≤ max 1 (9 / 2 * φb) := le_max_left _ _
  have hm1 : (1 : ℝ) ≤ max 1 (2 * √(α ^ 2 * CF / (2 * lam))) := le_max_left _ _
  have hlx : Real.log (L + L2 + 2) / (L + L2 + 2) ≤ Real.log L / L :=
    log_div_self_le hLe hLΞ
  have hlx0 : 0 ≤ Real.log (L + L2 + 2) / (L + L2 + 2) :=
    div_nonneg (Real.log_nonneg (by linarith)) hΞ0.le
  have hlL0 : 0 ≤ Real.log L / L := hlx0.trans hlx
  have hsk0 : 0 ≤ √(α ^ 2 / (2 * lam)) := Real.sqrt_nonneg _
  have hsτ0 : 0 ≤ √(mL / L) := Real.sqrt_nonneg _
  have hst0 : 0 ≤ √t := Real.sqrt_nonneg _
  have hT2 : (2 * Φ + (1 + ea) ^ 2 / (1 - em) * max 1 (2 * √(α ^ 2 * CF / (2 * lam)))) * √t ≤
      (2 * max 1 (9 / 2 * φb) + 9 / 2 * max 1 (2 * √(α ^ 2 * CF / (2 * lam))))
        * √(α ^ 2 / (2 * lam)) * √(mL / L) := by
    rw [mul_assoc]
    refine mul_le_mul ?_ hst hst0 (by positivity)
    have := mul_le_mul_of_nonneg_right hℓ92 (by linarith : (0 : ℝ) ≤
      max 1 (2 * √(α ^ 2 * CF / (2 * lam))))
    linarith
  have hT3 : 3 * Φ * (Real.log (L + L2 + 2) / (L + L2 + 2)) ≤
      3 * max 1 (9 / 2 * φb) * (Real.log L / L) :=
    mul_le_mul (by linarith) hlx hlx0 (by linarith)
  have hT1 : 9 / 4 * Δ ≤ 9 / 4 * (dNC / lam + numC * phiEtaC / lam ^ 2) * (sρ + ϑ2) := by
    have e : 9 / 4 * (dNC / lam + numC * phiEtaC / lam ^ 2) * (sρ + ϑ2) =
        9 / 4 * Δ + 9 / 4 * (dNC / lam) * ϑ2 := by rw [hΔ]; ring
    rw [e]
    have : 0 ≤ 9 / 4 * (dNC / lam) * ϑ2 := by positivity
    linarith
  have hT4 : 9 / 2 * φb * em ≤ 9 / 2 * φb * emC * sρ := by
    rw [mul_assoc (9 / 2 * φb)]
    exact mul_le_mul_of_nonneg_left hele (by positivity)
  have hfour := four_terms_le (A1 := 9 / 4 * (dNC / lam + numC * phiEtaC / lam ^ 2))
    (A2 := 9 / 2 * φb * emC)
    (A3 := (2 * max 1 (9 / 2 * φb) + 9 / 2 * max 1 (2 * √(α ^ 2 * CF / (2 * lam))))
      * √(α ^ 2 / (2 * lam)))
    (A4 := 3 * max 1 (9 / 2 * φb)) (x1 := √(mL / L)) (x2 := Real.log L / L) (x3 := sρ)
    (x4 := ϑ2) (by positivity) (by positivity) (by positivity) (by positivity) hsτ0 hlL0 hsρ hϑ2
  linarith
/-- Corollary `appD:cor:phibound`, last claim, at a fixed `n`: under the hypotheses of
`phibound_core` and `ϑ ≤ 1`, `φ ≤ c₂` with `c₂ = phiC2`.

Status: proved. -/
theorem phibound_c2 (h : P.PhiHyp s κ B ε₀ r r₃ CF δ n) {εadd : ℕ → ℝ}
    (hadd : 0 < εadd n ∧ εadd n ≤ 1 / 2) (hfin : P.phiFinite s κ B ε₀ r CF n)
    (hres1 : P.epsRes s κ B ε₀ r n ≤ 1)
    (hLe : Real.exp 1 ≤ Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)))
    (hϑ1 : P.ϑ s n ≤ 1) :
    P.gainExp s κ B ε₀ r CF εadd n ≤ s.phiC2 κ B ε₀ r CF := by
  have hcore := h.phibound_core hadd hfin hres1 hLe
  have hle : P.gMinus s n ≤ P.gPlus s n := (P.θ n).gMinus_le_gPlus s (P.sbar n)
  have c4 := (h.ratio_compare hfin hres1 le_rfl hle).2.2.2
  have d4 := (h.ratio_compare hfin hres1 hle le_rfl).2.2.2
  have hφb := h.phiGC_nonneg
  have hc1 := h.phiC1_nonneg
  have hL0 : 0 < Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) := by linarith [h.hL]
  have hF : (1 + εadd n) ^ 2 * max (P.varRatio s n (P.gMinus s n))
      (P.varRatio s n (P.gPlus s n)) ≤ 9 / 4 * s.phiGC κ B ε₀ r := by
    have ha2 : (1 + εadd n) ^ 2 ≤ 9 / 4 := by
      have := pow_le_pow_left₀ (by linarith [hadd.1] : (0 : ℝ) ≤ 1 + εadd n)
        (by linarith [hadd.2] : 1 + εadd n ≤ 3 / 2) 2
      norm_num at this
      exact this
    exact (mul_le_mul_of_nonneg_left (max_le c4 d4) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ha2 hφb)
  have h1 : √(P.maxLsq s n / Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) ≤ √CF := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ hL0]
    exact P.maxLsq_le s (mul_nonneg h.hCF hL0.le) h.hE1
  have h2 : Real.log (Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) /
      Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) ≤ 1 := by
    rw [div_le_one hL0]
    linarith [Real.log_le_sub_one_of_pos hL0]
  have h3 : √(P.ρ n) ≤ 1 := Real.sqrt_le_one.mpr h.hρ1
  have h4 : P.ϑ s n ^ 2 ≤ 1 := pow_le_one₀ (P.theta_nonneg s n) hϑ1
  have h5 := mul_le_mul_of_nonneg_left (by linarith :
    √(P.maxLsq s n / Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)))
      + Real.log (Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) /
        Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
      + √(P.ρ n) + P.ϑ s n ^ 2 ≤ √CF + 3) hc1
  have h6 := max_le_max (le_refl (1 : ℝ)) hF
  unfold Scales.phiC2
  linarith

end PhiHyp

variable {δD : ℕ → ℝ}

/-- Corollary `appD:cor:phibound` (An explicit bound on the gain exponent). Assume A1, A2, C1,
Condition `cond:calibration`, E1 and E2, and let `ε_add` be a slack sequence in `(0, ½]`. With the
explicit constants `c₁ = phiC1` and `c₂ = phiC2`, which depend only on the scales and on
`κ, B, ε₀, r, C_F`, for all large `n`: `ε₋ ≤ ½` and `λ^G ≥ λ₋` (so `φ` is finite),
`φ ≤ max{1, (1 + ε_add)² max_{g∈{g⁻,g⁺}} [αω(1 + αω‖β⋆‖² + q⋆) + α²(1 + αω‖β⋆‖²)g] /
[v(β⋆)(α²g + αω) + ω{(1-α)ω‖β⋆‖² - q⋆}]}
+ c₁{(max_{j∉S₀}L_j²/log{e(p - |S₀|)})^{1/2} + log log{e(p - |S₀|)}/log{e(p - |S₀|)}
+ ρ^{1/2} + ϑ²}`, and `1 ≤ φ ≤ c₂`.

Status: proved. -/
theorem phibound (hA1 : P.A1) (hA2 : P.A2) (hC1 : P.C1 B)
    (hCal : P.Calibration s B κ ε₀ r r₃ δD) (hE1 : P.E1 s CF) (hE2 : P.E2 s)
    {εadd : ℕ → ℝ} (hadd : Slack εadd) :
    ∀ᶠ n in atTop, P.phiFinite s κ B ε₀ r CF n ∧
      P.gainExp s κ B ε₀ r CF εadd n ≤
        max 1 ((1 + εadd n) ^ 2 * max (P.varRatio s n (P.gMinus s n))
          (P.varRatio s n (P.gPlus s n)))
        + s.phiC1 κ B ε₀ r CF *
          (√(P.maxLsq s n / Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)))
            + Real.log (Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) /
              Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
            + √(P.ρ n) + P.ϑ s n ^ 2) ∧
      1 ≤ P.gainExp s κ B ε₀ r CF εadd n ∧
      P.gainExp s κ B ε₀ r CF εadd n ≤ s.phiC2 κ B ε₀ r CF := by
  have hH := eventually_phiHyp hA1 hA2 hC1 hCal hE1
  have hρ := (orders_a hA1 hA2).1
  have hsq : Tendsto (fun n ↦ s.epsResC κ B ε₀ r * √(P.ρ n)) atTop (𝓝 0) := by
    simpa using (tendsto_sqrt_zero hρ).const_mul (s.epsResC κ B ε₀ r)
  filter_upwards [hH, eventually_phiFinite hA1 hA2 hC1 hCal hE1 hE2, phi_orders_f hA1,
    hsq.eventually (Iic_mem_nhds one_pos), hE2.eventually (Iic_mem_nhds one_pos)]
    with n h hfin hf hs hϑ
  have hres1 : P.epsRes s κ B ε₀ r n ≤ 1 := h.epsRes_le.trans hs
  exact ⟨hfin, h.phibound_core (hadd n) hfin hres1 hf.1,
    (h.phi_basic (hadd n).1 hfin).2.2.2.2, h.phibound_c2 (hadd n) hfin hres1 hf.1 hϑ⟩

/-- Corollary `appD:cor:phibound` for the gain exponent with values in `[-∞, ∞]`: under the
hypotheses of `phibound`, for all large `n` the extended gain exponent is the real number
`gainExp`, and `1 ≤ φ ≤ c₂`.

Status: proved. -/
theorem phibound_ereal (hA1 : P.A1) (hA2 : P.A2) (hC1 : P.C1 B)
    (hCal : P.Calibration s B κ ε₀ r r₃ δD) (hE1 : P.E1 s CF) (hE2 : P.E2 s)
    {εadd : ℕ → ℝ} (hadd : Slack εadd) :
    ∀ᶠ n in atTop,
      P.gainExpE s κ B ε₀ r CF εadd n = (P.gainExp s κ B ε₀ r CF εadd n : EReal) ∧
      1 ≤ P.gainExpE s κ B ε₀ r CF εadd n ∧
      P.gainExpE s κ B ε₀ r CF εadd n ≤ (s.phiC2 κ B ε₀ r CF : EReal) := by
  filter_upwards [phibound hA1 hA2 hC1 hCal hE1 hE2 hadd] with n hn
  obtain ⟨hfin, -, h1, h2⟩ := hn
  rw [P.gainExpE_of_finite s hfin]
  exact ⟨rfl, by exact_mod_cast h1, by exact_mod_cast h2⟩

end Problem

/-- Corollary `appD:cor:phibound` with the constants quantified before the sequence of problems:
for fixed scales and fixed `κ, B, ε₀, r, C_F` there are constants `c₁`, `c₂` such that, for every
sequence of problems satisfying A1, A2, C1, Condition `cond:calibration`, E1 and E2 with these
constants and every slack sequence `ε_add ∈ (0, ½]`, the bound of the corollary and
`1 ≤ φ ≤ c₂` hold for all large `n`.

Status: proved. -/
theorem exists_phibound (s : Scales) (κ B ε₀ r CF : ℝ) :
    ∃ c₁ c₂ : ℝ, ∀ (P : Problem) (r₃ : ℝ) (δD εadd : ℕ → ℝ), P.A1 → P.A2 → P.C1 B →
      P.Calibration s B κ ε₀ r r₃ δD → P.E1 s CF → P.E2 s → Problem.Slack εadd →
      ∀ᶠ n in atTop, P.phiFinite s κ B ε₀ r CF n ∧
        P.gainExp s κ B ε₀ r CF εadd n ≤
          max 1 ((1 + εadd n) ^ 2 * max (P.varRatio s n (P.gMinus s n))
            (P.varRatio s n (P.gPlus s n)))
          + c₁ * (√(P.maxLsq s n / Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)))
              + Real.log (Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) /
                Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
              + √(P.ρ n) + P.ϑ s n ^ 2) ∧
        1 ≤ P.gainExp s κ B ε₀ r CF εadd n ∧ P.gainExp s κ B ε₀ r CF εadd n ≤ c₂ :=
  ⟨s.phiC1 κ B ε₀ r CF, s.phiC2 κ B ε₀ r CF, fun _ _ _ _ hA1 hA2 hC1 hCal hE1 hE2 hadd ↦
    Problem.phibound hA1 hA2 hC1 hCal hE1 hE2 hadd⟩

end BayesEIVR
