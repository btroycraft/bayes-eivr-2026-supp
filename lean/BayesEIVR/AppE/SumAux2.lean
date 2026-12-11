import BayesEIVR.AppE.SumAux1

/-!
# The omission part of the capped sum: the fixed-`n` context and block bounds

Paper: Appendix E, proof of Proposition `appE:prop:sum` (main.tex 5273-5682): the facts on the
control event listed after the choice of constants (the clauses of the regularity event, the
transfer bounds, `λ₁(H_U) ≤ λ₊`, `‖H_{S₀,U\S₀}‖_op ≤ ϑ'`), the bound `‖H_{OT}‖_op` of the proof of
`appE:eq:env-bounds`, and the step `appE:eq:shift-step`.

The fixed-`n` context `Scales.OsumCtx` bundles the hypotheses of `appB:thm:geometry` at
`x = log n` (`GeoHyp`), membership of the noise in the base event `𝓔₀`, the regularity event of
the data, `ε_b ≤ r/4`, and the bound `γ_A ≤ γ_max` of `appB:lem:gain-orders` on the realized
gains. These hold on the control event for all large `n` (assembled in `AppE/Sum.lean`).

Block bounds are stated for vectors on `ℝ^p` (`extZero`) and the full matrices
`Hfull = α²ZᵀZ/(nσ²)` and `G`: `osum_G_within` (`‖G_{OT}‖_op ≤ |O|^{1/2}ϑ₀` for `T ⊆ S₀ \ O`),
`osum_H_within` (`‖H_{OT}‖_op ≤ α²|O|^{1/2}ϑ₀ + ωe₀`), `osum_H_cross`
(`‖H_{S₀A}‖_op ≤ α²ϑ + ωε`).

Departures. The Hessian-difference bound of `appB:thm:geometry`(b) against the population Hessian
is used twice, so that `|D²J_U(b)[u, w] - D²J_U(b')[u, w]| ≤ (20ωε + M₃‖b - b'‖)‖u‖‖w‖` for all
`b, b'` (`OsumCtx.hdiff`); this replaces the third-derivative bound on the ball in the paper's
Taylor arguments.
-/

open MeasureTheory Matrix Filter Topology Set

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-! ### Blocks on `ℝ^p` -/

lemma osum_H_dot (D : Data n p) (T : Finset (Fin p)) (x y : T → ℝ) :
    x ⬝ᵥ (s.H D T *ᵥ y) = extZero x ⬝ᵥ (s.Hfull D *ᵥ extZero y) := by
  rw [H_eq_Hblk, Hblk_eq_submatrix, dot_submatrix_mulVec]

/-- `|XᵀGY| ≤ |O|^{1/2}ϑ₀‖X‖‖Y‖` for `X` supported in `O ⊆ S₀` and `Y` in `S₀ \ O`. -/
lemma osum_G_within {O : Finset (Fin p)} (hO : O ⊆ θ.supp) {X Y : Fin p → ℝ}
    (hX : ∀ j ∉ O, X j = 0) (hY : ∀ j ∉ θ.supp \ O, Y j = 0) :
    |X ⬝ᵥ (θ.G s *ᵥ Y)| ≤ √(O.card : ℝ) * θ.coherence s * √(sqNorm X) * √(sqNorm Y) := by
  classical
  set c : Fin p → ℝ := fun i ↦ if i ∈ O then (θ.G s *ᵥ Y) i else 0 with hc
  have hXc : X ⬝ᵥ (θ.G s *ᵥ Y) = X ⬝ᵥ c := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ O
    · simp [c, hi]
    · simp [c, hi, hX i hi]
  have hci : ∀ i ∈ O, (θ.G s *ᵥ Y) i ^ 2 ≤ θ.coherence s ^ 2 * sqNorm Y := by
    intro i hi
    have hsum : (θ.G s *ᵥ Y) i = ∑ k ∈ θ.supp.erase i, θ.G s i k * Y k := by
      simp only [mulVec, dotProduct]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      have : k ∉ θ.supp \ O := by
        intro h
        exact hk (Finset.mem_erase.2 ⟨fun e ↦ (Finset.mem_sdiff.1 h).2 (e ▸ hi),
          (Finset.mem_sdiff.1 h).1⟩)
      rw [hY k this, mul_zero]
    rw [hsum]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (θ.supp.erase i) (fun k ↦ θ.G s i k) Y
    have hY2 : ∑ k ∈ θ.supp.erase i, Y k ^ 2 ≤ sqNorm Y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hG : √(∑ k ∈ θ.supp.erase i, θ.G s i k ^ 2) ≤ θ.coherence s :=
      le_ciSup (f := fun j : θ.supp ↦ √(∑ k ∈ θ.supp.erase j, θ.G s j k ^ 2))
        (Set.finite_range _).bddAbove ⟨i, hO hi⟩
    have hG2 : ∑ k ∈ θ.supp.erase i, θ.G s i k ^ 2 ≤ θ.coherence s ^ 2 := by
      have h0 : 0 ≤ ∑ k ∈ θ.supp.erase i, θ.G s i k ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      calc _ = √(∑ k ∈ θ.supp.erase i, θ.G s i k ^ 2) ^ 2 := (Real.sq_sqrt h0).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hG 2
    calc _ ≤ (∑ k ∈ θ.supp.erase i, θ.G s i k ^ 2) * ∑ k ∈ θ.supp.erase i, Y k ^ 2 := hcs
      _ ≤ θ.coherence s ^ 2 * sqNorm Y :=
          mul_le_mul hG2 hY2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  have hcn : sqNorm c ≤ O.card * (θ.coherence s ^ 2 * sqNorm Y) := by
    have e : sqNorm c = ∑ i ∈ O, (θ.G s *ᵥ Y) i ^ 2 := by
      unfold sqNorm
      rw [← Finset.sum_subset (Finset.subset_univ O) fun i _ hi ↦ by simp [c, hi]]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [c, hi]
    rw [e]
    calc _ ≤ ∑ i ∈ O, θ.coherence s ^ 2 * sqNorm Y := Finset.sum_le_sum hci
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hXc]
  refine (abs_dot_le X c).trans ?_
  have hϑ : 0 ≤ θ.coherence s := Real.iSup_nonneg fun _ ↦ Real.sqrt_nonneg _
  have : √(sqNorm c) ≤ √(O.card : ℝ) * θ.coherence s * √(sqNorm Y) := by
    rw [← Real.sqrt_sq hϑ, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul
      (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)
  calc √(sqNorm X) * √(sqNorm c) ≤ √(sqNorm X) * (√(O.card : ℝ) * θ.coherence s * √(sqNorm Y)) :=
        mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- `opNormSym(H_{S₀} - E₀[H_{S₀}]) ≤ ωe₀(x)` on the base event at level `x`. -/
lemma osum_HS0_dev (hn : 0 < n) {sbar : ℕ} {κ B x : ℝ} {ω : Noise n p}
    (hω : ω ∈ s.baseEvent θ sbar κ B x) :
    opNormSym (s.H (s.data θ ω) θ.supp - s.popH θ θ.supp) ≤ s.ω * s.tol θ κ B x 0 := by
  have h1 := (hω _ (θ.supp_mem_calU sbar) _ (subset_refl _)).1
  simp only [Finset.sdiff_self, Finset.card_empty] at h1
  have h2 := (s.blocks_le_opNormSym_K θ hn (s.data θ ω) θ.supp).2.2
  have hω0 := s.ω_pos
  rw [inv_mul_le_iff₀ hω0] at h2
  nlinarith

/-- `‖H_{OT}‖_op ≤ α²|O|^{1/2}ϑ₀ + ωe₀(x)` on the base event, for `X` supported in `O ⊆ S₀` and
`Y` in `S₀ \ O` (proof of `appE:eq:env-bounds`). -/
lemma osum_H_within (hn : 0 < n) {sbar : ℕ} {κ B x : ℝ} {ω : Noise n p}
    (hω : ω ∈ s.baseEvent θ sbar κ B x) {O : Finset (Fin p)} (hO : O ⊆ θ.supp)
    {X Y : Fin p → ℝ} (hX : ∀ j ∉ O, X j = 0) (hY : ∀ j ∉ θ.supp \ O, Y j = 0) :
    |X ⬝ᵥ (s.Hfull (s.data θ ω) *ᵥ Y)| ≤
      (s.α ^ 2 * √(O.card : ℝ) * θ.coherence s + s.ω * s.tol θ κ B x 0) *
        √(sqNorm X) * √(sqNorm Y) := by
  set D := s.data θ ω
  set x' := restr θ.supp X
  set y' := restr θ.supp Y
  have hXs : ∀ j ∉ θ.supp, X j = 0 := fun j hj ↦ hX j fun h ↦ hj (hO h)
  have hYs : ∀ j ∉ θ.supp, Y j = 0 := fun j hj ↦ hY j fun h ↦ hj (Finset.mem_sdiff.1 h).1
  have eX : extZero x' = X := extZero_restr hXs
  have eY : extZero y' = Y := extZero_restr hYs
  have hXY : X ⬝ᵥ Y = 0 := by
    unfold dotProduct
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∈ O
    · rw [hY j fun h ↦ (Finset.mem_sdiff.1 h).2 hj, mul_zero]
    · rw [hX j hj, zero_mul]
  set Δ := s.H D θ.supp - s.popH θ θ.supp
  have hΔ := s.osum_HS0_dev θ hn hω
  have hΔs : Δᵀ = Δ := by simp only [Δ, transpose_sub, s.H_transpose, s.popH_transpose]
  have e1 : X ⬝ᵥ (s.Hfull D *ᵥ Y) = s.α ^ 2 * (X ⬝ᵥ (θ.G s *ᵥ Y)) + x' ⬝ᵥ (Δ *ᵥ y') := by
    rw [← eX, ← eY, ← s.osum_H_dot D,
      show s.H D θ.supp = s.popH θ θ.supp + Δ by simp only [Δ, add_sub_cancel],
      add_mulVec, dotProduct_add]
    congr 1
    rw [popH_eq_submatrix, dot_submatrix_mulVec, eX, eY]
    simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hXY]
    ring
  have hG := s.osum_G_within θ hO hX hY
  have hb := abs_bilin_le_opNormSym hΔs x' y'
  have hx' : sqNorm x' = sqNorm X := sqNorm_restr hXs
  have hy' : sqNorm y' = sqNorm Y := sqNorm_restr hYs
  rw [hx', hy'] at hb
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_left hG (sq_nonneg s.α)
  have h2 := mul_le_mul_of_nonneg_right hΔ
    (mul_nonneg (Real.sqrt_nonneg (sqNorm X)) (Real.sqrt_nonneg (sqNorm Y)))
  nlinarith

/-- `U = S₀ ∪ A ∈ 𝒰` for `A ⊆ S₀ᶜ` with `|A| ≤ s̄`. -/
lemma osum_mem_calU {sbar : ℕ} {A : Finset (Fin p)} (hAs : A.card ≤ sbar) :
    θ.supp ∪ A ∈ θ.calU sbar := by
  refine Truth.mem_calU.2 ⟨Finset.subset_union_left, ?_⟩
  exact (Finset.card_le_card (fun j hj ↦ (Finset.mem_union.1 (Finset.mem_sdiff.1 hj).1).resolve_left
    (Finset.mem_sdiff.1 hj).2)).trans hAs

/-- `‖H_{S₀A}‖_op ≤ α²ϑ + ωε` on the base event (`appB:thm:geometry`(e)), for `X` supported in
`S₀` and `Y` in `A ⊆ S₀ᶜ`, `|A| ≤ s̄`. -/
lemma osum_H_cross {sbar : ℕ} {B κ δ ε₀ r x ε : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {ω : Noise n p} (hω : ω ∈ s.baseEvent θ sbar κ B x) {A : Finset (Fin p)}
    (hA : A ⊆ θ.suppᶜ) (hAs : A.card ≤ sbar) {X Y : Fin p → ℝ}
    (hX : ∀ j ∉ θ.supp, X j = 0) (hY : ∀ j ∉ A, Y j = 0) :
    |X ⬝ᵥ (s.Hfull (s.data θ ω) *ᵥ Y)| ≤
      (s.α ^ 2 * θ.crossCorr s sbar + s.ω * ε) * √(sqNorm X) * √(sqNorm Y) := by
  set U := θ.supp ∪ A
  have hU := osum_mem_calU θ hAs
  obtain ⟨h1, h2⟩ := geometry_e h hω U hU
  have hYs : ∀ j ∉ U \ θ.supp, Y j = 0 := by
    intro j hj
    refine hY j fun hjA ↦ hj (Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hjA, ?_⟩)
    exact Finset.mem_compl.1 (hA hjA)
  have eX : extZero (restr θ.supp X) = X := extZero_restr hX
  have eY : extZero (restr (U \ θ.supp) Y) = Y := extZero_restr hYs
  have e1 : X ⬝ᵥ (s.Hfull (s.data θ ω) *ᵥ Y) = restr θ.supp X ⬝ᵥ
      (s.Hblk (s.data θ ω) θ.supp (U \ θ.supp) *ᵥ restr (U \ θ.supp) Y) := by
    rw [Hblk_eq_submatrix, dot_submatrix_mulVec, eX, eY]
  rw [e1]
  refine (abs_dot_le_opNormRect _ _ _).trans ?_
  rw [sqNorm_restr hX, sqNorm_restr hYs]
  have := mul_le_mul_of_nonneg_right (h1.trans h2)
    (mul_nonneg (Real.sqrt_nonneg (sqNorm X)) (Real.sqrt_nonneg (sqNorm Y)))
  nlinarith

/-! ### The averaged Hessian is symmetric -/

lemma osum_Hbar_transpose (D : Data n p) (S : Finset (Fin p)) (b₀ b₁ : S → ℝ) :
    (s.Hbar D S b₀ b₁)ᵀ = s.Hbar D S b₀ b₁ := by
  ext i j
  simp only [transpose_apply, Hbar]
  congr 1
  funext t
  exact congrFun (congrFun (s.hess_transpose D S _) i) j

/-! ### The fixed-`n` context -/

/-- The fixed-`n` context of the proof of Proposition `appE:prop:sum`: the hypotheses of
`appB:thm:geometry` at `x = log n` and tolerance `ε`, the base event, the regularity event, the
bound `ε_b ≤ r/4`, and the realized gains `γ_A ≤ γ_max` for `1 ≤ |A| ≤ s̄`. -/
structure OsumCtx (sbar : ℕ) (B κ δ ε₀ r ε gmax : ℝ) (ω : Noise n p) : Prop where
  geo : s.GeoHyp θ sbar B κ δ ε₀ r (Real.log n) ε
  base : ω ∈ s.baseEvent θ sbar κ B (Real.log n)
  reg : s.RegEvent θ sbar B κ ε₀ r (s.data θ ω)
  epsb : s.epsBx θ κ B ε₀ (Real.log n) ≤ r / 4
  gmax0 : 0 ≤ gmax
  gain : ∀ A : Finset (Fin p), A ⊆ θ.suppᶜ → 1 ≤ A.card → A.card ≤ sbar →
    s.gain θ (s.data θ ω) A ≤ gmax

namespace OsumCtx

variable {s θ} {sbar : ℕ} {B κ δ ε₀ r ε gmax : ℝ} {ω : Noise n p}
  (C : s.OsumCtx θ sbar B κ δ ε₀ r ε gmax ω)
include C

lemma hn : 0 < n := C.geo.hn

lemma lm_pos : 0 < s.lamMinus ε₀ B := s.lamMinus_pos C.geo.hε B

lemma r_pos : 0 < r := C.geo.hr.1

lemma B_nonneg : 0 ≤ B := (Real.sqrt_nonneg _).trans C.geo.hB

lemma eps_nonneg : 0 ≤ ε := C.geo.eps_nonneg C.base

lemma M3_nonneg : 0 ≤ s.M3 B κ := s.M3_nonneg C.geo.hκ

lemma lm_le_lp : s.lamMinus ε₀ B ≤ s.lamPlus B κ := by
  have g := C.geo
  obtain ⟨-, ⟨hlam, -⟩, -⟩ := s.identification θ g.hn g.hB g.hκ g.hδ0 g.hδ g.hD1 g.hr g.hε g.hD2
  have hα := s.α_pos; have hτ := s.τx_pos; have hω := s.ω_pos
  have hm := s.matchedC1_nonneg B
  have hv := s.one_le_v θ.β0
  have h1 : s.lamD θ B κ δ r ≤ s.α * s.τx ^ 2 := by
    unfold lamD
    have : s.α * s.τx ^ 2 / s.v θ.β0 ≤ s.α * s.τx ^ 2 := div_le_self (by positivity) hv
    have : 0 ≤ s.matchedC1 B * r := mul_nonneg hm C.r_pos.le
    have : 0 ≤ δ * (s.α + 2 * s.ω * (B + 1) * (B + s.α * (B + 1))) ^ 2 :=
      mul_nonneg g.hδ0 (sq_nonneg _)
    have : 0 ≤ s.ω * (√(θ.eD s δ) + s.α * r * √(κ + δ)) ^ 2 := by positivity
    linarith
  have h2 : s.lamMinus ε₀ B ≤ ε₀ * (s.α * s.τx ^ 2) / (2 * (1 + s.ω * B ^ 2)) := by
    unfold lamMinus
    have : 0 ≤ ε₀ * (s.α * s.τx ^ 2) := by have := g.hε; positivity
    have hc : 0 < 1 + s.ω * B ^ 2 := by positivity
    rw [show ε₀ * s.α * s.τx ^ 2 = ε₀ * (s.α * s.τx ^ 2) by ring]
    exact div_le_div_of_nonneg_left this (by positivity) (by linarith)
  have h3 : s.α * s.τx ^ 2 ≤ s.lamPlus B κ := by
    unfold lamPlus
    have h5 : 0 ≤ κ * (s.α + 2 * s.ω * (B + 1) * (B + s.α * (B + 1))) ^ 2 :=
      mul_nonneg g.hκ (sq_nonneg _)
    have h6 : 0 ≤ s.ω * s.τx ^ 2 * (B + s.α * (B + 1)) ^ 2 := by positivity
    have h7 : 0 ≤ 1 / (s.σ ^ 2 * s.τβ ^ 2) := by have := s.σ_pos; have := s.τβ_pos; positivity
    nlinarith [sq_nonneg (s.ω * B)]
  linarith

end OsumCtx

end Scales

end BayesEIVR
