import BayesEIVR.AppE.SumAux2

/-!
# The omission part of the capped sum: gap, shift and Schur bounds on the context

Paper: Appendix E, proof of Proposition `appE:prop:sum` (main.tex 5273-5682):
- the lower bound `appE:eq:gap` of the union-fit gap by its Schur form (`OsumCtx.gap`);
- the step `appE:eq:shift-step` (`OsumCtx.step`) and the shift bound (a) of the omitted
  coordinates (`OsumCtx.shift`);
- the Schur bound (b) at the union fit (`OsumCtx.schur`);
- the hypotheses (O1)-(O3) of Theorem `appA:thm:omit` on the control event (`OsumCtx.omitHyp`).

Departures.
- `appE:eq:gap` is proved with the Hessian-difference bound `OsumCtx.hdiff` in place of the
  third-derivative bound along the segment:
  `Θ_S ≥ ½(1 - (20ωε + M₃(2Θ_S/λ₋)^{1/2})/λ₋)Q̂_S` (the paper has `M₃(2Θ_S)^{1/2}/(3λ₋^{3/2})`).
- The shift bound (a) is proved with the averaged Hessian `𝐇̄ = ∫₀¹∇²J_U(x₀ + tδ)dt`, which
  satisfies `𝐇̄δ = -∇₀` exactly; no block inverse of `∇²J_U(x₀)` is formed. It reads
  `λ₋‖δ_{S₀}‖ ≤ (ϑ' + 20ωε + (2ω(B + r)λ₊ + M₃)‖δ‖)‖δ‖`, `δ = b̂_U - (b̂_{S₀}, 0_A)`,
  `ϑ' = α²ϑ + ωε`; together with `λ₋‖δ‖²/2 ≤ γ_A` it gives the paper's form
  `‖δ_O‖ ≤ C₃ϑ''γ_A^{1/2} + C₄γ_A` with `ϑ'' = ϑ' + 20ωε`.
- In the Schur bound (b), `ε^∪ = 10ωε + M₃(ε_b + (2γ_max/λ₋)^{1/2})` with `γ_max` the bound on the
  realized gains.
-/

open MeasureTheory Matrix Filter Topology Set
open scoped Interval

namespace BayesEIVR

namespace Scales

variable {s : Scales} {n p : ℕ} {θ : Truth n p}

/-- `(β_{0,S₀}, 0) = β_{0,U}` for `S₀ ⊆ U`. -/
lemma osum_pad_restr {U : Finset (Fin p)} :
    pad U (restr θ.supp θ.β0) = restr U θ.β0 := by
  funext j
  rw [pad_apply, extZero_restr fun i hi ↦ θ.β0_eq_zero_of_not_mem hi]
  rfl

/-- The union `U = S₀ ∪ (S \ S₀)` of a support with the true support. -/
noncomputable abbrev osumU (θ : Truth n p) (S : Finset (Fin p)) : Finset (Fin p) :=
  θ.supp ∪ (S \ θ.supp)

lemma osum_subset_U (S : Finset (Fin p)) : S ⊆ osumU θ S := by
  intro j hj
  by_cases h : j ∈ θ.supp
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hj, h⟩)

lemma osum_sdiff_compl (S : Finset (Fin p)) : S \ θ.supp ⊆ θ.suppᶜ := fun j hj ↦
  Finset.mem_compl.2 (Finset.mem_sdiff.1 hj).2

lemma osum_U_mem {sbar : ℕ} {S : Finset (Fin p)} (hS : S.card ≤ sbar) :
    osumU θ S ∈ θ.calU sbar :=
  osum_mem_calU θ ((Finset.card_le_card Finset.sdiff_subset).trans hS)

namespace OsumCtx

variable {sbar : ℕ} {B κ δ ε₀ r ε gmax : ℝ} {ω : Noise n p}
  (C : s.OsumCtx θ sbar B κ δ ε₀ r ε gmax ω)
include C

lemma bhat_spec {T : Finset (Fin p)} (hT : T ∈ θ.calU sbar) :
    s.IsMinimizer (s.data θ ω) T (s.bhat (s.data θ ω) T) ∧
      (∀ b', s.IsMinimizer (s.data θ ω) T b' → b' = s.bhat (s.data θ ω) T) ∧
      √(sqNorm (s.bhat (s.data θ ω) T - restr T θ.β0)) ≤ r / 2 ∧
      √(sqNorm (s.bhat (s.data θ ω) T)) ≤ B + r :=
  ⟨(C.reg.2 T hT).1.1, (C.reg.2 T hT).1.2.1, (C.reg.2 T hT).1.2.2.1,
    (C.reg.2 T hT).1.2.2.2.1⟩

lemma hessB {T : Finset (Fin p)} (hT : T ∈ θ.calU sbar) {b : T → ℝ}
    (hb : √(sqNorm (b - restr T θ.β0)) ≤ r) (k : T → ℝ) :
    s.lamMinus ε₀ B * sqNorm k ≤ k ⬝ᵥ (s.hess (s.data θ ω) T b *ᵥ k) ∧
      k ⬝ᵥ (s.hess (s.data θ ω) T b *ᵥ k) ≤ s.lamPlus B κ * sqNorm k := by
  have h := ((C.reg.2 T hT).2.1 b hb).1 k
  rwa [← iteratedFDeriv_two_diag, s.iteratedFDeriv_two_J _ T C.hn] at h

lemma hpop {T : Finset (Fin p)} (hT : T ∈ θ.calU sbar) (b b' u w : T → ℝ) :
    |u ⬝ᵥ (s.hess (s.data θ ω) T b *ᵥ w) - u ⬝ᵥ (s.popHess θ T b' *ᵥ w)| ≤
      (10 * s.ω * ε + s.M3 B κ * √(sqNorm (b - b'))) * √(sqNorm u) * √(sqNorm w) := by
  have h := (geometry_b C.geo C.base T hT).2 b b' u w
  rwa [s.iteratedFDeriv_two_J_bilin C.hn, s.iteratedFDeriv_two_popJ θ C.hn] at h

lemma hdiff {T : Finset (Fin p)} (hT : T ∈ θ.calU sbar) (b b' u w : T → ℝ) :
    |u ⬝ᵥ (s.hess (s.data θ ω) T b *ᵥ w) - u ⬝ᵥ (s.hess (s.data θ ω) T b' *ᵥ w)| ≤
      (20 * s.ω * ε + s.M3 B κ * √(sqNorm (b - b'))) * √(sqNorm u) * √(sqNorm w) := by
  have h1 := C.hpop hT b b' u w
  have h2 := C.hpop hT b' b' u w
  rw [sub_self, sqrt_sqNorm_zero, mul_zero, add_zero] at h2
  have e : u ⬝ᵥ (s.hess (s.data θ ω) T b *ᵥ w) - u ⬝ᵥ (s.hess (s.data θ ω) T b' *ᵥ w) =
      (u ⬝ᵥ (s.hess (s.data θ ω) T b *ᵥ w) - u ⬝ᵥ (s.popHess θ T b' *ᵥ w)) -
        (u ⬝ᵥ (s.hess (s.data θ ω) T b' *ᵥ w) - u ⬝ᵥ (s.popHess θ T b' *ᵥ w)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have : 0 ≤ s.ω * ε * √(sqNorm u) * √(sqNorm w) := by
    have := s.ω_pos; have := C.eps_nonneg; positivity
  nlinarith

/-- `0 ≤ γ_A ≤ γ_max` with `γ_A = min J_{S₀} - min J_{S₀ ∪ A}`, for `A ⊆ S₀ᶜ`, `|A| ≤ s̄`
(`γ_∅ = 0`). -/
lemma gamma {A : Finset (Fin p)} (hA : A ⊆ θ.suppᶜ) (hAs : A.card ≤ sbar) :
    0 ≤ s.minJ (s.data θ ω) θ.supp - s.minJ (s.data θ ω) (θ.supp ∪ A) ∧
      s.minJ (s.data θ ω) θ.supp - s.minJ (s.data θ ω) (θ.supp ∪ A) ≤ gmax := by
  refine ⟨sub_nonneg.2 (s.minJ_le _ Finset.subset_union_left), ?_⟩
  rcases A.eq_empty_or_nonempty with h0 | hne
  · subst h0; rw [Finset.union_empty, sub_self]; exact C.gmax0
  · have hg := C.gain A hA (Finset.card_pos.2 hne) hAs
    rwa [Scales.gain, (s.isMinimizer_iff _ _ _).1 (s.bhat_isMinimizer C.hn _ _),
      (s.isMinimizer_iff _ _ _).1 (s.bhat_isMinimizer C.hn _ _)] at hg

lemma x0_dist (U : Finset (Fin p)) (hU : θ.supp ⊆ U) :
    √(sqNorm (pad U (s.bhat (s.data θ ω) θ.supp) - restr U θ.β0)) ≤ r / 2 := by
  rw [← osum_pad_restr, ← pad_sub, sqNorm_pad hU]
  exact (C.bhat_spec (θ.supp_mem_calU sbar)).2.2.1

/-- The step `appE:eq:shift-step`: `λ₋‖b̂_U - (b̂_{S₀}, 0_A)‖²/2 ≤ γ_A`. -/
lemma step {A : Finset (Fin p)} (hAs : A.card ≤ sbar) :
    s.lamMinus ε₀ B / 2 * sqNorm (s.bhat (s.data θ ω) (θ.supp ∪ A) -
        pad (θ.supp ∪ A) (s.bhat (s.data θ ω) θ.supp)) ≤
      s.minJ (s.data θ ω) θ.supp - s.minJ (s.data θ ω) (θ.supp ∪ A) := by
  set D := s.data θ ω
  set U := θ.supp ∪ A
  have hSU : θ.supp ⊆ U := Finset.subset_union_left
  have hU : U ∈ θ.calU sbar := osum_mem_calU θ hAs
  obtain ⟨hmU, -, hdU, -⟩ := C.bhat_spec hU
  obtain ⟨hm0, -, -, -⟩ := C.bhat_spec (θ.supp_mem_calU sbar)
  set bU := s.bhat D U
  set x0 := pad U (s.bhat D θ.supp)
  have hx0 := C.x0_dist U hSU
  have hr := C.r_pos
  set e := x0 - bU
  have hK : ∀ t ∈ Icc (0 : ℝ) 1,
      s.lamMinus ε₀ B * sqNorm e ≤ e ⬝ᵥ (s.hess D U (bU + t • e) *ᵥ e) := fun t ht ↦
    (C.hessB hU (seg_mem_ball (by linarith) (by linarith) ht) e).1
  have ht := _root_.BayesEIVR.taylor_lower (s.hasDerivAt_J_line D U C.hn bU e)
    (s.hasDerivAt_grad_line D C.hn bU e) hK
  simp only [zero_smul, add_zero, one_smul, s.grad_eq_zero_of_isMinimizer D U C.hn hmU,
    zero_dotProduct] at ht
  have h1 : bU + e = x0 := by simp [e]
  rw [h1, s.J_pad D hSU, (s.isMinimizer_iff D _ _).1 hm0, (s.isMinimizer_iff D _ _).1 hmU]
    at ht
  rw [sqNorm_sub_comm']
  linarith

/-- The averaged Hessian `𝐇̄` between two points of the ball has spectrum in `[λ₋, λ₊]`. -/
lemma Hbar_quad {T : Finset (Fin p)} (hT : T ∈ θ.calU sbar) {b₀ b₁ : T → ℝ}
    (h₀ : √(sqNorm (b₀ - restr T θ.β0)) ≤ r) (h₁ : √(sqNorm (b₁ - restr T θ.β0)) ≤ r)
    (k : T → ℝ) :
    s.lamMinus ε₀ B * sqNorm k ≤ k ⬝ᵥ (s.Hbar (s.data θ ω) T b₀ b₁ *ᵥ k) ∧
      k ⬝ᵥ (s.Hbar (s.data θ ω) T b₀ b₁ *ᵥ k) ≤ s.lamPlus B κ * sqNorm k := by
  rw [s.Hbar_bilin C.hn]
  have hc := (s.continuous_D2J_line C.hn (s.data θ ω) T b₀ (b₁ - b₀) k k).intervalIntegrable
    (μ := volume) 0 1
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, s.lamMinus ε₀ B * sqNorm k ≤
        iteratedFDeriv ℝ 2 (s.J (s.data θ ω) T) (b₀ + t • (b₁ - b₀)) ![k, k] ∧
      iteratedFDeriv ℝ 2 (s.J (s.data θ ω) T) (b₀ + t • (b₁ - b₀)) ![k, k] ≤
        s.lamPlus B κ * sqNorm k := fun t ht ↦
    ((C.reg.2 T hT).2.1 _ (seg_mem_ball h₀ h₁ ht)).1 k
  constructor
  · have := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (μ := (volume : Measure ℝ))) hc (fun t ht ↦ (hb t ht).1)
    simpa using this
  · have := intervalIntegral.integral_mono_on zero_le_one hc
      (intervalIntegrable_const (μ := (volume : Measure ℝ))) (fun t ht ↦ (hb t ht).2)
    simpa using this

/-- `|uᵀ𝐇̄w - uᵀ∇²J_T(b₀)w| ≤ (20ωε + M₃‖b₁ - b₀‖)‖u‖‖w‖`. -/
lemma Hbar_diff {T : Finset (Fin p)} (hT : T ∈ θ.calU sbar) (b₀ b₁ u w : T → ℝ) :
    |u ⬝ᵥ (s.Hbar (s.data θ ω) T b₀ b₁ *ᵥ w) - u ⬝ᵥ (s.hess (s.data θ ω) T b₀ *ᵥ w)| ≤
      (20 * s.ω * ε + s.M3 B κ * √(sqNorm (b₁ - b₀))) * √(sqNorm u) * √(sqNorm w) := by
  set D := s.data θ ω
  rw [s.Hbar_bilin C.hn]
  set c := u ⬝ᵥ (s.hess D T b₀ *ᵥ w)
  have hc := (s.continuous_D2J_line C.hn D T b₀ (b₁ - b₀) u w).intervalIntegrable (μ := volume) 0 1
  have e : (∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ 2 (s.J D T) (b₀ + t • (b₁ - b₀)) ![u, w]) - c =
      ∫ t in (0 : ℝ)..1, (iteratedFDeriv ℝ 2 (s.J D T) (b₀ + t • (b₁ - b₀)) ![u, w] - c) := by
    rw [intervalIntegral.integral_sub hc intervalIntegrable_const]; simp
  rw [e]
  have hM3 := C.M3_nonneg
  have hbd : ∀ t ∈ Ι (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 (s.J D T) (b₀ + t • (b₁ - b₀)) ![u, w] - c‖ ≤
        (20 * s.ω * ε + s.M3 B κ * √(sqNorm (b₁ - b₀))) * √(sqNorm u) * √(sqNorm w) := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [Real.norm_eq_abs, s.iteratedFDeriv_two_J_bilin C.hn]
    refine (C.hdiff hT _ _ u w).trans ?_
    have e2 : b₀ + t • (b₁ - b₀) - b₀ = t • (b₁ - b₀) := by abel
    rw [e2, sqrt_sqNorm_smul, abs_of_nonneg ht.1.le]
    have : t * √(sqNorm (b₁ - b₀)) ≤ √(sqNorm (b₁ - b₀)) :=
      mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2
    gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simpa using this

/-- The shift bound (a) of the proof of `appE:prop:sum`, in the form
`λ₋‖δ_{S₀}‖ ≤ (ϑ' + 20ωε + (2ω(B + r)λ₊ + M₃)‖δ‖)‖δ‖` with `δ = b̂_U - (b̂_{S₀}, 0_A)` and
`ϑ' = α²ϑ + ωε`. -/
theorem shift {A : Finset (Fin p)} (hA : A ⊆ θ.suppᶜ) (hAs : A.card ≤ sbar) :
    s.lamMinus ε₀ B * √(sqNorm (rS (Finset.subset_union_left : θ.supp ⊆ θ.supp ∪ A)
        (s.bhat (s.data θ ω) (θ.supp ∪ A) - pad (θ.supp ∪ A) (s.bhat (s.data θ ω) θ.supp)))) ≤
      (s.α ^ 2 * θ.crossCorr s sbar + s.ω * ε + 20 * s.ω * ε +
        (2 * s.ω * (B + r) * s.lamPlus B κ + s.M3 B κ) *
          √(sqNorm (s.bhat (s.data θ ω) (θ.supp ∪ A) -
            pad (θ.supp ∪ A) (s.bhat (s.data θ ω) θ.supp)))) *
        √(sqNorm (s.bhat (s.data θ ω) (θ.supp ∪ A) -
          pad (θ.supp ∪ A) (s.bhat (s.data θ ω) θ.supp))) := by
  set D := s.data θ ω
  set U := θ.supp ∪ A
  have hSU : θ.supp ⊆ U := Finset.subset_union_left
  have hU : U ∈ θ.calU sbar := osum_mem_calU θ hAs
  obtain ⟨hmU, -, hdU, -⟩ := C.bhat_spec hU
  obtain ⟨hm0, -, -, hb0⟩ := C.bhat_spec (θ.supp_mem_calU sbar)
  set b0 := s.bhat D θ.supp
  set bU := s.bhat D U
  set x0 := pad U b0
  set δv := bU - x0
  have hr := C.r_pos
  have hx0 := C.x0_dist U hSU
  set e : U → ℝ := pad U (rS hSU δv)
  set f : U → ℝ := δv - e
  have he0 : ∀ j : U, (j : Fin p) ∉ θ.supp → e j = 0 := fun j hj ↦ pad_not_mem _ j hj
  have hf0 : ∀ j : U, (j : Fin p) ∈ θ.supp → f j = 0 := by
    intro j hj
    simp only [f, e, Pi.sub_apply, pad_mem _ j hj, rS]
    simp
  have hef : δv = e + f := by simp [f]
  have he_le : sqNorm e ≤ sqNorm δv := by
    unfold sqNorm
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : (j : Fin p) ∈ θ.supp
    · simp [e, pad_mem _ j hj, rS]
    · rw [he0 j hj]; nlinarith [sq_nonneg (δv j)]
  have hf_le : sqNorm f ≤ sqNorm δv := by
    unfold sqNorm
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : (j : Fin p) ∈ θ.supp
    · rw [hf0 j hj]; nlinarith [sq_nonneg (δv j)]
    · simp [f, he0 j hj]
  -- the averaged Hessian along `[x₀, b̂_U]`
  set Hb := s.Hbar D U x0 bU
  have hHb := C.Hbar_quad hU (by linarith) (by linarith : √(sqNorm (bU - restr U θ.β0)) ≤ r)
  have hHbs : Hbᵀ = Hb := s.osum_Hbar_transpose D U x0 bU
  set g0 := s.grad D U x0
  have hHδ : Hb *ᵥ δv = -g0 := by
    rw [s.Hbar_mulVec C.hn, s.grad_eq_zero_of_isMinimizer D U C.hn hmU, zero_sub]
  have hg0 : ∀ j : U, (j : Fin p) ∈ θ.supp → g0 j = 0 := by
    intro j hj
    show s.grad D U (pad U b0) j = 0
    rw [s.grad_pad_mem D hSU b0 j hj, s.grad_eq_zero_of_isMinimizer D _ C.hn hm0]; rfl
  have heg : e ⬝ᵥ g0 = 0 := by
    unfold dotProduct
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : (j : Fin p) ∈ θ.supp
    · rw [hg0 j hj, mul_zero]
    · rw [he0 j hj, zero_mul]
  have hkey : e ⬝ᵥ (Hb *ᵥ e) = -(e ⬝ᵥ (Hb *ᵥ f)) := by
    have : e ⬝ᵥ (Hb *ᵥ δv) = 0 := by rw [hHδ, dotProduct_neg, heg, neg_zero]
    rw [hef, mulVec_add, dotProduct_add] at this
    linarith
  -- the cross term at `x₀`
  set H0 := s.hess D U x0
  set v0 := s.v b0
  have hv0 : 1 ≤ v0 := s.one_le_v b0
  set M : Matrix U U ℝ := (1 / v0) • s.H D U - (2 * s.ω / v0) • vecMulVec x0 g0
  have hEnt : ∀ i j : U, e i * H0 i j * f j = e i * M i j * f j := by
    intro i j
    by_cases hi : (i : Fin p) ∈ θ.supp
    · by_cases hj : (j : Fin p) ∈ θ.supp
      · rw [hf0 j hj, mul_zero, mul_zero]
      · have h1 := s.hess_pad_cross D C.hn hSU hm0 i j hi hj
        simp only [H0, x0, M, h1, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
          smul_eq_mul, pad_mem b0 i hi]
        rw [show s.grad D U (pad U b0) j = g0 j from rfl]
        ring
    · rw [he0 i hi, zero_mul, zero_mul, zero_mul, zero_mul]
  have hH0M : e ⬝ᵥ (H0 *ᵥ f) = e ⬝ᵥ (M *ᵥ f) := by
    rw [dot_mulVec_eq_sum, dot_mulVec_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, hEnt]
  have hMf : e ⬝ᵥ (M *ᵥ f) = (1 / v0) * (e ⬝ᵥ (s.H D U *ᵥ f)) -
      (2 * s.ω / v0) * ((e ⬝ᵥ x0) * (g0 ⬝ᵥ f)) := by
    simp only [M, sub_mulVec, smul_mulVec, vecMulVec_mulVec', dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    ring
  -- the bounds on the pieces
  set ne := √(sqNorm e)
  set nf := √(sqNorm f)
  set nd := √(sqNorm δv)
  have hne : ne ≤ nd := Real.sqrt_le_sqrt he_le
  have hnf : nf ≤ nd := Real.sqrt_le_sqrt hf_le
  have hcross : |e ⬝ᵥ (s.H D U *ᵥ f)| ≤
      (s.α ^ 2 * θ.crossCorr s sbar + s.ω * ε) * ne * nf := by
    have hc := s.osum_H_cross θ C.geo C.base (osum_sdiff_compl (θ := θ) U)
      (Truth.mem_calU.1 hU).2 (X := extZero e) (Y := extZero f) ?_ ?_
    · rw [sqNorm_extZero, sqNorm_extZero] at hc
      rw [s.osum_H_dot D U]; exact hc
    · intro j hj
      by_cases hjU : j ∈ U
      · rw [show extZero e j = e ⟨j, hjU⟩ from extZero_coe e ⟨j, hjU⟩]; exact he0 ⟨j, hjU⟩ hj
      · exact extZero_of_not_mem _ hjU
    · intro j hj
      by_cases hjU : j ∈ U
      · rw [show extZero f j = f ⟨j, hjU⟩ from extZero_coe f ⟨j, hjU⟩]
        exact hf0 ⟨j, hjU⟩ (by
          by_contra hjs; exact hj (Finset.mem_sdiff.2 ⟨hjU, hjs⟩))
      · exact extZero_of_not_mem _ hjU
  have hex : |e ⬝ᵥ x0| ≤ ne * (B + r) := by
    refine (abs_dot_le e x0).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    rw [sqNorm_pad hSU]; exact hb0
  have hgf : |g0 ⬝ᵥ f| ≤ s.lamPlus B κ * nf * nd := by
    have : g0 ⬝ᵥ f = -(f ⬝ᵥ (Hb *ᵥ δv)) := by
      rw [hHδ, dotProduct_neg, neg_neg, dotProduct_comm]
    rw [this, abs_neg]
    refine osum_abs_bilin_le hHbs (C.lm_pos.le.trans C.lm_le_lp) (fun z ↦ ⟨?_, (hHb z).2⟩) f δv
    exact le_trans (mul_nonneg C.lm_pos.le (sqNorm_nonneg z)) (hHb z).1
  have hdiffb := C.Hbar_diff hU x0 bU e f
  have hω := s.ω_pos
  have hε := C.eps_nonneg
  have hM3 := C.M3_nonneg
  have hB := C.B_nonneg
  have hlp : 0 ≤ s.lamPlus B κ := C.lm_pos.le.trans C.lm_le_lp
  have hϑ : 0 ≤ θ.crossCorr s sbar := Real.iSup_nonneg fun _ ↦ opNormRect_nonneg _
  -- `|eᵀH₀f|`
  have hH0 : |e ⬝ᵥ (H0 *ᵥ f)| ≤ (s.α ^ 2 * θ.crossCorr s sbar + s.ω * ε) * ne * nf +
      2 * s.ω * (B + r) * s.lamPlus B κ * nd * ne * nf := by
    rw [hH0M, hMf]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have hv1 : |1 / v0| ≤ 1 := by
      rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ hv0 (by linarith)
    have hv2 : |2 * s.ω / v0| ≤ 2 * s.ω := by
      rw [abs_of_pos (by positivity)]; exact div_le_self (by positivity) hv0
    have k1 : |1 / v0| * |e ⬝ᵥ (s.H D U *ᵥ f)| ≤
        (s.α ^ 2 * θ.crossCorr s sbar + s.ω * ε) * ne * nf :=
      (mul_le_mul hv1 hcross (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have k2 : |2 * s.ω / v0| * (|e ⬝ᵥ x0| * |g0 ⬝ᵥ f|) ≤
        2 * s.ω * (ne * (B + r) * (s.lamPlus B κ * nf * nd)) :=
      mul_le_mul hv2 (mul_le_mul hex hgf (abs_nonneg _) (by positivity))
        (by positivity) (by positivity)
    nlinarith
  -- conclusion
  have hq := (hHb e).1
  have hEf : |e ⬝ᵥ (Hb *ᵥ f)| ≤ |e ⬝ᵥ (H0 *ᵥ f)| +
      (20 * s.ω * ε + s.M3 B κ * nd) * ne * nf := by
    have : e ⬝ᵥ (Hb *ᵥ f) = (e ⬝ᵥ (Hb *ᵥ f) - e ⬝ᵥ (H0 *ᵥ f)) + e ⬝ᵥ (H0 *ᵥ f) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have : |e ⬝ᵥ (Hb *ᵥ f) - e ⬝ᵥ (H0 *ᵥ f)| ≤ (20 * s.ω * ε + s.M3 B κ * nd) * ne * nf :=
      hdiffb
    linarith
  set K := s.α ^ 2 * θ.crossCorr s sbar + s.ω * ε + 20 * s.ω * ε +
    (2 * s.ω * (B + r) * s.lamPlus B κ + s.M3 B κ) * nd
  have hK0 : 0 ≤ K := by positivity
  have hsq : s.lamMinus ε₀ B * ne ^ 2 ≤ K * ne * nf := by
    have hne2 : ne ^ 2 = sqNorm e := Real.sq_sqrt (sqNorm_nonneg e)
    rw [hne2]
    have := neg_abs_le (e ⬝ᵥ (Hb *ᵥ f))
    nlinarith
  have hrS : √(sqNorm (rS hSU δv)) = ne := by
    show √(sqNorm (rS hSU δv)) = √(sqNorm (pad U (rS hSU δv))); rw [sqNorm_pad hSU]
  rw [hrS]
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (sqNorm e)) with h0 | hpos
  · have h0' : ne = 0 := h0.symm
    rw [h0', mul_zero]; positivity
  · have : s.lamMinus ε₀ B * ne ≤ K * nf := by
      have h2 : s.lamMinus ε₀ B * ne * ne ≤ K * nf * ne := by
        calc s.lamMinus ε₀ B * ne * ne = s.lamMinus ε₀ B * ne ^ 2 := by ring
          _ ≤ K * ne * nf := hsq
          _ = K * nf * ne := by ring
      exact le_of_mul_le_mul_right h2 hpos
    calc s.lamMinus ε₀ B * ne ≤ K * nf := this
      _ ≤ K * nd := mul_le_mul_of_nonneg_left hnf hK0

end OsumCtx

end Scales

end BayesEIVR
