import BayesEIVR.AppE.SumAux3

/-!
# The omission part of the capped sum: the union-fit gap, the Schur bound and (O1)-(O3)

Paper: Appendix E, proof of Proposition `appE:prop:sum` (main.tex 5273-5682):
- the lower bound `appE:eq:gap` on the union-fit gap `Θ_S = min J_S - min J_{S∪S₀}` by its
  Schur form `Q̂_S = d̂ᵀ{({∇²J_U(b̂_U)}⁻¹)_{OO}}⁻¹d̂` (`OsumCtx.gap`);
- the Schur bound (b) at the union fit (`OsumCtx.schur`);
- the verification of (O1)-(O3) of Definition `appA:def:O` on the control event, with center
  `β_{0,U}`, `B̄ = B + r`, `C_y = 2 + (τ_x² + κ)B²` and `Θ_min = ½ε₀Δᵐ` (`OsumCtx.omitHyp`).

Departures: see `AppE/SumAux3.lean` (the gap bound uses the Hessian-difference bound; the Schur
bound uses `ε^∪ = 10ωε + M₃(ε_b + (2γ_max/λ₋)^{1/2})`). In (O3), `λ₁(H_U) ≤ λ₊` is proved from
`E₀[H_U] = α²(G_U + τ_z²I) ⪯ α²(τ_x² + κ + τ_z²)I`, `‖H_U - E₀[H_U]‖_op ≤ ωε ≤ 1/10` and
`α²(τ_x² + τ_z²) = ατ_x²`.
-/

open MeasureTheory Matrix Filter Topology Set

namespace BayesEIVR

namespace Scales

variable {s : Scales} {n p : ℕ} {θ : Truth n p}

namespace OsumCtx

variable {sbar : ℕ} {B κ δ ε₀ r ε gmax : ℝ} {ω : Noise n p}
  (C : s.OsumCtx θ sbar B κ δ ε₀ r ε gmax ω)
include C

/-- The union-fit gap `appE:eq:gap`: for `S ∈ 𝒞` with `Θ_S < Θ_min`, writing
`U = S₀ ∪ (S \ S₀)`, `δ = (b̂_S, 0_O) - b̂_U`, `λ₋‖δ‖²/2 ≤ Θ_S` and
`½(1 - (20ωε + M₃(2Θ_S/λ₋)^{1/2})/λ₋)Q̂_S ≤ Θ_S`, `Q̂_S = d̂ᵀ{({∇²J_U(b̂_U)}⁻¹)_{OO}}⁻¹d̂`,
`d̂ = (b̂_U)_O`. -/
theorem gap {S : Finset (Fin p)} (hS : S.card ≤ sbar)
    (hΘ : s.minJ (s.data θ ω) S - s.minJ (s.data θ ω) (osumU θ S) < ε₀ * s.DeltaM B r / 2) :
    s.lamMinus ε₀ B / 2 * sqNorm (pad (osumU θ S) (s.bhat (s.data θ ω) S) -
        s.bhat (s.data θ ω) (osumU θ S)) ≤
      s.minJ (s.data θ ω) S - s.minJ (s.data θ ω) (osumU θ S) ∧
    1 / 2 * (1 - (20 * s.ω * ε + s.M3 B κ *
        √(2 * (s.minJ (s.data θ ω) S - s.minJ (s.data θ ω) (osumU θ S)) / s.lamMinus ε₀ B)) /
          s.lamMinus ε₀ B) *
      (rD S (s.bhat (s.data θ ω) (osumU θ S)) ⬝ᵥ
        (omitCurv (fun j : (osumU θ S : Finset (Fin p)) ↦ (j : Fin p) ∉ S)
          (s.hess (s.data θ ω) (osumU θ S) (s.bhat (s.data θ ω) (osumU θ S))) *ᵥ
          rD S (s.bhat (s.data θ ω) (osumU θ S)))) ≤
      s.minJ (s.data θ ω) S - s.minJ (s.data θ ω) (osumU θ S) := by
  set D := s.data θ ω
  set U := osumU θ S
  have hSU : S ⊆ U := osum_subset_U S
  have hU : U ∈ θ.calU sbar := osum_U_mem hS
  obtain ⟨hmU, -, hdU, -⟩ := C.bhat_spec hU
  have hmS := s.bhat_isMinimizer C.hn D S
  set bU := s.bhat D U
  set xS := pad U (s.bhat D S)
  set Θ := s.minJ D S - s.minJ D U
  have hJx : s.J D U xS = s.minJ D S := by
    rw [s.J_pad D hSU, (s.isMinimizer_iff D _ _).1 hmS]
  have hJb : s.J D U bU = s.minJ D U := (s.isMinimizer_iff D _ _).1 hmU
  have hr := C.r_pos
  have hxS : √(sqNorm (xS - restr U θ.β0)) ≤ r := by
    by_contra hc
    have := (C.reg.2 U hU).2.2.1 xS (not_le.1 hc)
    rw [hJx] at this
    have : ε₀ * s.DeltaM B r / 2 ≤ Θ := by simp only [Θ]; rw [← hJb]; linarith
    linarith
  set δv := xS - bU
  have hlm := C.lm_pos
  have hM3 := C.M3_nonneg
  have hω := s.ω_pos
  have hε := C.eps_nonneg
  have hphi := _root_.BayesEIVR.taylor_lower (K := s.lamMinus ε₀ B * sqNorm δv)
    (s.hasDerivAt_J_line D U C.hn bU δv) (s.hasDerivAt_grad_line D C.hn bU δv)
    (fun t ht ↦ (C.hessB hU (seg_mem_ball (by linarith) hxS ht) δv).1)
  simp only [zero_smul, add_zero, one_smul, s.grad_eq_zero_of_isMinimizer D U C.hn hmU,
    zero_dotProduct] at hphi
  have h1 : bU + δv = xS := by simp [δv]
  rw [h1, hJx, hJb] at hphi
  have hfirst : s.lamMinus ε₀ B / 2 * sqNorm δv ≤ Θ := by simp only [Θ]; linarith
  refine ⟨hfirst, ?_⟩
  -- the second-order bound
  set q := δv ⬝ᵥ (s.hess D U bU *ᵥ δv)
  set nd := √(sqNorm δv)
  have hnd2 : nd ^ 2 = sqNorm δv := Real.sq_sqrt (sqNorm_nonneg _)
  have hK : ∀ t ∈ Icc (0 : ℝ) 1, q - (20 * s.ω * ε + s.M3 B κ * nd) * sqNorm δv ≤
      δv ⬝ᵥ (s.hess D U (bU + t • δv) *ᵥ δv) := by
    intro t ht
    have h := C.hdiff hU (bU + t • δv) bU δv δv
    rw [show bU + t • δv - bU = t • δv by abel, sqrt_sqNorm_smul, abs_of_nonneg ht.1] at h
    have ht1 : t * nd ≤ nd := mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2
    have : (20 * s.ω * ε + s.M3 B κ * (t * nd)) * nd * nd ≤
        (20 * s.ω * ε + s.M3 B κ * nd) * sqNorm δv := by
      rw [← hnd2]
      have : 0 ≤ nd := Real.sqrt_nonneg _
      have := mul_le_mul_of_nonneg_left ht1 hM3
      nlinarith
    have := neg_abs_le (δv ⬝ᵥ (s.hess D U (bU + t • δv) *ᵥ δv) - q)
    linarith
  have ht2 := _root_.BayesEIVR.taylor_lower
    (K := q - (20 * s.ω * ε + s.M3 B κ * nd) * sqNorm δv)
    (s.hasDerivAt_J_line D U C.hn bU δv) (s.hasDerivAt_grad_line D C.hn bU δv) hK
  simp only [zero_smul, add_zero, one_smul, s.grad_eq_zero_of_isMinimizer D U C.hn hmU,
    zero_dotProduct] at ht2
  rw [h1, hJx, hJb] at ht2
  have hsecond : q / 2 - (20 * s.ω * ε + s.M3 B κ * nd) * sqNorm δv / 2 ≤ Θ := by
    simp only [Θ]; linarith
  -- `Q̂ ≤ q`
  have hHs := s.hess_transpose D U bU
  have hpos : ∀ x, s.lamMinus ε₀ B * sqNorm x ≤ x ⬝ᵥ (s.hess D U bU *ᵥ x) :=
    fun x ↦ (C.hessB hU (by linarith) x).1
  have hQq : rD S bU ⬝ᵥ (omitCurv (fun j : U ↦ (j : Fin p) ∉ S) (s.hess D U bU) *ᵥ rD S bU) ≤ q
      := by
    have := omitCurv_le_quad (fun j : U ↦ (j : Fin p) ∉ S) hHs hlm hpos (rD S bU) (-δv)
      (fun j ↦ by
        simp only [δv, xS, Pi.neg_apply, Pi.sub_apply, pad_not_mem _ _ j.2, rD]
        ring)
    rwa [quad_neg] at this
  have hQ0 : 0 ≤ rD S bU ⬝ᵥ (omitCurv (fun j : U ↦ (j : Fin p) ∉ S) (s.hess D U bU) *ᵥ
      rD S bU) := by
    obtain ⟨z, -, hz⟩ := exists_quad_eq_omitCurv (fun j : U ↦ (j : Fin p) ∉ S) hHs hlm hpos
      (rD S bU)
    rw [← hz]; exact le_trans (mul_nonneg hlm.le (sqNorm_nonneg z)) (hpos z)
  set Q := rD S bU ⬝ᵥ (omitCurv (fun j : U ↦ (j : Fin p) ∉ S) (s.hess D U bU) *ᵥ rD S bU)
  -- `‖δ‖ ≤ (2Θ/λ₋)^{1/2}`
  have hΘ0 : 0 ≤ Θ := le_trans (mul_nonneg (by linarith) (sqNorm_nonneg _)) hfirst
  have hnd : nd ≤ √(2 * Θ / s.lamMinus ε₀ B) := by
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hlm]; linarith
  set c := 20 * s.ω * ε + s.M3 B κ * √(2 * Θ / s.lamMinus ε₀ B)
  have hc1 : 20 * s.ω * ε + s.M3 B κ * nd ≤ c := by
    have := mul_le_mul_of_nonneg_left hnd hM3; linarith
  have hq : s.lamMinus ε₀ B * sqNorm δv ≤ q := hpos δv
  have hcq : (20 * s.ω * ε + s.M3 B κ * nd) * sqNorm δv ≤ c / s.lamMinus ε₀ B * q := by
    have h0 : 0 ≤ 20 * s.ω * ε + s.M3 B κ * nd := by positivity
    calc (20 * s.ω * ε + s.M3 B κ * nd) * sqNorm δv ≤ c * sqNorm δv :=
          mul_le_mul_of_nonneg_right hc1 (sqNorm_nonneg _)
      _ ≤ c * (q / s.lamMinus ε₀ B) := by
          refine mul_le_mul_of_nonneg_left ?_ (h0.trans hc1)
          rw [le_div_iff₀ hlm]; linarith
      _ = c / s.lamMinus ε₀ B * q := by ring
  have hmain : 1 / 2 * (1 - c / s.lamMinus ε₀ B) * q ≤ Θ := by nlinarith
  by_cases hf : 0 ≤ 1 - c / s.lamMinus ε₀ B
  · calc 1 / 2 * (1 - c / s.lamMinus ε₀ B) * Q ≤ 1 / 2 * (1 - c / s.lamMinus ε₀ B) * q :=
          mul_le_mul_of_nonneg_left hQq (by positivity)
      _ ≤ Θ := hmain
  · have : 1 / 2 * (1 - c / s.lamMinus ε₀ B) * Q ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hQ0
    linarith

set_option maxHeartbeats 1000000 in
/-- The Schur bound (b): `{({∇²J_U(b̂_U)}⁻¹)_{OO}}⁻¹ ⪰ f₁{({∇²E₀[J_U](β⋆, 0_A)}⁻¹)_{OO}}⁻¹`,
`f₁ = (1 + λ₊ε^∪/λ₋²)⁻¹`, `ε^∪ = 10ωε + M₃(ε_b + (2γ_max/λ₋)^{1/2})`, `U = S₀ ∪ A`. -/
theorem schur {A O : Finset (Fin p)} (hA : A ⊆ θ.suppᶜ) (hAs : A.card ≤ sbar) :
    ∀ w : {j : (θ.supp ∪ A : Finset (Fin p)) // (j : Fin p) ∈ O} → ℝ,
      (1 + s.lamPlus B κ * (10 * s.ω * ε + s.M3 B κ * (s.epsBx θ κ B ε₀ (Real.log n) +
        √(2 * gmax / s.lamMinus ε₀ B))) / s.lamMinus ε₀ B ^ 2)⁻¹ *
        (w ⬝ᵥ (s.omissionCurv θ O A *ᵥ w)) ≤
      w ⬝ᵥ (omitCurv (fun j : (θ.supp ∪ A : Finset (Fin p)) ↦ (j : Fin p) ∈ O)
        (s.hess (s.data θ ω) (θ.supp ∪ A) (s.bhat (s.data θ ω) (θ.supp ∪ A))) *ᵥ w) := by
  set D := s.data θ ω
  set U := θ.supp ∪ A
  have hSU : θ.supp ⊆ U := Finset.subset_union_left
  have hU : U ∈ θ.calU sbar := osum_mem_calU θ hAs
  obtain ⟨hmU, -, hdU, -⟩ := C.bhat_spec hU
  have hlm := C.lm_pos
  have hr := C.r_pos
  have hM3 := C.M3_nonneg
  have hω := s.ω_pos
  have hε := C.eps_nonneg
  have g := C.geo
  set bU := s.bhat D U
  set H := s.hess D U bU
  set H' := s.popHess θ U (pad U (s.betaStar θ))
  have hH : Hᵀ = H := s.hess_transpose D U bU
  have hH' : H'ᵀ = H' := s.popHess_transpose θ U _
  have hpos : ∀ x, s.lamMinus ε₀ B * sqNorm x ≤ x ⬝ᵥ (H *ᵥ x) :=
    fun x ↦ (C.hessB hU (by linarith) x).1
  obtain ⟨-, ⟨hlam, -⟩, -⟩ := s.identification θ g.hn g.hB g.hκ g.hδ0 g.hδ g.hD1 g.hr g.hε g.hD2
  have hlam2 : s.lamMinus ε₀ B ≤ s.lamD θ B κ δ r := by
    refine le_trans ?_ hlam
    unfold lamMinus
    have : 0 ≤ ε₀ * (s.α * s.τx ^ 2) := by have := g.hε; have := s.α_pos; positivity
    rw [show ε₀ * s.α * s.τx ^ 2 = ε₀ * (s.α * s.τx ^ 2) by ring]
    exact div_le_div_of_nonneg_left this (by positivity) (by nlinarith [sq_nonneg B])
  have hpos' : ∀ x, s.lamMinus ε₀ B * sqNorm x ≤ x ⬝ᵥ (H' *ᵥ x) := fun x ↦
    le_trans (mul_le_mul_of_nonneg_right hlam2 (sqNorm_nonneg x))
      (s.hess_pad_bounds θ g.hn g.hB g.hκ g.hδ0 g.hδ g.hD1 g.hr g.hε g.hD2 hU x).1
  -- `‖b̂_U - (β⋆, 0)‖ ≤ ε_b + (2γ_max/λ₋)^{1/2}`
  have hstep := C.step hAs
  have hγ := (C.gamma hA hAs).2
  set b0 := s.bhat D θ.supp
  have hδ2 : sqNorm (bU - pad U b0) ≤ 2 * gmax / s.lamMinus ε₀ B := by
    rw [le_div_iff₀ hlm]; linarith
  have hδn : √(sqNorm (bU - pad U b0)) ≤ √(2 * gmax / s.lamMinus ε₀ B) := Real.sqrt_le_sqrt hδ2
  have hfit := (fit_fixed g C.base C.epsb).1
  have hdist : √(sqNorm (bU - pad U (s.betaStar θ))) ≤
      s.epsBx θ κ B ε₀ (Real.log n) + √(2 * gmax / s.lamMinus ε₀ B) := by
    have e : bU - pad U (s.betaStar θ) = (bU - pad U b0) + pad U (b0 - s.betaStar θ) := by
      rw [pad_sub]; abel
    rw [e]
    refine (sqrt_sqNorm_add_le _ _).trans ?_
    rw [sqNorm_pad hSU]
    linarith
  set εU := 10 * s.ω * ε + s.M3 B κ * (s.epsBx θ κ B ε₀ (Real.log n) +
    √(2 * gmax / s.lamMinus ε₀ B))
  have hεU : 0 ≤ εU := by
    have : 0 ≤ s.epsBx θ κ B ε₀ (Real.log n) := (Real.sqrt_nonneg _).trans hfit
    positivity
  have hop : opNormRect (H - H') ≤ εU := by
    refine opNormRect_le _ hεU fun x y hx hy ↦ ?_
    rw [sub_mulVec, dotProduct_sub]
    have h := C.hpop hU bU (pad U (s.betaStar θ)) x y
    rw [hx, hy, Real.sqrt_one, mul_one, mul_one] at h
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_left hdist hM3
    linarith
  intro w
  have hp := omitCurv_perturb (fun j : U ↦ (j : Fin p) ∈ O) hH hlm hpos hH' hpos' C.lm_le_lp hop w
  exact hp.2.trans hp.1

/-- (O1)-(O3) of Definition `appA:def:O` hold on the control event for every `U ∈ 𝒰`, with
center `β_{0,U}`, radius `r`, `λ₋, λ₊, M₃`, `B̄ = B + r`, `C_y = 2 + (τ_x² + κ)B²`,
`Θ_min = ½ε₀Δᵐ` and `b̂_U`. -/
theorem omitHyp {U : Finset (Fin p)} (hU : U ∈ θ.calU sbar) :
    s.OmitHyp (s.data θ ω) U (restr U θ.β0) r (s.lamMinus ε₀ B) (s.lamPlus B κ) (s.M3 B κ)
      (B + r) (2 + (s.τx ^ 2 + κ) * B ^ 2) (ε₀ * s.DeltaM B r / 2) (s.bhat (s.data θ ω) U) := by
  set D := s.data θ ω
  obtain ⟨hmU, huU, hdU, hbU⟩ := C.bhat_spec hU
  have g := C.geo
  have hY := C.reg.1
  refine ⟨hmU, huU, hdU, hbU, fun b hb z ↦ C.hessB hU hb z,
    fun b hb ↦ ((C.reg.2 U hU).2.1 b hb).2, fun b hb ↦ ?_, ?_, fun z ↦ ?_⟩
  · have := (C.reg.2 U hU).2.2.1 b hb
    rwa [(s.isMinimizer_iff D _ _).1 hmU] at this
  · calc sqNorm D.Y ≤ (2 + (s.τx ^ 2 + κ) * B ^ 2) * (n * s.σ ^ 2) := hY
      _ = (2 + (s.τx ^ 2 + κ) * B ^ 2) * n * s.σ ^ 2 := by ring
  · -- `zᵀH_Uz ≤ λ₊‖z‖²`
    have hω := s.ω_pos
    have hα := s.α_pos
    have hε := C.eps_nonneg
    set Δ := s.H D U - s.popH θ U
    have hΔ : opNormSym Δ ≤ s.ω * ε := by
      have := ((C.base U hU U (subset_refl U)).2.2.2).trans (g.htol U hU)
      rw [inv_mul_le_iff₀ hω] at this; exact this
    have hΔs : Δᵀ = Δ := by simp only [Δ, transpose_sub, s.H_transpose, s.popH_transpose]
    have hb := abs_bilin_le_opNormSym hΔs z z
    have hzz : √(sqNorm z) * √(sqNorm z) = sqNorm z := Real.mul_self_sqrt (sqNorm_nonneg z)
    rw [mul_assoc, hzz] at hb
    have hG := (g.hD1 U hU (extZero z) fun j hj ↦ extZero_of_not_mem z hj).2
    rw [sqNorm_extZero] at hG
    have hpop : z ⬝ᵥ (s.popH θ U *ᵥ z) = s.α ^ 2 * (extZero z ⬝ᵥ (θ.G s *ᵥ extZero z)) +
        s.α ^ 2 * s.τz ^ 2 * sqNorm z := by
      simp only [popH, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_smul,
        dotProduct_add, smul_eq_mul, Truth.Gblk, dot_submatrix_mulVec, sqNorm_eq_dot]
      ring
    have hsplit : z ⬝ᵥ (s.H D U *ᵥ z) = z ⬝ᵥ (s.popH θ U *ᵥ z) + z ⬝ᵥ (Δ *ᵥ z) := by
      rw [← dotProduct_add, ← add_mulVec]; simp only [Δ, add_sub_cancel]
    have hατ : s.α ^ 2 * (s.τx ^ 2 + s.τz ^ 2) = s.α * s.τx ^ 2 := by
      have : s.α * (s.τx ^ 2 + s.τz ^ 2) = s.τx ^ 2 := by
        unfold α; field_simp [s.denom_pos.ne']
      rw [sq, mul_assoc, this]
    have hlp : s.α ^ 2 * (s.τx ^ 2 + κ + s.τz ^ 2) + s.ω * ε ≤ s.lamPlus B κ := by
      have h10 := g.h10
      have hB := C.B_nonneg
      have hκ := g.hκ
      unfold lamPlus
      have hm := s.matchedC1_nonneg B
      have h5 : s.α ^ 2 * κ ≤ κ * (s.α + 2 * s.ω * (B + 1) * (B + s.α * (B + 1))) ^ 2 := by
        have : s.α ≤ s.α + 2 * s.ω * (B + 1) * (B + s.α * (B + 1)) := by
          have : 0 ≤ 2 * s.ω * (B + 1) * (B + s.α * (B + 1)) := by positivity
          linarith
        have := pow_le_pow_left₀ hα.le this 2
        nlinarith
      have h6 : 0 ≤ s.ω * s.τx ^ 2 * (B + s.α * (B + 1)) ^ 2 := by positivity
      have h7 : 0 ≤ 1 / (s.σ ^ 2 * s.τβ ^ 2) := by
        have := s.σ_pos; have := s.τβ_pos; positivity
      have h8 : 0 ≤ 2 * s.ω ^ 2 * B ^ 2 := by positivity
      nlinarith
    rw [hsplit, hpop]
    have h1 := mul_le_mul_of_nonneg_left hG (sq_nonneg s.α)
    have h2 := mul_le_mul_of_nonneg_right hΔ (sqNorm_nonneg z)
    have h3 := le_abs_self (z ⬝ᵥ (Δ *ᵥ z))
    have h4 : (s.α ^ 2 * (s.τx ^ 2 + κ + s.τz ^ 2) + s.ω * ε) * sqNorm z ≤
        s.lamPlus B κ * sqNorm z := mul_le_mul_of_nonneg_right hlp (sqNorm_nonneg z)
    nlinarith

end OsumCtx

end Scales

end BayesEIVR
