import BayesEIVR.AppD.SuperAux2

/-!
# Pure supermodels: the comparison with the Laplace values

Paper: Appendix D (`app:supermodels`), proof of Theorem `appD:thm:super`, second case
(`γ_A > C₁ε²`), display `appD:eq:loss`: on the regularity event the log-odds of `U = S₀ ∪ A`
against `S₀` are bounded by comparing `m_U` and `m_{S₀}` with their Laplace values
(Lemmas `appA:lem:compare`, `appA:lem:layered-rate`, `appA:lem:jensen`, `appA:lem:det`) and the
shared block by display `appD:eq:shared` (`supShared`).

The constant `C₂` of `appD:eq:loss` is the explicit `supLossC`; the bound
`a_{S₀} ≤ (2ω² + 4ω/(σ²τ_β²))(B + r)²/K`, `K = ½ε₀ατ_x²`, on the rank-one term of `S₀` is
`supAS_le`. The proof uses `16|S₀| ≤ nλ₋r²` for the Jensen radius (the paper's "for all large
`n`"); the theorem `appD:thm:super` derives it from `n ≥ c₁|U|/ε²`.
-/

open Matrix

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ}

/-- The bound `(2ω² + 4ω/(σ²τ_β²))(B + r)²/K`, `K = ½ε₀ατ_x²`, on the rank-one term `a_{S₀}` of
Lemma `appA:lem:det` (proof of display `appD:eq:loss`). -/
noncomputable def supAbound (B r ε₀ : ℝ) : ℝ :=
  (2 * s.ω ^ 2 + 4 * s.ω / (s.σ ^ 2 * s.τβ ^ 2)) * (B + r) ^ 2 / (ε₀ * s.α * s.τx ^ 2 / 2)

/-- The constant `C₂` of display `appD:eq:loss`:
`max{2.21 + 2 log 2 + ¼ + ½ log(1 + a̅), 5/4 + M4reg/(4λ₋²)}`. -/
noncomputable def supLossC (B κ r ε₀ : ℝ) : ℝ :=
  max (2.21 + 2 * Real.log 2 + 1 / 4 + Real.log (1 + s.supAbound B r ε₀) / 2)
    (5 / 4 + s.M4reg B κ r / (4 * s.lamMinus ε₀ B ^ 2))

lemma supAbound_nonneg {B r ε₀ : ℝ} (hε : 0 < ε₀) : 0 ≤ s.supAbound B r ε₀ := by
  have := s.ω_pos; have := s.σ_pos; have := s.τβ_pos; have := s.α_pos; have := s.τx_pos
  unfold supAbound; positivity

lemma supLossC_pos {B κ r ε₀ : ℝ} (hε : 0 < ε₀) : 0 < s.supLossC B κ r ε₀ := by
  have := s.supAbound_nonneg (B := B) (r := r) hε
  have : 0 ≤ Real.log (1 + s.supAbound B r ε₀) := Real.log_nonneg (by linarith)
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold supLossC
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- `T^{lay}_S ≥ 0`. -/
lemma supTlay_nonneg (D : Data n p) (S : Finset (Fin p)) [Nonempty S] (hn : 0 < n)
    {bh : S → ℝ} (hbh : s.IsMinimizer D S bh) (hpd : (s.Hk D S (s.κ D S bh)).PosDef) :
    0 ≤ s.Tlay D S bh := by
  have hN := s.Ntilde_pos D S hn hbh hpd
  have := ballVol_pos S.card
  unfold Tlay
  refine div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le this.le)
    (le_max_left _ _)) (mul_nonneg (Real.exp_pos _).le (by positivity))) hN.le

/-- The rank-one term of `appA:lem:det` is bounded: `a_S ≤ a̅` when `H_S + κ_S(b̂)I ⪰ ½ε₀ατ_x²I`
and `‖b̂‖ ≤ B + r`. -/
lemma supAS_le (D : Data n p) (S : Finset (Fin p)) (hn : 0 < n) {B r ε₀ : ℝ} (hε : 0 < ε₀)
    {bh : S → ℝ} (hK : ∀ k : S → ℝ, ε₀ * s.α * s.τx ^ 2 / 2 * sqNorm k ≤
      k ⬝ᵥ (s.Hk D S (s.κ D S bh) *ᵥ k)) (hb : √(sqNorm bh) ≤ B + r) :
    s.aS D S bh ≤ s.supAbound B r ε₀ := by
  have hω := s.ω_pos; have hσ := s.σ_pos; have hτ := s.τβ_pos
  have hα := s.α_pos; have hτx := s.τx_pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK0 : 0 < ε₀ * s.α * s.τx ^ 2 / 2 := by positivity
  have hT := s.Hk_transpose D S (s.κ D S bh)
  have hq0 := inv_psd hT hK0 hK bh
  have hq := quad_inv_le hK0 hK (isUnit_det_of_pd hT hK0 hK) bh
  have hB : sqNorm bh ≤ (B + r) ^ 2 :=
    (sqNorm_le_sq_iff ((Real.sqrt_nonneg _).trans hb)).mpr hb
  have hv := s.one_le_v bh
  have hc1 : 2 * s.ω ^ 2 / s.v bh ≤ 2 * s.ω ^ 2 :=
    div_le_self (by positivity) hv
  have hc2 : 4 * s.ω / (n * s.σ ^ 2 * s.τβ ^ 2) ≤ 4 * s.ω / (s.σ ^ 2 * s.τβ ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hn'
  have hq' : bh ⬝ᵥ ((s.Hk D S (s.κ D S bh))⁻¹ *ᵥ bh) ≤ (B + r) ^ 2 / (ε₀ * s.α * s.τx ^ 2 / 2) :=
    hq.trans (div_le_div_of_nonneg_right hB hK0.le)
  have e : s.supAbound B r ε₀ = (2 * s.ω ^ 2 + 4 * s.ω / (s.σ ^ 2 * s.τβ ^ 2)) *
      ((B + r) ^ 2 / (ε₀ * s.α * s.τx ^ 2 / 2)) := by
    unfold supAbound; ring
  rw [e]
  unfold aS
  exact mul_le_mul (add_le_add hc1 hc2) hq' hq0 (by positivity)

/-- Young's inequality for display `appD:eq:shared`: if `4C₃|S₀| ≤ εn`, then
`C₃|S₀|(γ^{1/2} + γ) ≤ (ε/2) nγ + C₃²|S₀|²/(εn)`. -/
lemma supYoung {C k ε γ N : ℝ} (hε : 0 < ε) (hN : 0 < N) (hγ : 0 ≤ γ)
    (h4 : 4 * C * k ≤ ε * N) :
    C * k * (√γ + γ) ≤ ε / 2 * (N * γ) + C ^ 2 * k ^ 2 / (ε * N) := by
  have hs := Real.sq_sqrt hγ
  have hs0 := Real.sqrt_nonneg γ
  have hεN : 0 < ε * N := by positivity
  have h1 : C * k * √γ ≤ ε / 4 * (N * γ) + C ^ 2 * k ^ 2 / (ε * N) := by
    have key : 0 ≤ (ε * N * √γ - 2 * C * k) ^ 2 := sq_nonneg _
    have h1' : C * k * √γ - ε / 4 * (N * γ) ≤ C ^ 2 * k ^ 2 / (ε * N) := by
      rw [le_div_iff₀ hεN]
      set t := √γ
      rw [← hs]
      nlinarith [key]
    linarith
  have h2 : C * k * γ ≤ ε / 4 * (N * γ) := by
    have := mul_le_mul_of_nonneg_right h4 hγ
    nlinarith
  nlinarith

/-- `u/(2√n) ≤ ¼ + u²/(4n)` for `n > 0`. -/
lemma supSqrtBound {u N : ℝ} (hN : 0 < N) : u / (2 * √N) ≤ 1 / 4 + u ^ 2 / (4 * N) := by
  have hs : 0 < √N := Real.sqrt_pos.mpr hN
  have hs2 : √N ^ 2 = N := Real.sq_sqrt hN.le
  set t := √N
  rw [← hs2, div_le_iff₀ (by positivity)]
  have e : (1 / 4 + u ^ 2 / (4 * t ^ 2)) * (2 * t) = t / 2 + u ^ 2 / (2 * t) := by
    field_simp; ring
  rw [e]
  have h : 0 ≤ (u - t) ^ 2 / (2 * t) := by positivity
  have e2 : (u - t) ^ 2 / (2 * t) = u ^ 2 / (2 * t) - u + t / 2 := by field_simp; ring
  linarith

/-- The Jensen remainder: `M k(k + 2)/(12nL²) ≤ (M/(4λ²)) k²/n` for `k ≥ 1`, `0 < λ ≤ L`. -/
lemma supJensenArith {M k N lm L : ℝ} (hM : 0 ≤ M) (hk : 1 ≤ k) (hN : 0 < N) (hlm : 0 < lm)
    (hL : lm ≤ L) : M * k * (k + 2) / (12 * N * L ^ 2) ≤ M / (4 * lm ^ 2) * (k ^ 2 / N) := by
  have hL0 : 0 < L := lt_of_lt_of_le hlm hL
  have h1 : lm ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlm.le hL 2
  rw [div_le_iff₀ (by positivity)]
  have e : M / (4 * lm ^ 2) * (k ^ 2 / N) * (12 * N * L ^ 2)
      = 3 * M * k ^ 2 * (L ^ 2 / lm ^ 2) := by
    field_simp; ring
  rw [e]
  have h2 : 1 ≤ L ^ 2 / lm ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  have h3 : M * k * (k + 2) ≤ 3 * M * k ^ 2 := by
    have : k + 2 ≤ 3 * k := by linarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hM (by linarith : (0 : ℝ) ≤ k))
    nlinarith
  calc M * k * (k + 2) ≤ 3 * M * k ^ 2 := h3
    _ = 3 * M * k ^ 2 * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by have := sq_nonneg k; positivity)

/-- The Jensen radius: `4k/(nL) ≤ (r/2)²` when `16k ≤ nλr²` and `0 < λ ≤ L`. -/
lemma supJensenRadius {k N lm L r : ℝ} (hk : 0 ≤ k) (hN : 0 < N) (hlm : 0 < lm) (hL : lm ≤ L)
    (h : 16 * k ≤ N * lm * r ^ 2) : 4 * k / (N * L) ≤ (r / 2) ^ 2 := by
  have h1 : 4 * k / (N * L) ≤ 4 * k / (N * lm) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hL hN.le)
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The constant part of display `appD:eq:loss`:
`(5/4)|U|²/n + (M4reg/(4λ₋²))|S₀|²/n ≤ C₂(|S₀|² + |U|²)/n` when `C₂ ≥ 5/4 + M4reg/(4λ₋²)`. -/
lemma supFracArith {u k N M lm C : ℝ} (hN : 0 < N) (hM : 0 ≤ M) (hlm : 0 < lm)
    (hC : 5 / 4 + M / (4 * lm ^ 2) ≤ C) :
    5 / 4 * (u ^ 2 / N) + M / (4 * lm ^ 2) * (k ^ 2 / N) ≤ C * ((k ^ 2 + u ^ 2) / N) := by
  have hu : 0 ≤ u ^ 2 / N := by positivity
  have hk : 0 ≤ k ^ 2 / N := by positivity
  have hm : 0 ≤ M / (4 * lm ^ 2) := by positivity
  have e : C * ((k ^ 2 + u ^ 2) / N) = C * (u ^ 2 / N) + C * (k ^ 2 / N) := by ring
  rw [e]
  have h1 : 5 / 4 * (u ^ 2 / N) ≤ C * (u ^ 2 / N) :=
    mul_le_mul_of_nonneg_right (by linarith) hu
  have h2 : M / (4 * lm ^ 2) * (k ^ 2 / N) ≤ C * (k ^ 2 / N) :=
    mul_le_mul_of_nonneg_right (by linarith) hk
  linarith

set_option maxHeartbeats 800000 in
-- one long chain of estimates
/-- Display `appD:eq:loss` together with `appD:eq:shared` (proof of Theorem `appD:thm:super`, second
case): on the regularity event, for `A` disjoint from `S₀ ≠ ∅`, `A ≠ ∅`, `U = S₀ ∪ A ∈ 𝒰`,
`16|S₀| ≤ nλ₋r²` and `4C₃|S₀| ≤ εn`, and for any class `𝒞 ∋ S₀, U`,
`log{Π(U)/Π(S₀)} ≤ -|A|Λ - (|A|/2) log n + (|A|/2) log(2π) + (|A|/2) log{(1 + ω(B + r)²)/K}
+ (1 + ε/2)nγ_A + C₂{1 + (|S₀|² + |U|²)/n} + C₃²|S₀|²/(εn)`, `K = ½ε₀ατ_x²`.

Status: proved. -/
theorem supLarge (hn : 0 < n) {θ : Truth n p} {sbar : ℕ} {B κ ε₀ r : ℝ} {D : Data n p}
    (hR : s.RegEvent θ sbar B κ ε₀ r D) {A : Finset (Fin p)} (hA : Disjoint A θ.supp)
    (hS0ne : θ.supp.Nonempty) (hU : θ.supp ∪ A ∈ θ.calU sbar)
    (hS0 : θ.supp ∈ θ.calU sbar) (hr : 0 < r) (hε₀ : 0 < ε₀) (hM4 : 0 ≤ s.M4reg B κ r)
    {ε : ℝ} (hε : 0 < ε)
    (hsize : 16 * (θ.supp.card : ℝ) ≤ n * s.lamMinus ε₀ B * r ^ 2)
    (hC3 : 4 * s.supSharedC B r ε₀ * θ.supp.card ≤ ε * n)
    (πn : ℝ) {𝒞 : Finset (Finset (Fin p))} (h0 : θ.supp ∈ 𝒞) (hU𝒞 : θ.supp ∪ A ∈ 𝒞) :
    Real.log (s.posterior D πn 𝒞 (θ.supp ∪ A) / s.posterior D πn 𝒞 θ.supp) ≤
      -(A.card : ℝ) * s.Λ πn - A.card / 2 * Real.log n + A.card / 2 * Real.log (2 * Real.pi)
        + A.card / 2 * Real.log ((1 + s.ω * (B + r) ^ 2) / (ε₀ * s.α * s.τx ^ 2 / 2))
        + (1 + ε / 2) * (n * (s.minJ D θ.supp - s.minJ D (θ.supp ∪ A)))
        + s.supLossC B κ r ε₀ * (1 + ((θ.supp.card : ℝ) ^ 2 + (θ.supp ∪ A).card ^ 2) / n)
        + s.supSharedC B r ε₀ ^ 2 * (θ.supp.card : ℝ) ^ 2 / (ε * n) := by
  set S0 := θ.supp with hS0def
  set U := S0 ∪ A with hUdef
  have hsub : S0 ⊆ U := Finset.subset_union_left
  have hcardU : U.card = S0.card + A.card := Finset.card_union_of_disjoint hA.symm
  have : Nonempty S0 := ⟨⟨hS0ne.choose, hS0ne.choose_spec⟩⟩
  have : Nonempty U := ⟨⟨hS0ne.choose, hsub hS0ne.choose_spec⟩⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hω := s.ω_pos; have hσ := s.σ_pos; have hτ := s.τβ_pos
  have hα := s.α_pos; have hτx := s.τx_pos
  have hpi := Real.pi_pos
  have hlm := s.lamMinus_pos hε₀ B
  set lm := s.lamMinus ε₀ B with hlmdef
  set K := ε₀ * s.α * s.τx ^ 2 / 2 with hKdef
  have hK : 0 < K := by positivity
  have hshared := s.supShared hn hR hsub hU hS0 hr hε₀ hM4
  obtain ⟨hY, hall⟩ := hR
  obtain ⟨⟨hmin0, -, hd0, hb0, -⟩, -, -, hiv0, hv0, -⟩ := hall S0 hS0
  obtain ⟨⟨hminU, -, -, -, hvU⟩, -, -, hivU, -, hTU⟩ := hall U hU
  set b0 := s.bhat D S0
  set bU := s.bhat D U
  set γ := s.minJ D S0 - s.minJ D U with hγdef
  have hγ0 : 0 ≤ γ := NestedHyp.gamma_nonneg hsub
  -- positive definiteness
  have hpd : ∀ (T : Finset (Fin p)) (b : T → ℝ), (∀ k : T → ℝ, K * sqNorm k ≤
      k ⬝ᵥ (s.Hk D T (s.κ D T b) *ᵥ k)) → (s.Hk D T (s.κ D T b)).PosDef := by
    intro T b h
    rw [posDef_iff_quad (s.Hk_transpose D T _)]
    intro x hx
    have h1 := h x; have h2 := sqNorm_pos hx
    nlinarith only [h1, h2, hK]
  have hpd0 := hpd S0 b0 fun k ↦ (hiv0 k).1
  have hpdU := hpd U bU fun k ↦ (hivU k).1
  -- the Hessian of `S₀` at its minimizer
  have hQ : ∀ x : S0 → ℝ, lm * sqNorm x ≤ x ⬝ᵥ (s.hess D S0 b0 *ᵥ x) := fun x ↦
    (s.supHess_bounds hn ⟨hY, hall⟩ hS0 (by linarith) x).1
  have hQpd : (s.hess D S0 b0).PosDef := by
    rw [posDef_iff_quad (s.hess_transpose D S0 _)]
    intro x hx
    have h1 := hQ x; have h2 := sqNorm_pos hx
    nlinarith only [h1, h2, hlm]
  have hlmin : lm ≤ lamMin (s.hess D S0 b0) := le_lamMin hQ
  -- comparison identity
  have hcomp := s.compare D hn πn hU𝒞 h0
  -- Laplace upper bound for `U`
  have hlay := s.layered_rate D U hn hminU hpdU
  have hmU := (s.m_pos_and_le D U hn).1
  have hm0 := (s.m_pos_and_le D S0 hn).1
  have hNU := s.Ntilde_pos D U hn hminU hpdU
  have hN0 := s.Ntilde_pos D S0 hn hmin0 hpd0
  have heU : 0 < Real.exp (n * s.minJ D U) * s.m D U := by positivity
  have he0 : 0 < Real.exp (n * s.minJ D S0) * s.m D S0 := by positivity
  rw [Real.log_div heU.ne' hNU.ne'] at hlay
  have hT0 := s.supTlay_nonneg D U hn hminU hpdU
  have hTlog : Real.log (1 + s.Tlay D U bU) ≤ Real.log 2 :=
    Real.log_le_log (by linarith) (by linarith)
  have hsq := supSqrtBound (u := (U.card : ℝ)) hn'
  -- Jensen lower bound for `S₀`
  have hjen := s.jensen_lower D S0 hn hmin0 hQpd hM4 fun b e he hb ↦ by
    have hb' : √(sqNorm (b - b0)) ≤ r / 2 := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ r / 2)]
      exact Real.sqrt_le_sqrt (hb.trans
        (supJensenRadius (Nat.cast_nonneg _) hn' hlm hlmin hsize))
    exact (le_abs_self _).trans (hv0 b hb' e he).1
  rw [Real.log_div hN0.ne' he0.ne'] at hjen
  have hS1 : (1 : ℝ) ≤ S0.card := by exact_mod_cast Finset.card_pos.mpr hS0ne
  have hjen2 := supJensenArith hM4 hS1 hn' hlm hlmin
  -- determinant comparison
  obtain ⟨-, hid, -, -, hdetb, -⟩ := s.detcomp D hn hsub hminU hmin0 hpdU hpd0
  have hAc : ((U.card - S0.card : ℕ) : ℝ) = A.card := by
    rw [hcardU, Nat.add_sub_cancel_left]
  rw [hAc] at hid hdetb
  have hlamU : K ≤ lamMin (s.H D U) + s.κ D U bU := by
    have : K - s.κ D U bU ≤ lamMin (s.H D U) := by
      refine le_lamMin fun x ↦ ?_
      have h1 : K * sqNorm x ≤ x ⬝ᵥ (s.Hk D U (s.κ D U bU) *ᵥ x) := (hivU x).1
      rw [Hk_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, ← sqNorm_eq_dot] at h1
      rw [sub_mul]; linarith only [h1]
    linarith only [this]
  have hdet2 : -((A.card : ℝ) / 2 * Real.log (lamMin (s.H D U) + s.κ D U bU))
      ≤ -((A.card : ℝ) / 2 * Real.log K) := by
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log hK hlamU)
      (by positivity : (0 : ℝ) ≤ A.card / 2)
    linarith only [h1]
  have hvlog' : (A.card : ℝ) / 2 * Real.log (s.v bU)
      ≤ A.card / 2 * Real.log (1 + s.ω * (B + r) ^ 2) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (s.v_pos _) hvU) (by positivity)
  -- the rank-one terms
  have ha0 := s.aS_nonneg_of_posDef D S0 hn hpd0
  have haU := s.aS_nonneg_of_posDef D U hn hpdU
  have ha0le := s.supAS_le D S0 hn hε₀ (fun k ↦ (hiv0 k).1) hb0
  have hra : Real.log ((1 + s.aS D S0 b0) / (1 + s.aS D U bU))
      = Real.log (1 + s.aS D S0 b0) - Real.log (1 + s.aS D U bU) :=
    Real.log_div (by linarith) (by linarith)
  rw [hra] at hid
  have halog : Real.log (1 + s.aS D S0 b0) ≤ Real.log (1 + s.supAbound B r ε₀) :=
    Real.log_le_log (by linarith) (by linarith)
  -- the logarithms of the ratio `n/(2π)` and of `(1 + ω(B + r)²)/K`
  have hlog1 : Real.log (n / (2 * Real.pi)) = Real.log n - Real.log (2 * Real.pi) :=
    Real.log_div hn'.ne' (by positivity)
  have hlog2 : Real.log ((1 + s.ω * (B + r) ^ 2) / K)
      = Real.log (1 + s.ω * (B + r) ^ 2) - Real.log K :=
    Real.log_div (by positivity) hK.ne'
  -- Young's inequality for the shared block
  have hY' := supYoung (C := s.supSharedC B r ε₀) (k := S0.card) hε hn' hγ0 hC3
  -- the constant `C₂`
  have hC2a : 2.21 + 2 * Real.log 2 + 1 / 4 + Real.log (1 + s.supAbound B r ε₀) / 2
      ≤ s.supLossC B κ r ε₀ := le_max_left _ _
  have hfrac : 5 / 4 * ((U.card : ℝ) ^ 2 / n) + s.M4reg B κ r / (4 * lm ^ 2) *
      ((S0.card : ℝ) ^ 2 / n) ≤ s.supLossC B κ r ε₀ * (((S0.card : ℝ) ^ 2 + U.card ^ 2) / n) :=
    supFracArith hn' hM4 hlm (le_max_right _ _)
  have hU2 : (U.card : ℝ) ^ 2 / n = 4 * ((U.card : ℝ) ^ 2 / (4 * n)) := by field_simp
  -- assembly
  have hcard' : ((S0.card : ℝ) - U.card) = -(A.card : ℝ) := by
    rw [hcardU]; push_cast; ring
  rw [hcard'] at hcomp
  rw [hcomp]
  have hmJ : s.minJ D U - s.minJ D S0 = -γ := by rw [hγdef]; ring
  rw [hmJ]
  have e1 : (1 + ε / 2) * (n * γ) = n * γ + ε / 2 * (n * γ) := by ring
  have e2 : s.supLossC B κ r ε₀ * (1 + ((S0.card : ℝ) ^ 2 + U.card ^ 2) / n)
      = s.supLossC B κ r ε₀
        + s.supLossC B κ r ε₀ * (((S0.card : ℝ) ^ 2 + U.card ^ 2) / n) := by ring
  rw [e1, e2]
  rw [hlog2]
  rw [hlog1] at hid
  have hshared' : (S0.card : ℝ) / 2 * Real.log (s.v bU / s.v b0)
      + Real.log ((s.Hk D S0 (s.κ D S0 b0)).det / (s.Hk D S0 (s.κ D U bU)).det) / 2
      ≤ s.supSharedC B r ε₀ * S0.card * (√γ + γ) := hshared
  linarith only [hlay, hTlog, hsq, hjen, hjen2, hid, hdetb, hdet2, hvlog', hshared', hY',
    halog, hC2a, hfrac, hU2]

end Scales

end BayesEIVR
