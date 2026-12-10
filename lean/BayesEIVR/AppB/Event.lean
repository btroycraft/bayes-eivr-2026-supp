import BayesEIVR.AppB.Fit
import BayesEIVR.AppA.Upper

/-!
# The regularity event, the realized gain and the control event

Paper: Appendix B, subsections `appB:sec:event` and `appB:sec:gain`: Definition `appB:def:event`
(Regularity event), Proposition `appB:prop:event` (The regularity event), Lemma
`appB:lem:gain-orders` (Order of the realized gain), Definition `appB:def:control` (Control
event) and Lemma `appB:lem:control` (The control event).

- `appB:def:event`: `RegEvent θ s̄ B κ ε₀ r D`, a predicate on the data `D = (Y, Z)` at a fixed `n`,
  with clauses (i)-(vi); (iv) uses `propKC1`, (v) uses `M4reg`, (vi) uses `Tlay`.
- `appB:prop:event`: `Problem.event`. Clause (vi) is `Tlay_le_one` (from `Tlay_le`,
  `R_∞² ≤ (e^{2C_y+4} - 1)/ω`, `|𝔹_{|T|}|(2π)^{-|T|/2} ≤ 1` and `λ_1 ≤ λ_+`) with
  `eventually_sqrt_pow_mul_exp_le` (A2).
- `appB:lem:gain-orders`: the gain `γ_A` is `gain`; the level `x = log(e + log n)` is `gainLevel`
  (`gainLevel_eq`: `= log log(e^e n)`); the `½`-nets are `Truth.gainNet` (at most `5^{|A|}`
  points), the added sets `Truth.addSets`, the levels `z_k` `Truth.gainZ`; the bad set of the
  nets is `gainBad` and the event is `gainEvent` (base event at `x` without `gainBad`). The constant is
  `c₁ = gainC1 = (6/λ₋){α² max(C_F, 0) + 16c₂²c_h² + K₃²}` (`c₂ = dirC2`, `c_h = effC`,
  `K₃ = gainK3`). Fixed-`n` layers: `gainBad_le` (`P(gainBad) ≤ 33e^{-x}`), `effDir_spec`,
  `gain_le_grad`, `gain_net_point`, `gain_arith`, `gain_fixed`; for the problem sequence
  `Problem.gain_orders` (`P(gainEventᶜ) ≤ 105/log n`).
- `appB:def:control`, `appB:lem:control`: `controlEvent`; `Problem.control_a`
  (`P(𝓔_coᶜ) ≤ 177/log n`), `Problem.control_b`, `Problem.control_geometry`,
  `Problem.control_fit`, `Problem.control_fourth_deriv`, and `Problem.control_of_base`.

Conventions and departures.
- "`≲`" is an explicit constant: `72/n` for `𝓔₀ᶜ`, `105/log n` for the gain event, `177/log n` for
  the control event.
- In `appB:def:event`(iii) the separation is stated for `‖b - β_{0,T}‖ > r`, as in the paper.
- The proof of `appB:lem:gain-orders` uses the direction `h = (-B_Aᵀy, y)` with the exact
  population block identity `(∇²E₀[J_U](β⋆, 0_A)h)_{S₀} = 0` (`effDir`); the mean-value remainder
  along `(b̂_{S₀} - β⋆, 0_A)` then replaces the term `(B_A - 𝐇_{A0}𝐇_{00}⁻¹)ζ₀` of
  `appB:eq:scoresplit` and is bounded by the same `C e₀(x){e₀(x) + e_k(x)}`. The empirical
  geometry is used at the level `x` through `GeoHyp.mono_level` (the tolerances increase with the
  level).
- The gain bounds hold on `gainEvent` itself (the paper intersects with `𝓔₀`); `gainEvent` is
  defined at every `n` (the paper needs `n ≥ 5` for `1 ≤ x ≤ log n`, which is absorbed in "for
  all large `n`").
- `appB:lem:control`(b) is split into `control_b` (membership in `𝓔₀`, the transfer bounds, the
  regularity event and the gain bound) and `control_geometry`, `control_fit`,
  `control_fourth_deriv` (the conclusions of `appB:thm:geometry`, `appB:lem:fit`,
  `appB:lem:M4`, restated on `𝓔_co`).
-/

open MeasureTheory Matrix Filter Topology

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-! ### Definition `appB:def:event` -/

/-- Definition `appB:def:event` (Regularity event), as a predicate on the data `D = (Y, Z)` at a
fixed `n`: `‖Y‖² ≤ {2 + (τ_x² + κ)B²}nσ²` and, for every `T ∈ 𝒰`,
(i) `J_T` has the unique global minimizer `b̂_T = bhat D T`, with `‖b̂_T - β_{0,T}‖ ≤ r/2`,
`‖b̂_T‖ ≤ B + r` and `v(b̂_T) ≤ 1 + ω(B + r)²`;
(ii) `λ₋I ⪯ ∇²J_T(b) ⪯ λ_+I` and `‖D³J_T(b)‖_op ≤ M₃` for `‖b - β_{0,T}‖ ≤ r`;
(iii) `J_T(b) - J_T(b̂_T) ≥ ½ε₀Δᵐ` for `‖b - β_{0,T}‖ > r`;
(iv) `½ε₀ατ_x²I ⪯ H_T + κ_T(b̂_T)I ⪯ c₁I` with `c₁ = propKC1` (Proposition `appB:prop:K`);
(v) `|D⁴J_T(b)[h, h, h, h]| ≤ M₄` (`M₄ = M4reg`, Lemma `appB:lem:M4`) for unit `h` and
`‖b - b̂_T‖ ≤ r/2`, for the line derivative `d4J` and the tensor;
(vi) the tail ratio `T^{lay}_T(b̂_T)` of `appA:lem:layered-rate` is at most one.
Loewner bounds are written on quadratic forms, as in `appB:thm:geometry` and `appB:prop:K`. -/
def RegEvent (sbar : ℕ) (B κ ε₀ r : ℝ) (D : Data n p) : Prop :=
  sqNorm D.Y ≤ (2 + (s.τx ^ 2 + κ) * B ^ 2) * (n * s.σ ^ 2) ∧
  ∀ T ∈ θ.calU sbar,
    -- (i)
    (s.IsMinimizer D T (s.bhat D T) ∧ (∀ b', s.IsMinimizer D T b' → b' = s.bhat D T) ∧
      √(sqNorm (s.bhat D T - restr T θ.β0)) ≤ r / 2 ∧ √(sqNorm (s.bhat D T)) ≤ B + r ∧
      s.v (s.bhat D T) ≤ 1 + s.ω * (B + r) ^ 2) ∧
    -- (ii)
    (∀ b : T → ℝ, √(sqNorm (b - restr T θ.β0)) ≤ r →
      (∀ k : T → ℝ, s.lamMinus ε₀ B * sqNorm k ≤ iteratedFDeriv ℝ 2 (s.J D T) b ![k, k] ∧
        iteratedFDeriv ℝ 2 (s.J D T) b ![k, k] ≤ s.lamPlus B κ * sqNorm k) ∧
      OpBound 3 (s.J D T) b (s.M3 B κ)) ∧
    -- (iii)
    (∀ b : T → ℝ, r < √(sqNorm (b - restr T θ.β0)) →
      ε₀ * s.DeltaM B r / 2 ≤ s.J D T b - s.J D T (s.bhat D T)) ∧
    -- (iv)
    (∀ k : T → ℝ, ε₀ * s.α * s.τx ^ 2 / 2 * sqNorm k ≤
        k ⬝ᵥ (s.Hk D T (s.κ D T (s.bhat D T)) *ᵥ k) ∧
      k ⬝ᵥ (s.Hk D T (s.κ D T (s.bhat D T)) *ᵥ k) ≤ s.propKC1 B κ r * sqNorm k) ∧
    -- (v)
    (∀ b : T → ℝ, √(sqNorm (b - s.bhat D T)) ≤ r / 2 → ∀ h : T → ℝ, sqNorm h = 1 →
      |s.d4J D T b h 0| ≤ s.M4reg B κ r ∧
        |iteratedFDeriv ℝ 4 (s.J D T) b (fun _ ↦ h)| ≤ s.M4reg B κ r) ∧
    -- (vi)
    s.Tlay D T (s.bhat D T) ≤ 1

/-! ### The tail ratio -/

/-- The bound on the tail ratio used for clause (vi): if `∇²J_T(b̂) ⪯ λI` with `λ ≥ 0`,
`‖Y‖² ≤ C_y nσ²`, and the two terms `(nλR̄²)^{|T|/2}e^{-(n/2)(log 2 - 1/2)}`,
`R̄² = (e^{2C_y+4} - 1)/ω`, and `(nλσ²τ_β²)^{|T|/2}e^{-n}` are at most `½`, then
`T^{lay}_T(b̂) ≤ 1`. It uses `R_∞² ≤ R̄²` and `|𝔹_{|T|}|(2π)^{-|T|/2} ≤ 1`.

Status: proved. -/
theorem Tlay_le_one (hn : 0 < n) (D : Data n p) (T : Finset (Fin p)) [Nonempty T]
    {bh : T → ℝ} (hbh : s.IsMinimizer D T bh) (hpd : (s.Hk D T (s.κ D T bh)).PosDef)
    {lam Cy : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : ∀ x : T → ℝ, x ⬝ᵥ (s.hess D T bh *ᵥ x) ≤ lam * sqNorm x)
    (hY : sqNorm D.Y ≤ Cy * (n * s.σ ^ 2))
    (h1 : √(n * lam * ((Real.exp (2 * Cy + 4) - 1) / s.ω)) ^ T.card *
      Real.exp (-((Real.log 2 - 1 / 2) / 2 * n)) ≤ 1 / 2)
    (h2 : √(n * lam * (s.σ ^ 2 * s.τβ ^ 2)) ^ T.card * Real.exp (-(1 * n)) ≤ 1 / 2) :
    s.Tlay D T bh ≤ 1 := by
  have hT := s.Tlay_le D T hn hbh hpd
  have hl : lamMax (s.hess D T bh) ≤ lam := lamMax_le hlam
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := s.σ_pos; have hω := s.ω_pos; have hτ := s.τβ_pos
  have hR : s.Rinf D ^ 2 ≤ (Real.exp (2 * Cy + 4) - 1) / s.ω := by
    rw [Rinf_sq]
    gcongr
    have : sqNorm D.Y / (n * s.σ ^ 2) ≤ Cy := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [mul_div_assoc]; linarith
  set k := T.card
  set R2 := (Real.exp (2 * Cy + 4) - 1) / s.ω
  have hR0 : 0 ≤ s.Rinf D ^ 2 := sq_nonneg _
  have hpi : 0 < 2 * Real.pi := by positivity
  have hb : ballVol k ≤ √(2 * Real.pi) ^ k := by
    have := ballVol_le_two_pi_rpow k
    rwa [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpi.le,
      show (1 / 2 : ℝ) * k = k / 2 by ring]
  have e1 : ballVol k * √(n * lamMax (s.hess D T bh) * s.Rinf D ^ 2 / (2 * Real.pi)) ^ k ≤
      √(n * lam * R2) ^ k := by
    have hq : n * lamMax (s.hess D T bh) * s.Rinf D ^ 2 ≤ n * lam * R2 := by
      have := mul_le_mul_of_nonneg_left hl hn'.le
      have h3 := mul_le_mul_of_nonneg_right this hR0
      have h4 := mul_le_mul_of_nonneg_left hR (mul_nonneg hn'.le hlam0)
      linarith
    calc ballVol k * √(n * lamMax (s.hess D T bh) * s.Rinf D ^ 2 / (2 * Real.pi)) ^ k
        ≤ √(2 * Real.pi) ^ k * √(n * lam * R2 / (2 * Real.pi)) ^ k := by
          gcongr
      _ = √(n * lam * R2) ^ k := by
          rw [← mul_pow, ← Real.sqrt_mul hpi.le]
          congr 2
          field_simp
  have e2 : √(n * lamMax (s.hess D T bh) * (s.σ ^ 2 * s.τβ ^ 2)) ^ k ≤
      √(n * lam * (s.σ ^ 2 * s.τβ ^ 2)) ^ k := by
    gcongr
  have ex1 : Real.exp (-(n / 2 * (Real.log 2 - 1 / 2))) =
      Real.exp (-((Real.log 2 - 1 / 2) / 2 * n)) := by ring_nf
  have ex2 : Real.exp (-(n : ℝ)) = Real.exp (-(1 * n)) := by ring_nf
  rw [ex1, ex2] at hT
  have := mul_le_mul_of_nonneg_right e1 (Real.exp_pos (-((Real.log 2 - 1 / 2) / 2 * n))).le
  have := mul_le_mul_of_nonneg_right e2 (Real.exp_pos (-(1 * (n : ℝ)))).le
  linarith

end Scales

/-- `(nK)^{k/2}e^{-cn} ≤ ½` for all large `n`, uniformly in `k ≤ N(n)`, when
`N(n) log(en)/n → 0` and `c > 0`.

Status: proved. -/
lemma eventually_sqrt_pow_mul_exp_le {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ (N n : ℝ) * Real.log (Real.exp 1 * n) / n) atTop (𝓝 0))
    {K c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ N n, √(n * K) ^ k * Real.exp (-(c * n)) ≤ 1 / 2 := by
  set K' := max K 1
  have hK1 : 1 ≤ K' := le_max_right _ _
  set L := Real.log K'
  have hL : 0 ≤ L := Real.log_nonneg hK1
  have ha : 0 < c / (1 + L) := by positivity
  have h1 := hN.eventually (Iic_mem_nhds ha)
  have h2 : ∀ᶠ n : ℕ in atTop, 2 * Real.log 2 / c ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h1, h2, eventually_ge_atTop 1] with n hn1 hn2 hn3 k hk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn3
  have hnK : 1 ≤ (n : ℝ) * K' := by nlinarith
  have hs1 : 1 ≤ √((n : ℝ) * K') := Real.one_le_sqrt.mpr hnK
  have step1 : √(n * K) ^ k ≤ √((n : ℝ) * K') ^ N n := by
    calc √(n * K) ^ k ≤ √((n : ℝ) * K') ^ k := by
          gcongr
          exact le_max_left _ _
      _ ≤ √((n : ℝ) * K') ^ N n := pow_le_pow_right₀ hs1 hk
  have step2 : √((n : ℝ) * K') ^ N n = Real.exp (N n * (Real.log (n * K') / 2)) := by
    rw [← Real.log_sqrt (by positivity), Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hlog : Real.log ((n : ℝ) * K') ≤ (1 + L) * Real.log (Real.exp 1 * n) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_exp]
    have : 0 ≤ Real.log n := Real.log_nonneg hn'
    nlinarith
  have hNb : (N n : ℝ) * Real.log (Real.exp 1 * n) ≤ c / (1 + L) * n := by
    have := hn1
    rw [div_le_iff₀ (by positivity)] at this
    exact this
  have hexp : (N n : ℝ) * (Real.log (n * K') / 2) ≤ c * n / 2 := by
    have hN0 : (0 : ℝ) ≤ N n := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left hlog hN0
    have h4 : (1 + L) * ((N n : ℝ) * Real.log (Real.exp 1 * n)) ≤ c * n := by
      have := mul_le_mul_of_nonneg_left hNb (by positivity : (0 : ℝ) ≤ 1 + L)
      rwa [show (1 + L) * (c / (1 + L) * n) = c * n by field_simp] at this
    nlinarith
  have hcn : Real.log 2 ≤ c * n / 2 := by
    rw [div_le_iff₀ hc] at hn2
    linarith
  calc √(n * K) ^ k * Real.exp (-(c * n))
      ≤ Real.exp (N n * (Real.log (n * K') / 2)) * Real.exp (-(c * n)) := by
        rw [← step2]; gcongr
    _ ≤ Real.exp (c * n / 2) * Real.exp (-(c * n)) := by gcongr
    _ = Real.exp (-(c * n / 2)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 (by linarith)
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

namespace Scales

variable (s : Scales)

lemma matchedC1_nonneg (B : ℝ) : 0 ≤ s.matchedC1 B := by
  have := s.ω_pos; have := s.α_pos; unfold matchedC1; positivity

lemma lamPlus_pos {B κ : ℝ} (hκ : 0 ≤ κ) : 0 < s.lamPlus B κ := by
  have := s.ω_pos; have := s.α_pos; have := s.σ_pos; have := s.τβ_pos
  have := s.matchedC1_nonneg B
  unfold lamPlus; positivity

end Scales

namespace Problem

variable {P : Problem} {s : Scales}

/-- Proposition `appB:prop:event` (The regularity event). Assume A1, A2, C1, Condition
`cond:calibration` (`Problem.Calibration`: D1, the radius condition, D2, D3) and E1. Then for all
large `n` every point `ω` of the base event `𝓔₀` (`x = log n`) satisfies the clauses of the
regularity event (`RegEvent`), and `P₀(𝓔₀ᶜ) ≤ 72/n`.

Proof as in the paper: the bound on `‖Y‖²` and (i)-(iii) are `appB:thm:geometry` (`geometry`,
`geometry_E1`), (iv) is `appB:prop:K` (`propK`), (v) is `appB:lem:M4` (`fourth_deriv`), and (vi)
follows from `Tlay_le_one` with `λ_1{∇²J_T(b̂_T)} ≤ λ_+` and `|T| ≤ |S₀| + s̄`, the two terms being
at most `½` for all large `n` by A2 (`eventually_sqrt_pow_mul_exp_le`). The probability bound is
`baseEvent_log_compl_le`.

Status: proved. -/
theorem event (hA1 : P.A1) (hA2 : P.A2) {B κ ε₀ r r₃ CF : ℝ} {δD : ℕ → ℝ} (hC1 : P.C1 B)
    (hcal : P.Calibration s B κ ε₀ r r₃ δD) (hE1 : P.E1 s CF) :
    (∀ᶠ n in atTop, ∀ ω ∈ s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n),
      s.RegEvent (P.θ n) (P.sbar n) B κ ε₀ r (s.data (P.θ n) ω)) ∧
    ∀ᶠ n in atTop, noiseLaw n (P.p n) (s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n))ᶜ ≤
      ENNReal.ofReal (72 / n) := by
  have hcal' := hcal
  obtain ⟨hε, -, hr, -, hD1, hD23⟩ := hcal
  have hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r := hD23.mono fun _ h ↦ h.1
  have hκ : 0 ≤ κ := hD1.1
  refine ⟨?_, ?_⟩
  · set Cy := 2 + (s.τx ^ 2 + κ) * B ^ 2
    set lam := s.lamPlus B κ
    have hlam := s.lamPlus_pos (B := B) hκ
    have hc1 : 0 < (Real.log 2 - 1 / 2) / 2 := by
      have := Real.log_two_gt_d9; linarith
    obtain ⟨-, hN, -⟩ := orders_a hA1 hA2
    have hN' : Tendsto (fun n : ℕ ↦ ((P.s0 n + P.sbar n : ℕ) : ℝ) *
        Real.log (Real.exp 1 * n) / n) atTop (𝓝 0) := by
      simpa only [Nat.cast_add] using hN
    have t1 := eventually_sqrt_pow_mul_exp_le hN'
      (K := lam * ((Real.exp (2 * Cy + 4) - 1) / s.ω)) hc1
    have t2 := eventually_sqrt_pow_mul_exp_le hN' (K := lam * (s.σ ^ 2 * s.τβ ^ 2))
      (c := 1) one_pos
    filter_upwards [geometry hA1 hA2 hC1 hD1 hr hε hD2, geometry_E1 hA1 hA2 hC1 hD1 hr hε hD2 hE1,
      propK hA1 hA2 hC1 hcal' hE1, fourth_deriv hA1 hA2 hC1 hD1 hr hε hD2, t1, t2, hA1.1]
      with n hgeo hE1n hK hM4 h1 h2 hA1n
    intro ω hω
    obtain ⟨⟨hY, -⟩, hb, hc, -, -⟩ := hgeo ω hω
    have hn : 0 < n := by unfold s0 at hA1n; omega
    refine ⟨hY, fun T hT ↦ ?_⟩
    set D := s.data (P.θ n) ω
    obtain ⟨hmin, huniq, hlt, hnorm, hv, hsep⟩ := hc T hT
    have hloc := hE1n ω hω T hT
    have hKT := hK ω hω T hT
    refine ⟨⟨hmin, huniq, hloc, hnorm, hv⟩, (hb T hT).1, fun b hb' ↦ ?_, hKT,
      fun b hb' h hh ↦ hM4 ω hω T hT hloc b hb' h hh, ?_⟩
    · obtain ⟨e1, e2⟩ := hsep b hb'.le
      linarith
    · have hTsub : (P.θ n).supp ⊆ T := (Truth.mem_calU.1 hT).1
      have hS1 : 1 ≤ (P.θ n).supp.card := hA1n.1
      obtain ⟨j, hj⟩ := Finset.card_pos.1 (by omega : 0 < (P.θ n).supp.card)
      have : Nonempty T := ⟨⟨j, hTsub hj⟩⟩
      have hpos : 0 < ε₀ * s.α * s.τx ^ 2 / 2 := by
        have := s.α_pos; have := s.τx_pos; positivity
      have hpd : (s.Hk D T (s.κ D T (s.bhat D T))).PosDef := by
        rw [posDef_iff_quad (s.Hk_transpose D T _)]
        intro x hx
        have := (hKT x).1
        have := sqNorm_pos hx
        nlinarith
      have hcard : T.card ≤ P.s0 n + P.sbar n := by
        have := Finset.card_sdiff_add_card_eq_card hTsub
        have := (Truth.mem_calU.1 hT).2
        unfold s0; omega
      have hl : ∀ x : T → ℝ, x ⬝ᵥ (s.hess D T (s.bhat D T) *ᵥ x) ≤ lam * sqNorm x := by
        intro x
        have := (((hb T hT).1 (s.bhat D T) hlt.le).1 x).2
        rwa [← Scales.iteratedFDeriv_two_diag, s.iteratedFDeriv_two_J D T hn] at this
      refine s.Tlay_le_one hn D T hmin hpd hlam.le hl hY ?_ ?_
      · have := h1 T.card hcard
        rwa [mul_assoc (n : ℝ)]
      · have := h2 T.card hcard
        rwa [mul_assoc (n : ℝ)]
  · filter_upwards [hA1.1, hC1, hD1.2, eventually_ge_atTop 3] with n hA hB hD hn3
    exact s.baseEvent_log_compl_le (P.θ n) hn3 (by unfold s0 at hA; omega) hB
      fun U hU v hv ↦ (hD.2.2 U hU v hv).2

end Problem

/-! ### Definitions for the realized gain -/

section Blocks

variable {p : ℕ}

/-- A sum over `U` whose terms vanish on `S` is the sum over the block `Blk S U = U \ S`. -/
lemma sum_eq_sum_blk {S U : Finset (Fin p)} (f : U → ℝ)
    (hf : ∀ i : U, (i : Fin p) ∈ S → f i = 0) : ∑ i, f i = ∑ j : Blk S U, f j.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i : U ↦ (i : Fin p) ∈ S) f,
    Finset.sum_eq_zero fun i _ ↦ hf i.1 i.2, zero_add]

lemma join_zero_mem {S U : Finset (Fin p)} (u : Blk S U → ℝ) (i : U) (hi : (i : Fin p) ∈ S) :
    join (0 : S → ℝ) u i = 0 := by
  simp [join, hi]

lemma join_zero_not_mem {S U : Finset (Fin p)} (u : Blk S U → ℝ) (i : U)
    (hi : (i : Fin p) ∉ S) : join (0 : S → ℝ) u i = u ⟨i, hi⟩ := by
  simp [join, hi]

lemma sqNorm_join_zero {S U : Finset (Fin p)} (u : Blk S U → ℝ) :
    sqNorm (join (0 : S → ℝ) u) = sqNorm u := by
  unfold sqNorm
  rw [sum_eq_sum_blk (S := S) _ fun i hi ↦ by rw [join_zero_mem u i hi]; ring]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [join_zero_not_mem u j.1 j.2]

/-- `(q, 0)ᵀ y = Σ_{i ∈ S} q_i y_i` for `S ⊆ U`. -/
lemma pad_dot {S U : Finset (Fin p)} (hSU : S ⊆ U) (q : S → ℝ) (y : U → ℝ) :
    pad U q ⬝ᵥ y = ∑ i : S, q i * y ⟨i, hSU i.2⟩ := by
  have h := sum_pad hSU (extZero y) q
  simp only [extZero_coe] at h
  unfold dotProduct
  rw [show ∑ j : U, pad U q j * y j = ∑ j : U, y j * pad U q j from
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _, h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]
  congr 1
  simp [extZero, hSU i.2]

/-- `|U \ S| ≥ |Blk S U|` in the form used for the nets: the block injects into `A` when
`U = S ∪ A`. -/
lemma card_blk_le (S A : Finset (Fin p)) : Fintype.card (Blk S (S ∪ A)) ≤ A.card := by
  have hf : Function.Injective (fun j : Blk S (S ∪ A) ↦
      (⟨j.1.1, (Finset.mem_union.1 j.1.2).resolve_left j.2⟩ : A)) := by
    intro a b h
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext (Subtype.ext h)
  simpa using Fintype.card_le_of_injective _ hf

end Blocks

namespace Truth

variable {n p : ℕ}

/-- The added sets of `appB:lem:gain-orders`: `A ⊆ S₀ᶜ` with `1 ≤ |A| ≤ s̄`. -/
noncomputable def addSets (θ : Truth n p) (sbar : ℕ) : Finset (Finset (Fin p)) :=
  θ.suppᶜ.powerset.filter fun A ↦ 1 ≤ A.card ∧ A.card ≤ sbar

lemma mem_addSets {θ : Truth n p} {sbar : ℕ} {A : Finset (Fin p)} :
    A ∈ θ.addSets sbar ↔ A ⊆ θ.suppᶜ ∧ 1 ≤ A.card ∧ A.card ≤ sbar := by
  simp [addSets]

/-- The level `z_k = x + 4k log(e(p - |S₀|))` of the proof of `appB:lem:gain-orders`. -/
noncomputable def gainZ (θ : Truth n p) (x : ℝ) (k : ℕ) : ℝ :=
  x + 4 * k * Real.log (Real.exp 1 * ((p : ℝ) - θ.supp.card))

/-- A `½`-net of the unit sphere of `ℝ^A`, the coordinates `A` indexed by the block
`Blk S₀ (S₀ ∪ A)` (Lemma `appB:lem:nets`), chosen once for each `A`. -/
noncomputable def gainNet (θ : Truth n p) (A : Finset (Fin p)) :
    Finset (Blk θ.supp (θ.supp ∪ A) → ℝ) :=
  Classical.choose (exists_net (ι := Blk θ.supp (θ.supp ∪ A)) (by norm_num : (0 : ℝ) < 1 / 2))

/-- `gainNet θ A` is a `½`-net with at most `5^{|A|}` points. -/
lemma gainNet_spec (θ : Truth n p) (A : Finset (Fin p)) :
    IsNet (1 / 2) (θ.gainNet A) ∧ ((θ.gainNet A).card : ℝ) ≤ 5 ^ A.card := by
  obtain ⟨h1, h2⟩ := Classical.choose_spec
    (exists_net (ι := Blk θ.supp (θ.supp ∪ A)) (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨h1, h2.trans ?_⟩
  rw [show (1 + 2 / (1 / 2) : ℝ) = 5 by norm_num]
  exact pow_le_pow_right₀ (by norm_num) (card_blk_le _ _)

end Truth

/-- The level `x = log(e + log n)` of `appB:lem:gain-orders`; it equals `log log(e^e n)` for
`n ≥ 1` (`gainLevel_eq`). -/
noncomputable def gainLevel (n : ℕ) : ℝ := Real.log (Real.exp 1 + Real.log n)

lemma gainLevel_eq {n : ℕ} (hn : 0 < n) :
    gainLevel n = Real.log (Real.log (Real.exp (Real.exp 1) * n)) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [gainLevel, Real.log_mul (Real.exp_pos _).ne' this.ne', Real.log_exp]

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- The realized gain `γ_A = J_{S₀}(b̂_{S₀}) - J_U(b̂_U)` of the added set `A`, `U = S₀ ∪ A`. -/
noncomputable def gain (D : Data n p) (A : Finset (Fin p)) : ℝ :=
  s.J D θ.supp (s.bhat D θ.supp) - s.J D (θ.supp ∪ A) (s.bhat D (θ.supp ∪ A))

/-- The deterministic direction `h = (-B_Aᵀy, y)` of the proof of `appB:lem:gain-orders`, for a
vector `w = (0, y)` on `U = S₀ ∪ A`: `h = w - (H⋆⁻¹ (P w)_{S₀}, 0)`, with
`P = ∇²E₀[J_U](β⋆, 0_A)` and `H⋆ = ∇²E₀[J_{S₀}](β⋆)`. It satisfies `(P h)_{S₀} = 0`
(`effDir_spec`), which removes the term `(B_A - 𝐇_{A0}𝐇_{00}⁻¹)ζ₀` of `appB:eq:scoresplit` at the
population level. -/
noncomputable def effDir (A : Finset (Fin p)) (w : (θ.supp ∪ A : Finset (Fin p)) → ℝ) :
    (θ.supp ∪ A : Finset (Fin p)) → ℝ :=
  w - pad (θ.supp ∪ A) ((s.popHess θ θ.supp (s.betaStar θ))⁻¹ *ᵥ
    fun i : θ.supp ↦ (s.popHess θ (θ.supp ∪ A) (pad (θ.supp ∪ A) (s.betaStar θ)) *ᵥ w)
      ⟨i, Finset.mem_union_left _ i.2⟩)

/-- The bad set of the nets in the proof of `appB:lem:gain-orders`, at level `x`: some added set
`A` and some point `u` of its net with
`|D_h(J_U - E₀[J_U])(β⋆, 0_A)| > c₂‖h‖{(z_k/n)^{1/2} + z_k/n}`, `h = effDir (0, u)`, `k = |A|`,
`c₂ = dirC2` (`appB:eq:dirtail`). -/
noncomputable def gainBad (sbar : ℕ) (B κ r x : ℝ) : Set (Noise n p) :=
  ⋃ A ∈ θ.addSets sbar, ⋃ u ∈ θ.gainNet A,
    {ω | s.dirC2 B κ r * √(sqNorm (s.effDir θ A (join (0 : θ.supp → ℝ) u))) *
        (√(θ.gainZ x A.card / n) + θ.gainZ x A.card / n) <
      |iteratedFDeriv ℝ 1 (s.Jdev θ (s.data θ ω) (θ.supp ∪ A))
        (pad (θ.supp ∪ A) (s.betaStar θ)) (fun _ ↦ s.effDir θ A (join (0 : θ.supp → ℝ) u))|}

/-- The event of `appB:lem:gain-orders`: the base event at `x = log(e + log n)` (the event of
`appB:thm:moments` at this `x`) without the bad set of the nets. -/
noncomputable def gainEvent (sbar : ℕ) (κ B r : ℝ) : Set (Noise n p) :=
  s.baseEvent θ sbar κ B (gainLevel n) ∩ (s.gainBad θ sbar B κ r (gainLevel n))ᶜ

/-- The norm factor `c_h = 1 + λ_+/(2λ₋)` of the directions `effDir` on unit vectors. -/
noncomputable def effC (B κ ε₀ : ℝ) : ℝ := 1 + s.lamPlus B κ / (2 * s.lamMinus ε₀ B)

/-- The constant `K₃ = c_h(10ω + M₃c)c(48M)²`, `c = 2ω^{1/2}/λ₋`,
`M = 1 + (τ_x² + κ)^{1/2}(B + τ_z⁻¹)`, of the shift term in the proof of
`appB:lem:gain-orders`. -/
noncomputable def gainK3 (B κ ε₀ : ℝ) : ℝ :=
  s.effC B κ ε₀ * (10 * s.ω + s.M3 B κ * (2 * √s.ω / s.lamMinus ε₀ B)) *
    (2 * √s.ω / s.lamMinus ε₀ B) * (48 * (1 + √(s.τx ^ 2 + κ) * (B + s.τz⁻¹))) ^ 2

/-- The constant `c₁` of `appB:lem:gain-orders`:
`c₁ = (6/λ₋){α² max(C_F, 0) + 16c₂²c_h² + K₃²}`, with `c₂ = dirC2`, `c_h = effC`, `K₃ = gainK3`.
It depends only on `C_F` and the fixed constants `σ, τ_x, τ_z, τ_β, B, κ, ε₀, r`. -/
noncomputable def gainC1 (B κ ε₀ r CF : ℝ) : ℝ :=
  6 / s.lamMinus ε₀ B * (s.α ^ 2 * max CF 0 + 16 * s.dirC2 B κ r ^ 2 * s.effC B κ ε₀ ^ 2 +
    s.gainK3 B κ ε₀ ^ 2)

/-- The control event `𝓔_co` of `appB:def:control`: the base event `𝓔₀` (`x = log n`)
intersected with the event of `appB:lem:gain-orders`. -/
noncomputable def controlEvent (sbar : ℕ) (κ B r : ℝ) : Set (Noise n p) :=
  s.baseEvent θ sbar κ B (Real.log n) ∩ s.gainEvent θ sbar κ B r

end Scales

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-! ### Auxiliary facts for the realized gain -/

lemma idC2_nonneg {B κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ s.idC2 B κ := by
  have h1 := s.matchedC1_nonneg B
  have h2 : 0 ≤ s.mismatchC1 B κ := by
    have := s.ω_pos; have := s.α_pos
    have : 0 ≤ κ + s.τx ^ 2 := by have := sq_nonneg s.τx; linarith
    unfold mismatchC1; positivity
  unfold idC2; linarith

lemma M3_nonneg {B κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ s.M3 B κ := by
  have := s.idC2_nonneg (B := B) hκ; unfold M3; linarith

lemma dirC2_nonneg {B κ r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) : 0 ≤ s.dirC2 B κ r := by
  have := s.quadC0_nonneg (κ := κ) hB
  have := s.ω_pos
  unfold dirC2; positivity

lemma effC_nonneg {B κ ε₀ : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε₀) : 0 ≤ s.effC B κ ε₀ := by
  have := s.lamPlus_pos (B := B) hκ
  have := s.lamMinus_pos hε B
  unfold effC; positivity

/-- `e_k(x)` is nondecreasing in `x`. -/
lemma tol_mono {κ B x y : ℝ} {k : ℕ} (hB : 0 ≤ B) (hxy : x ≤ y) :
    s.tol θ κ B x k ≤ s.tol θ κ B y k := by
  have hz := s.τz_pos
  have hM : 0 ≤ 12 * (1 + √(s.τx ^ 2 + κ) * (B + s.τz⁻¹)) := by positivity
  have hu : θ.uval x k / n ≤ θ.uval y k / n := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    unfold Truth.uval; linarith
  exact mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt hu) hu) hM

/-- `D E₀[J_U](b)[h] = ∇E₀[J_U](b)ᵀh`. -/
lemma iteratedFDeriv_one_popJ (hn : 0 < n) (U : Finset (Fin p)) (b h : U → ℝ) :
    iteratedFDeriv ℝ 1 (s.popJ θ U) b (fun _ ↦ h) = s.popGrad θ U b ⬝ᵥ h := by
  have h1 := hasDerivAt_line_one (s.contDiff_popJ θ hn U) b h 0
  rw [zero_smul, add_zero] at h1
  exact h1.unique (s.hasDerivAt_E0_J_line_zero θ hn U b h)

lemma pad_sub_restr' {U : Finset (Fin p)} (b : θ.supp → ℝ) :
    pad U b - restr U θ.β0 = pad U (b - restr θ.supp θ.β0) := by
  have h0 := θ.β0_zero_off (subset_refl θ.supp)
  funext j
  simp only [Pi.sub_apply, pad_apply, extZero, restr]
  by_cases hj : (j : Fin p) ∈ θ.supp
  · simp [hj]
  · simp [hj, h0 _ hj]

lemma pad_sub'' {S U : Finset (Fin p)} (a b : S → ℝ) : pad U a - pad U b = pad U (a - b) := by
  funext j
  simp only [Pi.sub_apply, pad_apply, extZero]
  split_ifs <;> simp

variable {s θ}

/-- A `GeoHyp` at level `x` gives one at every lower level `y ≤ x` with the same `ε`, since the
tolerances are nondecreasing in the level. -/
lemma GeoHyp.mono_level {sbar : ℕ} {B κ δ ε₀ r x y ε : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    (hyx : y ≤ x) : s.GeoHyp θ sbar B κ δ ε₀ r y ε := by
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans h.hB
  exact { h with
    htol := fun U hU ↦ (s.tol_mono θ hB0 hyx).trans (h.htol U hU)
    htol0 := (s.tol_mono θ hB0 hyx).trans h.htol0 }

/-- The directions `effDir`: for `U = S₀ ∪ A ∈ 𝒰` and `w ∈ ℝ^U`, with `P = ∇²E₀[J_U](β⋆, 0_A)`,
`h = effDir w` satisfies `‖h‖ ≤ c_h‖w‖` (`c_h = effC = 1 + λ_+/(2λ₋)`), `(Ph)_{S₀} = 0`, and
`h = w` off `S₀`. These are the facts `‖B_A‖_op ≤ λ_+/(2λ₋)` and `P_{S₀S₀} = ∇²E₀[J_{S₀}](β⋆)`
of the proof of `appB:lem:gain-orders`.

Status: proved. -/
theorem effDir_spec {sbar : ℕ} {B κ δ ε₀ r x ε : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {A : Finset (Fin p)} (hU : θ.supp ∪ A ∈ θ.calU sbar)
    (w : (θ.supp ∪ A : Finset (Fin p)) → ℝ) :
    √(sqNorm (s.effDir θ A w)) ≤ s.effC B κ ε₀ * √(sqNorm w) ∧
    (∀ i : (θ.supp ∪ A : Finset (Fin p)), (i : Fin p) ∈ θ.supp →
      (s.popHess θ _ (pad (θ.supp ∪ A) (s.betaStar θ)) *ᵥ s.effDir θ A w) i = 0) ∧
    (∀ i : (θ.supp ∪ A : Finset (Fin p)), (i : Fin p) ∉ θ.supp →
      s.effDir θ A w i = w i) := by
  have hSU : θ.supp ⊆ (θ.supp ∪ A) := Finset.subset_union_left
  have hS : θ.supp ∈ θ.calU sbar := θ.supp_mem_calU sbar
  set bs := s.betaStar θ
  set P := s.popHess θ (θ.supp ∪ A) (pad (θ.supp ∪ A) bs)
  set Hs := s.popHess θ θ.supp bs
  set q : θ.supp → ℝ := fun i ↦ (P *ᵥ w) ⟨i, Finset.mem_union_left _ i.2⟩
  set v := Hs⁻¹ *ᵥ q
  have he : s.effDir θ A w = w - pad (θ.supp ∪ A) v := rfl
  obtain ⟨⟨-, -, hhD, hhD4⟩, ⟨hlamD, hpb⟩, -⟩ :=
    s.identification θ h.hn h.hB h.hκ h.hδ0 h.hδ h.hD1 h.hr h.hε h.hD2
  have hr0 := h.hr.1
  have hbsr : √(sqNorm (bs - restr θ.supp θ.β0)) ≤ r := by linarith
  have hBsr : √(sqNorm (pad (θ.supp ∪ A) bs - restr (θ.supp ∪ A) θ.β0)) ≤ r := by
    rw [s.pad_sub_restr θ, sqNorm_pad hSU]; exact hbsr
  set lm := s.lamMinus ε₀ B
  have hlm : 0 < lm := s.lamMinus_pos h.hε B
  have hlam2 : 2 * lm ≤ s.lamD θ B κ δ r := by
    refine le_trans (le_of_eq ?_) hlamD
    simp only [lm]; unfold lamMinus; field_simp; ring
  have hcoer : ∀ k : θ.supp → ℝ, 2 * lm * sqNorm k ≤ k ⬝ᵥ (Hs *ᵥ k) := by
    intro k
    have h1 := ((hpb θ.supp hS bs hbsr).1 k).1
    rw [s.iteratedFDeriv_two_popJ_diag θ h.hn] at h1
    have := mul_le_mul_of_nonneg_right hlam2 (sqNorm_nonneg k)
    linarith
  obtain ⟨-, hmul, -, hinv⟩ := coercive_inv (by positivity : 0 < 2 * lm) hcoer
  have hop := ((s.population θ h.hn h.hB h.hκ h.hδ0 h.hδ h.hD1 h.hr h.hε h.hD2).1 (θ.supp ∪ A) hU
    (pad (θ.supp ∪ A) bs) hBsr).1
  have hlp := s.lamPlus_pos (B := B) h.hκ
  have hw0 : 0 ≤ √(sqNorm w) := Real.sqrt_nonneg _
  -- `‖q‖ ≤ λ_+ ‖w‖`
  have hq : √(sqNorm q) ≤ s.lamPlus B κ * √(sqNorm w) := by
    have e1 : sqNorm q = pad (θ.supp ∪ A) q ⬝ᵥ (P *ᵥ w) := by
      rw [pad_dot hSU]; unfold sqNorm
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have e2 : pad (θ.supp ∪ A) q ⬝ᵥ (P *ᵥ w) =
        iteratedFDeriv ℝ 2 (s.popJ θ (θ.supp ∪ A)) (pad (θ.supp ∪ A) bs) ![pad (θ.supp ∪ A) q, w] :=
      (s.iteratedFDeriv_two_popJ θ h.hn (θ.supp ∪ A) _ _ _).symm
    have h3 := hop ![pad (θ.supp ∪ A) q, w]
    rw [prod_fin_two_sqrt, ← e2, ← e1, sqNorm_pad hSU] at h3
    set a := √(sqNorm q)
    have ha : sqNorm q = a * a := (Real.mul_self_sqrt (sqNorm_nonneg _)).symm
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    rcases eq_or_lt_of_le ha0 with h0 | hpos
    · rw [← h0]; positivity
    · rw [abs_of_nonneg (sqNorm_nonneg _), ha] at h3
      have : a * a ≤ a * (s.lamPlus B κ * √(sqNorm w)) := by nlinarith
      exact le_of_mul_le_mul_left this hpos
  have hv : √(sqNorm v) ≤ √(sqNorm q) / (2 * lm) := hinv q
  refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [he]
    refine (sqrt_sqNorm_sub_le _ _).trans ?_
    rw [sqNorm_pad hSU]
    have : √(sqNorm v) ≤ s.lamPlus B κ * √(sqNorm w) / (2 * lm) :=
      hv.trans (div_le_div_of_nonneg_right hq (by positivity))
    have e : s.effC B κ ε₀ * √(sqNorm w) =
        √(sqNorm w) + s.lamPlus B κ * √(sqNorm w) / (2 * lm) := by
      simp only [effC, lm]; ring
    rw [e]; linarith
  · have hid := (s.identities_d θ h.hn h.hB h.hκ h.hδ0 h.hδ h.hD1 h.hr h.hε h.hD2 A hU).2.2.1
    rw [he, mulVec_sub, Pi.sub_apply, sub_eq_zero]
    have e1 : (P *ᵥ pad (θ.supp ∪ A) v) i = (Hs *ᵥ v) ⟨i, hi⟩ := by
      change (fun j ↦ P i j) ⬝ᵥ pad (θ.supp ∪ A) v = (fun l ↦ Hs ⟨i, hi⟩ l) ⬝ᵥ v
      rw [dotProduct_comm, pad_dot hSU, dotProduct]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_comm]
      congr 1
      exact hid i ⟨l, hSU l.2⟩ hi l.2
    have e2 : Hs *ᵥ v = q := by
      simp only [v]; rw [mulVec_mulVec, hmul, one_mulVec]
    rw [e1, e2]
  · rw [he, Pi.sub_apply, pad_not_mem v i hi, sub_zero]

/-- The realized gain through the gradient at the padded fit: on the base event at level `x`
(under `GeoHyp`), for `U = S₀ ∪ A ∈ 𝒰`, with `g = ∇J_U(b̂_{S₀}, 0_A)`: `γ_A ≥ 0`,
`γ_A ≤ ‖g‖²/(2λ₋)` (strong convexity of `J_U` on the ball of radius `r` around `β_{0,U}`), and
`g` vanishes on `S₀`.

Status: proved. -/
theorem gain_le_grad {sbar : ℕ} {B κ δ ε₀ r x ε : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {ω : Noise n p} (hω : ω ∈ s.baseEvent θ sbar κ B x) {A : Finset (Fin p)}
    (hU : θ.supp ∪ A ∈ θ.calU sbar) :
    0 ≤ s.gain θ (s.data θ ω) A ∧
    s.gain θ (s.data θ ω) A ≤ sqNorm (s.grad (s.data θ ω) (θ.supp ∪ A)
        (pad (θ.supp ∪ A) (s.bhat (s.data θ ω) θ.supp))) / (2 * s.lamMinus ε₀ B) ∧
    ∀ i : (θ.supp ∪ A : Finset (Fin p)), (i : Fin p) ∈ θ.supp →
      s.grad (s.data θ ω) (θ.supp ∪ A) (pad (θ.supp ∪ A) (s.bhat (s.data θ ω) θ.supp)) i =
        0 := by
  set D := s.data θ ω
  set S := θ.supp
  set U := S ∪ A
  have hSU : S ⊆ U := Finset.subset_union_left
  have hS : S ∈ θ.calU sbar := θ.supp_mem_calU sbar
  obtain ⟨hmS, -, hbS, -⟩ := geometry_c h hω S hS
  obtain ⟨hmU, -, hbU, -⟩ := geometry_c h hω U hU
  set b0 := s.bhat D S
  set B0 := pad U b0
  set g := s.grad D U B0
  have hJp : s.J D U B0 = s.J D S b0 := s.J_pad D hSU b0
  have hgS : ∀ i : U, (i : Fin p) ∈ S → g i = 0 := by
    intro i hi
    change s.grad D U (pad U b0) i = 0
    rw [s.grad_pad_mem D hSU b0 i hi, s.grad_eq_zero_of_isMinimizer D S h.hn hmS]
    rfl
  have hgain : s.gain θ D A = s.J D U B0 - s.J D U (s.bhat D U) := by
    rw [gain, hJp]
  refine ⟨?_, ?_, hgS⟩
  · rw [hgain]; linarith [hmU B0]
  · set d := s.bhat D U - B0
    have hB0r : √(sqNorm (B0 - restr U θ.β0)) ≤ r := by
      rw [pad_sub_restr' θ, sqNorm_pad hSU]; exact hbS.le
    have hJ := s.contDiff_J D U h.hn
    have ht := taylor_lower (φ := fun t ↦ s.J D U (B0 + t • d))
      (φ' := fun t ↦ iteratedFDeriv ℝ 1 (s.J D U) (B0 + t • d) (fun _ ↦ d))
      (φ'' := fun t ↦ iteratedFDeriv ℝ 2 (s.J D U) (B0 + t • d) ![d, d])
      (K := s.lamMinus ε₀ B * sqNorm d)
      (fun t ↦ hasDerivAt_line_one hJ B0 d t) (fun t ↦ hasDerivAt_line_two hJ B0 d t)
      (fun t ht ↦ (((geometry_b h hω U hU).1 _ (seg_mem_ball hB0r hbU.le ht)).1 d).1)
    simp only [zero_smul, add_zero, one_smul] at ht
    rw [show B0 + d = s.bhat D U by simp [d], s.iteratedFDeriv_one_J D U h.hn] at ht
    have hcs := abs_dot_le g d
    set G := √(sqNorm g)
    set t := √(sqNorm d)
    have hG : sqNorm g = G * G := (Real.mul_self_sqrt (sqNorm_nonneg _)).symm
    have htt : sqNorm d = t * t := (Real.mul_self_sqrt (sqNorm_nonneg _)).symm
    have hlm := s.lamMinus_pos h.hε B
    rw [hgain, le_div_iff₀ (by positivity), hG]
    rw [htt] at ht
    have h0 := (abs_le.1 hcs).1
    have h1 : s.J D U B0 - s.J D U (s.bhat D U) ≤
        G * t - s.lamMinus ε₀ B * (t * t) / 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * s.lamMinus ε₀ B)
    nlinarith [sq_nonneg (G - s.lamMinus ε₀ B * t)]

variable (s θ)

/-- The probability bound of the nets in the proof of `appB:lem:gain-orders`: under `n ≥ 1`,
`|S₀| < p`, C1, the upper bound of D1 on `𝒰` and `‖β⋆‖ ≤ B + r`, for `x ≥ 0`,
`P₀(gainBad) ≤ 33e^{-x}`. Each net point contributes `12e^{-z_k}` by `appB:eq:dirtail`
(`dir_tail`), the net of `A` has at most `5^{|A|}` points, and
`Σ_{A ⊆ S₀ᶜ} 5^{|A|}e^{-4|A|log(e(p-|S₀|))} = (1 + 5(e(p - |S₀|))^{-4})^{p-|S₀|} ≤ e`, so the
total is at most `12e·e^{-x} ≤ 33e^{-x}`. No measurability is needed.

Status: proved. -/
theorem gainBad_le (hn : 0 < n) (hp : θ.supp.card < p) {sbar : ℕ} {B κ r x : ℝ} (hx : 0 ≤ x)
    (hB : √(sqNorm θ.β0) ≤ B)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hβ : √(sqNorm (s.betaStar θ)) ≤ B + r) :
    noiseLaw n p (s.gainBad θ sbar B κ r x) ≤ ENNReal.ofReal (33 * Real.exp (-x)) := by
  set ℓ := Real.log (Real.exp 1 * ((p : ℝ) - θ.supp.card))
  have hm1 : (1 : ℝ) ≤ (p : ℝ) - θ.supp.card := by
    have : (θ.supp.card : ℝ) + 1 ≤ p := by exact_mod_cast hp
    linarith
  have hℓ : 1 ≤ ℓ := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    nlinarith [Real.exp_pos 1]
  have hpt : ∀ A ∈ θ.addSets sbar, ∀ u ∈ θ.gainNet A,
      noiseLaw n p {ω | s.dirC2 B κ r * √(sqNorm (s.effDir θ A (join (0 : θ.supp → ℝ) u))) *
          (√(θ.gainZ x A.card / n) + θ.gainZ x A.card / n) <
        |iteratedFDeriv ℝ 1 (s.Jdev θ (s.data θ ω) (θ.supp ∪ A))
          (pad (θ.supp ∪ A) (s.betaStar θ)) (fun _ ↦ s.effDir θ A (join (0 : θ.supp → ℝ) u))|} ≤
        ENNReal.ofReal (12 * Real.exp (-θ.gainZ x A.card)) := by
    intro A hA u _
    obtain ⟨hAc, hA1, hAs⟩ := Truth.mem_addSets.1 hA
    have hSU : θ.supp ⊆ θ.supp ∪ A := Finset.subset_union_left
    have hdisj : Disjoint A θ.supp := by
      rw [Finset.disjoint_left]; intro a ha haS; exact (Finset.mem_compl.1 (hAc ha)) haS
    have hUS : (θ.supp ∪ A) \ θ.supp = A := by
      rw [Finset.union_sdiff_left]; exact Finset.sdiff_eq_self_of_disjoint hdisj
    have hU : θ.supp ∪ A ∈ θ.calU sbar := Truth.mem_calU.2 ⟨hSU, by rw [hUS]; exact hAs⟩
    have hz : 0 < θ.gainZ x A.card := by
      have : (1 : ℝ) ≤ A.card := by exact_mod_cast hA1
      unfold Truth.gainZ
      have : 0 < 4 * (A.card : ℝ) * ℓ := by positivity
      linarith
    exact s.dir_tail θ hn hSU hB (hD1 _ hU) _ _ (by rw [sqNorm_pad hSU]; exact hβ) hz
  set a := 5 * Real.exp (-(4 * ℓ))
  have ha0 : 0 ≤ a := by positivity
  have hexpz : ∀ k : ℕ, Real.exp (-θ.gainZ x k) = Real.exp (-x) * Real.exp (-(4 * ℓ)) ^ k := by
    intro k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    unfold Truth.gainZ
    congr 1; ring
  have hm : ((θ.suppᶜ.card : ℕ) : ℝ) = (p : ℝ) - θ.supp.card := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hp.le]
  have hreal : ∑ A ∈ θ.addSets sbar, (5 : ℝ) ^ A.card * (12 * Real.exp (-θ.gainZ x A.card)) ≤
      33 * Real.exp (-x) := by
    have e1 : ∑ A ∈ θ.addSets sbar, (5 : ℝ) ^ A.card * (12 * Real.exp (-θ.gainZ x A.card)) =
        12 * Real.exp (-x) * ∑ A ∈ θ.addSets sbar, a ^ A.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [hexpz, mul_pow]; ring
    have h2 : ∑ A ∈ θ.addSets sbar, a ^ A.card ≤ ∑ A ∈ θ.suppᶜ.powerset, a ^ A.card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ by positivity
    have h3 : ∑ A ∈ θ.suppᶜ.powerset, a ^ A.card = (a + 1) ^ θ.suppᶜ.card := by
      rw [← Finset.sum_pow_mul_eq_add_pow]; simp
    have h4 : (a + 1) ^ θ.suppᶜ.card ≤ Real.exp 1 := by
      calc (a + 1) ^ θ.suppᶜ.card ≤ Real.exp a ^ θ.suppᶜ.card :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp a]) _
        _ = Real.exp (θ.suppᶜ.card * a) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.2
          rw [hm]
          have hel : Real.exp ℓ = Real.exp 1 * ((p : ℝ) - θ.supp.card) :=
            Real.exp_log (by positivity)
          have h5 : ((p : ℝ) - θ.supp.card) * Real.exp (-(4 * ℓ)) = Real.exp (-1 - 3 * ℓ) := by
            have : (p : ℝ) - θ.supp.card = Real.exp (ℓ - 1) := by
              rw [Real.exp_sub, hel]; field_simp
            rw [this, ← Real.exp_add]; congr 1; ring
          have h6 : Real.exp (-1 - 3 * ℓ) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
          have h7 : 5 * Real.exp (-4) ≤ 1 := by
            have := Real.add_one_le_exp 4
            rw [Real.exp_neg]
            rw [mul_inv_le_iff₀ (Real.exp_pos 4)]; linarith
          calc ((p : ℝ) - θ.supp.card) * a = 5 * (((p : ℝ) - θ.supp.card) *
                Real.exp (-(4 * ℓ))) := by simp only [a]; ring
            _ ≤ 1 := by rw [h5]; linarith
    have he := Real.exp_one_lt_d9
    rw [e1]
    have hx0 : 0 ≤ 12 * Real.exp (-x) := by positivity
    calc 12 * Real.exp (-x) * ∑ A ∈ θ.addSets sbar, a ^ A.card
        ≤ 12 * Real.exp (-x) * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (h2.trans (h3.le.trans h4)) hx0
      _ ≤ 33 * Real.exp (-x) := by nlinarith [Real.exp_pos (-x)]
  calc noiseLaw n p (s.gainBad θ sbar B κ r x)
      ≤ ∑ A ∈ θ.addSets sbar, ∑ u ∈ θ.gainNet A,
          ENNReal.ofReal (12 * Real.exp (-θ.gainZ x A.card)) :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun A hA ↦
          (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun u hu ↦ hpt A hA u hu))
    _ = ENNReal.ofReal (∑ A ∈ θ.addSets sbar, ((θ.gainNet A).card : ℝ) *
          (12 * Real.exp (-θ.gainZ x A.card))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun A _ ↦ by positivity]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        conv_rhs => rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (∑ A ∈ θ.addSets sbar, (5 : ℝ) ^ A.card *
          (12 * Real.exp (-θ.gainZ x A.card))) :=
        ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun A _ ↦
          mul_le_mul_of_nonneg_right (θ.gainNet_spec A).2 (by positivity))
    _ ≤ ENNReal.ofReal (33 * Real.exp (-x)) := ENNReal.ofReal_le_ofReal hreal

variable {s θ}

/-- The bound at one net point in the proof of `appB:lem:gain-orders`: under the hypotheses of
`gain_fixed`, for every `u` in the net of `A`, with `g = ∇J_U(b̂_{S₀}, 0_A)`,
`|uᵀg_A| ≤ α(|A| max(C_F, 0)ℓ/n)^{1/2} + c₂c_h{(z_k/n)^{1/2} + z_k/n}
+ (10ωe_k(x) + M₃ε_b)ε_b c_h`.

Status: proved. -/
theorem gain_net_point {sbar : ℕ} {B κ δ ε₀ r x ε CF : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {ω : Noise n p} (hω : ω ∈ s.baseEvent θ sbar κ B x) (hgood : ω ∉ s.gainBad θ sbar B κ r x)
    (hεb : s.epsBx θ κ B ε₀ x ≤ r / 4)
    (hE1 : ∀ j ∉ θ.supp, s.scoreBias θ j ^ 2 ≤
      CF * Real.log (Real.exp 1 * ((p : ℝ) - θ.supp.card)))
    (hℓ : 1 ≤ Real.log (Real.exp 1 * ((p : ℝ) - θ.supp.card))) (hx0 : 0 ≤ x)
    {A : Finset (Fin p)} (hA : A ⊆ θ.suppᶜ) (hA1 : 1 ≤ A.card) (hAs : A.card ≤ sbar)
    {u : Blk θ.supp (θ.supp ∪ A) → ℝ} (hu : u ∈ θ.gainNet A) :
    |u ⬝ᵥ (fun j : Blk θ.supp (θ.supp ∪ A) ↦ s.grad (s.data θ ω) (θ.supp ∪ A)
        (pad (θ.supp ∪ A) (s.bhat (s.data θ ω) θ.supp)) j.1)| ≤
      s.α * √(A.card * max CF 0 * Real.log (Real.exp 1 * ((p : ℝ) - θ.supp.card))) / √n +
        s.dirC2 B κ r * s.effC B κ ε₀ *
          (√(θ.gainZ x A.card / n) + θ.gainZ x A.card / n) +
        (10 * s.ω * s.tol θ κ B x A.card + s.M3 B κ * s.epsBx θ κ B ε₀ x) *
          s.epsBx θ κ B ε₀ x * s.effC B κ ε₀ := by
  set ℓ := Real.log (Real.exp 1 * ((p : ℝ) - θ.supp.card)) with hℓdef
  have hSU : θ.supp ⊆ θ.supp ∪ A := Finset.subset_union_left
  have hdisj : Disjoint A θ.supp := by
    rw [Finset.disjoint_left]; intro a ha haS; exact (Finset.mem_compl.1 (hA ha)) haS
  have hUS : (θ.supp ∪ A) \ θ.supp = A := by
    rw [Finset.union_sdiff_left]; exact Finset.sdiff_eq_self_of_disjoint hdisj
  have hU : θ.supp ∪ A ∈ θ.calU sbar := Truth.mem_calU.2 ⟨hSU, by rw [hUS]; exact hAs⟩
  have hAadd : A ∈ θ.addSets sbar := Truth.mem_addSets.2 ⟨hA, hA1, hAs⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans h.hB
  have hκ := h.hκ
  have hω0 := s.ω_pos
  have hα := s.α_pos
  have hgS := (gain_le_grad h hω hU).2.2
  set c2 := s.dirC2 B κ r
  have hc2 : 0 ≤ c2 := s.dirC2_nonneg hB0 h.hr.1.le
  set ch := s.effC B κ ε₀
  have hch : 0 ≤ ch := s.effC_nonneg hκ h.hε
  set M3 := s.M3 B κ
  have hM3 : 0 ≤ M3 := s.M3_nonneg hκ
  set k := A.card
  have hℓ0 : 0 ≤ ℓ := by linarith
  set ek := s.tol θ κ B x k
  have hek0 : 0 ≤ ek := (opNormSym_nonneg _).trans
    ((hω _ hU _ (subset_refl _)).1.trans (le_of_eq (by rw [hUS])))
  set εb := s.epsBx θ κ B ε₀ x
  have hεb0 : 0 ≤ εb := (Real.sqrt_nonneg _).trans (fit_fixed h hω hεb).1
  set z := θ.gainZ x k
  set Z := √(z / n) + z / n
  have hZ0 : 0 ≤ Z := by
    have : 0 ≤ z := by
      simp only [z, Truth.gainZ]
      have : 0 ≤ 4 * (k : ℝ) * ℓ := by positivity
      linarith
    positivity
  set CFp := max CF 0
  have hCFp : 0 ≤ CFp := le_max_right _ _
  set T1 := s.α * √(k * CFp * ℓ) / √n
  set T2 := c2 * ch * Z
  set T3 := (10 * s.ω * ek + M3 * εb) * εb * ch
  set b0 := s.bhat (s.data θ ω) θ.supp
  set g := s.grad (s.data θ ω) (θ.supp ∪ A) (pad (θ.supp ∪ A) b0)
  have hnet := (θ.gainNet_spec A).1
  have hu1 : sqNorm u = 1 := hnet.1 u hu
  have hw1 : sqNorm (join (0 : θ.supp → ℝ) u) = 1 := by rw [sqNorm_join_zero]; exact hu1
  obtain ⟨hhn, hPh, hhw⟩ := effDir_spec h hU (join (0 : θ.supp → ℝ) u)
  set hd := s.effDir θ A (join (0 : θ.supp → ℝ) u)
  have hhd : √(sqNorm hd) ≤ ch := by
    rw [hw1, Real.sqrt_one, mul_one] at hhn; exact hhn
  have hhd0 : 0 ≤ √(sqNorm hd) := Real.sqrt_nonneg _
  have e1 : u ⬝ᵥ (fun j : Blk θ.supp (θ.supp ∪ A) ↦ g j.1) = g ⬝ᵥ hd := by
    rw [dotProduct, dotProduct, sum_eq_sum_blk (S := θ.supp) (fun i ↦ g i * hd i)
      (fun i hi ↦ by rw [hgS i hi, zero_mul])]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hhw j.1 j.2, join_zero_not_mem u j.1 j.2]
    exact mul_comm _ _
  set bs := s.betaStar θ
  set Bs := pad (θ.supp ∪ A) bs
  set Δt := pad (θ.supp ∪ A) b0 - Bs
  have hΔ : Δt = pad (θ.supp ∪ A) (b0 - bs) := pad_sub'' b0 bs
  have hΔn : √(sqNorm Δt) ≤ εb := by
    rw [hΔ, sqNorm_pad hSU]; exact (fit_fixed h hω hεb).1
  have hΔS : ∀ i : (θ.supp ∪ A : Finset (Fin p)), (i : Fin p) ∉ θ.supp → Δt i = 0 := by
    intro i hi; rw [hΔ]; exact pad_not_mem _ i hi
  have hJ := s.contDiff_J (s.data θ ω) (θ.supp ∪ A) h.hn
  have hF1 : iteratedFDeriv ℝ 1 (s.J (s.data θ ω) (θ.supp ∪ A)) (Bs + (1 : ℝ) • Δt)
      (fun _ ↦ hd) = g ⬝ᵥ hd := by
    rw [one_smul, show Bs + Δt = pad (θ.supp ∪ A) b0 by simp [Δt],
      s.iteratedFDeriv_one_J _ _ h.hn]
  have hF0 : iteratedFDeriv ℝ 1 (s.J (s.data θ ω) (θ.supp ∪ A)) (Bs + (0 : ℝ) • Δt)
      (fun _ ↦ hd) = s.popGrad θ (θ.supp ∪ A) Bs ⬝ᵥ hd +
        iteratedFDeriv ℝ 1 (s.Jdev θ (s.data θ ω) (θ.supp ∪ A)) Bs (fun _ ↦ hd) := by
    rw [zero_smul, add_zero, s.iteratedFDeriv_J_split θ h.hn _ _ 1,
      s.iteratedFDeriv_one_popJ θ h.hn]
  -- the population score
  have hpg : |s.popGrad θ (θ.supp ∪ A) Bs ⬝ᵥ hd| ≤ T1 := by
    have hgp := fun i ↦ s.grad_pad θ h.hn hSU i
    set cs := s.α / (√(n : ℝ) * s.v bs)
    have e : s.popGrad θ (θ.supp ∪ A) Bs ⬝ᵥ hd =
        cs * ((fun j : Blk θ.supp (θ.supp ∪ A) ↦ s.scoreBias θ j.1) ⬝ᵥ u) := by
      rw [dotProduct, sum_eq_sum_blk (S := θ.supp)
        (fun i ↦ s.popGrad θ (θ.supp ∪ A) Bs i * hd i)
        (fun i hi ↦ by rw [(hgp i).1 hi, zero_mul]), dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hgp j.1).2 j.2, hhw j.1 j.2, join_zero_not_mem u j.1 j.2]
      simp only [cs]
      ring
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
    have hv1 := s.one_le_v bs
    have hcs0 : 0 ≤ cs := by positivity
    have hcs : cs ≤ s.α / √n := by
      refine div_le_div_of_nonneg_left hα.le hsn ?_
      nlinarith
    have hL := abs_dot_le (fun j : Blk θ.supp (θ.supp ∪ A) ↦ s.scoreBias θ j.1) u
    rw [hu1, Real.sqrt_one, mul_one] at hL
    have hLs : sqNorm (fun j : Blk θ.supp (θ.supp ∪ A) ↦ s.scoreBias θ j.1) ≤
        k * CFp * ℓ := by
      unfold sqNorm
      calc ∑ j : Blk θ.supp (θ.supp ∪ A), s.scoreBias θ j.1 ^ 2
          ≤ ∑ _j : Blk θ.supp (θ.supp ∪ A), CFp * ℓ :=
            Finset.sum_le_sum fun j _ ↦ (hE1 j.1 j.2).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hℓ0)
        _ = Fintype.card (Blk θ.supp (θ.supp ∪ A)) * (CFp * ℓ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ k * (CFp * ℓ) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_blk_le θ.supp A) (by positivity)
        _ = k * CFp * ℓ := by ring
    rw [e, abs_mul, abs_of_nonneg hcs0]
    calc cs * |(fun j : Blk θ.supp (θ.supp ∪ A) ↦ s.scoreBias θ j.1) ⬝ᵥ u|
        ≤ s.α / √n * √(k * CFp * ℓ) :=
          mul_le_mul hcs (hL.trans (Real.sqrt_le_sqrt hLs)) (abs_nonneg _) (by positivity)
      _ = T1 := by simp only [T1]; ring
  -- the directional deviation, on the nets
  have hdev : |iteratedFDeriv ℝ 1 (s.Jdev θ (s.data θ ω) (θ.supp ∪ A)) Bs (fun _ ↦ hd)| ≤
      c2 * √(sqNorm hd) * Z := by
    by_contra hc'
    exact hgood (Set.mem_iUnion₂.2 ⟨A, hAadd, Set.mem_iUnion₂.2 ⟨u, hu, not_le.1 hc'⟩⟩)
  -- the mean-value remainder
  have hpop3 : ∀ b, OpBound 3 (s.popJ θ (θ.supp ∪ A)) b (s.idC2 B κ) := fun b ↦
    s.opBound_three_popJ θ h.hn h.hB hSU (h.hD1 _ hU) h.hδ h.hκ b
  have htr : ∀ b, OpBound 2 (s.Jdev θ (s.data θ ω) (θ.supp ∪ A)) b (10 * s.ω * ek) := by
    intro b
    have := (s.baseEvent_transfer θ h.hn hω hU (subset_refl _) b).2.2.1
    rwa [hUS] at this
  have hP0 : iteratedFDeriv ℝ 2 (s.popJ θ (θ.supp ∪ A)) Bs ![Δt, hd] = 0 := by
    rw [s.iteratedFDeriv_two_popJ θ h.hn, dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : (i : Fin p) ∈ θ.supp
    · rw [hPh i hi, mul_zero]
    · rw [hΔS i hi, zero_mul]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun t : ℝ ↦ iteratedFDeriv ℝ 1 (s.J (s.data θ ω) (θ.supp ∪ A)) (Bs + t • Δt)
        (fun _ ↦ hd))
      (iteratedFDeriv ℝ 2 (s.J (s.data θ ω) (θ.supp ∪ A)) (Bs + t • Δt) ![Δt, hd])
      (Set.Icc 0 1) t := by
    intro t _
    have h1 := hasDerivAt_iteratedFDeriv_line hJ 1 Bs Δt (fun _ ↦ hd) t
    have e : (Fin.cons Δt (fun _ : Fin 1 ↦ hd) : Fin 2 → (θ.supp ∪ A : Finset (Fin p)) → ℝ) =
        ![Δt, hd] := by
      funext i; fin_cases i <;> rfl
    rw [e] at h1
    exact h1.hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 (s.J (s.data θ ω) (θ.supp ∪ A)) (Bs + t • Δt) ![Δt, hd]‖ ≤ T3 := by
    intro t ht
    rw [Real.norm_eq_abs, s.iteratedFDeriv_J_split θ h.hn]
    have hm := abs_iteratedFDeriv_two_sub_le (s.contDiff_popJ θ h.hn _) hpop3
      (Bs + t • Δt) Bs Δt hd
    rw [hP0, sub_zero] at hm
    have hd2 := htr (Bs + t • Δt) ![Δt, hd]
    rw [prod_fin_two_sqrt] at hd2
    have hts : √(sqNorm (Bs + t • Δt - Bs)) ≤ √(sqNorm Δt) := by
      rw [add_sub_cancel_left, sqrt_sqNorm_smul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2.le
    have hidM : s.idC2 B κ ≤ M3 := by simp only [M3, Scales.M3]; linarith
    have ha0 : 0 ≤ √(sqNorm Δt) := Real.sqrt_nonneg _
    have k1 : s.idC2 B κ * √(sqNorm (Bs + t • Δt - Bs)) * √(sqNorm Δt) * √(sqNorm hd) ≤
        M3 * εb * εb * ch := by
      have h1 := mul_le_mul hidM (hts.trans hΔn) (Real.sqrt_nonneg _) hM3
      have h2 := mul_le_mul h1 hΔn ha0 (by positivity)
      exact mul_le_mul h2 hhd hhd0 (by positivity)
    have k2 : 10 * s.ω * ek * (√(sqNorm Δt) * √(sqNorm hd)) ≤ 10 * s.ω * ek * (εb * ch) := by
      have h10 : 0 ≤ 10 * s.ω * ek := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul hΔn hhd hhd0 hεb0) h10
    have hT3 : T3 = 10 * s.ω * ek * (εb * ch) + M3 * εb * εb * ch := by
      simp only [T3]; ring
    refine (abs_add_le _ _).trans ?_
    linarith
  have hFd := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbd 1 ⟨zero_le_one, le_rfl⟩
  simp only [Real.norm_eq_abs, sub_zero, mul_one] at hFd
  rw [hF1, hF0] at hFd
  rw [e1]
  have a1 := abs_add_le (s.popGrad θ (θ.supp ∪ A) Bs ⬝ᵥ hd)
    (iteratedFDeriv ℝ 1 (s.Jdev θ (s.data θ ω) (θ.supp ∪ A)) Bs (fun _ ↦ hd))
  have a2 := abs_sub_abs_le_abs_sub (g ⬝ᵥ hd) (s.popGrad θ (θ.supp ∪ A) Bs ⬝ᵥ hd +
    iteratedFDeriv ℝ 1 (s.Jdev θ (s.data θ ω) (θ.supp ∪ A)) Bs (fun _ ↦ hd))
  have a3 : c2 * √(sqNorm hd) * Z ≤ T2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhd hc2) hZ0
  linarith

/-- The real arithmetic at the end of the proof of `appB:lem:gain-orders`: with
`T = α(kCℓ/n)^{1/2} + c₂c_h{(z/n)^{1/2} + z/n} + (10ωe_k + M₃ce₀)ce₀c_h`, `z = x + 4kℓ`,
`e₀ ≤ 48M{(s₀ + x)/n}^{1/2}`, `e_k ≤ 48M{(s₀ + x + kℓ)/n}^{1/2}` and `4(s₀ + x + kℓ) ≤ n`:
`n · 2T²/λ ≤ (6/λ)(α²C + 16c₂²c_h² + K₃²){kℓ + x + (s₀ + x)²/n}`,
`K₃ = c_h(10ω + M₃c)c(48M)²`.

Status: proved. -/
lemma _root_.BayesEIVR.gain_arith {n α C ℓ k x s0 c2 ch ω ek e0 M3 c M lm : ℝ} (hn : 0 < n)
    (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k) (hx : 0 ≤ x) (hs0 : 0 ≤ s0)
    (hch : 0 ≤ ch) (hω : 0 ≤ ω) (hek : 0 ≤ ek) (he0 : 0 ≤ e0) (hM3 : 0 ≤ M3) (hc : 0 ≤ c)
    (hM : 0 ≤ M) (hlm : 0 < lm) (hsize : 4 * (s0 + x + k * ℓ) ≤ n)
    (he0b : e0 ≤ 48 * M * √((s0 + x) / n)) (hekb : ek ≤ 48 * M * √((s0 + x + k * ℓ) / n)) :
    n * (2 * (α * √(k * C * ℓ) / √n + c2 * ch * (√((x + 4 * k * ℓ) / n) +
        (x + 4 * k * ℓ) / n) + (10 * ω * ek + M3 * (c * e0)) * (c * e0) * ch) ^ 2 / lm) ≤
      6 / lm * (α ^ 2 * C + 16 * c2 ^ 2 * ch ^ 2 +
        (ch * (10 * ω + M3 * c) * c * (48 * M) ^ 2) ^ 2) * (k * ℓ + x + (s0 + x) ^ 2 / n) := by
  set z := x + 4 * k * ℓ
  set r0 := (s0 + x) / n
  set rk := (s0 + x + k * ℓ) / n
  set K3 := ch * (10 * ω + M3 * c) * c * (48 * M) ^ 2
  set W := (s0 + x) ^ 2 / n
  set T1 := α * √(k * C * ℓ) / √n
  set Z := √(z / n) + z / n
  set T2 := c2 * ch * Z
  set T3 := (10 * ω * ek + M3 * (c * e0)) * (c * e0) * ch
  have hkl0 : 0 ≤ k * ℓ := mul_nonneg hk hℓ
  have hz0 : 0 ≤ z := by simp only [z]; positivity
  have hzn : z / n ≤ 1 := by rw [div_le_one hn]; simp only [z]; linarith
  have hzn0 : 0 ≤ z / n := div_nonneg hz0 hn.le
  have hZ0 : 0 ≤ Z := by positivity
  have hr00 : 0 ≤ r0 := div_nonneg (by linarith) hn.le
  have hr0k : r0 ≤ rk := div_le_div_of_nonneg_right (by linarith) hn.le
  have hW : 0 ≤ W := by positivity
  -- the three terms
  have hT : (T1 + T2 + T3) ^ 2 ≤ 3 * (T1 ^ 2 + T2 ^ 2 + T3 ^ 2) := by
    nlinarith [sq_nonneg (T1 - T2), sq_nonneg (T2 - T3), sq_nonneg (T1 - T3)]
  have hT1 : n * T1 ^ 2 = α ^ 2 * C * (k * ℓ) := by
    simp only [T1]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn.le]
    field_simp
  have hT2 : n * T2 ^ 2 ≤ 4 * c2 ^ 2 * ch ^ 2 * z := by
    have hZ : Z ≤ 2 * √(z / n) := by
      have : z / n ≤ √(z / n) :=
        calc z / n = √((z / n) ^ 2) := (Real.sqrt_sq hzn0).symm
          _ ≤ √(z / n) := Real.sqrt_le_sqrt (by nlinarith)
      simp only [Z]; linarith
    have hZ2 : Z ^ 2 ≤ 4 * (z / n) := by
      have := pow_le_pow_left₀ hZ0 hZ 2
      rwa [mul_pow, Real.sq_sqrt hzn0, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
    have e : n * T2 ^ 2 = c2 ^ 2 * ch ^ 2 * (n * Z ^ 2) := by simp only [T2]; ring
    have h1 : n * Z ^ 2 ≤ 4 * z := by
      have := mul_le_mul_of_nonneg_left hZ2 hn.le
      rwa [show n * (4 * (z / n)) = 4 * z by field_simp] at this
    rw [e]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c2 ^ 2 * ch ^ 2)
    linarith
  have hT3 : n * T3 ^ 2 ≤ K3 ^ 2 * (W + k * ℓ) := by
    have hsr : √r0 ≤ √rk := Real.sqrt_le_sqrt hr0k
    have hA1 : 10 * ω * ek + M3 * (c * e0) ≤ (10 * ω + M3 * c) * (48 * M * √rk) := by
      have h1 : 10 * ω * ek ≤ 10 * ω * (48 * M * √rk) :=
        mul_le_mul_of_nonneg_left hekb (by positivity)
      have h2 : M3 * c * e0 ≤ M3 * c * (48 * M * √rk) :=
        mul_le_mul_of_nonneg_left (he0b.trans (mul_le_mul_of_nonneg_left hsr (by positivity)))
          (mul_nonneg hM3 hc)
      nlinarith
    have hA2 : c * e0 ≤ c * (48 * M * √r0) := mul_le_mul_of_nonneg_left he0b hc
    have hT30 : 0 ≤ T3 := by simp only [T3]; positivity
    have hT3le : T3 ≤ K3 * (√rk * √r0) := by
      have : T3 ≤ (10 * ω + M3 * c) * (48 * M * √rk) * (c * (48 * M * √r0)) * ch :=
        mul_le_mul_of_nonneg_right (mul_le_mul hA1 hA2 (by positivity) (by positivity)) hch
      refine this.trans (le_of_eq ?_)
      simp only [K3]; ring
    have hsq := pow_le_pow_left₀ hT30 hT3le 2
    have hrk0 : 0 ≤ rk := hr00.trans hr0k
    have e : (K3 * (√rk * √r0)) ^ 2 = K3 ^ 2 * (rk * r0) := by
      have e' : (√rk * √r0) ^ 2 = rk * r0 := by
        rw [mul_pow, Real.sq_sqrt hrk0, Real.sq_sqrt hr00]
      rw [mul_pow, e']
    rw [e] at hsq
    have hnr : n * (rk * r0) ≤ W + k * ℓ := by
      have e : n * (rk * r0) = W + k * ℓ * ((s0 + x) / n) := by
        simp only [rk, r0, W]; field_simp
      have h1 : (s0 + x) / n ≤ 1 := by rw [div_le_one hn]; linarith
      have := mul_le_mul_of_nonneg_left h1 hkl0
      linarith
    have h1 := mul_le_mul_of_nonneg_left hsq hn.le
    have h2 := mul_le_mul_of_nonneg_left hnr (sq_nonneg K3)
    calc n * T3 ^ 2 ≤ n * (K3 ^ 2 * (rk * r0)) := h1
      _ = K3 ^ 2 * (n * (rk * r0)) := by ring
      _ ≤ _ := h2
  have hsum : n * T1 ^ 2 + n * T2 ^ 2 + n * T3 ^ 2 ≤
      (α ^ 2 * C + 16 * c2 ^ 2 * ch ^ 2 + K3 ^ 2) * (k * ℓ + x + W) := by
    have hzx : z = x + 4 * (k * ℓ) := by simp only [z]; ring
    rw [hzx] at hT2
    have p : 0 ≤ α ^ 2 * C * (x + W) + 12 * (c2 ^ 2 * ch ^ 2) * x +
        16 * (c2 ^ 2 * ch ^ 2) * W + K3 ^ 2 * x := by positivity
    have key : (α ^ 2 * C + 16 * c2 ^ 2 * ch ^ 2 + K3 ^ 2) * (k * ℓ + x + W) =
        α ^ 2 * C * (k * ℓ) + 4 * c2 ^ 2 * ch ^ 2 * (x + 4 * (k * ℓ)) + K3 ^ 2 * (W + k * ℓ) +
          (α ^ 2 * C * (x + W) + 12 * (c2 ^ 2 * ch ^ 2) * x +
            16 * (c2 ^ 2 * ch ^ 2) * W + K3 ^ 2 * x) := by ring
    rw [key]
    linarith only [hT1, hT2, hT3, p]
  calc n * (2 * (T1 + T2 + T3) ^ 2 / lm) = 2 / lm * (n * (T1 + T2 + T3) ^ 2) := by ring
    _ ≤ 2 / lm * (3 * (n * T1 ^ 2 + n * T2 ^ 2 + n * T3 ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hT hn.le).trans
          (le_of_eq ?_)) (by positivity)
        ring
    _ ≤ 2 / lm * (3 * ((α ^ 2 * C + 16 * c2 ^ 2 * ch ^ 2 + K3 ^ 2) * (k * ℓ + x + W))) := by
        gcongr
    _ = _ := by ring

/-- Lemma `appB:lem:gain-orders` at a fixed `n`. Assume `GeoHyp` at the level `x` (the hypotheses
of `appB:thm:geometry` and the requirements absorbed by "for all large `n`"), `ε_b(x) ≤ r/4`,
E1 at `n` with constant `C_F`, `ℓ = log(e(p - |S₀|)) ≥ 1`, `x ≥ 0` and
`4(|S₀| + x + s̄ℓ) ≤ n`. At a point of the base event at level `x` outside the bad set of the
nets, every `A ⊆ S₀ᶜ` with `1 ≤ |A| ≤ s̄` has `0 ≤ γ_A` and
`nγ_A ≤ c₁{|A|ℓ + x + (|S₀| + x)²/n}` with `c₁ = gainC1 B κ ε₀ r C_F`.

Proof as in the paper, with one change of bookkeeping: the score split `appB:eq:scoresplit` is
applied along the deterministic direction `h = effDir (0, y)`, for which
`D_hJ_U(b̂_{S₀}, 0_A) = yᵀ∇_AJ_U(b̂_{S₀}, 0_A)`; its three terms are the population score
`αL_A/(√n v(β⋆))`, the directional deviation at `(β⋆, 0_A)` (bounded on the nets by
`appB:eq:dirtail` at `z_k`), and the mean-value remainder along `(b̂_{S₀} - β⋆, 0)`, bounded by
`(10ωe_k(x) + M₃ε_b)ε_b c_h` because `∇²E₀[J_U](β⋆, 0_A)h` vanishes on `S₀`
(`gain_net_point`). The `½`-net gives `‖∇_AJ_U(b̂_{S₀}, 0_A)‖ ≤ 2T`, strong convexity gives
`γ_A ≤ ‖∇_AJ_U(b̂_{S₀}, 0_A)‖²/(2λ₋)` (`gain_le_grad`), and `gain_arith` collects the terms.

Status: proved. -/
theorem gain_fixed {sbar : ℕ} {B κ δ ε₀ r x ε CF : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {ω : Noise n p} (hω : ω ∈ s.baseEvent θ sbar κ B x) (hgood : ω ∉ s.gainBad θ sbar B κ r x)
    (hεb : s.epsBx θ κ B ε₀ x ≤ r / 4)
    (hE1 : ∀ j ∉ θ.supp, s.scoreBias θ j ^ 2 ≤
      CF * Real.log (Real.exp 1 * ((p : ℝ) - θ.supp.card)))
    (hℓ : 1 ≤ Real.log (Real.exp 1 * ((p : ℝ) - θ.supp.card))) (hx0 : 0 ≤ x)
    (hsize : 4 * (θ.supp.card + x + sbar * Real.log (Real.exp 1 * ((p : ℝ) - θ.supp.card))) ≤
      n)
    {A : Finset (Fin p)} (hA : A ⊆ θ.suppᶜ) (hA1 : 1 ≤ A.card) (hAs : A.card ≤ sbar) :
    0 ≤ s.gain θ (s.data θ ω) A ∧
      n * s.gain θ (s.data θ ω) A ≤ s.gainC1 B κ ε₀ r CF *
        (A.card * Real.log (Real.exp 1 * ((p : ℝ) - θ.supp.card)) + x +
          (θ.supp.card + x) ^ 2 / n) := by
  have hSU : θ.supp ⊆ θ.supp ∪ A := Finset.subset_union_left
  have hdisj : Disjoint A θ.supp := by
    rw [Finset.disjoint_left]; intro a ha haS; exact (Finset.mem_compl.1 (hA ha)) haS
  have hUS : (θ.supp ∪ A) \ θ.supp = A := by
    rw [Finset.union_sdiff_left]; exact Finset.sdiff_eq_self_of_disjoint hdisj
  have hU : θ.supp ∪ A ∈ θ.calU sbar := Truth.mem_calU.2 ⟨hSU, by rw [hUS]; exact hAs⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans h.hB
  obtain ⟨hg0, hgle, hgS⟩ := gain_le_grad h hω hU
  refine ⟨hg0, ?_⟩
  set ℓ := Real.log (Real.exp 1 * ((p : ℝ) - θ.supp.card)) with hℓdef
  set g := s.grad (s.data θ ω) (θ.supp ∪ A) (pad (θ.supp ∪ A) (s.bhat (s.data θ ω) θ.supp))
  set T := s.α * √(A.card * max CF 0 * ℓ) / √n +
        s.dirC2 B κ r * s.effC B κ ε₀ *
          (√(θ.gainZ x A.card / n) + θ.gainZ x A.card / n) +
        (10 * s.ω * s.tol θ κ B x A.card + s.M3 B κ * s.epsBx θ κ B ε₀ x) *
          s.epsBx θ κ B ε₀ x * s.effC B κ ε₀
  have hkey : ∀ u ∈ θ.gainNet A,
      |u ⬝ᵥ (fun j : Blk θ.supp (θ.supp ∪ A) ↦ g j.1)| ≤ T := fun u hu ↦
    gain_net_point h hω hgood hεb hE1 hℓ hx0 hA hA1 hAs hu
  -- the gradient from the nets
  have hnet := (θ.gainNet_spec A).1
  have hne : Nonempty (Blk θ.supp (θ.supp ∪ A)) := by
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
    exact ⟨⟨⟨a, Finset.mem_union_right _ ha⟩, Finset.mem_compl.1 (hA ha)⟩⟩
  have hN := hnet.nonempty
  have hgB := sqrt_sqNorm_le_two_mul_sup' hnet hN (fun j : Blk θ.supp (θ.supp ∪ A) ↦ g j.1)
  have hsup := Finset.sup'_le hN _ hkey
  have hgg : sqNorm g = sqNorm (fun j : Blk θ.supp (θ.supp ∪ A) ↦ g j.1) := by
    unfold sqNorm
    exact sum_eq_sum_blk (S := θ.supp) (fun i ↦ g i ^ 2) (fun i hi ↦ by rw [hgS i hi]; ring)
  have hg2T : √(sqNorm g) ≤ 2 * T := by
    rw [hgg]; exact hgB.trans (mul_le_mul_of_nonneg_left hsup (by norm_num))
  have hg4 : sqNorm g ≤ (2 * T) ^ 2 := sqNorm_le_of_sqrt_le' hg2T
  have hlm := s.lamMinus_pos h.hε B
  have hγ : s.gain θ (s.data θ ω) A ≤ 2 * T ^ 2 / s.lamMinus ε₀ B := by
    refine hgle.trans ?_
    rw [div_le_div_iff₀ (by positivity) hlm]
    nlinarith only [hg4, hlm]
  -- the arithmetic
  have hk0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hks : (A.card : ℝ) ≤ sbar := by exact_mod_cast hAs
  have hkl : (A.card : ℝ) * ℓ ≤ sbar * ℓ := mul_le_mul_of_nonneg_right hks (by linarith)
  have hsize' : 4 * ((θ.supp.card : ℝ) + x + A.card * ℓ) ≤ n := by linarith
  have hM0 : 0 ≤ 1 + √(s.τx ^ 2 + κ) * (B + s.τz⁻¹) := by
    have : 0 ≤ B + s.τz⁻¹ := add_nonneg hB0 (inv_nonneg.2 s.τz_pos.le)
    have := mul_nonneg (Real.sqrt_nonneg (s.τx ^ 2 + κ)) this
    linarith
  have hs0 : (0 : ℝ) ≤ θ.supp.card := Nat.cast_nonneg _
  have hu0 : θ.uval x 0 / n = 4 * (((θ.supp.card : ℝ) + x) / n) := by
    simp only [Truth.uval, Nat.cast_zero, zero_mul, add_zero]; ring
  have huk : θ.uval x A.card / n = 4 * (((θ.supp.card : ℝ) + x + A.card * ℓ) / n) := by
    simp only [Truth.uval]; ring
  have hr0 : 0 ≤ ((θ.supp.card : ℝ) + x) / n := div_nonneg (by linarith) hn'.le
  have hrk : 0 ≤ ((θ.supp.card : ℝ) + x + A.card * ℓ) / n :=
    div_nonneg (by have := mul_nonneg hk0 (by linarith : (0 : ℝ) ≤ ℓ); linarith) hn'.le
  have hkl0 : 0 ≤ (A.card : ℝ) * ℓ := mul_nonneg hk0 (by linarith)
  have hu00 : 0 ≤ θ.uval x 0 / n := by rw [hu0]; exact mul_nonneg (by norm_num) hr0
  have huk0 : 0 ≤ θ.uval x A.card / n := by rw [huk]; exact mul_nonneg (by norm_num) hrk
  have he0 := s.tol_le θ (κ := κ) hB0 hu00 hu0.le
    (by rw [mul_div_assoc', div_le_one hn']; linarith)
  have hek := s.tol_le θ (κ := κ) hB0 huk0 huk.le
    (by rw [mul_div_assoc', div_le_one hn']; linarith)
  have he00 := s.tol_nonneg θ (κ := κ) hB0 hu00
  have hek0 := s.tol_nonneg θ (κ := κ) hB0 huk0
  have hεbe : s.epsBx θ κ B ε₀ x = 2 * √s.ω / s.lamMinus ε₀ B * s.tol θ κ B x 0 := by
    simp only [epsBx]; ring
  have hz : θ.gainZ x A.card = x + 4 * A.card * ℓ := rfl
  have harith := gain_arith (α := s.α) (c2 := s.dirC2 B κ r) hn' (le_max_right CF 0)
    (by linarith : (0 : ℝ) ≤ ℓ) hk0
    hx0 hs0 (s.effC_nonneg (B := B) h.hκ h.hε)
    s.ω_pos.le hek0 he00 (s.M3_nonneg (B := B) h.hκ)
    (by positivity : 0 ≤ 2 * √s.ω / s.lamMinus ε₀ B)
    hM0 hlm hsize' he0 hek
  rw [← hεbe, ← hz] at harith
  calc n * s.gain θ (s.data θ ω) A ≤ n * (2 * T ^ 2 / s.lamMinus ε₀ B) :=
        mul_le_mul_of_nonneg_left hγ hn'.le
    _ ≤ _ := harith
    _ = _ := by simp only [gainC1, gainK3, ℓ]

/-- For `n ≥ 5`, `1 ≤ log(e + log n) ≤ log n`. -/
lemma gainLevel_bounds {n : ℕ} (hn : 5 ≤ n) :
    1 ≤ gainLevel n ∧ gainLevel n ≤ Real.log n := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have hepos := Real.exp_pos 1
  constructor
  · rw [gainLevel, Real.le_log_iff_exp_le (by positivity)]; linarith
  · rw [gainLevel]
    apply Real.log_le_log (by positivity)
    have h1 : Real.log n ≤ n / Real.exp 1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / Real.exp 1 by positivity)
      rw [Real.log_div (by positivity) hepos.ne', Real.log_exp] at this
      linarith
    have h2 : Real.exp 1 + n / Real.exp 1 ≤ n := by
      rw [div_eq_mul_inv]
      have hinv : (Real.exp 1)⁻¹ ≤ 1 / 2.718 := by
        rw [inv_le_comm₀ hepos (by norm_num)]; norm_num; linarith
      nlinarith
    linarith

lemma gainC1_nonneg {B κ ε₀ r CF : ℝ} (hε : 0 < ε₀) : 0 ≤ s.gainC1 B κ ε₀ r CF := by
  have := s.lamMinus_pos hε B
  have : 0 ≤ max CF 0 := le_max_right _ _
  unfold gainC1; positivity

end Scales

namespace Problem

variable {P : Problem} {s : Scales}

/-- Lemma `appB:lem:gain-orders` (Order of the realized gain). Assume A1, A2, C1, D1, the radius
condition, `ε₀ > 0`, D2 for all large `n`, and E1 with constant `C_F`. With the explicit constant
`c₁ = gainC1 B κ ε₀ r C_F`, depending only on `C_F` and the fixed constants, and the explicit event
`gainEvent` (the base event at `x = log(e + log n) = log log(e^e n)` without the bad set of the
`½`-nets):

(a) for all large `n`, `P₀(gainEventᶜ) ≤ 105/log n`;

(b) for all large `n`, at every point of `gainEvent`, every `A ⊆ S₀ᶜ` with `1 ≤ |A| ≤ s̄` has
`0 ≤ γ_A`, `nγ_A ≤ c₁{|A| log(e(p - |S₀|)) + x + (|S₀| + x)²/n}` and `nγ_A ≤ 2c₁nρ`.

Departure: the bounds hold on `gainEvent` itself; the paper states them on its intersection with
`𝓔₀`, which is contained in it.

Status: proved. -/
theorem gain_orders (hA1 : P.A1) (hA2 : P.A2) {B κ r ε₀ CF : ℝ} {δD : ℕ → ℝ}
    (hC1 : P.C1 B) (hD1 : P.D1 s κ δD) (hr : s.RadiusCond B r) (hε : 0 < ε₀)
    (hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r) (hE1 : P.E1 s CF) :
    (∀ᶠ n in atTop, noiseLaw n (P.p n) (s.gainEvent (P.θ n) (P.sbar n) κ B r)ᶜ ≤
      ENNReal.ofReal (105 / Real.log n)) ∧
    ∀ᶠ n in atTop, ∀ ω ∈ s.gainEvent (P.θ n) (P.sbar n) κ B r,
      ∀ A : Finset (Fin (P.p n)), A ⊆ (P.θ n).suppᶜ → 1 ≤ A.card → A.card ≤ P.sbar n →
        0 ≤ s.gain (P.θ n) (s.data (P.θ n) ω) A ∧
        n * s.gain (P.θ n) (s.data (P.θ n) ω) A ≤ s.gainC1 B κ ε₀ r CF *
          (A.card * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) + gainLevel n +
            (P.s0 n + gainLevel n) ^ 2 / n) ∧
        n * s.gain (P.θ n) (s.data (P.θ n) ω) A ≤ 2 * s.gainC1 B κ ε₀ r CF * (n * P.ρ n) := by
  obtain ⟨n0, hn0⟩ := hC1.exists
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hn0
  obtain ⟨-, -, -, hεb⟩ := orders_b s hA1 hA2 (κ := κ) hε hB0
  obtain ⟨hρ, -, hle⟩ := orders_a hA1 hA2
  have hεb4 := hεb.eventually (Iic_mem_nhds (by linarith [hr.1] : (0 : ℝ) < r / 4))
  have hρ4 : ∀ᶠ n in atTop, P.ρ n ≤ 1 / 4 :=
    hρ.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_geoHyp hA1 hA2 hC1 hD1 hr hε hD2, hA1.1, eventually_ge_atTop 5]
      with n h hA hn5
    obtain ⟨⟨-, -, hhD, hhD4⟩, -, -⟩ :=
      s.identification (P.θ n) h.hn h.hB h.hκ h.hδ0 h.hδ h.hD1 h.hr h.hε h.hD2
    obtain ⟨hx1, hxl⟩ := Scales.gainLevel_bounds hn5
    have hβ : √(sqNorm (s.betaStar (P.θ n))) ≤ B + r := by
      have e : s.betaStar (P.θ n) = (s.betaStar (P.θ n) - restr (P.θ n).supp (P.θ n).β0) +
          restr (P.θ n).supp (P.θ n).β0 := by abel
      rw [e]
      refine (sqrt_sqNorm_add_le _ _).trans ?_
      rw [sqNorm_restr ((P.θ n).β0_zero_off (subset_refl _))]
      linarith [h.hB, h.hr.1]
    have hp : (P.θ n).supp.card < P.p n := by unfold s0 at hA; omega
    have hD1u : ∀ U ∈ (P.θ n).calU (P.sbar n), ∀ v : Fin (P.p n) → ℝ, (∀ j ∉ U, v j = 0) →
        v ⬝ᵥ ((P.θ n).G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v :=
      fun U hU v hv ↦ (h.hD1 U hU v hv).2
    have h1 := s.baseEvent_compl_le (P.θ n) h.hn hp hx1 h.hB hD1u
    have h2 := s.gainBad_le (P.θ n) h.hn hp (sbar := P.sbar n) (κ := κ) (x := gainLevel n)
      (by linarith) h.hB hD1u hβ
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hex : Real.exp (-gainLevel n) = 1 / (Real.exp 1 + Real.log n) := by
      rw [Real.exp_neg, gainLevel, Real.exp_log (by positivity), one_div]
    unfold Scales.gainEvent
    rw [Set.compl_inter, compl_compl]
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add h1 h2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hex]
    have : 1 / (Real.exp 1 + Real.log n) ≤ 1 / Real.log n :=
      one_div_le_one_div_of_le hl (by linarith [Real.exp_pos 1])
    have e : 105 / Real.log n = 105 * (1 / Real.log n) := by ring
    rw [e]; nlinarith
  · filter_upwards [eventually_geoHyp hA1 hA2 hC1 hD1 hr hε hD2, hE1, eventually_orders hA1, hle,
      hρ4, hεb4, eventually_ge_atTop 5] with n h hE hord hρn hρ4n hεbn hn5
    intro ω hω A hA hA1' hAs
    obtain ⟨hx1, hxl⟩ := Scales.gainLevel_bounds hn5
    have hB0' : 0 ≤ B := (Real.sqrt_nonneg _).trans h.hB
    have h' := h.mono_level hxl
    have hεb' : s.epsBx (P.θ n) κ B ε₀ (gainLevel n) ≤ r / 4 := by
      refine le_trans ?_ hεbn
      rw [epsB_eq]
      unfold Scales.epsBx
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (s.tol_mono (P.θ n) hB0' hxl) (by positivity)) (s.lamMinus_pos hε B).le
    obtain ⟨hℓ, -, -, -, hlog, -, -, hn1⟩ := hord
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    have hmρ := mul_ρ hn1 (P := P)
    have hsize : 4 * ((P.θ n).supp.card + gainLevel n + P.sbar n *
        Real.log (Real.exp 1 * ((P.p n : ℝ) - (P.θ n).supp.card))) ≤ n := by
      have : (n : ℝ) * P.ρ n ≤ n / 4 := by nlinarith
      unfold s0 at hmρ
      linarith
    have hE' : ∀ j ∉ (P.θ n).supp, s.scoreBias (P.θ n) j ^ 2 ≤
        CF * Real.log (Real.exp 1 * ((P.p n : ℝ) - (P.θ n).supp.card)) := hE
    obtain ⟨hg0, hg⟩ := Scales.gain_fixed h' hω.1 hω.2 hεb' hE' hℓ (by linarith) hsize hA hA1'
      hAs
    refine ⟨hg0, hg, hg.trans ?_⟩
    -- the braces are at most `2nρ`
    set ℓ := Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
    have hℓ0 : 0 ≤ ℓ := by linarith
    have hks : (A.card : ℝ) * ℓ ≤ P.sbar n * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hAs) hℓ0
    have hs0 : (0 : ℝ) ≤ P.s0 n := Nat.cast_nonneg _
    have hsb : (0 : ℝ) ≤ P.sbar n * ℓ := by positivity
    have hsx : (P.s0 n : ℝ) + gainLevel n ≤ n := by
      have h0 := mul_nonneg (Nat.cast_nonneg (P.sbar n)) (show 0 ≤ Real.log (Real.exp 1 *
        ((P.p n : ℝ) - (P.θ n).supp.card)) from hℓ0)
      have hs : (P.s0 n : ℝ) = (P.θ n).supp.card := rfl
      rw [hs]; linarith
    have hsq : ((P.s0 n : ℝ) + gainLevel n) ^ 2 / n ≤ P.s0 n + gainLevel n := by
      rw [div_le_iff₀ hn', sq]
      exact mul_le_mul_of_nonneg_left hsx (by linarith)
    have hR : (A.card : ℝ) * ℓ + gainLevel n + (P.s0 n + gainLevel n) ^ 2 / n ≤
        2 * (n * P.ρ n) := by
      rw [hmρ]; linarith
    have hc := s.gainC1_nonneg (B := B) (κ := κ) (r := r) (CF := CF) hε
    calc s.gainC1 B κ ε₀ r CF * ((A.card : ℝ) * ℓ + gainLevel n +
          (P.s0 n + gainLevel n) ^ 2 / n) ≤ s.gainC1 B κ ε₀ r CF * (2 * (n * P.ρ n)) :=
          mul_le_mul_of_nonneg_left hR hc
      _ = _ := by ring

/-- Every property that holds for all large `n` on the base event `𝓔₀` (`x = log n`) holds for all
large `n` on the control event, since `𝓔_co ⊆ 𝓔₀` (the deterministic consequences of `𝓔₀` in
`appB:lem:control`(b)).

Status: proved. -/
theorem control_of_base {κ B r : ℝ} {Q : ∀ n : ℕ, Noise n (P.p n) → Prop}
    (h : ∀ᶠ n in atTop, ∀ ω ∈ s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n), Q n ω) :
    ∀ᶠ n in atTop, ∀ ω ∈ s.controlEvent (P.θ n) (P.sbar n) κ B r, Q n ω :=
  h.mono fun _ h ω hω ↦ h ω hω.1

/-- Lemma `appB:lem:control`(a) (The control event). Assume A1, A2, C1, Condition
`cond:calibration` and E1. For all large `n`, `P₀(𝓔_coᶜ) ≤ 177/log n`: the union bound over
`P₀(𝓔₀ᶜ) ≤ 72/n ≤ 72/log n` (`baseEvent_log_compl_le`) and `P₀(gainEventᶜ) ≤ 105/log n`
(`gain_orders`).

Status: proved. -/
theorem control_a (hA1 : P.A1) (hA2 : P.A2) {B κ ε₀ r r₃ CF : ℝ} {δD : ℕ → ℝ}
    (hC1 : P.C1 B) (hcal : P.Calibration s B κ ε₀ r r₃ δD) (hE1 : P.E1 s CF) :
    ∀ᶠ n in atTop, noiseLaw n (P.p n) (s.controlEvent (P.θ n) (P.sbar n) κ B r)ᶜ ≤
      ENNReal.ofReal (177 / Real.log n) := by
  have hcal' := hcal
  obtain ⟨hε, -, hr, -, hD1, hD23⟩ := hcal
  have hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r := hD23.mono fun _ h ↦ h.1
  filter_upwards [(event hA1 hA2 hC1 hcal' hE1).2,
    (gain_orders hA1 hA2 hC1 hD1 hr hε hD2 hE1).1, eventually_ge_atTop 2] with n h1 h2 hn2
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hln : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn').trans (by linarith)
  unfold Scales.controlEvent
  rw [Set.compl_inter]
  refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have : 72 / (n : ℝ) ≤ 72 / Real.log n := div_le_div_of_nonneg_left (by norm_num) hl hln
  have e : 177 / Real.log n = 72 / Real.log n + 105 / Real.log n := by ring
  linarith

/-- Lemma `appB:lem:control`(b) (The control event). Assume A1, A2, C1, Condition
`cond:calibration` and E1. For all large `n`, at every point `ω` of `𝓔_co`: `ω ∈ 𝓔₀`, so the moment
bounds `appB:eq:moments` hold at `x = log n` over `𝒰` (the definition of `baseEvent`); the transfer
bounds `appB:eq:transfer` hold over `𝒰`; the clauses of the regularity event hold; and the bound of
`appB:lem:gain-orders` holds for every `A ⊆ S₀ᶜ` with `1 ≤ |A| ≤ s̄`. The conclusions of
`appB:thm:geometry`, `appB:lem:fit` and `appB:lem:M4` on `𝓔_co` are `control_geometry`,
`control_fit` and `control_fourth_deriv`.

Status: proved. -/
theorem control_b (hA1 : P.A1) (hA2 : P.A2) {B κ ε₀ r r₃ CF : ℝ} {δD : ℕ → ℝ}
    (hC1 : P.C1 B) (hcal : P.Calibration s B κ ε₀ r r₃ δD) (hE1 : P.E1 s CF) :
    ∀ᶠ n in atTop, ∀ ω ∈ s.controlEvent (P.θ n) (P.sbar n) κ B r,
      ω ∈ s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n) ∧
      (∀ U ∈ (P.θ n).calU (P.sbar n), ∀ T ⊆ U, ∀ b : T → ℝ,
        |s.Jdev (P.θ n) (s.data (P.θ n) ω) T b| ≤
            s.tol (P.θ n) κ B (Real.log n) (U \ (P.θ n).supp).card / 2 ∧
          OpBound 1 (s.Jdev (P.θ n) (s.data (P.θ n) ω) T) b
            (2 * √s.ω * s.tol (P.θ n) κ B (Real.log n) (U \ (P.θ n).supp).card) ∧
          OpBound 2 (s.Jdev (P.θ n) (s.data (P.θ n) ω) T) b
            (10 * s.ω * s.tol (P.θ n) κ B (Real.log n) (U \ (P.θ n).supp).card) ∧
          OpBound 3 (s.Jdev (P.θ n) (s.data (P.θ n) ω) T) b
            (72 * √s.ω ^ 3 * s.tol (P.θ n) κ B (Real.log n) (U \ (P.θ n).supp).card) ∧
          |s.r (s.data (P.θ n) ω) T b - s.E0 (P.θ n) (fun D ↦ s.r D T b)| ≤
            s.tol (P.θ n) κ B (Real.log n) (U \ (P.θ n).supp).card * s.v b) ∧
      s.RegEvent (P.θ n) (P.sbar n) B κ ε₀ r (s.data (P.θ n) ω) ∧
      ∀ A : Finset (Fin (P.p n)), A ⊆ (P.θ n).suppᶜ → 1 ≤ A.card → A.card ≤ P.sbar n →
        0 ≤ s.gain (P.θ n) (s.data (P.θ n) ω) A ∧
        n * s.gain (P.θ n) (s.data (P.θ n) ω) A ≤ s.gainC1 B κ ε₀ r CF *
          (A.card * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) + gainLevel n +
            (P.s0 n + gainLevel n) ^ 2 / n) ∧
        n * s.gain (P.θ n) (s.data (P.θ n) ω) A ≤ 2 * s.gainC1 B κ ε₀ r CF * (n * P.ρ n) := by
  have hcal' := hcal
  obtain ⟨hε, -, hr, -, hD1, hD23⟩ := hcal
  have hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r := hD23.mono fun _ h ↦ h.1
  filter_upwards [(event hA1 hA2 hC1 hcal' hE1).1, (gain_orders hA1 hA2 hC1 hD1 hr hε hD2 hE1).2,
    hA1.1] with n hreg hgain hA
  intro ω hω
  have hn : 0 < n := by unfold s0 at hA; omega
  exact ⟨hω.1, fun U hU T hT b ↦ s.baseEvent_transfer (P.θ n) hn hω.1 hU hT b, hreg ω hω.1,
    hgain ω hω.2⟩

/-- Lemma `appB:lem:control`(b), the conclusions of `appB:thm:geometry` on the control event
(E1 is not needed for them).

Status: proved. -/
theorem control_geometry (hA1 : P.A1) (hA2 : P.A2) {B κ ε₀ r r₃ : ℝ} {δD : ℕ → ℝ}
    (hC1 : P.C1 B) (hcal : P.Calibration s B κ ε₀ r r₃ δD) :
    ∀ᶠ n in atTop, ∀ ω ∈ s.controlEvent (P.θ n) (P.sbar n) κ B r,
      let θ := P.θ n
      let D := s.data θ ω
      let ε := P.epsMom s κ B n
      -- (a)
      (sqNorm D.Y ≤ (2 + (s.τx ^ 2 + κ) * B ^ 2) * (n * s.σ ^ 2) ∧
        ∀ (S : Finset (Fin (P.p n))) (b : S → ℝ), s.IsMinimizer D S b →
          sqNorm b ≤ (Real.exp (2 + (s.τx ^ 2 + κ) * B ^ 2) - 1) / s.ω) ∧
      -- (b)
      (∀ T ∈ θ.calU (P.sbar n),
        (∀ b : T → ℝ, √(sqNorm (b - restr T θ.β0)) ≤ r →
          (∀ k : T → ℝ,
            s.lamMinus ε₀ B * sqNorm k ≤ iteratedFDeriv ℝ 2 (s.J D T) b ![k, k] ∧
            iteratedFDeriv ℝ 2 (s.J D T) b ![k, k] ≤ s.lamPlus B κ * sqNorm k) ∧
          OpBound 3 (s.J D T) b (s.M3 B κ)) ∧
        ∀ b b' u w : T → ℝ,
          |iteratedFDeriv ℝ 2 (s.J D T) b ![u, w] - iteratedFDeriv ℝ 2 (s.popJ θ T) b' ![u, w]| ≤
            (10 * s.ω * ε + s.M3 B κ * √(sqNorm (b - b'))) * √(sqNorm u) * √(sqNorm w)) ∧
      -- (c)
      (∀ T ∈ θ.calU (P.sbar n),
        s.IsMinimizer D T (s.bhat D T) ∧ (∀ b', s.IsMinimizer D T b' → b' = s.bhat D T) ∧
        √(sqNorm (s.bhat D T - restr T θ.β0)) < r ∧ √(sqNorm (s.bhat D T)) ≤ B + r ∧
        s.v (s.bhat D T) ≤ 1 + s.ω * (B + r) ^ 2 ∧
        ∀ b : T → ℝ, r ≤ √(sqNorm (b - restr T θ.β0)) →
          s.J D T b - s.J D T (restr T θ.β0) ≤ s.J D T b - s.J D T (s.bhat D T) ∧
          ε₀ * s.DeltaM B r / 2 ≤ s.J D T b - s.J D T (restr T θ.β0)) ∧
      -- (d)
      (∀ T ∈ θ.calU (P.sbar n), ∀ L : ℝ, (∀ j ∉ θ.supp, |s.scoreBias θ j| ≤ L) →
        √(sqNorm (s.bhat D T - pad T (s.betaStar θ))) ≤
          (s.lamMinus ε₀ B)⁻¹ * (s.α * √(((T \ θ.supp).card : ℝ) / n) * L + 2 * √s.ω * ε)) ∧
      -- (e)
      (∀ U ∈ θ.calU (P.sbar n),
        opNormRect (s.Hblk D θ.supp (U \ θ.supp)) ≤
            s.α ^ 2 * opNormRect (θ.Gblk s θ.supp (U \ θ.supp)) + s.ω * ε ∧
          s.α ^ 2 * opNormRect (θ.Gblk s θ.supp (U \ θ.supp)) + s.ω * ε ≤
            s.α ^ 2 * θ.crossCorr s (P.sbar n) + s.ω * ε) := by
  obtain ⟨hε, -, hr, -, hD1, hD23⟩ := hcal
  have hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r := hD23.mono fun _ h ↦ h.1
  exact control_of_base (geometry hA1 hA2 hC1 hD1 hr hε hD2)

/-- Lemma `appB:lem:control`(b), the conclusions of `appB:lem:fit` on the control event.

Status: proved. -/
theorem control_fit (hA1 : P.A1) (hA2 : P.A2) {B κ ε₀ r r₃ : ℝ} {δD : ℕ → ℝ}
    (hC1 : P.C1 B) (hcal : P.Calibration s B κ ε₀ r r₃ δD) :
    ∀ᶠ n in atTop, ∀ ω ∈ s.controlEvent (P.θ n) (P.sbar n) κ B r,
      √(sqNorm (s.bhat (s.data (P.θ n) ω) (P.θ n).supp - s.betaStar (P.θ n))) ≤
          P.epsB s κ B ε₀ n ∧
        √(sqNorm (s.bhat (s.data (P.θ n) ω) (P.θ n).supp - restr (P.θ n).supp (P.θ n).β0)) ≤
          r / 2 ∧
        |s.v (s.bhat (s.data (P.θ n) ω) (P.θ n).supp) - s.v (s.betaStar (P.θ n))| ≤
          2 * s.ω * (B + r) * P.epsB s κ B ε₀ n ∧
        |s.r (s.data (P.θ n) ω) (P.θ n).supp (s.bhat (s.data (P.θ n) ω) (P.θ n).supp) /
              s.v (s.bhat (s.data (P.θ n) ω) (P.θ n).supp)
            - s.E0 (P.θ n) (fun D ↦ s.r D (P.θ n).supp (s.betaStar (P.θ n))) /
              s.v (s.betaStar (P.θ n))| ≤
          s.tol (P.θ n) κ B (Real.log n) 0 + s.fitC1 B κ r * P.epsB s κ B ε₀ n ∧
        max 1 (s.v (s.betaStar (P.θ n)) - 2 * s.ω * (B + r) * P.epsB s κ B ε₀ n) ≤
          s.v (s.bhat (s.data (P.θ n) ω) (P.θ n).supp) := by
  obtain ⟨hε, -, hr, -, hD1, hD23⟩ := hcal
  have hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r := hD23.mono fun _ h ↦ h.1
  exact control_of_base (fit hA1 hA2 hC1 hD1 hr hε hD2)

/-- Lemma `appB:lem:control`(b), the conclusions of `appB:lem:M4` on the control event.

Status: proved. -/
theorem control_fourth_deriv (hA1 : P.A1) (hA2 : P.A2) {B κ ε₀ r r₃ : ℝ} {δD : ℕ → ℝ}
    (hC1 : P.C1 B) (hcal : P.Calibration s B κ ε₀ r r₃ δD) :
    ∀ᶠ n in atTop, ∀ ω ∈ s.controlEvent (P.θ n) (P.sbar n) κ B r,
      ∀ T ∈ (P.θ n).calU (P.sbar n),
        √(sqNorm (s.bhat (s.data (P.θ n) ω) T - restr T (P.θ n).β0)) ≤ r / 2 →
        ∀ b : T → ℝ, √(sqNorm (b - s.bhat (s.data (P.θ n) ω) T)) ≤ r / 2 →
        ∀ k : T → ℝ, sqNorm k = 1 →
          |s.d4J (s.data (P.θ n) ω) T b k 0| ≤ s.M4reg B κ r ∧
            |iteratedFDeriv ℝ 4 (s.J (s.data (P.θ n) ω) T) b (fun _ ↦ k)| ≤ s.M4reg B κ r := by
  obtain ⟨hε, -, hr, -, hD1, hD23⟩ := hcal
  have hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r := hD23.mono fun _ h ↦ h.1
  exact control_of_base (fourth_deriv hA1 hA2 hC1 hD1 hr hε hD2)

end Problem

end BayesEIVR
