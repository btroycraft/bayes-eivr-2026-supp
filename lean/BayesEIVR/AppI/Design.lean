import BayesEIVR.AppI.DesignAux
import BayesEIVR.AppC.Sandwich

/-!
# Appendix I: The design lemma

Paper: Appendix I, Subsection `appI:sec:design` (The design lemma), definitions preceding
Lemma `appI:lem:design` and Lemma `appI:lem:design` itself (`main.tex`, lines 5935--6040).

For a Gaussian design sequence `G : GaussProblem` with `X₀` having i.i.d. `N(0, τ_x² σ²)` entries
(`designLaw s n (G.p n)`), we define the constants `r = designR s B`, `Δᵐ = designDeltaM s B`,
`κ = designKappa s B`, `r₃ = designR3 s B`, `C_F = designCF s B`, the deviation sequence
`δ_D = designDelta s G`, the matched Hessian `matchedHess s β` (`∇²F^m_β(β)`), and the five-clause
design event `designEvent s B G n` (`cE_des`).

## Main results

* `rCal_designKappa`: `s.rCal B (designKappa s B) = designR s B` (exact match with `dprime_fixed`).
* `matchedHess_eq_iteratedFDeriv`: `hᵀ (matchedHess s β) k = D²F^m_β(β)[h, k]`.
* `pop_perturb_bounds`: deterministic perturbation bounds on `q⋆`, `(1 - α)ω‖β⋆‖² - q⋆` and
  `∇²E₀[J_{S₀}](β⋆) - ∇²F^m_{β₀}(β₀)` in terms of `‖G_{S₀} - τ_x² I‖_op`, `‖β⋆ - β_{0,S₀}‖`, and
  `1/n`, with an explicit constant `popPerturbC s B` independent of `|S₀|`.
* `design_det`: deterministic consequences (a) and (b) of Lemma `appI:lem:design` on
  `X ∈ designEvent s B G n` for all large `n`, uniformly over realizations (does NOT require
  `GordonBounds`).
* `designEvent_eq_meas`: for all large `n`, `designEvent s B G n` coincides identically with the
  five-clause event formulated using the constructive Borel measurable selection `measBetaStar`
  from `Select.lean`.
* `design_prob`: probability bound `P((designEvent s B G n)ᶜ) ≤ 5 (1 / log n + 1 / (p - |S₀|))`
  for all large `n`, carrying `(hG : GordonBounds)`.
* `design_lemma`: complete statement of Lemma `appI:lem:design`, carrying `(hG : GordonBounds)`.

## Departures

* The standing assumptions `G.Setting` and `G.C1 B` of Subsection `appI:sec:setting` are explicit
  hypotheses.
* All constants are explicit closed-form functions of `s` and `B` only (`designR`, `designDeltaM`,
  `designKappa`, `designR3`, `designCF`, `designC`, `designC5`, plus universal `5`, `18`, `14`,
  `56`).
* Clause (iii) of `designEvent` is stated directly with `Scales.scoreBias` and `Scales.qStar` for
  seamless compatibility with `Problem.E1` and Appendix C; `designEvent_eq_meas` shows that for
  all large `n` it agrees identically with the measurable-selection version using `measScoreBias`
  and `measQStar` (Theorem `appC:thm:identification` gives uniqueness of the minimizer on clauses
  (i)--(ii)).
* `design_prob` and `design_lemma` carry `(hG : GordonBounds)` explicitly, to be discharged once
  Gordon's expectation bounds are proved.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Set

namespace BayesEIVR.AppI

/-! ### Definitions of the design constants, matched Hessian, and design event -/

section Defs

/-- Maximum cardinality `d = |S₀| + min(s̄, p - |S₀|)` of sets `U ∈ 𝒰`. -/
noncomputable def designD (G : GaussProblem) (n : ℕ) : ℕ :=
  G.s0 n + min (G.sbar n) (G.p n - G.s0 n)

/-- Wishart level `y = log(e p) + log{2 · 9^d · binom(p, d)}` for `δ_D`. -/
noncomputable def designY (G : GaussProblem) (n : ℕ) : ℝ :=
  wishartLevel (G.p n) (designD G n) (Real.log (Real.exp 1 * G.p n))

/-- Lower deviation sequence `δ_D = 4 τ_x² {(y / n)^{1/2} + y / n}` of D1. -/
noncomputable def designDelta (s : Scales) (G : GaussProblem) (n : ℕ) : ℝ :=
  4 * s.τx ^ 2 * (√(designY G n / n) + designY G n / n)

/-- Radius `r = min{1, α τ_x² / (2 (1 + ω B²) c₁)}` of Appendix I. -/
noncomputable def designR (s : Scales) (B : ℝ) : ℝ :=
  min 1 (s.α * s.τx ^ 2 / (2 * (1 + s.ω * B ^ 2) * s.matchedC1 B))

/-- Gap `Δᵐ = α τ_x² r² / {2 (1 + 2 ω B² + 2 ω r²)}` at `r = designR s B`. -/
noncomputable def designDeltaM (s : Scales) (B : ℝ) : ℝ :=
  s.DeltaM B (designR s B)

/-- Upper deviation constant `κ = min{τ_x² / 2, τ_x² / (16 ω α r² (1 + ω B²))}` of D1. -/
noncomputable def designKappa (s : Scales) (B : ℝ) : ℝ :=
  min (s.τx ^ 2 / 2)
    (s.τx ^ 2 / (16 * s.ω * s.α * designR s B ^ 2 * (1 + s.ω * B ^ 2)))

/-- Second radius `r₃` of Lemma `appC:lem:Dprime` at `κ = designKappa s B`. -/
noncomputable def designR3 (s : Scales) (B : ℝ) : ℝ :=
  s.r3Cal B (designKappa s B)

/-- Score-bias constant `C_F = 4 τ_x² (τ_x² + κ) {B + α (B + r)}²` of E1. -/
noncomputable def designCF (s : Scales) (B : ℝ) : ℝ :=
  4 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * (B + s.α * (B + designR s B)) ^ 2

/-- The matched Hessian `∇²F^m_β(β) = (α τ_x² / v(β)) I + (2 ω² / v(β)²) β βᵀ`
(Lemma `appC:lem:matched`(b)). -/
noncomputable def matchedHess (s : Scales) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → ℝ) : Matrix ι ι ℝ :=
  (s.α * s.τx ^ 2 / s.v β) • (1 : Matrix ι ι ℝ) +
    (2 * s.ω ^ 2 / s.v β ^ 2) • vecMulVec β β

lemma matchedHess_transpose (s : Scales) {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ι → ℝ) :
    (matchedHess s β)ᵀ = matchedHess s β := by
  rw [matchedHess, transpose_add, transpose_smul, transpose_one, transpose_smul,
    transpose_vecMulVec]

/-- Bilinear form of `matchedHess s β` agrees with `D²F^m_β(β)[h, k]`. -/
lemma matchedHess_eq_iteratedFDeriv (s : Scales) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β h k : ι → ℝ) :
    h ⬝ᵥ (matchedHess s β *ᵥ k) = iteratedFDeriv ℝ 2 (s.Fm β) β ![h, k] := by
  rw [s.iteratedFDeriv_two_Fm_self, matchedHess, add_mulVec, smul_mulVec, smul_mulVec,
    one_mulVec, vecMulVec_mulVec_eq, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, dotProduct_comm h β]
  ring

/-- The five-clause design event `cE_des` of Appendix I (`main.tex`, lines 5941--5948). -/
def designEvent (s : Scales) (B : ℝ) (G : GaussProblem) (n : ℕ) :
    Set (Matrix (Fin n) (Fin (G.p n)) ℝ) :=
  {X |
    (∀ U : Finset (Fin (G.p n)), U.card ≤ designD G n →
      opNormSym (Truth.Gblk s (G.truth n X) U U - s.τx ^ 2 • (1 : Matrix U U ℝ)) ≤
        designDelta s G n) ∧
    (opNormSym (Truth.Gblk s (G.truth n X) (G.S0 n) (G.S0 n) -
        s.τx ^ 2 • (1 : Matrix (G.S0 n) (G.S0 n) ℝ)) ≤
      4 * s.τx ^ 2 *
        (√(Real.log (2 * (9 : ℝ) ^ G.s0 n * n) / n) +
          Real.log (2 * (9 : ℝ) ^ G.s0 n * n) / n)) ∧
    (∀ j ∉ G.S0 n, s.scoreBias (G.truth n X) j ^ 2 ≤
      4 * s.τx ^ 2 * s.qStar (G.truth n X) *
        Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n))) ∧
    (∀ A : Finset (Fin (G.p n)), Disjoint A (G.S0 n) → 1 ≤ A.card → A.card ≤ G.sbar n →
      opNormRect (Truth.Gblk s (G.truth n X) (G.S0 n) A) ^ 2 ≤
        56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * G.ρ n) ∧
    (s.calErr (G.truth n X) ≤
      11 * s.τx ^ 2 * B *
        √(((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) / n))}

/-- The measurable-selection version of `designEvent`, replacing `scoreBias`/`qStar` in clause
(iii) with `measScoreBias`/`measQStar` from `Select.lean`. -/
def designEventMeas (s : Scales) (B : ℝ) (G : GaussProblem) (n : ℕ) :
    Set (Matrix (Fin n) (Fin (G.p n)) ℝ) :=
  {X |
    (∀ U : Finset (Fin (G.p n)), U.card ≤ designD G n →
      opNormSym (Truth.Gblk s (G.truth n X) U U - s.τx ^ 2 • (1 : Matrix U U ℝ)) ≤
        designDelta s G n) ∧
    (opNormSym (Truth.Gblk s (G.truth n X) (G.S0 n) (G.S0 n) -
        s.τx ^ 2 • (1 : Matrix (G.S0 n) (G.S0 n) ℝ)) ≤
      4 * s.τx ^ 2 *
        (√(Real.log (2 * (9 : ℝ) ^ G.s0 n * n) / n) +
          Real.log (2 * (9 : ℝ) ^ G.s0 n * n) / n)) ∧
    (∀ j ∉ G.S0 n, measScoreBias s (G.β0 n) X j ^ 2 ≤
      4 * s.τx ^ 2 * measQStar s (G.β0 n) (colSubmatrix X (G.S0 n)) *
        Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n))) ∧
    (∀ A : Finset (Fin (G.p n)), Disjoint A (G.S0 n) → 1 ≤ A.card → A.card ≤ G.sbar n →
      opNormRect (Truth.Gblk s (G.truth n X) (G.S0 n) A) ^ 2 ≤
        56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * G.ρ n) ∧
    (s.calErr (G.truth n X) ≤
      11 * s.τx ^ 2 * B *
        √(((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) / n))}

end Defs

/-! ### Basic properties of the design constants -/

section ConstProps

lemma designR_pos (s : Scales) (B : ℝ) : 0 < designR s B := by
  have hα := s.α_pos
  have hτ := pow_pos s.τx_pos 2
  have hω := s.ω_pos
  have hc1 := s.matchedC1_pos B
  have hL : 0 < 1 + s.ω * B ^ 2 := by positivity
  exact lt_min one_pos (by positivity)

lemma designR_le_one (s : Scales) (B : ℝ) : designR s B ≤ 1 := min_le_left _ _

lemma designKappa_pos (s : Scales) (B : ℝ) : 0 < designKappa s B := by
  have hα := s.α_pos
  have hτ := pow_pos s.τx_pos 2
  have hω := s.ω_pos
  have hr := designR_pos s B
  have hL : 0 < 1 + s.ω * B ^ 2 := by positivity
  exact lt_min (by positivity) (by positivity)

lemma rCal_designKappa (s : Scales) (B : ℝ) :
    s.rCal B (designKappa s B) = designR s B := by
  have hα := s.α_pos
  have hτ := pow_pos s.τx_pos 2
  have hω := s.ω_pos
  have hr := designR_pos s B
  have hκ := designKappa_pos s B
  have hL : 0 < 1 + s.ω * B ^ 2 := by positivity
  rw [Scales.rCal, ite_eq_right_iff.mpr (fun h ↦ absurd h hκ.ne')]
  refine min_eq_left ?_
  have hk_le : designKappa s B ≤
      s.τx ^ 2 / (16 * s.ω * s.α * designR s B ^ 2 * (1 + s.ω * B ^ 2)) := min_le_right _ _
  have hsq : designR s B ^ 2 ≤
      s.τx ^ 2 / (16 * s.α * s.ω * designKappa s B * (1 + s.ω * B ^ 2)) := by
    rw [le_div_iff₀ (by positivity)] at hk_le ⊢
    linarith
  change designR s B ≤ _
  rw [← Real.sqrt_sq hr.le]
  exact Real.sqrt_le_sqrt hsq

lemma calThr_pos (s : Scales) {B κ : ℝ} (hB0 : 0 ≤ B) (hκ : 0 ≤ κ) :
    0 < s.calThr B κ := by
  have hα := s.α_pos
  have hτ := pow_pos s.τx_pos 2
  have hω := s.ω_pos
  have hrad := (s.rCal_props (B := B) hκ).1
  have hr0 := hrad.1
  have h3 := (s.r3Cal_props hB0 hκ).1
  have hΔ := s.DeltaM_pos (B := B) hr0
  have hC1 := s.calC1_nonneg hB0
  have hC2 := s.calC2_nonneg B
  have hL : 0 < 1 + s.ω * B ^ 2 := by positivity
  refine lt_min (by positivity) (lt_min ?_ ?_)
  · exact div_pos (lt_min (by positivity) (by positivity)) (by positivity)
  · exact div_pos (lt_min (by positivity) (by positivity)) (by positivity)

end ConstProps

/-! ### Deterministic level bounds -/

section LevelBounds

/-- `designD G n` bounds under `1 ≤ |S₀| ≤ s̄ < p`: `1 ≤ d ≤ p` and `d ≤ |S₀| + s̄`. -/
lemma designD_bounds {G : GaussProblem} {n : ℕ}
    (hs0 : 1 ≤ G.s0 n) (hp : G.s0 n < G.p n) :
    1 ≤ designD G n ∧ designD G n ≤ G.p n ∧ designD G n ≤ G.s0 n + G.sbar n := by
  unfold designD
  refine ⟨by omega, by omega, by omega⟩

/-- Every `U ∈ 𝒰` has `|U| ≤ designD G n`. -/
lemma card_le_designD {G : GaussProblem} {n : ℕ} (X : Matrix (Fin n) (Fin (G.p n)) ℝ)
    {U : Finset (Fin (G.p n))} (hU : U ∈ (G.truth n X).calU (G.sbar n)) :
    U.card ≤ designD G n := by
  obtain ⟨hS0U, hdiff⟩ := Truth.mem_calU.mp hU
  rw [GaussProblem.truth_supp] at hS0U hdiff
  have hcard : U.card = (G.S0 n).card + (U \ G.S0 n).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS0U]
  have hle_p : (U \ G.S0 n).card ≤ G.p n - G.s0 n := by
    have hsub : U \ G.S0 n ⊆ (G.S0 n)ᶜ := fun j hj ↦
      Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
    have := Finset.card_le_card hsub
    rwa [Finset.card_compl, Fintype.card_fin] at this
  unfold designD GaussProblem.s0 at *
  omega

/-- Deterministic level bound for `designY`: `y ≤ 5 * (|S₀| + s̄) * log(e p)`. -/
lemma designY_le {G : GaussProblem} {n : ℕ}
    (hs0 : 1 ≤ G.s0 n) (hp : G.s0 n < G.p n) :
    0 ≤ designY G n ∧
      designY G n ≤ 5 * ((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) := by
  obtain ⟨hd1, hdp, hds⟩ := designD_bounds hs0 hp
  have hd_pos : (1 : ℝ) ≤ designD G n := by exact_mod_cast hd1
  have hp1 : (1 : ℝ) ≤ G.p n := by exact_mod_cast (show 1 ≤ G.p n by omega)
  have hL1 : 1 ≤ Real.log (Real.exp 1 * G.p n) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    linarith [Real.log_nonneg hp1]
  have hch_pos : (1 : ℝ) ≤ ((G.p n).choose (designD G n) : ℝ) := by
    exact_mod_cast Nat.choose_pos hdp
  have h29 : (1 : ℝ) ≤ 2 * (9 : ℝ) ^ designD G n * ((G.p n).choose (designD G n) : ℝ) := by
    have h9 : (1 : ℝ) ≤ (9 : ℝ) ^ designD G n := one_le_pow₀ (by norm_num)
    nlinarith
  have hy0 : 0 ≤ designY G n := by
    unfold designY wishartLevel
    linarith [Real.log_nonneg h29]
  have hw := wishartLevel_le hd1 hdp (Real.log (Real.exp 1 * G.p n))
  have hlogdiv : Real.log (Real.exp 1 * G.p n / designD G n) ≤
      Real.log (Real.exp 1 * G.p n) := by
    refine Real.log_le_log (by positivity) ?_
    exact div_le_self (by positivity) hd_pos
  have hmul1 : (designD G n : ℝ) * (Real.log (Real.exp 1 * G.p n / designD G n) + 2.2) ≤
      (designD G n : ℝ) * (Real.log (Real.exp 1 * G.p n) + 2.2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hd_real : (designD G n : ℝ) ≤ G.s0 n + G.sbar n := by exact_mod_cast hds
  have hy_d : designY G n ≤ 5 * (designD G n : ℝ) * Real.log (Real.exp 1 * G.p n) := by
    have h1 : Real.log (Real.exp 1 * G.p n) ≤
        (designD G n : ℝ) * Real.log (Real.exp 1 * G.p n) :=
      le_mul_of_one_le_left (by linarith) hd_pos
    have h2 : (0.7 : ℝ) ≤ 0.7 * ((designD G n : ℝ) * Real.log (Real.exp 1 * G.p n)) := by
      nlinarith
    have h3 : (designD G n : ℝ) * 2.2 ≤
        2.2 * ((designD G n : ℝ) * Real.log (Real.exp 1 * G.p n)) := by
      nlinarith
    unfold designY
    linarith
  refine ⟨hy0, hy_d.trans ?_⟩
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_real (by norm_num : (0 : ℝ) ≤ 5))
    (by linarith : 0 ≤ Real.log (Real.exp 1 * G.p n))
  exact this

/-- Deterministic level bound for clause (ii): `log(2 · 9^{|S₀|} n) ≤ 3 (|S₀| + log n)`. -/
lemma log_active_level_le {s0 n : ℕ} (hs0 : 1 ≤ s0) (hn : 1 ≤ n) :
    0 ≤ Real.log (2 * (9 : ℝ) ^ s0 * n) ∧
      Real.log (2 * (9 : ℝ) ^ s0 * n) ≤ 3 * ((s0 : ℝ) + Real.log n) := by
  have hs0' : (1 : ℝ) ≤ s0 := by exact_mod_cast hs0
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn'
  have h1 : Real.log (2 * (9 : ℝ) ^ s0 * n) = Real.log 2 + s0 * Real.log 9 + Real.log n := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hlog2 := log_two_le_seven_tenths
  have hlog9 := log_nine_le_two_point_two
  have h29 : (1 : ℝ) ≤ 2 * (9 : ℝ) ^ s0 * n := by
    have : (1 : ℝ) ≤ (9 : ℝ) ^ s0 := one_le_pow₀ (by norm_num)
    nlinarith
  exact ⟨Real.log_nonneg h29, by rw [h1]; nlinarith⟩

/-- `designDelta s G n` bounds and convergence to `0` under `G.Setting`, `G.G1 CR`, `G.G3`. -/
lemma designDelta_bounds {s : Scales} {G : GaussProblem} {CR : ℝ}
    (hSet : G.Setting) (hG1 : G.G1 CR) (hG3 : G.G3) :
    (∀ᶠ n in atTop, 0 ≤ designDelta s G n ∧
      designDelta s G n ≤
        18 * s.τx ^ 2 * √(((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n)) ∧
    Tendsto (designDelta s G) atTop (𝓝 0) := by
  have hrate := (gaussian_rates_a hSet hG1 hG3).2.1
  have hsmall := (tendsto_order.1 hrate).2 (1 / 5) (by norm_num)
  have hev : ∀ᶠ n in atTop, 0 ≤ designDelta s G n ∧
      designDelta s G n ≤
        18 * s.τx ^ 2 * √(((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n) := by
    filter_upwards [eventually_ge_atTop 1, hSet, hsmall] with n hn ⟨h1, h2, h3, _⟩ hsm
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ⟨hy0, hyle⟩ := designY_le (G := G) (n := n) h1 (lt_of_le_of_lt h2 h3)
    have hyn0 : 0 ≤ designY G n / n := div_nonneg hy0 hn'.le
    have hyn_le : designY G n / n ≤
        5 * (((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hn'.le
    have hyn1 : designY G n / n ≤ 1 := by linarith
    have hsq : designY G n / n ≤ √(designY G n / n) := by
      have hs1 : √(designY G n / n) ≤ 1 := by simpa using Real.sqrt_le_sqrt hyn1
      have hself : designY G n / n = √(designY G n / n) * √(designY G n / n) :=
        (Real.mul_self_sqrt hyn0).symm
      nlinarith [Real.sqrt_nonneg (designY G n / n)]
    have hsqrt5 : 8 * √5 ≤ (18 : ℝ) := by
      have h1' : (8 * √5) ^ 2 ≤ (18 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 5]
    have hτ2 : 0 ≤ s.τx ^ 2 := sq_nonneg _
    have hsqrt_le : √(designY G n / n) ≤
        √5 * √(((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
      exact Real.sqrt_le_sqrt hyn_le
    refine ⟨by unfold designDelta; positivity, ?_⟩
    unfold designDelta
    calc 4 * s.τx ^ 2 * (√(designY G n / n) + designY G n / n)
        ≤ 4 * s.τx ^ 2 * (2 * √(designY G n / n)) := by nlinarith
      _ = 8 * s.τx ^ 2 * √(designY G n / n) := by ring
      _ ≤ 8 * s.τx ^ 2 *
            (√5 * √(((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (8 * √5) * (s.τx ^ 2 *
            √(((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n)) := by ring
      _ ≤ 18 * (s.τx ^ 2 *
            √(((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n)) :=
          mul_le_mul_of_nonneg_right hsqrt5 (by positivity)
      _ = 18 * s.τx ^ 2 *
            √(((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n) := by ring
  refine ⟨hev, ?_⟩
  have hup : Tendsto (fun n ↦ 18 * s.τx ^ 2 *
      √(((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n)) atTop (𝓝 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hrate
    rw [Real.sqrt_zero] at hsq
    simpa using hsq.const_mul (18 * s.τx ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

/-- Deterministic active-block level bound: on clause (ii),
`‖G_{S₀} - τ_x² I‖_op ≤ 14 τ_x² {(|S₀| + log n) / n}^{1/2}` for all large `n`. -/
lemma active_level_bounds {s : Scales} {G : GaussProblem} {CR : ℝ}
    (hSet : G.Setting) (hG1 : G.G1 CR) (hG3 : G.G3) :
    ∀ᶠ n in atTop,
      4 * s.τx ^ 2 *
        (√(Real.log (2 * (9 : ℝ) ^ G.s0 n * n) / n) +
          Real.log (2 * (9 : ℝ) ^ G.s0 n * n) / n) ≤
        14 * s.τx ^ 2 * √(((G.s0 n : ℝ) + Real.log n) / n) := by
  have hrate := (gaussian_rates_a hSet hG1 hG3).2.2.1
  have hsmall := (tendsto_order.1 hrate).2 (1 / 3) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, hSet, hsmall] with n hn ⟨h1, _, _, _⟩ hsm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ⟨hl0, hle⟩ := log_active_level_le h1 hn
  set L := Real.log (2 * (9 : ℝ) ^ G.s0 n * n)
  have hLn0 : 0 ≤ L / n := div_nonneg hl0 hn'.le
  have hLn_le : L / n ≤ 3 * (((G.s0 n : ℝ) + Real.log n) / n) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hle hn'.le
  have hLn1 : L / n ≤ 1 := by linarith
  have hsq : L / n ≤ √(L / n) := by
    have hs1 : √(L / n) ≤ 1 := by simpa using Real.sqrt_le_sqrt hLn1
    have hself : L / n = √(L / n) * √(L / n) := (Real.mul_self_sqrt hLn0).symm
    nlinarith [Real.sqrt_nonneg (L / n)]
  have hsqrt3 : 8 * √3 ≤ (14 : ℝ) := by
    have h1' : (8 * √3) ^ 2 ≤ (14 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hsqrt_le : √(L / n) ≤ √3 * √(((G.s0 n : ℝ) + Real.log n) / n) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt hLn_le
  calc 4 * s.τx ^ 2 * (√(L / n) + L / n)
      ≤ 4 * s.τx ^ 2 * (2 * √(L / n)) := by nlinarith [sq_nonneg s.τx]
    _ = 8 * s.τx ^ 2 * √(L / n) := by ring
    _ ≤ 8 * s.τx ^ 2 * (√3 * √(((G.s0 n : ℝ) + Real.log n) / n)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = (8 * √3) * (s.τx ^ 2 * √(((G.s0 n : ℝ) + Real.log n) / n)) := by ring
    _ ≤ 14 * (s.τx ^ 2 * √(((G.s0 n : ℝ) + Real.log n) / n)) :=
        mul_le_mul_of_nonneg_right hsqrt3 (by positivity)
    _ = 14 * s.τx ^ 2 * √(((G.s0 n : ℝ) + Real.log n) / n) := by ring

end LevelBounds

/-! ### Deterministic perturbation bounds for population quantities -/

section PopPerturb

/-- Explicit constant for the population perturbation bounds in `pop_perturb_bounds` (depending
only on `s` and `B`, independent of `|S₀|`). -/
noncomputable def popPerturbC (s : Scales) (B : ℝ) : ℝ :=
  2 * (B + 1) ^ 2 + s.α ^ 2 +
    (2 * s.τx ^ 2 * s.α + (1 - s.α) ^ 2 * s.τx ^ 2 +
      s.α * s.τx ^ 2 * s.ω +
      s.ω * ((B + 1) ^ 2 + s.τx ^ 2 * s.α * (2 * B + 1) + (1 - s.α) ^ 2 * s.τx ^ 2 * (2 * B + 1)) +
      4 * s.ω ^ 3 * (B + 1) ^ 2 + 2 * s.ω ^ 2) * (2 * B + 1) +
    s.ω * (B + 1) ^ 2 +
    (1 + s.ω * (B + 1) ^ 2 + 4 * s.ω * (B + 1) ^ 2) / (s.σ ^ 2 * s.τβ ^ 2)

/-- Deterministic perturbation bounds on `q⋆`, `(q⋆ - (1-α)ω‖β⋆‖²)/v(β⋆)` and
`∇²E₀[J_{S₀}](β⋆) - ∇²F^m_{β₀}(β₀)` in terms of `‖G_{S₀} - τ_x² I‖_op`, `‖β⋆ - β_{0,S₀}‖` and
`1/n`, with constant `popPerturbC s B` independent of `|S₀|`. -/
lemma pop_perturb_bounds (s : Scales) {n p : ℕ} (hn : 0 < n) (θ : Truth n p) {B : ℝ}
    (hB : √(sqNorm θ.β0) ≤ B)
    (hΔ1 : √(sqNorm (s.betaStar θ - restr θ.supp θ.β0)) ≤ 1) :
    let β0S := restr θ.supp θ.β0
    let βs := s.betaStar θ
    let EG := opNormSym (θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ))
    let Δ := √(sqNorm (βs - β0S))
    |s.qStar θ - (1 - s.α) * s.ω * sqNorm βs| / s.v βs +
      |s.qStar θ - (1 - s.α) ^ 2 * s.τx ^ 2 * sqNorm θ.β0| +
      opNormSym (s.popHess θ θ.supp βs - matchedHess s β0S) ≤
      popPerturbC s B * (EG + Δ + 1 / n) := by
  intro β0S βs EG Δ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  have hα := s.α_pos
  have hα1 : s.α < 1 := s.α_lt_one
  have h1α : 0 < 1 - s.α := by linarith
  have hω := s.ω_pos
  have hτ2 : 0 < s.τx ^ 2 := pow_pos s.τx_pos 2
  have hσ := s.σ_pos
  have hτβ := s.τβ_pos
  have hEG0 : 0 ≤ EG := opNormSym_nonneg _
  have hΔ0 : 0 ≤ Δ := Real.sqrt_nonneg _
  have hinvn0 : (0 : ℝ) ≤ 1 / n := by positivity
  have hβ0_sq : sqNorm β0S = sqNorm θ.β0 := sqNorm_restr (θ.β0_zero_off (subset_refl _))
  have hβ0_norm : √(sqNorm β0S) ≤ B := by rwa [hβ0_sq]
  have hβs_norm : √(sqNorm βs) ≤ B + 1 := by
    have h1 := sqrt_sqNorm_add_le (βs - β0S) β0S
    rw [sub_add_cancel] at h1
    linarith
  have hβs_sq : sqNorm βs ≤ (B + 1) ^ 2 := Scales.sqNorm_le_of_sqrt_le' hβs_norm
  have hvs1 : 1 ≤ s.v βs := s.one_le_v βs
  have hv01 : 1 ≤ s.v β0S := s.one_le_v β0S
  have hvs_pos : 0 < s.v βs := s.v_pos βs
  have hv0_pos : 0 < s.v β0S := s.v_pos β0S
  have hvs_le : s.v βs ≤ 1 + s.ω * (B + 1) ^ 2 := by
    unfold Scales.v; nlinarith
  -- Squared-norm and variance-factor differences
  have hsq_diff : |sqNorm βs - sqNorm β0S| ≤ (2 * B + 1) * Δ := by
    have heq : sqNorm βs - sqNorm β0S = (βs - β0S) ⬝ᵥ (βs + β0S) := by
      simp only [sqNorm_eq_dot, sub_dotProduct, dotProduct_add, dotProduct_comm β0S βs]; ring
    rw [heq]
    refine (abs_dot_le _ _).trans ?_
    have hadd : √(sqNorm (βs + β0S)) ≤ 2 * B + 1 := by
      linarith [sqrt_sqNorm_add_le βs β0S]
    calc Δ * √(sqNorm (βs + β0S)) ≤ Δ * (2 * B + 1) := mul_le_mul_of_nonneg_left hadd hΔ0
      _ = (2 * B + 1) * Δ := by ring
  have hv_diff : |s.v βs - s.v β0S| ≤ s.ω * (2 * B + 1) * Δ := by
    have heq : s.v βs - s.v β0S = s.ω * (sqNorm βs - sqNorm β0S) := by unfold Scales.v; ring
    rw [heq, abs_mul, abs_of_pos hω]
    calc s.ω * |sqNorm βs - sqNorm β0S| ≤ s.ω * ((2 * B + 1) * Δ) :=
          mul_le_mul_of_nonneg_left hsq_diff hω.le
      _ = s.ω * (2 * B + 1) * Δ := by ring
  -- Part 1: `|q⋆ - (1 - α)² τ_x² ‖β₀‖²|`
  have hq_bound : |s.qStar θ - (1 - s.α) ^ 2 * s.τx ^ 2 * sqNorm θ.β0| ≤
      (B + 1) ^ 2 * EG + s.τx ^ 2 * s.α * (2 * B + 1) * Δ := by
    set u := β0S - s.α • βs
    set u0 := (1 - s.α) • β0S
    have hu_sub : u - u0 = (-s.α) • (βs - β0S) := by
      ext j; simp only [u, u0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hu_sub_n : √(sqNorm (u - u0)) = s.α * Δ := by
      rw [hu_sub, sqrt_sqNorm_smul, abs_neg, abs_of_pos hα]
    have hu0_n : √(sqNorm u0) ≤ B := by
      rw [sqrt_sqNorm_smul, abs_of_pos h1α]
      have : (1 - s.α) * √(sqNorm β0S) ≤ 1 * B :=
        mul_le_mul (by linarith) hβ0_norm (Real.sqrt_nonneg _) zero_le_one
      linarith
    have hu_n : √(sqNorm u) ≤ B + 1 := by
      have h1 := sqrt_sqNorm_add_le (u - u0) u0
      rw [sub_add_cancel, hu_sub_n] at h1
      have : s.α * Δ ≤ 1 := by nlinarith
      linarith
    have hu_sq : sqNorm u ≤ (B + 1) ^ 2 := Scales.sqNorm_le_of_sqrt_le' hu_n
    have hu_add : √(sqNorm (u + u0)) ≤ 2 * B + 1 := by
      linarith [sqrt_sqNorm_add_le u u0]
    have hq_split : s.qStar θ - (1 - s.α) ^ 2 * s.τx ^ 2 * sqNorm θ.β0 =
        u ⬝ᵥ ((θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ)) *ᵥ u) +
          s.τx ^ 2 * (sqNorm u - sqNorm u0) := by
      have hu0_sq : sqNorm u0 = (1 - s.α) ^ 2 * sqNorm θ.β0 := by
        rw [sqNorm_smul, hβ0_sq]
      rw [Scales.qStar, hu0_sq, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, ← sqNorm_eq_dot]
      ring
    have hsymmG : (θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ))ᵀ =
        θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • 1 := by
      rw [transpose_sub, transpose_smul, transpose_one, Truth.Gblk, transpose_submatrix,
        θ.G_transpose s]
    have ht1 : |u ⬝ᵥ ((θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • 1) *ᵥ u)| ≤ (B + 1) ^ 2 * EG := by
      have h1 := abs_bilin_le_opNormSym hsymmG u u
      rw [mul_assoc, Real.mul_self_sqrt (sqNorm_nonneg u)] at h1
      exact h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hu_sq hEG0)
    have ht2 : |s.τx ^ 2 * (sqNorm u - sqNorm u0)| ≤ s.τx ^ 2 * s.α * (2 * B + 1) * Δ := by
      rw [abs_mul, abs_of_pos hτ2]
      have heq : sqNorm u - sqNorm u0 = (u - u0) ⬝ᵥ (u + u0) := by
        simp only [sqNorm_eq_dot, sub_dotProduct, dotProduct_add, dotProduct_comm u0 u]; ring
      rw [heq]
      have hd := abs_dot_le (u - u0) (u + u0)
      rw [hu_sub_n] at hd
      calc s.τx ^ 2 * |(u - u0) ⬝ᵥ (u + u0)|
          ≤ s.τx ^ 2 * (s.α * Δ * √(sqNorm (u + u0))) := mul_le_mul_of_nonneg_left hd hτ2.le
        _ ≤ s.τx ^ 2 * (s.α * Δ * (2 * B + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_add (by positivity)) hτ2.le
        _ = s.τx ^ 2 * s.α * (2 * B + 1) * Δ := by ring
    rw [hq_split]
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  -- Part 2: `|q⋆ - (1 - α) ω ‖β⋆‖²| / v(β⋆)`
  have hqω_bound : |s.qStar θ - (1 - s.α) * s.ω * sqNorm βs| / s.v βs ≤
      (B + 1) ^ 2 * EG + (s.τx ^ 2 * s.α + (1 - s.α) ^ 2 * s.τx ^ 2) * (2 * B + 1) * Δ := by
    have hidω : (1 - s.α) * s.ω = (1 - s.α) ^ 2 * s.τx ^ 2 := by
      rw [s.identities.2.2]; ring
    have hsplit : s.qStar θ - (1 - s.α) * s.ω * sqNorm βs =
        (s.qStar θ - (1 - s.α) ^ 2 * s.τx ^ 2 * sqNorm θ.β0) -
          (1 - s.α) ^ 2 * s.τx ^ 2 * (sqNorm βs - sqNorm β0S) := by
      rw [hidω, hβ0_sq]; ring
    have hnum : |s.qStar θ - (1 - s.α) * s.ω * sqNorm βs| ≤
        (B + 1) ^ 2 * EG + (s.τx ^ 2 * s.α + (1 - s.α) ^ 2 * s.τx ^ 2) * (2 * B + 1) * Δ := by
      rw [hsplit]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 - s.α) ^ 2 * s.τx ^ 2)]
      have h2 := mul_le_mul_of_nonneg_left hsq_diff
        (by positivity : 0 ≤ (1 - s.α) ^ 2 * s.τx ^ 2)
      linarith
    exact (div_le_self (abs_nonneg _) hvs1).trans hnum
  -- Part 3: `opNormSym (popHess - matchedHess)` via `hess_pad_identity` on `S₀`
  have hhess_id : s.popHess θ θ.supp βs =
      (s.α ^ 2 / s.v βs) • θ.Gblk s θ.supp θ.supp +
      (s.dStar θ / s.v βs) • (1 : Matrix θ.supp θ.supp ℝ) +
      (2 * s.ω ^ 2 / s.v βs ^ 2 + 4 * s.ω / (s.v βs * (n * s.σ ^ 2 * s.τβ ^ 2))) •
        vecMulVec βs βs := by
    have hid := s.hess_pad_identity θ hn (subset_refl θ.supp)
    rw [Scales.pad_self, s.scoreVec_supp] at hid
    have h1 : s.v βs • s.popHess θ θ.supp βs =
        s.α ^ 2 • θ.Gblk s θ.supp θ.supp + s.dStar θ • (1 : Matrix θ.supp θ.supp ℝ) +
        (2 * s.ω / s.v βs * (s.ω + 2 * s.v βs / (n * s.σ ^ 2 * s.τβ ^ 2))) •
          vecMulVec βs βs := by
      simpa using hid
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    refine mul_left_cancel₀ hvs_pos.ne' ?_
    rw [hij]
    have hvne := hvs_pos.ne'
    have hnne : (n : ℝ) * s.σ ^ 2 * s.τβ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hαω_id : s.α ^ 2 * s.τx ^ 2 + s.α * s.ω = s.α * s.τx ^ 2 := by
    linarith [s.identities.1, s.identities.2.1]
  -- Decompose `popHess - matchedHess` into 6 elementary matrices
  let T1 : Matrix θ.supp θ.supp ℝ :=
    (s.α ^ 2 / s.v βs) • (θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ))
  let T2 : Matrix θ.supp θ.supp ℝ :=
    (s.α * s.τx ^ 2 / s.v βs - s.α * s.τx ^ 2 / s.v β0S) • (1 : Matrix θ.supp θ.supp ℝ)
  let T3 : Matrix θ.supp θ.supp ℝ :=
    ((s.dStar θ - s.α * s.ω) / s.v βs) • (1 : Matrix θ.supp θ.supp ℝ)
  let T4 : Matrix θ.supp θ.supp ℝ :=
    (4 * s.ω / (s.v βs * (n * s.σ ^ 2 * s.τβ ^ 2))) • vecMulVec βs βs
  let T5 : Matrix θ.supp θ.supp ℝ :=
    (2 * s.ω ^ 2 / s.v βs ^ 2 - 2 * s.ω ^ 2 / s.v β0S ^ 2) • vecMulVec βs βs
  let T6 : Matrix θ.supp θ.supp ℝ :=
    (2 * s.ω ^ 2 / s.v β0S ^ 2) • (vecMulVec βs βs - vecMulVec β0S β0S)
  have hdecomp : s.popHess θ θ.supp βs - matchedHess s β0S =
      T1 + T2 + T3 + T4 + T5 + T6 := by
    rw [hhess_id, matchedHess]
    ext i j
    simp only [T1, T2, T3, T4, T5, T6, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hvne := hvs_pos.ne'
    have hv0ne := hv0_pos.ne'
    have hnne : (n : ℝ) * s.σ ^ 2 * s.τβ ^ 2 ≠ 0 := by positivity
    field_simp
    linear_combination (1 : Matrix θ.supp θ.supp ℝ) i j * s.v βs * s.v β0S ^ 2 *
      (n * s.σ ^ 2 * s.τβ ^ 2) * hαω_id
  have hT1 : opNormSym T1 ≤ s.α ^ 2 * EG := by
    rw [opNormSym_smul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_right (div_le_self (sq_nonneg _) hvs1) hEG0
  have hT2 : opNormSym T2 ≤ s.α * s.τx ^ 2 * s.ω * (2 * B + 1) * Δ := by
    rw [opNormSym_smul]
    refine (mul_le_of_le_one_right (abs_nonneg _) opNormSym_one_le).trans ?_
    have heq : s.α * s.τx ^ 2 / s.v βs - s.α * s.τx ^ 2 / s.v β0S =
        -(s.α * s.τx ^ 2 * (s.v βs - s.v β0S)) / (s.v βs * s.v β0S) := by
      field_simp; ring
    rw [heq, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < s.α * s.τx ^ 2),
      abs_of_pos (mul_pos hvs_pos hv0_pos)]
    have hprod1 : 1 ≤ s.v βs * s.v β0S := one_le_mul_of_one_le_of_one_le hvs1 hv01
    refine (div_le_self (by positivity) hprod1).trans ?_
    calc s.α * s.τx ^ 2 * |s.v βs - s.v β0S|
        ≤ s.α * s.τx ^ 2 * (s.ω * (2 * B + 1) * Δ) :=
          mul_le_mul_of_nonneg_left hv_diff (by positivity)
      _ = s.α * s.τx ^ 2 * s.ω * (2 * B + 1) * Δ := by ring
  have hT3 : opNormSym T3 ≤
      s.ω * ((B + 1) ^ 2 * EG + (s.τx ^ 2 * s.α + (1 - s.α) ^ 2 * s.τx ^ 2) * (2 * B + 1) * Δ) +
      (1 + s.ω * (B + 1) ^ 2) / (s.σ ^ 2 * s.τβ ^ 2) * (1 / n) := by
    rw [opNormSym_smul]
    refine (mul_le_of_le_one_right (abs_nonneg _) opNormSym_one_le).trans ?_
    rw [abs_div, abs_of_pos hvs_pos]
    refine (div_le_self (abs_nonneg _) hvs1).trans ?_
    have hd_sub : s.dStar θ - s.α * s.ω =
        s.ω * ((1 - s.α) * s.ω * sqNorm βs - s.qStar θ) / s.v βs +
          s.v βs / (n * s.σ ^ 2 * s.τβ ^ 2) := by
      unfold Scales.dStar; ring
    rw [hd_sub]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [mul_div_assoc, abs_mul, abs_of_pos hω, abs_div, abs_of_pos hvs_pos, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hqω_bound hω.le
    · rw [abs_of_pos (by positivity)]
      calc s.v βs / (n * s.σ ^ 2 * s.τβ ^ 2)
          ≤ (1 + s.ω * (B + 1) ^ 2) / (n * s.σ ^ 2 * s.τβ ^ 2) :=
            div_le_div_of_nonneg_right hvs_le (by positivity)
        _ = (1 + s.ω * (B + 1) ^ 2) / (s.σ ^ 2 * s.τβ ^ 2) * (1 / n) := by ring
  have hT4 : opNormSym T4 ≤ 4 * s.ω * (B + 1) ^ 2 / (s.σ ^ 2 * s.τβ ^ 2) * (1 / n) := by
    rw [opNormSym_smul, abs_of_pos (by positivity)]
    have hv_div : 4 * s.ω / (s.v βs * (n * s.σ ^ 2 * s.τβ ^ 2)) ≤
        4 * s.ω / (n * s.σ ^ 2 * s.τβ ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_left (by positivity) hvs1)
    calc 4 * s.ω / (s.v βs * (n * s.σ ^ 2 * s.τβ ^ 2)) * opNormSym (vecMulVec βs βs)
        ≤ 4 * s.ω / (n * s.σ ^ 2 * s.τβ ^ 2) * (B + 1) ^ 2 :=
          mul_le_mul hv_div ((opNormSym_vecMulVec_le βs).trans hβs_sq)
            (opNormSym_nonneg _) (by positivity)
      _ = 4 * s.ω * (B + 1) ^ 2 / (s.σ ^ 2 * s.τβ ^ 2) * (1 / n) := by ring
  have hT5 : opNormSym T5 ≤ 4 * s.ω ^ 3 * (B + 1) ^ 2 * (2 * B + 1) * Δ := by
    rw [opNormSym_smul]
    have hcoeff : |2 * s.ω ^ 2 / s.v βs ^ 2 - 2 * s.ω ^ 2 / s.v β0S ^ 2| ≤
        4 * s.ω ^ 3 * (2 * B + 1) * Δ := by
      have heq : 2 * s.ω ^ 2 / s.v βs ^ 2 - 2 * s.ω ^ 2 / s.v β0S ^ 2 =
          -(2 * s.ω ^ 2) * (s.v βs - s.v β0S) * (1 / s.v βs + 1 / s.v β0S) /
            (s.v βs * s.v β0S) := by
        field_simp; ring
      rw [heq, abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * s.ω ^ 2),
        abs_of_pos (by positivity : 0 < 1 / s.v βs + 1 / s.v β0S),
        abs_of_pos (mul_pos hvs_pos hv0_pos)]
      have hprod1 : 1 ≤ s.v βs * s.v β0S := one_le_mul_of_one_le_of_one_le hvs1 hv01
      have hinv2 : 1 / s.v βs + 1 / s.v β0S ≤ 2 := by
        have h1 : 1 / s.v βs ≤ 1 := div_le_one_of_le₀ hvs1 hvs_pos.le
        have h2 : 1 / s.v β0S ≤ 1 := div_le_one_of_le₀ hv01 hv0_pos.le
        linarith
      refine (div_le_self (by positivity) hprod1).trans ?_
      calc 2 * s.ω ^ 2 * |s.v βs - s.v β0S| * (1 / s.v βs + 1 / s.v β0S)
          ≤ 2 * s.ω ^ 2 * (s.ω * (2 * B + 1) * Δ) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hv_diff (by positivity)) hinv2
              (by positivity) (by positivity)
        _ = 4 * s.ω ^ 3 * (2 * B + 1) * Δ := by ring
    calc |2 * s.ω ^ 2 / s.v βs ^ 2 - 2 * s.ω ^ 2 / s.v β0S ^ 2| * opNormSym (vecMulVec βs βs)
        ≤ (4 * s.ω ^ 3 * (2 * B + 1) * Δ) * (B + 1) ^ 2 :=
          mul_le_mul hcoeff ((opNormSym_vecMulVec_le βs).trans hβs_sq)
            (opNormSym_nonneg _) (by positivity)
      _ = 4 * s.ω ^ 3 * (B + 1) ^ 2 * (2 * B + 1) * Δ := by ring
  have hT6 : opNormSym T6 ≤ 2 * s.ω ^ 2 * (2 * B + 1) * Δ := by
    rw [opNormSym_smul, abs_of_pos (by positivity)]
    have hc : 2 * s.ω ^ 2 / s.v β0S ^ 2 ≤ 2 * s.ω ^ 2 :=
      div_le_self (by positivity) (one_le_pow₀ hv01)
    have hvm := opNormSym_vecMulVec_sub_le βs β0S
    have hsum_n : √(sqNorm βs) + √(sqNorm β0S) ≤ 2 * B + 1 := by linarith
    have hvm' : opNormSym (vecMulVec βs βs - vecMulVec β0S β0S) ≤ (2 * B + 1) * Δ := by
      calc opNormSym (vecMulVec βs βs - vecMulVec β0S β0S)
          ≤ Δ * (√(sqNorm βs) + √(sqNorm β0S)) := hvm
        _ ≤ Δ * (2 * B + 1) := mul_le_mul_of_nonneg_left hsum_n hΔ0
        _ = (2 * B + 1) * Δ := by ring
    calc 2 * s.ω ^ 2 / s.v β0S ^ 2 * opNormSym (vecMulVec βs βs - vecMulVec β0S β0S)
        ≤ (2 * s.ω ^ 2) * ((2 * B + 1) * Δ) :=
          mul_le_mul hc hvm' (opNormSym_nonneg _) (by positivity)
      _ = 2 * s.ω ^ 2 * (2 * B + 1) * Δ := by ring
  have hhess : opNormSym (s.popHess θ θ.supp βs - matchedHess s β0S) ≤
      opNormSym T1 + opNormSym T2 + opNormSym T3 + opNormSym T4 + opNormSym T5 + opNormSym T6 := by
    rw [hdecomp]
    exact (opNormSym_add_le _ _).trans (add_le_add
      ((opNormSym_add_le _ _).trans (add_le_add
        ((opNormSym_add_le _ _).trans (add_le_add
          ((opNormSym_add_le _ _).trans (add_le_add (opNormSym_add_le _ _) le_rfl))
          le_rfl))
        le_rfl))
      le_rfl)
  -- Sum all bounds and match `popPerturbC s B * (EG + Δ + 1 / n)`
  set A1 := (B + 1) ^ 2 + (B + 1) ^ 2 + s.α ^ 2 + s.ω * (B + 1) ^ 2
  set A2 := (2 * s.τx ^ 2 * s.α + (1 - s.α) ^ 2 * s.τx ^ 2 +
      s.α * s.τx ^ 2 * s.ω +
      s.ω * (s.τx ^ 2 * s.α + (1 - s.α) ^ 2 * s.τx ^ 2) +
      4 * s.ω ^ 3 * (B + 1) ^ 2 + 2 * s.ω ^ 2) * (2 * B + 1)
  set A3 := (1 + s.ω * (B + 1) ^ 2 + 4 * s.ω * (B + 1) ^ 2) / (s.σ ^ 2 * s.τβ ^ 2)
  have hsum :
      |s.qStar θ - (1 - s.α) * s.ω * sqNorm βs| / s.v βs +
        |s.qStar θ - (1 - s.α) ^ 2 * s.τx ^ 2 * sqNorm θ.β0| +
        opNormSym (s.popHess θ θ.supp βs - matchedHess s β0S) ≤
        A1 * EG + A2 * Δ + A3 * (1 / n) := by
    simp only [A1, A2, A3]
    have hdiv_add : (1 + s.ω * (B + 1) ^ 2) / (s.σ ^ 2 * s.τβ ^ 2) * (1 / n) +
        4 * s.ω * (B + 1) ^ 2 / (s.σ ^ 2 * s.τβ ^ 2) * (1 / n) =
        (1 + s.ω * (B + 1) ^ 2 + 4 * s.ω * (B + 1) ^ 2) / (s.σ ^ 2 * s.τβ ^ 2) * (1 / n) := by
      ring
    have hmul_EG : (B + 1) ^ 2 * EG + (B + 1) ^ 2 * EG + s.α ^ 2 * EG +
        s.ω * ((B + 1) ^ 2 * EG) =
        ((B + 1) ^ 2 + (B + 1) ^ 2 + s.α ^ 2 + s.ω * (B + 1) ^ 2) * EG := by ring
    have hmul_Δ : s.τx ^ 2 * s.α * (2 * B + 1) * Δ +
        (s.τx ^ 2 * s.α + (1 - s.α) ^ 2 * s.τx ^ 2) * (2 * B + 1) * Δ +
        s.α * s.τx ^ 2 * s.ω * (2 * B + 1) * Δ +
        s.ω * ((s.τx ^ 2 * s.α + (1 - s.α) ^ 2 * s.τx ^ 2) * (2 * B + 1) * Δ) +
        4 * s.ω ^ 3 * (B + 1) ^ 2 * (2 * B + 1) * Δ +
        2 * s.ω ^ 2 * (2 * B + 1) * Δ =
        (2 * s.τx ^ 2 * s.α + (1 - s.α) ^ 2 * s.τx ^ 2 + s.α * s.τx ^ 2 * s.ω +
          s.ω * (s.τx ^ 2 * s.α + (1 - s.α) ^ 2 * s.τx ^ 2) +
          4 * s.ω ^ 3 * (B + 1) ^ 2 + 2 * s.ω ^ 2) * (2 * B + 1) * Δ := by ring
    have hT3' : opNormSym T3 ≤
        s.ω * ((B + 1) ^ 2 * EG) +
        s.ω * ((s.τx ^ 2 * s.α + (1 - s.α) ^ 2 * s.τx ^ 2) * (2 * B + 1) * Δ) +
        (1 + s.ω * (B + 1) ^ 2) / (s.σ ^ 2 * s.τβ ^ 2) * (1 / n) := by
      linarith only [hT3]
    linarith only [hq_bound, hqω_bound, hhess, hT1, hT2, hT3', hT4, hT5, hT6,
      hdiv_add, hmul_EG, hmul_Δ]
  have hA1 : A1 ≤ popPerturbC s B := by
    unfold popPerturbC
    have h1 : 0 ≤ (2 * s.τx ^ 2 * s.α + (1 - s.α) ^ 2 * s.τx ^ 2 +
        s.α * s.τx ^ 2 * s.ω +
        s.ω * ((B + 1) ^ 2 + s.τx ^ 2 * s.α * (2 * B + 1) +
          (1 - s.α) ^ 2 * s.τx ^ 2 * (2 * B + 1)) +
        4 * s.ω ^ 3 * (B + 1) ^ 2 + 2 * s.ω ^ 2) * (2 * B + 1) := by positivity
    have h2 : 0 ≤ (1 + s.ω * (B + 1) ^ 2 + 4 * s.ω * (B + 1) ^ 2) / (s.σ ^ 2 * s.τβ ^ 2) := by
      positivity
    simp only [A1]; linarith only [h1, h2]
  have hA2 : A2 ≤ popPerturbC s B := by
    unfold popPerturbC
    have h2B1 : (1 : ℝ) ≤ 2 * B + 1 := by linarith only [hB0]
    have hmid : s.τx ^ 2 * s.α + (1 - s.α) ^ 2 * s.τx ^ 2 ≤
        (B + 1) ^ 2 + s.τx ^ 2 * s.α * (2 * B + 1) + (1 - s.α) ^ 2 * s.τx ^ 2 * (2 * B + 1) := by
      have h1 : s.τx ^ 2 * s.α ≤ s.τx ^ 2 * s.α * (2 * B + 1) :=
        le_mul_of_one_le_right (by positivity) h2B1
      have h2 : (1 - s.α) ^ 2 * s.τx ^ 2 ≤ (1 - s.α) ^ 2 * s.τx ^ 2 * (2 * B + 1) :=
        le_mul_of_one_le_right (by positivity) h2B1
      have h3 : 0 ≤ (B + 1) ^ 2 := sq_nonneg _
      linarith only [h1, h2, h3]
    have hmid' := mul_le_mul_of_nonneg_left hmid hω.le
    have hmul := mul_le_mul_of_nonneg_right
      (show 2 * s.τx ^ 2 * s.α + (1 - s.α) ^ 2 * s.τx ^ 2 + s.α * s.τx ^ 2 * s.ω +
          s.ω * (s.τx ^ 2 * s.α + (1 - s.α) ^ 2 * s.τx ^ 2) +
          4 * s.ω ^ 3 * (B + 1) ^ 2 + 2 * s.ω ^ 2 ≤
        2 * s.τx ^ 2 * s.α + (1 - s.α) ^ 2 * s.τx ^ 2 + s.α * s.τx ^ 2 * s.ω +
          s.ω * ((B + 1) ^ 2 + s.τx ^ 2 * s.α * (2 * B + 1) +
            (1 - s.α) ^ 2 * s.τx ^ 2 * (2 * B + 1)) +
          4 * s.ω ^ 3 * (B + 1) ^ 2 + 2 * s.ω ^ 2 by linarith only [hmid'])
      (by positivity : 0 ≤ 2 * B + 1)
    have hrest : 0 ≤ 2 * (B + 1) ^ 2 + s.α ^ 2 + s.ω * (B + 1) ^ 2 +
        (1 + s.ω * (B + 1) ^ 2 + 4 * s.ω * (B + 1) ^ 2) / (s.σ ^ 2 * s.τβ ^ 2) := by positivity
    simp only [A2]; linarith only [hmul, hrest]
  have hA3 : A3 ≤ popPerturbC s B := by
    unfold popPerturbC
    have hrest : 0 ≤ 2 * (B + 1) ^ 2 + s.α ^ 2 +
        (2 * s.τx ^ 2 * s.α + (1 - s.α) ^ 2 * s.τx ^ 2 +
          s.α * s.τx ^ 2 * s.ω +
          s.ω * ((B + 1) ^ 2 + s.τx ^ 2 * s.α * (2 * B + 1) +
            (1 - s.α) ^ 2 * s.τx ^ 2 * (2 * B + 1)) +
          4 * s.ω ^ 3 * (B + 1) ^ 2 + 2 * s.ω ^ 2) * (2 * B + 1) +
        s.ω * (B + 1) ^ 2 := by positivity
    simp only [A3]; linarith only [hrest]
  calc _ ≤ A1 * EG + A2 * Δ + A3 * (1 / n) := hsum
    _ ≤ popPerturbC s B * EG + popPerturbC s B * Δ + popPerturbC s B * (1 / n) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hA1 hEG0)
          (mul_le_mul_of_nonneg_right hA2 hΔ0)) (mul_le_mul_of_nonneg_right hA3 hinvn0)
    _ = popPerturbC s B * (EG + Δ + 1 / n) := by ring

end PopPerturb

/-! ### Deterministic consequences on `designEvent` and identification of `measBetaStar` -/

section DesignDet

/-- Explicit constant `C` for the five-term perturbation display of Lemma `appI:lem:design`(b),
depending only on `s` and `B`. -/
noncomputable def designC (s : Scales) (B : ℝ) : ℝ :=
  (1 + s.calC2 B) * (14 * s.τx ^ 2 * B) + s.calC3 B +
    popPerturbC s B * (14 * s.τx ^ 2 + s.calC2 B * (14 * s.τx ^ 2 * B) + s.calC3 B + 1)

/-- Explicit constant for the `log log(e^e n)` display of Lemma `appI:lem:design`(b), depending
only on `s` and `B`. -/
noncomputable def designC5 (s : Scales) (B : ℝ) : ℝ :=
  (1 + s.calC2 B) * (11 * s.τx ^ 2 * B) + s.calC3 B

/-- Helper: on clauses (i) and (ii) for all large `n`, `D1`, `D2`, `D3`, `dprime_fixed`, and
uniqueness of the minimizer of `popJ` hold uniformly over realizations `X`. -/
lemma design_clauses12_ident {s : Scales} {B CR : ℝ} {G : GaussProblem}
    (hSet : G.Setting) (hC1 : G.C1 B) (hG1 : G.G1 CR) (hG3 : G.G3) :
    ∀ᶠ n in atTop, 0 < n ∧ 1 ≤ G.s0 n ∧ G.s0 n ≤ G.sbar n ∧ G.sbar n < G.p n ∧
      2 * G.s0 n ≤ G.p n ∧ √(sqNorm (G.β0 n)) ≤ B ∧
      0 ≤ designDelta s G n ∧ designDelta s G n ≤ designKappa s B ∧
      designDelta s G n < s.τx ^ 2 ∧
      designDelta s G n ≤
        18 * s.τx ^ 2 * √(((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n) ∧
      4 * s.τx ^ 2 *
        (√(Real.log (2 * (9 : ℝ) ^ G.s0 n * n) / n) +
          Real.log (2 * (9 : ℝ) ^ G.s0 n * n) / n) ≤
        14 * s.τx ^ 2 * √(((G.s0 n : ℝ) + Real.log n) / n) ∧
      ∀ X : Matrix (Fin n) (Fin (G.p n)) ℝ,
        (∀ U : Finset (Fin (G.p n)), U.card ≤ designD G n →
          opNormSym (Truth.Gblk s (G.truth n X) U U - s.τx ^ 2 • (1 : Matrix U U ℝ)) ≤
            designDelta s G n) →
        (opNormSym (Truth.Gblk s (G.truth n X) (G.S0 n) (G.S0 n) -
            s.τx ^ 2 • (1 : Matrix (G.S0 n) (G.S0 n) ℝ)) ≤
          4 * s.τx ^ 2 *
            (√(Real.log (2 * (9 : ℝ) ^ G.s0 n * n) / n) +
              Real.log (2 * (9 : ℝ) ^ G.s0 n * n) / n)) →
        let θ := G.truth n X
        (∀ U ∈ θ.calU (G.sbar n), ∀ v : Fin (G.p n) → ℝ, (∀ j ∉ U, v j = 0) →
          (s.τx ^ 2 - designDelta s G n) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
            v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + designKappa s B) * sqNorm v) ∧
        s.D2a θ B (1 / 2) (designDelta s G n) (designR s B) ∧
        s.D2b θ B (designKappa s B) (1 / 2) (designDelta s G n) (designR s B) ∧
        s.D2c θ B (designKappa s B) (designDelta s G n) (designR s B) ∧
        s.D2 θ B (designKappa s B) (1 / 2) (designDelta s G n) (designR s B) ∧
        s.D3 θ B (designKappa s B) (1 / 2) (designDelta s G n) (designR s B) (designR3 s B) ∧
        s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) ≤
          s.calC2 B * s.calErr θ + s.calC3 B / n ∧
        (∀ b : θ.supp → ℝ, (∀ b', s.popJ θ θ.supp b ≤ s.popJ θ θ.supp b') →
          b = s.betaStar θ) ∧
        √(sqNorm (s.betaStar θ - restr θ.supp θ.β0)) ≤
          s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) ∧
        s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) ≤ designR s B / 4 := by
  have hB0 : 0 ≤ B := G.B_nonneg_of_C1 hC1
  have hκ := designKappa_pos s B
  have hr := designR_pos s B
  have hr_eq := rCal_designKappa s B
  have hrad : s.RadiusCond B (designR s B) := by
    rw [← hr_eq]; exact (s.rCal_props hκ.le).1
  have hthr := calThr_pos s hB0 hκ.le
  have hΔpos : 0 < s.DeltaM B (designR s B) := s.DeltaM_pos hr
  have h3pos : 0 < designR3 s B := (s.r3Cal_props hB0 hκ.le).1
  obtain ⟨hδ_ev, hδ_lim⟩ := designDelta_bounds (s := s) hSet hG1 hG3
  have hact_ev := active_level_bounds (s := s) hSet hG1 hG3
  have hrate2 := (gaussian_rates_a hSet hG1 hG3).2.2.1
  have hsq_lim : Tendsto (fun n ↦ 14 * s.τx ^ 2 * B * √(((G.s0 n : ℝ) + Real.log n) / n))
      atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hrate2
    rw [Real.sqrt_zero] at h1
    simpa using h1.const_mul (14 * s.τx ^ 2 * B)
  have hδ_le_κ := (tendsto_order.1 hδ_lim).2 (designKappa s B) hκ
  have hδ_le_thr := (tendsto_order.1 hδ_lim).2 (s.calThr B (designKappa s B)) hthr
  have hδ_lt_τ := (tendsto_order.1 hδ_lim).2 (s.τx ^ 2) (pow_pos s.τx_pos 2)
  have hcal_le_thr := (tendsto_order.1 hsq_lim).2 (s.calThr B (designKappa s B)) hthr
  have hs1_ev := (tendsto_order.1 (tendsto_const_div_atTop_nhds_zero_nat
    (B ^ 2 / (2 * s.σ ^ 2 * s.τβ ^ 2)))).2 (s.DeltaM B (designR s B) / 4) (by positivity)
  have hs2_ev := (tendsto_order.1 (tendsto_const_div_atTop_nhds_zero_nat (s.calC3 B))).2
    (min (designR s B / 8) (designR3 s B / 4)) (lt_min (by positivity) (by positivity))
  filter_upwards [eventually_gt_atTop 0, hSet, hC1, hδ_ev, hact_ev, hδ_le_κ, hδ_le_thr,
    hδ_lt_τ, hcal_le_thr, hs1_ev, hs2_ev] with
    n hn ⟨h1, h2, h3, h4⟩ hB ⟨hδ0, hδ_ub⟩ hact hδκ hδthr hδτ hcthr hs1 hs2
  refine ⟨hn, h1, h2, h3, h4, hB, hδ0, hδκ.le, hδτ, hδ_ub, hact, fun X hA1 hA2 ↦ ?_⟩
  set θ := G.truth n X
  -- D1 on all `U ∈ 𝒰`
  have hD1 : ∀ U ∈ θ.calU (G.sbar n), ∀ v : Fin (G.p n) → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - designDelta s G n) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + designKappa s B) * sqNorm v := by
    intro U hU v hv
    have hUcard : U.card ≤ designD G n := card_le_designD X hU
    have hop := hA1 U hUcard
    set w := restr U v
    have hvw : v ⬝ᵥ (θ.G s *ᵥ v) = w ⬝ᵥ (θ.Gblk s U U *ᵥ w) := (quad_restr (θ.G s) hv).symm
    have hsq : sqNorm w = sqNorm v := sqNorm_restr hv
    have hsymm : (θ.Gblk s U U - s.τx ^ 2 • (1 : Matrix U U ℝ))ᵀ =
        θ.Gblk s U U - s.τx ^ 2 • 1 := by
      rw [transpose_sub, transpose_smul, transpose_one, Truth.Gblk, transpose_submatrix,
        θ.G_transpose s]
    have habs : |w ⬝ᵥ ((θ.Gblk s U U - s.τx ^ 2 • 1) *ᵥ w)| ≤ designDelta s G n * sqNorm w := by
      have hb := abs_bilin_le_opNormSym hsymm w w
      rw [mul_assoc, Real.mul_self_sqrt (sqNorm_nonneg w)] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right hop (sqNorm_nonneg w))
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      ← sqNorm_eq_dot] at habs
    rw [hvw, ← hsq]
    have ⟨hl, hu⟩ := abs_le.mp habs
    constructor
    · linarith
    · have : designDelta s G n * sqNorm w ≤ designKappa s B * sqNorm w :=
        mul_le_mul_of_nonneg_right hδκ.le (sqNorm_nonneg w)
      linarith
  have hS0_mem : θ.supp ∈ θ.calU (G.sbar n) := Truth.mem_calU.mpr ⟨subset_refl _, by simp⟩
  have hcal_le : s.calErr θ ≤ s.calThr B (designKappa s B) := by
    have h1' := calErr_le_mul_opNormSym s θ
    have h2' : opNormSym (θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • 1) ≤
        14 * s.τx ^ 2 * √(((G.s0 n : ℝ) + Real.log n) / n) := hA2.trans hact
    have h3' : s.calErr θ ≤ 14 * s.τx ^ 2 * B * √(((G.s0 n : ℝ) + Real.log n) / n) := by
      calc s.calErr θ ≤ √(sqNorm θ.β0) * opNormSym (θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • 1) := h1'
        _ ≤ B * (14 * s.τx ^ 2 * √(((G.s0 n : ℝ) + Real.log n) / n)) :=
            mul_le_mul hB h2' (opNormSym_nonneg _) hB0
        _ = 14 * s.τx ^ 2 * B * √(((G.s0 n : ℝ) + Real.log n) / n) := by ring
    exact h3'.trans hcthr.le
  have hs1' : B ^ 2 / (2 * n * s.σ ^ 2 * s.τβ ^ 2) ≤
      s.DeltaM B (s.rCal B (designKappa s B)) / 4 := by
    rw [hr_eq]
    have e : B ^ 2 / (2 * n * s.σ ^ 2 * s.τβ ^ 2) = B ^ 2 / (2 * s.σ ^ 2 * s.τβ ^ 2) / n := by
      rw [div_div]; congr 1; ring
    rw [e]; exact hs1.le
  have hs2' : s.calC3 B / n ≤
      min (s.rCal B (designKappa s B) / 8) (s.r3Cal B (designKappa s B) / 4) := by
    rw [hr_eq]; exact hs2.le
  obtain ⟨_, hD2a, hD2b, hD2c, hD3, hlam, hhD⟩ :=
    s.dprime_fixed θ hn hB hκ.le (hD1 _ hS0_mem) hδ0 hcal_le hδthr.le hs1' hs2'
  rw [hr_eq] at hD2a hD2b hD2c hD3 hlam hhD
  have hD2 : s.D2 θ B (designKappa s B) (1 / 2) (designDelta s G n) (designR s B) :=
    ⟨hD2a, s.lamD_ge_of_D2b θ hB hrad (by norm_num) hD2b, hD2c⟩
  obtain ⟨⟨_, huniq, hdist, hDr⟩, _, _⟩ :=
    s.identification θ hn hB hκ.le hδ0 hδτ.le hD1 hrad (by norm_num) hD2
  exact ⟨hD1, hD2a, hD2b, hD2c, hD2, hD3, hhD, huniq, hdist, hDr⟩

/-- For all large `n`, `designEvent s B G n` equals `designEventMeas s B G n` (the version using
the constructive Borel measurable selection `measBetaStar` from `Select.lean`). -/
lemma designEvent_eq_meas {s : Scales} {B CR : ℝ} {G : GaussProblem}
    (hSet : G.Setting) (hC1 : G.C1 B) (hG1 : G.G1 CR) (hG3 : G.G3) :
    ∀ᶠ n in atTop, designEvent s B G n = designEventMeas s B G n := by
  filter_upwards [design_clauses12_ident (s := s) hSet hC1 hG1 hG3] with
    n ⟨hn, _, _, _, _, _, _, _, _, _, _, hident⟩
  ext X
  constructor
  · rintro ⟨hA1, hA2, hA3, hA4, hA5⟩
    obtain ⟨_, _, _, _, _, _, _, huniq, _, _⟩ := hident X hA1 hA2
    have hβ := measBetaStar_eq_betaStar_of_unique s hn (G.β0 n) X huniq
    have hq : measQStar s (G.β0 n) (colSubmatrix X (G.S0 n)) = s.qStar (G.truth n X) :=
      measQStar_eq_qStar s (G.β0 n) X hβ
    have hL : ∀ j, measScoreBias s (G.β0 n) X j = s.scoreBias (G.truth n X) j :=
      fun j ↦ measScoreBias_eq_scoreBias s (G.β0 n) X hβ j
    refine ⟨hA1, hA2, fun j hj ↦ ?_, hA4, hA5⟩
    rw [hq, hL j]; exact hA3 j hj
  · rintro ⟨hA1, hA2, hA3, hA4, hA5⟩
    obtain ⟨_, _, _, _, _, _, _, huniq, _, _⟩ := hident X hA1 hA2
    have hβ := measBetaStar_eq_betaStar_of_unique s hn (G.β0 n) X huniq
    have hq : measQStar s (G.β0 n) (colSubmatrix X (G.S0 n)) = s.qStar (G.truth n X) :=
      measQStar_eq_qStar s (G.β0 n) X hβ
    have hL : ∀ j, measScoreBias s (G.β0 n) X j = s.scoreBias (G.truth n X) j :=
      fun j ↦ measScoreBias_eq_scoreBias s (G.β0 n) X hβ j
    refine ⟨hA1, hA2, fun j hj ↦ ?_, hA4, hA5⟩
    rw [← hq, ← hL j]; exact hA3 j hj

/-- Deterministic part of Lemma `appI:lem:design`: parts (a) and (b) hold uniformly for every
realization `X ∈ designEvent s B G n` for all large `n` (independent of `GordonBounds`). -/
theorem design_det {s : Scales} {B CR : ℝ} {G : GaussProblem}
    (hSet : G.Setting) (hC1 : G.C1 B) (hG1 : G.G1 CR) (hG3 : G.G3) :
    (∀ᶠ n in atTop,
      0 ≤ designDelta s G n ∧ designDelta s G n < s.τx ^ 2 ∧
      designDelta s G n ≤
        18 * s.τx ^ 2 * √(((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n) ∧
      ∀ X ∈ designEvent s B G n,
        let θ := G.truth n X
        let β0S := restr (G.S0 n) (G.β0 n)
        -- (a) Conditions at `n`
        (∀ U ∈ θ.calU (G.sbar n), ∀ v : Fin (G.p n) → ℝ, (∀ j ∉ U, v j = 0) →
          (s.τx ^ 2 - designDelta s G n) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
            v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + designKappa s B) * sqNorm v) ∧
        s.D2a θ B (1 / 2) (designDelta s G n) (designR s B) ∧
        s.D2b θ B (designKappa s B) (1 / 2) (designDelta s G n) (designR s B) ∧
        s.D2c θ B (designKappa s B) (designDelta s G n) (designR s B) ∧
        s.D2 θ B (designKappa s B) (1 / 2) (designDelta s G n) (designR s B) ∧
        s.D3 θ B (designKappa s B) (1 / 2) (designDelta s G n) (designR s B) (designR3 s B) ∧
        -- (b) Sizes at `n`
        opNormSym (θ.Gblk s (G.S0 n) (G.S0 n) - s.τx ^ 2 • (1 : Matrix (G.S0 n) (G.S0 n) ℝ)) ≤
          14 * s.τx ^ 2 * √(((G.s0 n : ℝ) + Real.log n) / n) ∧
        θ.crossCorr s (G.sbar n) ≤ designDelta s G n ∧
        θ.crossCorr s (G.sbar n) ^ 2 ≤
          56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * G.ρ n ∧
        (s.calErr θ +
          s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) +
          |s.qStar θ - (1 - s.α) * s.ω * sqNorm (s.betaStar θ)| / s.v (s.betaStar θ) +
          |s.qStar θ - (1 - s.α) ^ 2 * s.τx ^ 2 * sqNorm θ.β0| +
          opNormSym (s.popHess θ (G.S0 n) (s.betaStar θ) - matchedHess s β0S) ≤
            designC s B * √(((G.s0 n : ℝ) + Real.log n) / n)) ∧
        (∀ j ∉ G.S0 n,
          s.scoreBias θ j ^ 2 ≤
            4 * s.τx ^ 2 * s.qStar θ * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ∧
          4 * s.τx ^ 2 * s.qStar θ * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ≤
            designCF s B * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n))) ∧
        (s.calErr θ + s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) ≤
          designC5 s B *
            √(((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) / n))) ∧
    -- Sequence-level conditions for any realization eventually in `designEvent`
    (∀ X : ∀ n, Matrix (Fin n) (Fin (G.p n)) ℝ,
      (∀ᶠ n in atTop, X n ∈ designEvent s B G n) →
      (G.toProblem X).A1 ∧ (G.toProblem X).A2 ∧ (G.toProblem X).C1 B ∧
      (G.toProblem X).Calibration s B (designKappa s B) (1 / 2) (designR s B) (designR3 s B)
        (designDelta s G) ∧
      (G.toProblem X).E1 s (designCF s B) ∧ (G.toProblem X).E2 s) := by
  have hB0 : 0 ≤ B := G.B_nonneg_of_C1 hC1
  have hκ := designKappa_pos s B
  have hr := designR_pos s B
  have hr1 := designR_le_one s B
  have hr_eq := rCal_designKappa s B
  have hrad : s.RadiusCond B (designR s B) := by
    rw [← hr_eq]; exact (s.rCal_props hκ.le).1
  have h3pos : 0 < designR3 s B := (s.r3Cal_props hB0 hκ.le).1
  have hδ_lim := (designDelta_bounds (s := s) hSet hG1 hG3).2
  have hmain : ∀ᶠ n in atTop,
      0 ≤ designDelta s G n ∧ designDelta s G n < s.τx ^ 2 ∧
      designDelta s G n ≤
        18 * s.τx ^ 2 * √(((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n) ∧
      ∀ X ∈ designEvent s B G n,
        let θ := G.truth n X
        let β0S := restr (G.S0 n) (G.β0 n)
        (∀ U ∈ θ.calU (G.sbar n), ∀ v : Fin (G.p n) → ℝ, (∀ j ∉ U, v j = 0) →
          (s.τx ^ 2 - designDelta s G n) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
            v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + designKappa s B) * sqNorm v) ∧
        s.D2a θ B (1 / 2) (designDelta s G n) (designR s B) ∧
        s.D2b θ B (designKappa s B) (1 / 2) (designDelta s G n) (designR s B) ∧
        s.D2c θ B (designKappa s B) (designDelta s G n) (designR s B) ∧
        s.D2 θ B (designKappa s B) (1 / 2) (designDelta s G n) (designR s B) ∧
        s.D3 θ B (designKappa s B) (1 / 2) (designDelta s G n) (designR s B) (designR3 s B) ∧
        opNormSym (θ.Gblk s (G.S0 n) (G.S0 n) - s.τx ^ 2 • (1 : Matrix (G.S0 n) (G.S0 n) ℝ)) ≤
          14 * s.τx ^ 2 * √(((G.s0 n : ℝ) + Real.log n) / n) ∧
        θ.crossCorr s (G.sbar n) ≤ designDelta s G n ∧
        θ.crossCorr s (G.sbar n) ^ 2 ≤
          56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * G.ρ n ∧
        (s.calErr θ +
          s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) +
          |s.qStar θ - (1 - s.α) * s.ω * sqNorm (s.betaStar θ)| / s.v (s.betaStar θ) +
          |s.qStar θ - (1 - s.α) ^ 2 * s.τx ^ 2 * sqNorm θ.β0| +
          opNormSym (s.popHess θ (G.S0 n) (s.betaStar θ) - matchedHess s β0S) ≤
            designC s B * √(((G.s0 n : ℝ) + Real.log n) / n)) ∧
        (∀ j ∉ G.S0 n,
          s.scoreBias θ j ^ 2 ≤
            4 * s.τx ^ 2 * s.qStar θ * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ∧
          4 * s.τx ^ 2 * s.qStar θ * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ≤
            designCF s B * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n))) ∧
        (s.calErr θ + s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) ≤
          designC5 s B *
            √(((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) / n)) := by
    filter_upwards [design_clauses12_ident (s := s) hSet hC1 hG1 hG3] with
      n ⟨hn, hs0_1, hs0_sb, hsb_p, h2s0_p, hB, hδ0, hδκ, hδτ, hδ_ub, hact, hident⟩
    refine ⟨hδ0, hδτ, hδ_ub, fun X ⟨hA1, hA2, hA3, hA4, hA5⟩ ↦ ?_⟩
    let θ := G.truth n X
    let β0S := restr (G.S0 n) (G.β0 n)
    obtain ⟨hD1, hD2a, hD2b, hD2c, hD2, hD3, hhD, _, hdist, hDr⟩ := hident X hA1 hA2
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hs0_real : (1 : ℝ) ≤ G.s0 n := by exact_mod_cast hs0_1
    have hlogem : 1 ≤ Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) :=
      (log_ep_bounds (lt_of_le_of_lt hs0_sb hsb_p) h2s0_p).1
    have hρ0 : 0 ≤ G.ρ n := by
      unfold GaussProblem.ρ
      have : 0 ≤ (G.sbar n : ℝ) * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) := by positivity
      positivity
    -- Active-block deviation bound
    have hEG : opNormSym (θ.Gblk s (G.S0 n) (G.S0 n) -
        s.τx ^ 2 • (1 : Matrix (G.S0 n) (G.S0 n) ℝ)) ≤
        14 * s.τx ^ 2 * √(((G.s0 n : ℝ) + Real.log n) / n) := hA2.trans hact
    -- Cross-correlation `ϑ ≤ δ_D`
    have hϑ_le_δ : θ.crossCorr s (G.sbar n) ≤ designDelta s G n := by
      refine Real.iSup_le (fun U ↦ ?_) hδ0
      have hdisj : Disjoint (U.1 \ G.S0 n) (G.S0 n) := Finset.sdiff_disjoint
      have hun : G.S0 n ∪ (U.1 \ G.S0 n) = U.1 :=
        Finset.union_sdiff_of_subset (Truth.mem_calU.mp U.2).1
      have h1 := opNormRect_offdiag_le_opNormSym s θ hdisj
      have hUcard : (G.S0 n ∪ (U.1 \ G.S0 n)).card ≤ designD G n := by
        rw [hun]; exact card_le_designD X U.2
      exact h1.trans (hA1 _ hUcard)
    -- Cross-correlation `ϑ² ≤ 56 τ_x² (τ_x² + κ) ρ`
    have hϑ_sq : θ.crossCorr s (G.sbar n) ^ 2 ≤
        56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * G.ρ n := by
      have hϑ0 : 0 ≤ θ.crossCorr s (G.sbar n) :=
        Real.iSup_nonneg fun _ ↦ opNormRect_nonneg _
      have hbound : θ.crossCorr s (G.sbar n) ≤
          √(56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * G.ρ n) := by
        refine Real.iSup_le (fun U ↦ ?_) (Real.sqrt_nonneg _)
        set A := U.1 \ G.S0 n
        by_cases hA0 : A.card = 0
        · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
          have hop0 : opNormRect (θ.Gblk s (G.S0 n) A) = 0 := by
            refine le_antisymm ?_ (opNormRect_nonneg _)
            refine opNormRect_le _ le_rfl fun _ y _ hy ↦ ?_
            exfalso
            have : sqNorm y = 0 := by
              unfold sqNorm
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hj : j.1 ∈ (∅ : Finset _) := hAe ▸ j.2
              exact absurd hj (Finset.notMem_empty _)
            linarith
          change opNormRect (θ.Gblk s (G.S0 n) A) ≤ _
          rw [hop0]; exact Real.sqrt_nonneg _
        · have hA1' : 1 ≤ A.card := Nat.pos_of_ne_zero hA0
          have hAsb : A.card ≤ G.sbar n := (Truth.mem_calU.mp U.2).2
          have hdisj : Disjoint A (G.S0 n) := Finset.sdiff_disjoint
          have hsq := hA4 A hdisj hA1' hAsb
          rw [← Real.sqrt_sq (opNormRect_nonneg _)]
          exact Real.sqrt_le_sqrt hsq
      have hsq := pow_le_pow_left₀ hϑ0 hbound 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    -- `1 / n ≤ √((|S₀| + log log(e^e n)) / n)` and `1 / n ≤ √((|S₀| + log n) / n)`
    have hinvn_le_sq1 : (1 : ℝ) / n ≤ √(((G.s0 n : ℝ) + Real.log n) / n) := by
      have h1 : (1 : ℝ) / n ≤ √(1 / n) := by
        have hle1 : (1 : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hn'.le
        have hs1 : √(1 / n) ≤ 1 := by simpa using Real.sqrt_le_sqrt hle1
        have hsq : (1 : ℝ) / n = √(1 / n) * √(1 / n) := (Real.mul_self_sqrt (by positivity)).symm
        nlinarith [Real.sqrt_nonneg (1 / n)]
      exact h1.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hn'.le))
    have hinvn_le_sq5 :
        (1 : ℝ) / n ≤ √(((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) / n) := by
      have hx1 := one_le_log_log_exp_exp_mul hn
      have h1 : (1 : ℝ) / n ≤ √(1 / n) := by
        have hle1 : (1 : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hn'.le
        have hs1 : √(1 / n) ≤ 1 := by simpa using Real.sqrt_le_sqrt hle1
        have hsq : (1 : ℝ) / n = √(1 / n) * √(1 / n) := (Real.mul_self_sqrt (by positivity)).symm
        nlinarith [Real.sqrt_nonneg (1 / n)]
      exact h1.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hn'.le))
    -- 5-term perturbation sum
    have hcal_G : s.calErr θ ≤ 14 * s.τx ^ 2 * B * √(((G.s0 n : ℝ) + Real.log n) / n) := by
      calc s.calErr θ
          ≤ √(sqNorm θ.β0) *
              opNormSym (θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ)) :=
            calErr_le_mul_opNormSym s θ
        _ ≤ B * (14 * s.τx ^ 2 * √(((G.s0 n : ℝ) + Real.log n) / n)) :=
            mul_le_mul hB hEG (opNormSym_nonneg _) hB0
        _ = 14 * s.τx ^ 2 * B * √(((G.s0 n : ℝ) + Real.log n) / n) := by ring
    have hC20 := s.calC2_nonneg B
    have hC30 : 0 ≤ s.calC3 B := by
      unfold Scales.calC3
      have := s.ω_pos; have := s.α_pos; have := s.τx_pos; have := s.σ_pos; have := s.τβ_pos
      positivity
    have hhD_G : s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) ≤
        (s.calC2 B * (14 * s.τx ^ 2 * B) + s.calC3 B) * √(((G.s0 n : ℝ) + Real.log n) / n) := by
      calc s.hD θ B (designKappa s B) (designDelta s G n) (designR s B)
          ≤ s.calC2 B * s.calErr θ + s.calC3 B * (1 / n) := by
            simpa [div_eq_mul_inv] using hhD
        _ ≤ s.calC2 B * (14 * s.τx ^ 2 * B * √(((G.s0 n : ℝ) + Real.log n) / n)) +
              s.calC3 B * √(((G.s0 n : ℝ) + Real.log n) / n) :=
            add_le_add (mul_le_mul_of_nonneg_left hcal_G hC20)
              (mul_le_mul_of_nonneg_left hinvn_le_sq1 hC30)
        _ = (s.calC2 B * (14 * s.τx ^ 2 * B) + s.calC3 B) *
              √(((G.s0 n : ℝ) + Real.log n) / n) := by ring
    have hΔ1 : √(sqNorm (s.betaStar θ - restr θ.supp θ.β0)) ≤ 1 := by linarith
    have hpop := pop_perturb_bounds s hn θ hB hΔ1
    have hpopC0 : 0 ≤ popPerturbC s B := by
      unfold popPerturbC
      have := s.α_pos; have := s.ω_pos; have := s.τx_pos; have := s.σ_pos; have := s.τβ_pos
      have : 0 ≤ 1 - s.α := by linarith [s.α_lt_one]
      positivity
    have h5sum :
        s.calErr θ +
          s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) +
          |s.qStar θ - (1 - s.α) * s.ω * sqNorm (s.betaStar θ)| / s.v (s.betaStar θ) +
          |s.qStar θ - (1 - s.α) ^ 2 * s.τx ^ 2 * sqNorm θ.β0| +
          opNormSym (s.popHess θ (G.S0 n) (s.betaStar θ) - matchedHess s β0S) ≤
            designC s B * √(((G.s0 n : ℝ) + Real.log n) / n) := by
      have harg : opNormSym (θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ)) +
            √(sqNorm (s.betaStar θ - restr θ.supp θ.β0)) + 1 / n ≤
          (14 * s.τx ^ 2 + s.calC2 B * (14 * s.τx ^ 2 * B) + s.calC3 B + 1) *
            √(((G.s0 n : ℝ) + Real.log n) / n) := by
        have hEG' : opNormSym (θ.Gblk s θ.supp θ.supp -
            s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ)) ≤
            14 * s.τx ^ 2 * √(((G.s0 n : ℝ) + Real.log n) / n) := hEG
        have hΔ_le : √(sqNorm (s.betaStar θ - restr θ.supp θ.β0)) ≤
            (s.calC2 B * (14 * s.τx ^ 2 * B) + s.calC3 B) *
              √(((G.s0 n : ℝ) + Real.log n) / n) := hdist.trans hhD_G
        linarith only [hEG', hΔ_le, hinvn_le_sq1]
      have hpop' :
          |s.qStar θ - (1 - s.α) * s.ω * sqNorm (s.betaStar θ)| / s.v (s.betaStar θ) +
            |s.qStar θ - (1 - s.α) ^ 2 * s.τx ^ 2 * sqNorm θ.β0| +
            opNormSym (s.popHess θ (G.S0 n) (s.betaStar θ) - matchedHess s β0S) ≤
            popPerturbC s B *
              ((14 * s.τx ^ 2 + s.calC2 B * (14 * s.τx ^ 2 * B) + s.calC3 B + 1) *
                √(((G.s0 n : ℝ) + Real.log n) / n)) :=
        hpop.trans (mul_le_mul_of_nonneg_left harg hpopC0)
      unfold designC
      linarith only [hcal_G, hhD_G, hpop']
    -- E1 score-bias bound
    have hq_le : s.qStar θ ≤ (s.τx ^ 2 + designKappa s B) * (B + s.α * (B + designR s B)) ^ 2 :=
      (s.betaStar_bounds θ hn (sbar := G.sbar n) hB hκ.le hδ0 hδτ.le hD1 hrad (by norm_num)
        hD2).2.2.2
    have hE1_n : ∀ j ∉ G.S0 n,
        s.scoreBias θ j ^ 2 ≤
          4 * s.τx ^ 2 * s.qStar θ * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ∧
        4 * s.τx ^ 2 * s.qStar θ * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ≤
          designCF s B * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) := by
      intro j hj
      refine ⟨hA3 j hj, ?_⟩
      unfold designCF
      have h1 : 4 * s.τx ^ 2 * s.qStar θ ≤
          4 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * (B + s.α * (B + designR s B)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hq_le (by positivity : 0 ≤ 4 * s.τx ^ 2)
        linarith
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    -- `log log(e^e n)` bound for `calErr + hD`
    have hcal5 : s.calErr θ + s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) ≤
        designC5 s B *
          √(((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) / n) := by
      have hhD5 : s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) ≤
          (s.calC2 B * (11 * s.τx ^ 2 * B) + s.calC3 B) *
            √(((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) / n) := by
        calc s.hD θ B (designKappa s B) (designDelta s G n) (designR s B)
            ≤ s.calC2 B * s.calErr θ + s.calC3 B * (1 / n) := by
              simpa [div_eq_mul_inv] using hhD
          _ ≤ s.calC2 B * (11 * s.τx ^ 2 * B *
                √(((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) / n)) +
                s.calC3 B *
                  √(((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) / n) :=
              add_le_add (mul_le_mul_of_nonneg_left hA5 hC20)
                (mul_le_mul_of_nonneg_left hinvn_le_sq5 hC30)
          _ = _ := by ring
      unfold designC5
      linarith
    exact ⟨hD1, hD2a, hD2b, hD2c, hD2, hD3, hEG, hϑ_le_δ, hϑ_sq, h5sum, hE1_n, hcal5⟩
  refine ⟨hmain, fun X hX ↦ ?_⟩
  have hA12 := (gaussian_rates_a hSet hG1 hG3).1 X
  have hD1_seq : (G.toProblem X).D1 s (designKappa s B) (designDelta s G) := by
    refine ⟨hκ.le, ?_⟩
    filter_upwards [hmain, hX] with n ⟨hδ0, hδτ, _, hdet⟩ hXn
    exact ⟨hδ0, hδτ, (hdet (X n) hXn).1⟩
  have hCal : (G.toProblem X).Calibration s B (designKappa s B) (1 / 2)
      (designR s B) (designR3 s B) (designDelta s G) := by
    refine ⟨by norm_num, by norm_num, hrad, h3pos, hD1_seq, ?_⟩
    filter_upwards [hmain, hX] with n ⟨_, _, _, hdet⟩ hXn
    have h := hdet (X n) hXn
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  have hE1_seq : (G.toProblem X).E1 s (designCF s B) := by
    filter_upwards [hmain, hX] with n ⟨_, _, _, hdet⟩ hXn
    intro j hj
    have h := (hdet (X n) hXn).2.2.2.2.2.2.2.2.2.2.1 j hj
    exact h.1.trans h.2
  have hE2_seq : (G.toProblem X).E2 s := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ_lim ?_ ?_
    · exact Eventually.of_forall fun n ↦ Real.iSup_nonneg fun _ ↦ opNormRect_nonneg _
    · filter_upwards [hmain, hX] with n ⟨_, _, _, hdet⟩ hXn
      exact (hdet (X n) hXn).2.2.2.2.2.2.2.1
  exact ⟨hA12.1, hA12.2, (G.C1_iff_toProblem B X).mp hC1, hCal, hE1_seq, hE2_seq⟩

end DesignDet

/-! ### Probability bound and Lemma `appI:lem:design` -/

section DesignProb

/-- Probability bound of Lemma `appI:lem:design`: for all large `n`,
`P((designEvent s B G n)ᶜ) ≤ 5 (1 / log n + 1 / (p - |S₀|))`, carrying `(hG : GordonBounds)`. -/
theorem design_prob (hG : GordonBounds) {s : Scales} {B CR : ℝ} {G : GaussProblem}
    (hSet : G.Setting) (hC1 : G.C1 B) (hG1 : G.G1 CR) (hG3 : G.G3) :
    ∀ᶠ n in atTop,
      (designLaw s n (G.p n) (designEvent s B G n)ᶜ).toReal ≤
        5 * (1 / Real.log n + 1 / ((G.p n : ℝ) - G.s0 n)) := by
  have hκ := designKappa_pos s B
  filter_upwards [eventually_ge_atTop 2, design_clauses12_ident (s := s) hSet hC1 hG1 hG3,
    designEvent_eq_meas (s := s) hSet hC1 hG1 hG3] with
    n hn2 ⟨hn, hs0_1, hs0_sb, hsb_p, h2s0_p, hB, hδ0, hδκ, _, _, _, hident⟩ heq_meas
  rw [heq_meas]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hS0p : G.s0 n < G.p n := lt_of_le_of_lt hs0_sb hsb_p
  obtain ⟨hd1, hdp, _⟩ := designD_bounds hs0_1 hS0p
  set m : ℝ := (G.p n : ℝ) - G.s0 n
  have hm1 : (1 : ℝ) ≤ m := by
    have : (G.s0 n : ℝ) + 1 ≤ G.p n := by exact_mod_cast hS0p
    linarith
  have hm0 : 0 < m := by linarith
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  -- Define the five bad sets covering `(designEventMeas s B G n)ᶜ`
  set B1 : Set (Matrix (Fin n) (Fin (G.p n)) ℝ) :=
    {X | ∃ U : Finset (Fin (G.p n)), U.card ≤ designD G n ∧
      designDelta s G n <
        opNormSym (Truth.Gblk s (G.truth n X) U U - s.τx ^ 2 • (1 : Matrix U U ℝ))}
  set B2 : Set (Matrix (Fin n) (Fin (G.p n)) ℝ) :=
    {X | 4 * s.τx ^ 2 *
        (√(Real.log (2 * (9 : ℝ) ^ G.s0 n * n) / n) +
          Real.log (2 * (9 : ℝ) ^ G.s0 n * n) / n) <
      opNormSym (Truth.Gblk s (G.truth n X) (G.S0 n) (G.S0 n) -
        s.τx ^ 2 • (1 : Matrix (G.S0 n) (G.S0 n) ℝ))}
  set B3 : Set (Matrix (Fin n) (Fin (G.p n)) ℝ) :=
    {X | ∃ j ∉ G.S0 n, 4 * s.τx ^ 2 * measQStar s (G.β0 n) (colSubmatrix X (G.S0 n)) *
        Real.log (Real.exp 1 * m) < measScoreBias s (G.β0 n) X j ^ 2}
  set B4 : Set (Matrix (Fin n) (Fin (G.p n)) ℝ) :=
    {X | (∀ w : G.S0 n → ℝ,
        w ⬝ᵥ (Truth.Gblk s (G.truth n X) (G.S0 n) (G.S0 n) *ᵥ w) ≤
          (s.τx ^ 2 + designKappa s B) * sqNorm w) ∧
      ∃ A : Finset (Fin (G.p n)), Disjoint A (G.S0 n) ∧ 1 ≤ A.card ∧ A.card ≤ G.sbar n ∧
        56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * G.ρ n <
          opNormRect (Truth.Gblk s (G.truth n X) (G.S0 n) A) ^ 2}
  set B5 : Set (Matrix (Fin n) (Fin (G.p n)) ℝ) :=
    {X | 11 * s.τx ^ 2 * B *
        √(((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) / n) <
      s.calErr (G.truth n X)}
  have hcover : (designEventMeas s B G n)ᶜ ⊆ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 := by
    intro X hX
    by_cases h1 : X ∈ B1
    · left; left; left; left; exact h1
    by_cases h2 : X ∈ B2
    · left; left; left; right; exact h2
    by_cases h3 : X ∈ B3
    · left; left; right; exact h3
    by_cases h5 : X ∈ B5
    · right; exact h5
    -- Otherwise (i), (ii), (iii), (v) hold; hence (iv) fails while `G_{S₀} ⪯ (τ_x²+κ)I`
    left; right
    have hA1 : ∀ U : Finset (Fin (G.p n)), U.card ≤ designD G n →
        opNormSym (Truth.Gblk s (G.truth n X) U U - s.τx ^ 2 • (1 : Matrix U U ℝ)) ≤
          designDelta s G n := by
      intro U hU; by_contra hlt; exact h1 ⟨U, hU, not_le.mp hlt⟩
    have hA2 : opNormSym (Truth.Gblk s (G.truth n X) (G.S0 n) (G.S0 n) -
        s.τx ^ 2 • (1 : Matrix (G.S0 n) (G.S0 n) ℝ)) ≤
        4 * s.τx ^ 2 *
          (√(Real.log (2 * (9 : ℝ) ^ G.s0 n * n) / n) +
            Real.log (2 * (9 : ℝ) ^ G.s0 n * n) / n) := not_lt.mp h2
    have hA3 : ∀ j ∉ G.S0 n, measScoreBias s (G.β0 n) X j ^ 2 ≤
        4 * s.τx ^ 2 * measQStar s (G.β0 n) (colSubmatrix X (G.S0 n)) *
          Real.log (Real.exp 1 * m) := by
      intro j hj; by_contra hlt; exact h3 ⟨j, hj, not_le.mp hlt⟩
    have hA5 : s.calErr (G.truth n X) ≤
        11 * s.τx ^ 2 * B *
          √(((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) / n) :=
      not_lt.mp h5
    have hnot4 : ¬ ∀ A : Finset (Fin (G.p n)), Disjoint A (G.S0 n) →
        1 ≤ A.card → A.card ≤ G.sbar n →
        opNormRect (Truth.Gblk s (G.truth n X) (G.S0 n) A) ^ 2 ≤
          56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * G.ρ n :=
      fun hA4 ↦ hX ⟨hA1, hA2, hA3, hA4, hA5⟩
    push Not at hnot4
    have hD1 := (hident X hA1 hA2).1
    have hS0_mem : (G.truth n X).supp ∈ (G.truth n X).calU (G.sbar n) :=
      Truth.mem_calU.mpr ⟨subset_refl _, by simp⟩
    refine ⟨fun w ↦ ?_, hnot4⟩
    have hz : ∀ j ∉ G.S0 n, extZero w j = 0 := fun j hj ↦ extZero_of_not_mem w hj
    have hq := quad_restr ((G.truth n X).G s) hz
    rw [restr_extZero] at hq
    rw [Truth.Gblk, hq]
    have hup := (hD1 _ hS0_mem (extZero w) hz).2
    rwa [sqNorm_extZero] at hup
  -- Bound each of the 5 probabilities
  have hp_pos : (0 : ℝ) < G.p n := by exact_mod_cast (show 0 < G.p n by omega)
  have hlogep_pos : 0 < Real.log (Real.exp 1 * G.p n) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hp_pos.ne', Real.log_exp]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ G.p n by exact_mod_cast (show 1 ≤ G.p n by omega))]
  have hP1 : designLaw s n (G.p n) B1 ≤ ENNReal.ofReal (1 / m) := by
    have h1 := prob_clause_i hG s hn hd1 hdp (G.β0 n) hlogep_pos
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.exp_neg, Real.exp_log (mul_pos (Real.exp_pos 1) hp_pos), ← one_div]
    refine div_le_div_of_nonneg_left zero_le_one hm0 ?_
    have : m ≤ G.p n := by simp only [m]; linarith [Nat.cast_nonneg (α := ℝ) (G.s0 n)]
    nlinarith
  have hP2 : designLaw s n (G.p n) B2 ≤ ENNReal.ofReal (1 / Real.log n) := by
    have h2 := prob_clause_ii hG s hn (G.β0 n) hs0_1 hlogn_pos
    have hlog_eq : Real.log n + Real.log (2 * (9 : ℝ) ^ G.s0 n) =
        Real.log (2 * (9 : ℝ) ^ G.s0 n * n) := by
      rw [Real.log_mul (by positivity) hn'.ne', add_comm]
    have hB2eq : B2 = {X | 4 * s.τx ^ 2 *
        (√((Real.log n + Real.log (2 * (9 : ℝ) ^ (suppOf (G.β0 n)).card)) / n) +
          (Real.log n + Real.log (2 * (9 : ℝ) ^ (suppOf (G.β0 n)).card)) / n) <
        opNormSym (Truth.Gblk s ⟨X, G.β0 n⟩ (suppOf (G.β0 n)) (suppOf (G.β0 n)) -
          s.τx ^ 2 • (1 : Matrix (suppOf (G.β0 n)) (suppOf (G.β0 n)) ℝ))} := by
      ext X; simp only [B2]; rw [← hlog_eq]; rfl
    rw [hB2eq]
    refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.exp_neg, Real.exp_log hn', ← one_div]
    refine div_le_div_of_nonneg_left zero_le_one hlogn_pos ?_
    linarith [Real.log_le_sub_one_of_pos hn']
  have hP3 : designLaw s n (G.p n) B3 ≤ ENNReal.ofReal (1 / m) := by
    have h3 := prob_clause_iii_meas s hn (G.β0 n) hS0p
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_left zero_le_one hm0 (le_mul_of_one_le_left hm0.le he1)
  have hP4 : designLaw s n (G.p n) B4 ≤ ENNReal.ofReal (1 / m) := by
    have h4 := prob_clause_iv s hn (G.β0 n) hs0_1 hs0_sb hsb_p hκ.le
    refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_left zero_le_one hm0 (le_mul_of_one_le_left hm0.le he1)
  have hP5 : designLaw s n (G.p n) B5 ≤ ENNReal.ofReal (4 / Real.log n) := by
    have h5 := prob_clause_v s hn (G.β0 n) hB
    refine h5.trans (ENNReal.ofReal_le_ofReal ?_)
    refine div_le_div_of_nonneg_left (by norm_num) hlogn_pos ?_
    rw [Real.log_mul (Real.exp_pos _).ne' hn'.ne', Real.log_exp]
    linarith [Real.exp_pos 1]
  have htot : designLaw s n (G.p n) (designEventMeas s B G n)ᶜ ≤
      ENNReal.ofReal (5 * (1 / Real.log n + 1 / m)) := by
    set μ := designLaw s n (G.p n)
    calc μ (designEventMeas s B G n)ᶜ
        ≤ μ (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5) := measure_mono hcover
      _ ≤ μ B1 + μ B2 + μ B3 + μ B4 + μ B5 := by
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / m) + ENNReal.ofReal (1 / Real.log n) +
            ENNReal.ofReal (1 / m) + ENNReal.ofReal (1 / m) +
            ENNReal.ofReal (4 / Real.log n) :=
          add_le_add (add_le_add (add_le_add (add_le_add hP1 hP2) hP3) hP4) hP5
      _ = ENNReal.ofReal (5 / Real.log n + 3 / m) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (5 * (1 / Real.log n + 1 / m)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h53 : 5 / Real.log n + 3 / m = 5 * (1 / Real.log n) + 3 * (1 / m) := by ring
          have : 0 ≤ 1 / m := by positivity
          linarith
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr htot |>.trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Lemma `appI:lem:design` (The design lemma): probability bound and deterministic conditions
(a) and sizes (b) on `designEvent s B G n`, carrying `(hG : GordonBounds)`.

Status: proved. -/
theorem design_lemma (hG : GordonBounds) {s : Scales} {B CR : ℝ} {G : GaussProblem}
    (hSet : G.Setting) (hC1 : G.C1 B) (hG1 : G.G1 CR) (hG3 : G.G3) :
    (∀ᶠ n in atTop,
      (designLaw s n (G.p n) (designEvent s B G n)ᶜ).toReal ≤
        5 * (1 / Real.log n + 1 / ((G.p n : ℝ) - G.s0 n))) ∧
    (∀ᶠ n in atTop,
      0 ≤ designDelta s G n ∧ designDelta s G n < s.τx ^ 2 ∧
      designDelta s G n ≤
        18 * s.τx ^ 2 * √(((G.s0 n : ℝ) + G.sbar n) * Real.log (Real.exp 1 * G.p n) / n) ∧
      ∀ X ∈ designEvent s B G n,
        let θ := G.truth n X
        let β0S := restr (G.S0 n) (G.β0 n)
        (∀ U ∈ θ.calU (G.sbar n), ∀ v : Fin (G.p n) → ℝ, (∀ j ∉ U, v j = 0) →
          (s.τx ^ 2 - designDelta s G n) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
            v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + designKappa s B) * sqNorm v) ∧
        s.D2a θ B (1 / 2) (designDelta s G n) (designR s B) ∧
        s.D2b θ B (designKappa s B) (1 / 2) (designDelta s G n) (designR s B) ∧
        s.D2c θ B (designKappa s B) (designDelta s G n) (designR s B) ∧
        s.D2 θ B (designKappa s B) (1 / 2) (designDelta s G n) (designR s B) ∧
        s.D3 θ B (designKappa s B) (1 / 2) (designDelta s G n) (designR s B) (designR3 s B) ∧
        opNormSym (θ.Gblk s (G.S0 n) (G.S0 n) - s.τx ^ 2 • (1 : Matrix (G.S0 n) (G.S0 n) ℝ)) ≤
          14 * s.τx ^ 2 * √(((G.s0 n : ℝ) + Real.log n) / n) ∧
        θ.crossCorr s (G.sbar n) ≤ designDelta s G n ∧
        θ.crossCorr s (G.sbar n) ^ 2 ≤
          56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B) * G.ρ n ∧
        (s.calErr θ +
          s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) +
          |s.qStar θ - (1 - s.α) * s.ω * sqNorm (s.betaStar θ)| / s.v (s.betaStar θ) +
          |s.qStar θ - (1 - s.α) ^ 2 * s.τx ^ 2 * sqNorm θ.β0| +
          opNormSym (s.popHess θ (G.S0 n) (s.betaStar θ) - matchedHess s β0S) ≤
            designC s B * √(((G.s0 n : ℝ) + Real.log n) / n)) ∧
        (∀ j ∉ G.S0 n,
          s.scoreBias θ j ^ 2 ≤
            4 * s.τx ^ 2 * s.qStar θ * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ∧
          4 * s.τx ^ 2 * s.qStar θ * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ≤
            designCF s B * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n))) ∧
        (s.calErr θ + s.hD θ B (designKappa s B) (designDelta s G n) (designR s B) ≤
          designC5 s B *
            √(((G.s0 n : ℝ) + Real.log (Real.log (Real.exp (Real.exp 1) * n))) / n))) ∧
    (∀ X : ∀ n, Matrix (Fin n) (Fin (G.p n)) ℝ,
      (∀ᶠ n in atTop, X n ∈ designEvent s B G n) →
      (G.toProblem X).A1 ∧ (G.toProblem X).A2 ∧ (G.toProblem X).C1 B ∧
      (G.toProblem X).Calibration s B (designKappa s B) (1 / 2) (designR s B) (designR3 s B)
        (designDelta s G) ∧
      (G.toProblem X).E1 s (designCF s B) ∧ (G.toProblem X).E2 s) :=
  ⟨design_prob hG hSet hC1 hG1 hG3, design_det hSet hC1 hG1 hG3⟩

end DesignProb

end BayesEIVR.AppI
