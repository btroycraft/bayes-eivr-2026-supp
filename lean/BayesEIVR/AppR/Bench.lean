import BayesEIVR.AppR.BenchAux6

/-!
# Appendix R: The regression benchmark

Paper: `/repos/bayes_reg/main.tex`, Appendix R ("The regression benchmark",
`\label{app:regression}`): setting and display `appR:eq:post`, conditions R1–R4,
Proposition `appR:prop:bench`, and Lemma `appR:lem:odds`.

## Summary of public definitions and results

Setting (from `BayesEIVR.AppR.BenchAux1`–`BenchAux5`):
- `Qmat`: `Q_S = (I_n + τ_β² X_{0,S} X_{0,S}ᵀ)⁻¹`.
- `regMarginal`, `regWeight`, `regPosterior`: exact marginal likelihood, unnormalized weight, and
  posterior `Π(S ∣ Y, X₀, 𝒞)` (with `𝒞 = Finset.univ` for the unrestricted posterior and
  `𝒞 = capClass p sbar` for the capped class `|S| ≤ s̄`); `regPosterior_eq` proves `appR:eq:post`.
- `regW` (`W = Λ + ½ log n`), `regMu` (`μ = (8 / τ_x²)^{1/2} (p - |S₀|) √(log(p - |S₀|)) e^{-W}`),
  `poissonLim` (`{∑_{k=0}^{s̄ - |S₀|} μ^k / k!}⁻¹`).
- `regX`, `regY`: the observed regression data under `noiseLaw n p` where `X_{0,S₀}` is
  deterministic and `(X_{0,S₀ᶜ}, ε)` has independent entries `X_{0,ij} ~ N(0, τ_x² σ²)` and
  `ε_i ~ N(0, 1)`.

Conditions R1–R4 (`appR:sec:setting`):
- Pointwise / sequence versions: `R1At`, `R2Seq`, `R3Seq`, `R4At`.
- `Problem`-level versions (in this file): `R1`, `R2`, `R3`, `R4`.

Main theorems:
- `lemma_odds_a`, `lemma_odds_b`: Lemma `appR:lem:odds`(a) and (b).
- `prop_bench_a`, `prop_bench_b`: Proposition `appR:prop:bench`(a) and (b) for a `Problem`.
- `prop_bench_a_uniform`, `prop_bench_a_conseq_uniform`, `prop_bench_b_uniform`,
  `prop_bench_b_select_uniform`, `prop_bench_b_converse`, `prop_bench_b_boundary_uniform`:
  the uniform versions of Proposition `appR:prop:bench`(a) and (b) over truth classes sharing
  `(B, C_R)` (and a common diverging floor `a_n → ∞` for R4).

## Departures from the paper

1. **Prior probability bounds `0 < π_n < 1`.** The paper writes `Bernoulli(π_n)` and
   `Λ = log{(1 - π_n) / π_n} + log(√(2π) σ τ_β)` without separately displaying `0 < π_n < 1`;
   this formalization states `∀ᶠ n in atTop, 0 < π_n ∧ π_n < 1` explicitly.
2. **Truncated WLLN (`appR:lem:odds`(b)).** Instead of citing Durrett, Theorem 2.2.7, we prove
   `V / [2 P (log P / π)^{1/2}] → 1` in probability directly by truncating at `ζ_j² ≤ 2 log P`,
   computing the exact truncated expectation `2 (log P / π)^{1/2}`, and applying Chebyshev's
   inequality (`expHalfSqSum_ratio_tail` in `BenchAux2.lean`).
3. **Explicit constants.** The paper leaves the constants `c_0, c_1, c_2, c_3, c_4, c_5` implicit;
   this formalization provides closed forms `regC0`–`regC5` (with `etaSq` factor `36` in place of
   `12` to absorb `12 + 24 = 36` cleanly in the cross-term bound of `BenchAux3.lean`).
4. **Direct case split in Proposition `appR:prop:bench`(b).** Instead of passing to subsequences
   for `μ_n` and `s̄_n - |S₀|`, `prop_bench_b_uniform` fixes `ε, δ > 0` and splits each large `n`
   directly into `s̄ = |S₀|`, `s̄ ≥ |S₀| + 1 ∧ μ ≥ 4 / ε`, and `s̄ ≥ |S₀| + 1 ∧ μ < 4 / ε`, proving
   the exact same uniform convergence in probability.
-/

open MeasureTheory Matrix Filter Topology Set
open scoped Real BigOperators

namespace BayesEIVR.Regression

/-! ### Conditions R1–R4 for a `Problem` (`appR:sec:setting`) -/

section Conditions

/-- Condition R1 (`appR:sec:setting`) for a `Problem` with fixed `B` and `C_R ≥ 1`:
`n C_R⁻¹ I ⪯ X_{0,S₀}ᵀ X_{0,S₀} ⪯ n C_R I` and `‖β₀‖ ≤ B` eventually; the inactive columns
`X_{0,j}` (`j ∉ S₀`) are independent `N_n(0, τ_x² σ² I_n)` and independent of `ε` under
`noiseLaw n (P.p n)` via `regX` and `regY`. -/
def R1 (P : Problem) (B CR : ℝ) : Prop :=
  1 ≤ CR ∧ ∀ᶠ n in atTop, R1At B CR (P.θ n)

/-- Condition R2 (`appR:sec:setting`) for a `Problem`:
`|S₀| ≥ 1`, `|S₀| / n → 0`, `p - |S₀| → ∞`, and `log³{e(p - |S₀|)} / n → 0`. -/
def R2 (P : Problem) : Prop :=
  R2Seq P.p P.s0

/-- Condition R3 (`appR:sec:setting`) for a `Problem` with fixed `C_R`:
`|S₀| ≤ s̄` and `s̄ log³{e(p - |S₀|)} ≤ C_R n` eventually. -/
def R3 (P : Problem) (CR : ℝ) : Prop :=
  R3Seq CR P.p P.s0 P.sbar

/-- Condition R4 (`appR:sec:setting`) for a `Problem`:
`Λ ≥ 0` eventually and `n min_{j ∈ S₀} β_{0j}² / {W + log(e p)} → ∞`. -/
def R4 (P : Problem) (s : Scales) : Prop :=
  (∀ᶠ n in atTop, 0 ≤ s.Λ (P.πn n)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (P.θ n).betaMin ^ 2 /
      (P.W s n + Real.log (Real.exp 1 * P.p n))) atTop atTop

lemma regW_eq_W (P : Problem) (s : Scales) (n : ℕ) : regW s n (P.πn n) = P.W s n := rfl

end Conditions

/-! ### Lemma `appR:lem:odds`: Exact odds and exponentiated squares -/

section LemmaOdds

/-- Lemma `appR:lem:odds`(a):
1. For every support `S`, `Yᵀ Q_S Y = min_b {‖Y - X_{0,S} b‖² + ‖b‖² / τ_β²}`.
2. For `0 < π_n < 1` and nested supports `S ⊆ T` in `𝒞` with `A = T \ S`,
   `Π(T ∣ Y, X₀, 𝒞) / Π(S ∣ Y, X₀, 𝒞) = {π_n / (1 - π_n)}^{|A|} det(I + τ_β² X_Aᵀ Q_S X_A)^{-1/2}`
   `· exp(Yᵀ Q_S X_A (τ_β⁻² I + X_Aᵀ Q_S X_A)⁻¹ X_Aᵀ Q_S Y / (2 σ²))`,
   and the exponent equals `(Yᵀ Q_S Y - Yᵀ Q_T Y) / (2 σ²)`.

Status: proved. -/
theorem lemma_odds_a (s : Scales) {n p : ℕ} (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ) :
    (∀ S : Finset (Fin p),
      IsLeast (Set.range fun b : S → ℝ ↦ sqNorm (Y - Xcol X S *ᵥ b) + sqNorm b / s.τβ ^ 2)
        (Y ⬝ᵥ (Qmat s X S *ᵥ Y))) ∧
    (∀ {πn : ℝ}, 0 < πn → πn < 1 →
      ∀ {𝒞 : Finset (Finset (Fin p))} {S T : Finset (Fin p)},
        S ∈ 𝒞 → T ∈ 𝒞 → S ⊆ T →
        let A := T \ S
        regPosterior s Y X πn 𝒞 T / regPosterior s Y X πn 𝒞 S =
          (πn / (1 - πn)) ^ A.card *
            (Real.sqrt (1 + s.τβ ^ 2 • ((Xcol X A)ᵀ * Qmat s X S * Xcol X A)).det)⁻¹ *
            Real.exp (Y ⬝ᵥ ((Qmat s X S * Xcol X A *
              ((s.τβ ^ 2)⁻¹ • (1 : Matrix A A ℝ) + (Xcol X A)ᵀ * Qmat s X S * Xcol X A)⁻¹ *
              (Xcol X A)ᵀ * Qmat s X S) *ᵥ Y) / (2 * s.σ ^ 2)) ∧
        Y ⬝ᵥ ((Qmat s X S * Xcol X A *
            ((s.τβ ^ 2)⁻¹ • (1 : Matrix A A ℝ) + (Xcol X A)ᵀ * Qmat s X S * Xcol X A)⁻¹ *
            (Xcol X A)ᵀ * Qmat s X S) *ᵥ Y) / (2 * s.σ ^ 2) =
          (Y ⬝ᵥ (Qmat s X S *ᵥ Y) - Y ⬝ᵥ (Qmat s X T *ᵥ Y)) / (2 * s.σ ^ 2)) :=
  ⟨fun S ↦ ridge_isLeast s Y X S, fun {_} hπ0 hπ1 {_ _ _} hS hT hST ↦
    ⟨lemma_odds_a_odds s Y X hπ0 hπ1 hS hT hST, lemma_odds_a_exponent s Y X hST⟩⟩

/-- Lemma `appR:lem:odds`(b): for independent standard normal variables `ζ₁, …, ζ_P`
(`stdGauss (Fin P)`),
1. for `P ≥ 3` and `u = 2 log P + log log P`,
   `P{max_j ζ_j² > u} ≤ 1 / (π^{1/2} log P)` and `P{max_j ζ_j² > 2 log P} ≤ 1 / (π log P)^{1/2}`;
2. `V / [2 P (log P / π)^{1/2}] → 1` in probability as `P → ∞`, where `V = ∑_{j=1}^P e^{ζ_j² / 2}`.

Status: proved. -/
theorem lemma_odds_b :
    (∀ {P : ℕ} (hP : 3 ≤ P),
      have hne : (Finset.univ : Finset (Fin P)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
      (stdGauss (Fin P) {ζ : Fin P → ℝ |
          uLevel P < Finset.univ.sup' hne (fun j ↦ ζ j ^ 2)}).toReal ≤
        (Real.sqrt π * Real.log P)⁻¹ ∧
      (stdGauss (Fin P) {ζ : Fin P → ℝ |
        2 * Real.log P < Finset.univ.sup' hne (fun j ↦ ζ j ^ 2)}).toReal ≤
        (Real.sqrt (π * Real.log P))⁻¹) ∧
    (∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun P ↦ (stdGauss (Fin P) {ζ : Fin P → ℝ |
        ε < |expHalfSqSum P ζ / expHalfSqScale P - 1|}).toReal) atTop (𝓝 0)) :=
  ⟨fun hP ↦ ⟨max_sq_gt_u_le hP, max_sq_gt_two_log_le hP⟩, fun hε ↦ expHalfSqSum_ratio_tendsto hε⟩

end LemmaOdds

/-! ### Proposition `appR:prop:bench`: The regression benchmark -/

section PropBench

private lemma tendsto_prob_zero_of_eventually_le {p : ℕ → ℕ} {E : ∀ n, Set (Noise n (p n))}
    (h : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ n in atTop, noiseLaw n (p n) (E n) ≤ ENNReal.ofReal δ) :
    Tendsto (fun n ↦ (noiseLaw n (p n) (E n)).toReal) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h (half_pos hδ))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have hle : (noiseLaw n (p n) (E n)).toReal ≤ δ / 2 := by
    calc (noiseLaw n (p n) (E n)).toReal
        ≤ (ENNReal.ofReal (δ / 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN n hn)
      _ = δ / 2 := ENNReal.toReal_ofReal (half_pos hδ).le
  linarith

/-- Proposition `appR:prop:bench`(a): assume R1 and R2 (with `0 < π_n < 1`). Then
1. `μ⁻¹ ∑_{j ∉ S₀} Π(S₀ ∪ {j} ∣ Y, X₀) / Π(S₀ ∣ Y, X₀) → 1` in probability.
2. Consequently, `W - log(p - |S₀|) - ½ log log(p - |S₀|) → -∞` implies `Π(S₀ ∣ Y, X₀) → 0` in
   probability, and also `Π(S₀ ∣ Y, X₀, 𝒞) → 0` in probability when `s̄ ≥ |S₀| + 1` eventually.

For the uniform statement over all active blocks `X_{0,S₀}` and coefficients `β₀` satisfying R1
with the same `(B, C_R)`, see `prop_bench_a_uniform` and `prop_bench_a_conseq_uniform`.

Status: proved. -/
theorem prop_bench_a (P : Problem) (s : Scales) {B CR : ℝ}
    (hR1 : R1 P B CR) (hR2 : R2 P) (hπ : ∀ᶠ n in atTop, 0 < P.πn n ∧ P.πn n < 1) :
    (∀ ε > 0, Tendsto (fun n ↦ (noiseLaw n (P.p n) {ω |
      ε < |(regMu s n (P.p n) (P.s0 n) (P.πn n))⁻¹ *
        (∑ j ∈ (P.θ n).suppᶜ,
          regPosterior s (regY s (P.θ n) ω) (regX s (P.θ n) ω) (P.πn n) Finset.univ
            ((P.θ n).supp ∪ {j}) /
          regPosterior s (regY s (P.θ n) ω) (regX s (P.θ n) ω) (P.πn n) Finset.univ
            (P.θ n).supp) - 1|}).toReal) atTop (𝓝 0)) ∧
    (Tendsto (fun n ↦ P.W s n - Real.log ((P.p n : ℝ) - P.s0 n) -
        Real.log (Real.log ((P.p n : ℝ) - P.s0 n)) / 2) atTop atBot →
      (∀ ε > 0, Tendsto (fun n ↦ (noiseLaw n (P.p n) {ω |
        ε < |regPosterior s (regY s (P.θ n) ω) (regX s (P.θ n) ω) (P.πn n) Finset.univ
          (P.θ n).supp|}).toReal) atTop (𝓝 0)) ∧
      ((∀ᶠ n in atTop, P.s0 n + 1 ≤ P.sbar n) →
        ∀ ε > 0, Tendsto (fun n ↦ (noiseLaw n (P.p n) {ω |
          ε < |regPosterior s (regY s (P.θ n) ω) (regX s (P.θ n) ω) (P.πn n)
            (capClass (P.p n) (P.sbar n)) (P.θ n).supp|}).toReal) atTop (𝓝 0))) := by
  refine ⟨fun ε hε ↦ tendsto_prob_zero_of_eventually_le fun hδ ↦ ?_, fun hdiv ↦ ⟨?_, ?_⟩⟩
  · filter_upwards [prop_bench_a_uniform s B hR1.1 hR2 hπ hε hδ, hR1.2] with n hn hR1n
    exact hn (P.θ n) rfl hR1n
  · intro ε hε
    refine tendsto_prob_zero_of_eventually_le fun hδ ↦ ?_
    have h1 := (prop_bench_a_conseq_uniform s B hR1.1 hR2 hπ hdiv hε hδ).1
    filter_upwards [h1, hR1.2] with n hn hR1n
    exact hn (P.θ n) rfl hR1n
  · intro hsbar1 ε hε
    refine tendsto_prob_zero_of_eventually_le fun hδ ↦ ?_
    have h2 := (prop_bench_a_conseq_uniform s B hR1.1 hR2 hπ hdiv hε hδ).2 P.sbar hsbar1
    filter_upwards [h2, hR1.2] with n hn hR1n
    exact hn (P.θ n) rfl hR1n

/-- Proposition `appR:prop:bench`(b): assume R1–R4 (with `0 < π_n < 1`). Then
1. `Π(S₀ ∣ Y, X₀, 𝒞) - {∑_{k=0}^{s̄ - |S₀|} μ^k / k!}⁻¹ → 0` in probability.
2. In particular, `W - log(p - |S₀|) - ½ log log(p - |S₀|) → ∞` implies
   `Π(S₀ ∣ Y, X₀, 𝒞) → 1` in probability.
3. Conversely, when `s̄ ≥ |S₀| + 1` eventually, `Π(S₀ ∣ Y, X₀, 𝒞) → 1` in probability implies
   `W - log(p - |S₀|) - ½ log log(p - |S₀|) → ∞`.
4. If `W - log(p - |S₀|) - ½ log log(p - |S₀|) → w ∈ ℝ` and `s̄ - |S₀| → ∞`, then
   `Π(S₀ ∣ Y, X₀, 𝒞) → exp(-(8 / τ_x²)^{1/2} e^{-w})` in probability.

For the uniform statement over classes sharing `(B, C_R)` and a common diverging lower bound
`a_n → ∞` in R4, see `prop_bench_b_uniform`, `prop_bench_b_select_uniform`,
`prop_bench_b_converse`, and `prop_bench_b_boundary_uniform`.

Status: proved. -/
theorem prop_bench_b (P : Problem) (s : Scales) {B CR : ℝ}
    (hR1 : R1 P B CR) (hR2 : R2 P) (hR3 : R3 P CR) (hR4 : R4 P s)
    (hπ : ∀ᶠ n in atTop, 0 < P.πn n ∧ P.πn n < 1) :
    (∀ ε > 0, Tendsto (fun n ↦ (noiseLaw n (P.p n) {ω |
      ε < |regPosterior s (regY s (P.θ n) ω) (regX s (P.θ n) ω) (P.πn n)
        (capClass (P.p n) (P.sbar n)) (P.θ n).supp -
        poissonLim s n (P.p n) (P.s0 n) (P.sbar n) (P.πn n)|}).toReal) atTop (𝓝 0)) ∧
    (Tendsto (fun n ↦ P.W s n - Real.log ((P.p n : ℝ) - P.s0 n) -
        Real.log (Real.log ((P.p n : ℝ) - P.s0 n)) / 2) atTop atTop →
      ∀ ε > 0, Tendsto (fun n ↦ (noiseLaw n (P.p n) {ω |
        ε < |regPosterior s (regY s (P.θ n) ω) (regX s (P.θ n) ω) (P.πn n)
          (capClass (P.p n) (P.sbar n)) (P.θ n).supp - 1|}).toReal) atTop (𝓝 0)) ∧
    ((∀ᶠ n in atTop, P.s0 n + 1 ≤ P.sbar n) →
      (∀ ε > 0, Tendsto (fun n ↦ (noiseLaw n (P.p n) {ω |
        ε < |regPosterior s (regY s (P.θ n) ω) (regX s (P.θ n) ω) (P.πn n)
          (capClass (P.p n) (P.sbar n)) (P.θ n).supp - 1|}).toReal) atTop (𝓝 0)) →
      Tendsto (fun n ↦ P.W s n - Real.log ((P.p n : ℝ) - P.s0 n) -
        Real.log (Real.log ((P.p n : ℝ) - P.s0 n)) / 2) atTop atTop) ∧
    (∀ {w : ℝ},
      Tendsto (fun n ↦ P.W s n - Real.log ((P.p n : ℝ) - P.s0 n) -
        Real.log (Real.log ((P.p n : ℝ) - P.s0 n)) / 2) atTop (𝓝 w) →
      Tendsto (fun n ↦ P.sbar n - P.s0 n) atTop atTop →
      ∀ ε > 0, Tendsto (fun n ↦ (noiseLaw n (P.p n) {ω |
        ε < |regPosterior s (regY s (P.θ n) ω) (regX s (P.θ n) ω) (P.πn n)
          (capClass (P.p n) (P.sbar n)) (P.θ n).supp -
          Real.exp (-(Real.sqrt (8 / s.τx ^ 2) * Real.exp (-w)))|}).toReal) atTop (𝓝 0)) := by
  let a : ℕ → ℝ := fun n ↦
    (n : ℝ) * (P.θ n).betaMin ^ 2 / (P.W s n + Real.log (Real.exp 1 * P.p n))
  have ha : Tendsto a atTop atTop := hR4.2
  have hR4at : ∀ n, R4At s (P.πn n) (a n) (P.θ n) := fun _ ↦ le_rfl
  refine ⟨fun ε hε ↦ tendsto_prob_zero_of_eventually_le fun hδ ↦ ?_,
    fun hdiv ε hε ↦ tendsto_prob_zero_of_eventually_le fun hδ ↦ ?_,
    fun hsbar1 hsel ↦ ?_,
    fun hw hgap ε hε ↦ tendsto_prob_zero_of_eventually_le fun hδ ↦ ?_⟩
  · filter_upwards [prop_bench_b_uniform s B hR1.1 hR2 hR3 hπ hR4.1 ha hε hδ, hR1.2]
      with n hn hR1n
    exact hn (P.θ n) rfl hR1n (hR4at n)
  · filter_upwards [prop_bench_b_select_uniform s B hR1.1 hR2 hR3 hπ hR4.1 ha hdiv hε hδ, hR1.2]
      with n hn hR1n
    exact hn (P.θ n) rfl hR1n (hR4at n)
  · exact prop_bench_b_converse s B hR1.1 hR2 hR3 hsbar1 hπ hR4.1 ha P.θ
      (Eventually.of_forall fun _ ↦ rfl) hR1.2 (Eventually.of_forall hR4at) hsel
  · filter_upwards [prop_bench_b_boundary_uniform s B hR1.1 hR2 hR3 hπ hR4.1 ha hw hgap hε hδ,
      hR1.2] with n hn hR1n
    exact hn (P.θ n) rfl hR1n (hR4at n)

end PropBench

end BayesEIVR.Regression
