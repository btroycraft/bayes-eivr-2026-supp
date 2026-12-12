import BayesEIVR.AppD.AddsumAux15

/-!
# The addition sum

Paper: Section 3 (`sec:conditions`), the addition margin `Ω` (display before the conditions B1-B4)
and condition B3; Appendix D (`app:supermodels`), Theorem `appD:thm:addsum` (The addition sum),
statement and proof (main.tex 4612-4905).

Definitions: the addition margin `Ω` (`Problem.Omega`, with the gain exponent `φ = gainExp`), the
condition B3 (`Problem.B3`), the bound `R_A` (`Problem.addR`), the event `𝓔_add`
(`Problem.addEvent`); the constants `C₀ = addC0`, `c₅ = addC5` (`AppD/AddsumAux15.lean`).

Results: `Problem.addsum` (Theorem `appD:thm:addsum`), with the fixed-`n` layers
`Problem.addEvent_prob` (part (a)), `Problem.addOdds_fixed` (part (b)) and `Problem.addSum_fixed`
(part (c)).

The proof is spread over `AppD/AddsumAux1.lean` … `AppD/AddsumAux15.lean`; their module docstrings
describe the steps.

Departures from the paper.
* **Constants.** `C₀ = 2c₂C_L + 2c₁ + 5α⁴C_b² max{1, 8τ_z²(τ_x² + κ)}/λ₋` and
  `c₅ = 3 + 5C_φ + c₁ + c₄`, with `c₁ = superC1`, `c₂ = superC2`, `c₄ = superC4`, `C_L = leakC`,
  `C_b = ordC`, `C_φ = phiC2`; they depend on the scales and `B, κ, ε₀, r` (`c₅` also on `C_F`),
  and are fixed before the problem sequence. Part (a) holds with the explicit constant
  `76 + e^{c₅/2}`.
* **The event `𝓔_M(x)`.** The paper bounds `‖M_A‖_op`, `M_A = X_{0,A}ᵀE_{S₀}/(n^{1/2}σ)`, uniformly
  over `A` by nets. Here the column event `addColEv` bounds `‖E_{S₀}ᵀX_{0,j}‖` for each `j ∉ S₀`
  (chi-square tails at level `log{2n(p - |S₀|)}`, probability `≤ 1/(2n)`), and
  `‖V_{3,A}‖² ≤ 2α²|A|ε_b²{nϑ² + τ_z²(τ_x² + κ)(|S₀|^{1/2} + (2 log{2n(p - |S₀|)})^{1/2})²}`. The
  paper's once-paid `Υ^{gain}` and per-variable `e^{gain}` become a single per-variable cost
  `e^{gain}` (`addEgain`), of the order of the comparison cost of B3 (`addEgain_le`).
* **Maclaurin's inequality** is replaced by `∑_{|A| = k}∏_{j∈A}y_j ≤ (∑_j y_j)^k`, and the paper's
  `x_k = x + log{π²(k + 1)²/6 · binom(p - |S₀|, k)}` by `x_k = x + k log{e(p - |S₀|)}`; both
  replacements give the same bound `e^{-x}` for the maximal event and `e^{-ka}` for the first
  moment.
* **The Schur complement** of item `appD:it:base-quad` is not formed: the quadratic-form bound
  `lᵀ∇²J_U(b̂, 0_A)l ≥ (α²l_AᵀG_{AA}l_A + d̂‖l_A‖²)/v(b̂)` (`addBlock`) is combined with Taylor's
  formula and completed squares in the eigenbasis of `G_{AA}` (`addBase`).
* **Conditioning on `(ε, E_{S₀})`** is Tonelli's theorem after the column split
  `(ε, E) ↦ ((ε, E_{·,Aᶜ}), E_{·,A})` (`addColSplit`), and `b̂_{S₀}` is replaced by the measurable
  minimizer `leakMin` (equal to `b̂_{S₀}` on `𝓔₀`). The event `𝓕`, `X_A`, the maximal event and
  `R^{fm}` are defined at `leakMin`.
* **Probabilities** are outer-measure bounds on complements, as for the base event.
* **The event `𝓔_max(u)`** is always included (the paper omits it when `u = ℓ_g/2`).
* **The odds** are those of the posterior restricted to any finite class `𝒞` containing `S₀` and
  `S₀ ∪ A` (as in `Problem.super`); `γ_A = min J_{S₀} - min J_{S₀ ∪ A}`. In part (c) the sum of
  the odds is over the added sets `A` with `S₀ ∪ A ∈ 𝒞`.
* "For all large `n`" in (c) is stated as: for all large `n`, if `Ω ≥ c₅ + 2` at `n`, then … .
-/

open MeasureTheory Matrix Filter Topology

namespace BayesEIVR

namespace Problem

variable (P : Problem) (s : Scales)

/-- The addition margin `Ω` of Section 3 (display before B1-B4):
`Ω = Λ + ½ log n - log(p - |S₀|) - (φ - 1) log{(p - |S₀|) log n}
  - (C₀/ε_add)(|S₀| + log n){ϑ² + (|S₀| + log(np))/n}`,
with the gain exponent `φ = gainExp` of Definition `appD:def:phi` (finite for all large `n` under
E2, `phiFinite`), and a constant `C₀`. -/
noncomputable def Omega (κ B ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (C₀ : ℝ) (n : ℕ) : ℝ :=
  P.W s n - Real.log ((P.p n : ℝ) - P.s0 n)
    - (P.gainExp s κ B ε₀ r CF εadd n - 1) * Real.log (((P.p n : ℝ) - P.s0 n) * Real.log n)
    - C₀ / εadd n * ((P.s0 n : ℝ) + Real.log n) *
      (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n)

/-- Condition B3 (Section 3): `Ω → ∞`. -/
def B3 (κ B ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (C₀ : ℝ) : Prop :=
  Tendsto (P.Omega s κ B ε₀ r CF εadd C₀) atTop atTop

/-- The bound `R_A` of Theorem `appD:thm:addsum`:
`R_A = exp{c₁(1 + 2|S₀|³/(ε_add n²)) - |A|(W - ½ log(2π) - c₄ - (2c₂/ε_add)(|S₀|²/n)L̄²)
  + (1 + ε_add)nγ_A}`, `γ_A = min J_{S₀} - min J_{S₀ ∪ A}`, with `c₁ = superC1`, `c₂ = superC2`,
`c₄ = superC4` of Theorem `appD:thm:super` and `L̄ = Lbar` of Lemma `appD:lem:leak`. -/
noncomputable def addR (B κ ε₀ r : ℝ) (εadd : ℕ → ℝ) (n : ℕ) (D : Data n (P.p n))
    (A : Finset (Fin (P.p n))) : ℝ :=
  Real.exp (s.superC1 B κ ε₀ r * (1 + 2 * (P.s0 n : ℝ) ^ 3 / (εadd n * n ^ 2))
    - A.card * (P.W s n - Real.log (2 * Real.pi) / 2 - s.superC4 B ε₀ r
      - 2 * s.superC2 B κ ε₀ r / εadd n * ((P.s0 n : ℝ) ^ 2 / n) *
        s.Lbar (P.θ n) (P.sbar n) B κ ε₀ r ^ 2)
    + (1 + εadd n) * (n * (s.minJ D (P.θ n).supp - s.minJ D ((P.θ n).supp ∪ A))))

/-- The Markov event `{R^{fm} ≤ e^{y}E R^{fm}}`, `y = (Ω - c₅)/2`, of the proof of Theorem
`appD:thm:addsum`. -/
noncomputable def addMarkovEv (κ B ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (C₀ c₅ : ℝ) (n : ℕ) :
    Set (Noise n (P.p n)) :=
  {ω | ENNReal.ofReal (P.addRfm s κ B ε₀ r CF εadd n ω) ≤
    ENNReal.ofReal (Real.exp ((P.Omega s κ B ε₀ r CF εadd C₀ n - c₅) / 2)) *
      ∫⁻ ω', ENNReal.ofReal (P.addRfm s κ B ε₀ r CF εadd n ω') ∂noiseLaw n (P.p n)}

/-- The event `𝓔_add` of Theorem `appD:thm:addsum`: the base event `𝓔₀`, the column event, the
maximal event, the Markov event and the event `𝓔_bias` of Lemma `appD:lem:leak`. -/
noncomputable def addEvent (κ B ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (C₀ c₅ : ℝ) (n : ℕ) :
    Set (Noise n (P.p n)) :=
  s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n) ∩ (P.θ n).addColEv ∩
    P.addMaxEv s κ B ε₀ r CF εadd n ∩ P.addMarkovEv s κ B ε₀ r CF εadd C₀ c₅ n ∩
    s.leakEbias (P.θ n) (P.sbar n) B κ ε₀ r

variable {P s} {κ B ε₀ r r₃ CF δ : ℝ} {n : ℕ}

/-- On the base event, `min J_{S₀} - min J_{S₀ ∪ A}` is the realized gain `γ_A` at the chosen
minimizers. -/
lemma addMinJ (hG : s.GeoHyp (P.θ n) (P.sbar n) B κ δ ε₀ r (Real.log n) (P.epsMom s κ B n))
    {ω : Noise n (P.p n)} (hω : ω ∈ s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n))
    {A : Finset (Fin (P.p n))} (hA : A ∈ (P.θ n).addSets (P.sbar n)) :
    s.minJ (s.data (P.θ n) ω) (P.θ n).supp - s.minJ (s.data (P.θ n) ω) ((P.θ n).supp ∪ A) =
      s.gain (P.θ n) (s.data (P.θ n) ω) A := by
  obtain ⟨hAsub, -, hAs⟩ := Truth.mem_addSets.1 hA
  have hAd : Disjoint A (P.θ n).supp :=
    Finset.disjoint_left.2 fun a ha haS ↦ (Finset.mem_compl.1 (hAsub ha)) haS
  have hUS : ((P.θ n).supp ∪ A) \ (P.θ n).supp = A := by
    rw [Finset.union_sdiff_left]; exact Finset.sdiff_eq_self_of_disjoint hAd
  have hU : (P.θ n).supp ∪ A ∈ (P.θ n).calU (P.sbar n) :=
    Truth.mem_calU.2 ⟨Finset.subset_union_left, by rw [hUS]; exact hAs⟩
  have hS := (P.θ n).supp_mem_calU (P.sbar n)
  have h1 := (Scales.geometry_c hG hω _ hS).1
  have h2 := (Scales.geometry_c hG hω _ hU).1
  rw [Scales.gain, ← (s.isMinimizer_iff _ _ _).1 h1, ← (s.isMinimizer_iff _ _ _).1 h2]

set_option maxHeartbeats 2000000 in
-- the assembly of part (c)
/-- Theorem `appD:thm:addsum`(c) at a fixed `n`: under the standing assumptions at `n`, if
`Ω ≥ c₅ + 2`, then on `𝓔_add`, `∑_{1 ≤ |A| ≤ s̄} R_A ≤ 1.6 exp{-(Ω - c₅)/2}`.

Status: proved. -/
theorem addSum_fixed (hP : P.PhiHyp s κ B ε₀ r r₃ CF δ n)
    (hG : s.GeoHyp (P.θ n) (P.sbar n) B κ δ ε₀ r (Real.log n) (P.epsMom s κ B n))
    (hεb : P.epsB s κ B ε₀ n ≤ r / 4) (hfin : P.phiFinite s κ B ε₀ r CF n)
    (h : AddSizes P s n) {εadd : ℕ → ℝ} (hadd : 0 < εadd n) (hadd1 : εadd n ≤ 1 / 2)
    (hφ : P.gainExp s κ B ε₀ r CF εadd n ≤ s.phiC2 κ B ε₀ r CF)
    (hΞ : P.Xi n ≤ Real.log (((P.p n : ℝ) - P.s0 n) * Real.log n) + 5)
    (hεb2 : P.epsB s κ B ε₀ n ≤ s.ordC κ B ε₀ * √(((P.s0 n : ℝ) + Real.log n) / n))
    (hL : s.Lbar (P.θ n) (P.sbar n) B κ ε₀ r ^ 2 ≤
      s.leakC B κ ε₀ r * (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n))
    (hc1 : 0 ≤ s.superC1 B κ ε₀ r) (hc2 : 0 ≤ s.superC2 B κ ε₀ r)
    (hEL : s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n) ⊆ s.leakEL (P.θ n) B κ ε₀ r)
    (hΩ : s.addC5 B κ ε₀ r CF + 2 ≤ P.Omega s κ B ε₀ r CF εadd (s.addC0 B κ ε₀ r) n)
    {ω : Noise n (P.p n)}
    (hω : ω ∈ P.addEvent s κ B ε₀ r CF εadd (s.addC0 B κ ε₀ r) (s.addC5 B κ ε₀ r CF) n) :
    ∑ A ∈ (P.θ n).addSets (P.sbar n), P.addR s B κ ε₀ r εadd n (s.data (P.θ n) ω) A ≤
      1.6 * Real.exp (-((P.Omega s κ B ε₀ r CF εadd (s.addC0 B κ ε₀ r) n
        - s.addC5 B κ ε₀ r CF) / 2)) := by
  obtain ⟨⟨⟨⟨hb, hcol⟩, hmax⟩, hmk⟩, -⟩ := hω
  set θ := P.θ n
  set D := s.data θ ω
  set bh := s.bhat D θ.supp
  have hn := hG.hn
  obtain ⟨hmin, huniq, -⟩ := hEL hb
  have hlm : s.leakMin θ θ.supp ω = bh := s.leakMin_eq hn θ θ.supp ω hmin huniq
  obtain ⟨hF, -⟩ := addBase hP hG hεb hfin hb
  have hFset : ω ∈ P.addFset s κ B ε₀ r n := by
    change P.addF s κ B ε₀ r n _ _
    rw [hlm]; exact hF
  set u := P.addU s κ B ε₀ r CF εadd n
  obtain ⟨hu0, -, hu2, -⟩ := addU_spec hP hadd hfin
  set ε := εadd n
  set Υ := s.superC1 B κ ε₀ r * (1 + 2 * (P.s0 n : ℝ) ^ 3 / (ε * n ^ 2))
  have hem1 : P.epsMinus s κ B ε₀ CF n ≤ 1 / 2 := hfin.1
  -- the per-`A` bound
  have hRA : ∀ A ∈ θ.addSets (P.sbar n), P.addR s B κ ε₀ r εadd n D A ≤
      Real.exp Υ * (Real.exp (P.addCk s κ B ε₀ r CF εadd n A.card) *
        Real.exp (u * P.addX s κ B ε₀ r CF n A ω)) := by
    intro A hA
    have hrep := addGainRep hP hG hεb hfin hb hcol hadd hA
    have hX : P.addX s κ B ε₀ r CF n A ω = P.addXb s κ B ε₀ r CF n ω bh A := by
      unfold addX; rw [hlm]
    have hmaxA := hmax A hA hFset
    rw [hX] at hmaxA
    rw [← Real.exp_add, ← Real.exp_add]
    unfold addR
    rw [addMinJ hG hb hA]
    apply Real.exp_le_exp.2
    set g := s.gain θ D A
    set X := P.addXb s κ B ε₀ r CF n ω bh A
    set k : ℝ := (A.card : ℝ)
    set K := 2 * s.α ^ 2 * P.epsB s κ B ε₀ n ^ 2 *
      (n * P.ϑ s n ^ 2 + s.τz ^ 2 * (s.τx ^ 2 + κ) * P.addCc n ^ 2)
    set q := s.α ^ 2 / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n)
    have hpos : 0 < 2 * (1 - P.epsMinus s κ B ε₀ CF n) := by linarith
    have hrep' : 2 * (1 - P.epsMinus s κ B ε₀ CF n) * (n * g) ≤
        (1 + ε) * X + (1 + ε⁻¹) * q * (k * K) := by
      have e : 2 * s.α ^ 2 * A.card * P.epsB s κ B ε₀ n ^ 2 *
          (n * P.ϑ s n ^ 2 + s.τz ^ 2 * (s.τx ^ 2 + κ) * P.addCc n ^ 2) = k * K := by
        simp only [k, K]; ring
      rw [← e]; exact hrep
    have h1 : (1 + ε) * (n * g) ≤ P.ellG s κ B ε₀ CF εadd n / 2 * X +
        (1 + ε) * k * P.addEgain s κ B ε₀ r CF εadd n := by
      have e1 : (1 + ε) * (n * g) = (1 + ε) / (2 * (1 - P.epsMinus s κ B ε₀ CF n)) *
          (2 * (1 - P.epsMinus s κ B ε₀ CF n) * (n * g)) := by
        have hd : 2 * (1 - P.epsMinus s κ B ε₀ CF n) ≠ 0 := hpos.ne'
        have hd' : 1 - P.epsMinus s κ B ε₀ CF n ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hd; exact hd rfl
        field_simp
      have e2 : (1 + ε) / (2 * (1 - P.epsMinus s κ B ε₀ CF n)) *
          ((1 + ε) * X + (1 + ε⁻¹) * q * (k * K)) =
          P.ellG s κ B ε₀ CF εadd n / 2 * X + (1 + ε) * k * P.addEgain s κ B ε₀ r CF εadd n := by
        have hd' : 1 - P.epsMinus s κ B ε₀ CF n ≠ 0 := by linarith
        have hε0 : εadd n ≠ 0 := hadd.ne'
        have hv : P.vZero s κ B ε₀ r n ≠ 0 := by
          have : 1 ≤ P.vZero s κ B ε₀ r n := le_max_left _ _; linarith
        have hlamG : P.lamG s κ B ε₀ r CF n ≠ 0 :=
          (lt_of_lt_of_le hP.lam_pos hfin.2).ne'
        simp only [ellG, addEgain, q, K, ε]
        field_simp
      rw [e1, ← e2]
      exact mul_le_mul_of_nonneg_left hrep' (div_nonneg (by linarith) hpos.le)
    have h2 : P.ellG s κ B ε₀ CF εadd n / 2 * X ≤
        u * X + (P.ellG s κ B ε₀ CF εadd n / 2 - u) * P.addTk s κ B ε₀ r CF εadd n A.card := by
      have := mul_le_mul_of_nonneg_left hmaxA (by linarith : (0 : ℝ) ≤
        P.ellG s κ B ε₀ CF εadd n / 2 - u)
      nlinarith
    unfold addCk addWc addLp
    nlinarith
  -- the sum
  have hsum : ∑ A ∈ θ.addSets (P.sbar n), P.addR s B κ ε₀ r εadd n D A ≤
      Real.exp Υ * P.addRfm s κ B ε₀ r CF εadd n ω := by
    unfold addRfm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun A hA ↦ ?_
    rw [Set.indicator_of_mem hFset]
    exact hRA A hA
  -- the margin
  set Ω := P.Omega s κ B ε₀ r CF εadd (s.addC0 B κ ε₀ r) n
  set c₅ := s.addC5 B κ ε₀ r CF
  set a := P.addMarg s κ B ε₀ r CF εadd n
  have hmarg := addMargin hP h hadd hadd1 hfin hφ hΞ hεb2 hL hc1 hc2
  have hΩe : Ω = P.W s n - Real.log ((P.p n : ℝ) - P.s0 n)
      - (P.gainExp s κ B ε₀ r CF εadd n - 1) * Real.log (((P.p n : ℝ) - P.s0 n) * Real.log n)
      - s.addC0 B κ ε₀ r * addComp P s εadd n := by
    simp only [Ω, Omega, addComp]
    field_simp
  have hΥ0 : 0 ≤ Υ := by
    have h0 : 0 ≤ 2 * (P.s0 n : ℝ) ^ 3 / (ε * n ^ 2) := by positivity
    exact mul_nonneg hc1 (by linarith)
  have hma : Ω - c₅ ≤ a - Υ := by rw [hΩe]; exact hmarg
  have ha1 : 1 ≤ a := by linarith
  -- Markov
  have hmean := addRfm_mean hP hadd hfin ha1
  have hR : P.addRfm s κ B ε₀ r CF εadd n ω ≤
      Real.exp ((Ω - c₅) / 2) * (1.6 * Real.exp (-a)) := by
    have h1 : ENNReal.ofReal (P.addRfm s κ B ε₀ r CF εadd n ω) ≤
        ENNReal.ofReal (Real.exp ((Ω - c₅) / 2) * (1.6 * Real.exp (-a))) := by
      refine hmk.trans ?_
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left hmean (zero_le : (0 : ENNReal) ≤ _)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  calc ∑ A ∈ θ.addSets (P.sbar n), P.addR s B κ ε₀ r εadd n D A
      ≤ Real.exp Υ * P.addRfm s κ B ε₀ r CF εadd n ω := hsum
    _ ≤ Real.exp Υ * (Real.exp ((Ω - c₅) / 2) * (1.6 * Real.exp (-a))) :=
        mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le
    _ = 1.6 * Real.exp (Υ + (Ω - c₅) / 2 - a) := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_neg]; field_simp
    _ ≤ 1.6 * Real.exp (-((Ω - c₅) / 2)) := by
        gcongr; linarith

end Problem

/-- `e^a x ≤ e^{a + b}` when `log x ≤ b` (for `x ≤ 0` the left side is not positive). -/
lemma addExpLog {x a b : ℝ} (h : Real.log x ≤ b) : Real.exp a * x ≤ Real.exp (a + b) := by
  rcases lt_or_ge 0 x with hx | hx
  · rw [← Real.exp_log hx, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos a).le hx).trans (Real.exp_pos _).le

/-- The size conditions of Theorem `appD:thm:super` at the fraction `ε/2`, from
`m log(eN)/(Nε²) ≤ min{1/(4c₁), 1/(12c₃(1 + log c₃))}`, `u ≤ m`, `u + 2 ≤ 3m`. -/
lemma addSizeCond {c₁ c₃ u m N ε L : ℝ} (hc1 : 1 ≤ c₁) (hc3 : 1 ≤ c₃) (hN : 1 ≤ N) (hε : 0 < ε)
    (hL1 : 1 ≤ L) (hNL : Real.log N ≤ L) (hu0 : 0 ≤ u) (hum : u ≤ m) (hu2 : u + 2 ≤ 3 * m)
    (h : m * L / (N * ε ^ 2) ≤ min (1 / (4 * c₁)) (1 / (12 * c₃ * (1 + Real.log c₃)))) :
    c₁ * u / (ε / 2) ^ 2 ≤ N ∧ c₃ * (u + 2) * Real.log (c₃ * N) ≤ N * (ε / 2) ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hlc : 0 ≤ Real.log c₃ := Real.log_nonneg hc3
  have hm0 : 0 ≤ m := hu0.trans hum
  have hD : 0 < N * ε ^ 2 := by positivity
  have h1 : m * L ≤ N * ε ^ 2 / (4 * c₁) := by
    have := (h.trans (min_le_left _ _))
    rw [div_le_div_iff₀ hD (by positivity)] at this
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h2 : m * L ≤ N * ε ^ 2 / (12 * c₃ * (1 + Real.log c₃)) := by
    have := (h.trans (min_le_right _ _))
    rw [div_le_div_iff₀ hD (by positivity)] at this
    rw [le_div_iff₀ (by positivity)]; nlinarith
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have hmL : m ≤ m * L := le_mul_of_one_le_right hm0 hL1
    have : c₁ * u ≤ c₁ * (N * ε ^ 2 / (4 * c₁)) :=
      mul_le_mul_of_nonneg_left (hum.trans (hmL.trans h1)) (by linarith)
    have e : c₁ * (N * ε ^ 2 / (4 * c₁)) = N * (ε / 2) ^ 2 := by field_simp; ring
    linarith
  · have hlog : Real.log (c₃ * N) ≤ (1 + Real.log c₃) * L := by
      rw [Real.log_mul (by linarith) hN0.ne']
      nlinarith
    have hlog0 : 0 ≤ Real.log (c₃ * N) := Real.log_nonneg (by nlinarith)
    calc c₃ * (u + 2) * Real.log (c₃ * N) ≤ c₃ * (3 * m) * ((1 + Real.log c₃) * L) := by
          gcongr
      _ = 3 * c₃ * (1 + Real.log c₃) * (m * L) := by ring
      _ ≤ 3 * c₃ * (1 + Real.log c₃) * (N * ε ^ 2 / (12 * c₃ * (1 + Real.log c₃))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = N * (ε / 2) ^ 2 := by field_simp; ring

namespace Problem

set_option maxHeartbeats 4000000 in
-- the assembly of Theorem `appD:thm:addsum`
/-- Theorem `appD:thm:addsum` (The addition sum). Fix the scales and the constants
`B, κ, ε₀, r, r₃, C_F`. There are constants `C₀ = addC0`, `c₅ = addC5` and `C = 76 + e^{c₅/2}`,
depending only on these fixed constants, such that for every sequence of problems satisfying the
standing assumptions of Appendix D (A1, A2, C1, Condition `cond:calibration`, E1) and E2, and every
slack sequence `ε_add ∈ (0, ½]` satisfying the first half of B4,
`(|S₀| + s̄) log(en)/(nε_add²) → 0`, there are events `𝓔_add`, contained in the base event `𝓔₀`
and in the event `𝓔_bias` of Lemma `appD:lem:leak`, such that, with `Ω` the addition margin at
`ε_add` and `C₀`:

(a) for all large `n`, `P₀{𝓔_addᶜ} ≤ C(1/log n + e^{-Ω/2})`;

(b) for all large `n`, on `𝓔_add`, for every `A ⊆ S₀ᶜ` with `1 ≤ |A| ≤ s̄` and every finite class
`𝒞 ∋ S₀, S₀ ∪ A`: `e^{(ε_add/2)nγ_A} Π(S₀ ∪ A)/Π(S₀) ≤ R_A`;

(c) for all large `n`, if `Ω ≥ c₅ + 2`, then on `𝓔_add`, `∑_{1 ≤ |A| ≤ s̄} R_A ≤
1.6 exp{-(Ω - c₅)/2}`, and the odds of the pure supermodels `S₀ ∪ A ∈ 𝒞` add up to at most
`1.6 exp{-(Ω - c₅)/2}`.

Status: proved. -/
theorem addsum (s : Scales) (B κ ε₀ r r₃ CF : ℝ) :
    ∃ C₀ c₅ C : ℝ, C₀ = s.addC0 B κ ε₀ r ∧ c₅ = s.addC5 B κ ε₀ r CF ∧
      C = 76 + Real.exp (c₅ / 2) ∧
    ∀ (P : Problem) (δD εadd : ℕ → ℝ), P.A1 → P.A2 → P.C1 B →
      P.Calibration s B κ ε₀ r r₃ δD → P.E1 s CF → P.E2 s → Slack εadd →
      Tendsto (fun n ↦ ((P.s0 n : ℝ) + P.sbar n) * Real.log (Real.exp 1 * n) / (n * εadd n ^ 2))
        atTop (𝓝 0) →
      ∃ Eadd : ∀ n, Set (Noise n (P.p n)),
        (∀ n, Eadd n ⊆ s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n) ∧
          Eadd n ⊆ s.leakEbias (P.θ n) (P.sbar n) B κ ε₀ r) ∧
        (∀ᶠ n in atTop, noiseLaw n (P.p n) (Eadd n)ᶜ ≤ ENNReal.ofReal
          (C * (1 / Real.log n + Real.exp (-P.Omega s κ B ε₀ r CF εadd C₀ n / 2)))) ∧
        (∀ᶠ n in atTop, ∀ ω ∈ Eadd n, ∀ A : Finset (Fin (P.p n)), Disjoint A (P.θ n).supp →
          1 ≤ A.card → A.card ≤ P.sbar n → ∀ 𝒞 : Finset (Finset (Fin (P.p n))),
          (P.θ n).supp ∈ 𝒞 → (P.θ n).supp ∪ A ∈ 𝒞 →
            Real.exp (εadd n / 2 * (n * (s.minJ (s.data (P.θ n) ω) (P.θ n).supp -
              s.minJ (s.data (P.θ n) ω) ((P.θ n).supp ∪ A)))) *
              (s.posterior (s.data (P.θ n) ω) (P.πn n) 𝒞 ((P.θ n).supp ∪ A) /
                s.posterior (s.data (P.θ n) ω) (P.πn n) 𝒞 (P.θ n).supp) ≤
            P.addR s B κ ε₀ r εadd n (s.data (P.θ n) ω) A) ∧
        (∀ᶠ n in atTop, c₅ + 2 ≤ P.Omega s κ B ε₀ r CF εadd C₀ n → ∀ ω ∈ Eadd n,
          ∑ A ∈ (P.θ n).addSets (P.sbar n), P.addR s B κ ε₀ r εadd n (s.data (P.θ n) ω) A ≤
            1.6 * Real.exp (-((P.Omega s κ B ε₀ r CF εadd C₀ n - c₅) / 2)) ∧
          ∀ 𝒞 : Finset (Finset (Fin (P.p n))), (P.θ n).supp ∈ 𝒞 →
            ∑ A ∈ ((P.θ n).addSets (P.sbar n)).filter (fun A ↦ (P.θ n).supp ∪ A ∈ 𝒞),
              s.posterior (s.data (P.θ n) ω) (P.πn n) 𝒞 ((P.θ n).supp ∪ A) /
                s.posterior (s.data (P.θ n) ω) (P.πn n) 𝒞 (P.θ n).supp ≤
            1.6 * Real.exp (-((P.Omega s κ B ε₀ r CF εadd C₀ n - c₅) / 2))) := by
  refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
  intro P δD εadd hA1 hA2 hC1 hcal hE1 hE2 hslack hB4
  set C₀ := s.addC0 B κ ε₀ r
  set c₅ := s.addC5 B κ ε₀ r CF
  have hcal' := hcal
  obtain ⟨hε, hε1, hr, -, hD1, hD23⟩ := hcal
  have hB0 : 0 ≤ B := by
    obtain ⟨n, hn⟩ := hC1.exists; exact (Real.sqrt_nonneg _).trans hn
  have hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r := hD23.mono fun _ h ↦ h.1
  have hPhi := eventually_phiHyp hA1 hA2 hC1 hcal' hE1
  have hGeo := eventually_geoHyp hA1 hA2 hC1 hD1 hr hε hD2
  obtain ⟨-, -, -, hεb0⟩ := orders_b s hA1 hA2 (κ := κ) hε hB0
  have hεbE : ∀ᶠ n in atTop, P.epsB s κ B ε₀ n ≤ r / 4 :=
    hεb0.eventually (Iic_mem_nhds (by linarith [hr.1]))
  have hφE := phibound hA1 hA2 hC1 hcal' hE1 hE2 hslack
  have hfE := phi_orders_f hA1
  have hobE := orders_b_explicit (s := s) hA1 hA2 (κ := κ) hε hB0
  obtain ⟨hbiasE, hELE, hLE⟩ := leak hA1 hA2 hC1 hcal' hE1
  obtain ⟨hRegE, hbaseE⟩ := event hA1 hA2 hC1 hcal' hE1
  obtain ⟨c₁, c₂, c₃, c₄, hc₁, hc₂, hc₃, hc₄, e₁, e₂, e₃, e₄, hsupE⟩ := super hA1 hC1 hcal'
  subst e₁ e₂ e₃ e₄
  have hn3 : ∀ᶠ n : ℕ in atTop, 3 ≤ n := eventually_ge_atTop 3
  have hsizesE : ∀ᶠ n in atTop, AddSizes P s n := by
    filter_upwards [hA1.1, hn3] with n hA hn
    obtain ⟨hs1, hss, hsp, hsn⟩ := hA
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hsp' : (P.s0 n : ℝ) + 1 ≤ P.p n := by exact_mod_cast (show P.s0 n + 1 ≤ P.p n by omega)
    have hp1 : (1 : ℝ) ≤ P.p n := by have : (0 : ℝ) ≤ P.s0 n := Nat.cast_nonneg _; linarith
    refine ⟨by omega, by exact_mod_cast (show P.s0 n ≤ n by omega),
      Real.log_nonneg (by linarith), by nlinarith, by linarith,
      by have : (0 : ℝ) ≤ P.s0 n := Nat.cast_nonneg _; linarith⟩
  set δ := min (1 / (4 * s.superC1 B κ ε₀ r))
    (1 / (12 * s.superC3 B κ ε₀ r * (1 + Real.log (s.superC3 B κ ε₀ r))))
  have hδ : 0 < δ := by
    have := Real.log_nonneg hc₃
    have : 0 < s.superC1 B κ ε₀ r := by linarith
    have : 0 < s.superC3 B κ ε₀ r := by linarith
    exact lt_min (by positivity) (by positivity)
  have hB4E := hB4.eventually (Iic_mem_nhds hδ)
  -- part (b)
  have hbE : ∀ᶠ n in atTop, ∀ ω ∈ P.addEvent s κ B ε₀ r CF εadd C₀ c₅ n,
      ∀ A : Finset (Fin (P.p n)), Disjoint A (P.θ n).supp →
      1 ≤ A.card → A.card ≤ P.sbar n → ∀ 𝒞 : Finset (Finset (Fin (P.p n))),
      (P.θ n).supp ∈ 𝒞 → (P.θ n).supp ∪ A ∈ 𝒞 →
        Real.exp (εadd n / 2 * (n * (s.minJ (s.data (P.θ n) ω) (P.θ n).supp -
          s.minJ (s.data (P.θ n) ω) ((P.θ n).supp ∪ A)))) *
          (s.posterior (s.data (P.θ n) ω) (P.πn n) 𝒞 ((P.θ n).supp ∪ A) /
            s.posterior (s.data (P.θ n) ω) (P.πn n) 𝒞 (P.θ n).supp) ≤
        P.addR s B κ ε₀ r εadd n (s.data (P.θ n) ω) A := by
    filter_upwards [hsupE, hRegE, hELE, hB4E, hA1.1, hn3] with n hsup hReg hEL hB4n hA hn
    intro ω hω A hAd hA1' hAs 𝒞 h0 hU
    obtain ⟨hs1, hss, -, -⟩ := hA
    have hb := hω.1.1.1.1
    have hbias := hω.2
    set ε := εadd n
    obtain ⟨hε0, hε12⟩ := hslack n
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    -- the size conditions
    have hcardU : ((P.θ n).supp ∪ A).card = P.s0 n + A.card :=
      Finset.card_union_of_disjoint hAd.symm
    have hu0 : (0 : ℝ) ≤ (((P.θ n).supp ∪ A).card : ℝ) := Nat.cast_nonneg _
    have hum : (((P.θ n).supp ∪ A).card : ℝ) ≤ (P.s0 n : ℝ) + P.sbar n := by
      rw [hcardU]; push_cast; exact_mod_cast (show P.s0 n + A.card ≤ P.s0 n + P.sbar n by omega)
    have hu2 : (((P.θ n).supp ∪ A).card : ℝ) + 2 ≤ 3 * ((P.s0 n : ℝ) + P.sbar n) := by
      have : (1 : ℝ) ≤ P.s0 n := by exact_mod_cast hs1
      have : (0 : ℝ) ≤ P.sbar n := Nat.cast_nonneg _
      linarith
    have hL1 : 1 ≤ Real.log (Real.exp 1 * n) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ n); linarith
    have hNL : Real.log n ≤ Real.log (Real.exp 1 * n) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]; linarith
    obtain ⟨hz1, hz2⟩ := addSizeCond hc₁ hc₃ (by linarith) hε0 hL1 hNL hu0 hum hu2
      (le_of_eq_of_le rfl hB4n)
    have hR := hReg ω hb
    have hlog := hsup (s.data (P.θ n) ω) hR (ε / 2) (by positivity) (by linarith) A hAd hA1'
      hAs hz1 hz2 𝒞 h0 hU
    -- the realized score biases
    have hELω := hEL hb
    have hLt : ∑ j ∈ A, s.LtildeJ (s.data (P.θ n) ω) (P.θ n).supp
        (s.bhat (s.data (P.θ n) ω) (P.θ n).supp) j ^ 2 ≤
        A.card * s.Lbar (P.θ n) (P.sbar n) B κ ε₀ r ^ 2 := by
      rcases hbias with hc | hle
      · exact absurd hELω hc
      · have : ∀ j ∈ A, s.LtildeJ (s.data (P.θ n) ω) (P.θ n).supp
            (s.bhat (s.data (P.θ n) ω) (P.θ n).supp) j ^ 2 ≤
            s.Lbar (P.θ n) (P.sbar n) B κ ε₀ r ^ 2 := by
          intro j hj
          have h1 := hle j (Finset.disjoint_left.1 hAd hj)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        refine (Finset.sum_le_sum this).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    unfold addR
    refine (addExpLog hlog).trans (Real.exp_le_exp.2 ?_)
    have hn0 : (0 : ℝ) < n := by linarith
    have hk : (0 : ℝ) ≤ (P.s0 n : ℝ) ^ 2 / n := by positivity
    have hc2' : (0 : ℝ) ≤ s.superC2 B κ ε₀ r / (ε / 2) :=
      div_nonneg (by linarith) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left hLt (mul_nonneg hc2' hk)
    have e5 : s.superC2 B κ ε₀ r / (ε / 2) = 2 * s.superC2 B κ ε₀ r / ε := by field_simp
    have e6 : s.superC1 B κ ε₀ r * (1 + (P.s0 n : ℝ) ^ 3 / (ε / 2 * n ^ 2)) =
        s.superC1 B κ ε₀ r * (1 + 2 * (P.s0 n : ℝ) ^ 3 / (ε * n ^ 2)) := by field_simp
    rw [e5] at h3 hlog ⊢
    rw [e6] at hlog
    linarith
  refine ⟨fun n ↦ P.addEvent s κ B ε₀ r CF εadd C₀ c₅ n,
    fun n ↦ ⟨fun ω hω ↦ hω.1.1.1.1, fun ω hω ↦ hω.2⟩, ?_, hbE, ?_⟩
  -- part (a)
  · filter_upwards [hPhi, hφE, hbaseE, hbiasE, hA1.1, hn3] with n hP hφn hb hbias hA hn
    have hfin := hφn.1
    obtain ⟨hs1, hss, hsp, -⟩ := hA
    obtain ⟨hε0, -⟩ := hslack n
    set Ω := P.Omega s κ B ε₀ r CF εadd C₀ n
    set y := (Ω - c₅) / 2
    have hmk : (P.addMarkovEv s κ B ε₀ r CF εadd C₀ c₅ n)ᶜ = {ω | ENNReal.ofReal (Real.exp y) *
        ∫⁻ ω', ENNReal.ofReal (P.addRfm s κ B ε₀ r CF εadd n ω') ∂noiseLaw n (P.p n) <
          ENNReal.ofReal (P.addRfm s κ B ε₀ r CF εadd n ω)} := by
      ext ω; simp only [addMarkovEv, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]; rfl
    have hsub : (P.addEvent s κ B ε₀ r CF εadd C₀ c₅ n)ᶜ ⊆
        (s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n))ᶜ ∪ ((P.θ n).addColEv)ᶜ ∪
          (P.addMaxEv s κ B ε₀ r CF εadd n)ᶜ ∪ (P.addMarkovEv s κ B ε₀ r CF εadd C₀ c₅ n)ᶜ ∪
            (s.leakEbias (P.θ n) (P.sbar n) B κ ε₀ r)ᶜ := by
      intro ω hω
      simp only [addEvent, Set.mem_compl_iff, Set.mem_inter_iff, not_and_or, Set.mem_union]
        at hω ⊢
      tauto
    have h1 : noiseLaw n (P.p n) ((P.θ n).addColEv)ᶜ ≤ ENNReal.ofReal (1 / (2 * n)) :=
      Scales.addColEv_prob (by omega) (P.θ n) (by unfold s0 at hs1; omega)
        (by unfold s0 at hss; omega)
    have h2 := addMaxEv_prob hP hε0 hfin
    have h3 : noiseLaw n (P.p n) (P.addMarkovEv s κ B ε₀ r CF εadd C₀ c₅ n)ᶜ ≤
        ENNReal.ofReal (Real.exp (-y)) := by
      rw [hmk]
      exact addMarkov _ (measurable_addRfm κ B ε₀ r CF εadd n).ennreal_ofReal.aemeasurable y
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 < Real.log n := Real.log_pos (by linarith)
    have hlogn : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hinv : 1 / (n : ℝ) ≤ 1 / Real.log n := one_div_le_one_div_of_le hlog hlogn
    have hx : Real.exp (-gainLevel n) ≤ 1 / Real.log n := by
      rw [gainLevel, Real.exp_neg, Real.exp_log (by positivity), ← one_div]
      exact one_div_le_one_div_of_le hlog (by linarith [Real.exp_pos 1])
    have hy : Real.exp (-y) = Real.exp (c₅ / 2) * Real.exp (-Ω / 2) := by
      rw [← Real.exp_add]; congr 1; simp only [y]; ring
    calc noiseLaw n (P.p n) (P.addEvent s κ B ε₀ r CF εadd C₀ c₅ n)ᶜ
        ≤ noiseLaw n (P.p n) ((s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n))ᶜ ∪
            ((P.θ n).addColEv)ᶜ ∪ (P.addMaxEv s κ B ε₀ r CF εadd n)ᶜ ∪
              (P.addMarkovEv s κ B ε₀ r CF εadd C₀ c₅ n)ᶜ ∪
                (s.leakEbias (P.θ n) (P.sbar n) B κ ε₀ r)ᶜ) := measure_mono hsub
      _ ≤ ENNReal.ofReal (72 / n) + ENNReal.ofReal (1 / (2 * n)) +
          ENNReal.ofReal (Real.exp (-gainLevel n)) + ENNReal.ofReal (Real.exp (-y)) +
            ENNReal.ofReal (3 / (2 * n)) := by
        refine (measure_union_le _ _).trans (add_le_add ?_ hbias)
        refine (measure_union_le _ _).trans (add_le_add ?_ h3)
        refine (measure_union_le _ _).trans (add_le_add ?_ h2)
        exact (measure_union_le _ _).trans (add_le_add hb h1)
      _ = ENNReal.ofReal (72 / n + 1 / (2 * n) + Real.exp (-gainLevel n) + Real.exp (-y) +
            3 / (2 * n)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal ((76 + Real.exp (c₅ / 2)) * (1 / Real.log n + Real.exp (-Ω / 2))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hy]
        have e1 : 72 / (n : ℝ) = 72 * (1 / n) := by ring
        have e2 : 1 / (2 * (n : ℝ)) = 1 / 2 * (1 / n) := by field_simp
        have e3 : 3 / (2 * (n : ℝ)) = 3 / 2 * (1 / n) := by field_simp
        rw [e1, e2, e3]
        have hΩ0 := Real.exp_pos (-Ω / 2)
        have hc0 := Real.exp_pos (c₅ / 2)
        have hl0 : 0 < 1 / Real.log n := by positivity
        nlinarith
  -- part (c)
  · filter_upwards [hPhi, hGeo, hεbE, hφE, hfE, hobE, hELE, hLE, hsizesE, hbE]
      with n hP hG hεb hφn hf hob hEL hL hsz hbn
    intro hΩ ω hω
    obtain ⟨hε0, hε12⟩ := hslack n
    have hεb2 : P.epsB s κ B ε₀ n ≤ s.ordC κ B ε₀ * √(((P.s0 n : ℝ) + Real.log n) / n) := by
      have := hob.2.1; have := hob.1.1; linarith
    have hsum := addSum_fixed hP hG hεb hφn.1 hsz hε0 hε12 hφn.2.2.2 hf.2.2.1 hεb2 hL
      (by linarith) (by linarith) hEL hΩ hω
    refine ⟨hsum, fun 𝒞 h0 ↦ ?_⟩
    refine le_trans ?_ hsum
    have hR0 : ∀ A, 0 ≤ P.addR s B κ ε₀ r εadd n (s.data (P.θ n) ω) A :=
      fun A ↦ (Real.exp_pos _).le
    refine (Finset.sum_le_sum fun A hA ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A _ _ ↦ hR0 A)
    obtain ⟨hA', hU⟩ := Finset.mem_filter.1 hA
    obtain ⟨hAsub, hA1', hAs⟩ := Truth.mem_addSets.1 hA'
    have hAd : Disjoint A (P.θ n).supp :=
      Finset.disjoint_left.2 fun a ha haS ↦ (Finset.mem_compl.1 (hAsub ha)) haS
    have hb1 := hbn ω hω A hAd hA1' hAs 𝒞 h0 hU
    set o := s.posterior (s.data (P.θ n) ω) (P.πn n) 𝒞 ((P.θ n).supp ∪ A) /
      s.posterior (s.data (P.θ n) ω) (P.πn n) 𝒞 (P.θ n).supp
    have hγ : 0 ≤ εadd n / 2 * (n * (s.minJ (s.data (P.θ n) ω) (P.θ n).supp -
        s.minJ (s.data (P.θ n) ω) ((P.θ n).supp ∪ A))) := by
      have := s.minJ_le (s.data (P.θ n) ω) (Finset.subset_union_left (s₁ := (P.θ n).supp) (s₂ := A))
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have : 0 ≤ εadd n := hε0.le
      have : 0 ≤ s.minJ (s.data (P.θ n) ω) (P.θ n).supp -
          s.minJ (s.data (P.θ n) ω) ((P.θ n).supp ∪ A) := by linarith
      positivity
    rcases le_or_gt o 0 with ho | ho
    · exact ho.trans (hR0 A)
    · have h1 : 1 ≤ Real.exp (εadd n / 2 * (n * (s.minJ (s.data (P.θ n) ω) (P.θ n).supp -
          s.minJ (s.data (P.θ n) ω) ((P.θ n).supp ∪ A)))) := Real.one_le_exp hγ
      nlinarith


end Problem

end BayesEIVR
