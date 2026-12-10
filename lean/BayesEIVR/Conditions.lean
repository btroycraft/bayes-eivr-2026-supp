import BayesEIVR.AppB.Moments
import BayesEIVR.Threshold

/-!
# The conditions of Section 3

Paper: Section 3 (`sec:conditions`): the class `𝒰` (`Truth.calU`), the rate `ρ`, the
cross-correlation `ϑ`, the coherence `ϑ₀` within the true support, the total per-variable penalty
`W = Λ + ½ log n`, the capped class `𝒞` of A0, and the conditions A1, A2, B1, B2, B4, C1, D1, E2
and E3.

The conditions that involve the pseudo-true coefficient `β⋆` (C2 through the per-omission gaps `Δ_O`
and the variance ratios `ν_O`, D2 and D3 through `h_D` and `λ_D`, E1 through the score biases `L_j`)
or the gain exponent `φ` (B3 through the addition margin `Ω`) are stated where those objects are
defined, in the files for Appendices C and D.

**Asymptotic framework.** The conditions concern a sequence of problems, one for each sample size
`n`, and the paper's statements hold for all sufficiently large `n`. A `Problem` gives, for every
`n`, the number of covariates `p n`, the truth `θ n` (the latent design and the coefficients), the
cap `s̄ n` of A0 and the prior inclusion probability `π n`. The scales `σ, τ_z, τ_x, τ_β` are fixed
(`Scales`), and so are the numbers `B`, `κ` and the like, which are parameters of the conditions. A
requirement that the paper states at each `n` is imposed for all large `n` (`∀ᶠ n in atTop`);
"`→ 0`" is `Tendsto · atTop (𝓝 0)`, "`→ ∞`" is `Tendsto · atTop atTop`, and `f = o(g)` is
Mathlib's `f =o[atTop] g`.
-/

open Filter Topology Asymptotics Matrix

namespace BayesEIVR

section OpNormRect

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The Euclidean operator norm `‖M‖_op = sup {|xᵀ M y| : ‖x‖ = ‖y‖ = 1}` of a rectangular matrix
(`0` when there is no unit vector). -/
noncomputable def opNormRect (M : Matrix α β ℝ) : ℝ :=
  ⨆ (x : {x : α → ℝ // sqNorm x = 1}) (y : {y : β → ℝ // sqNorm y = 1}), |x.1 ⬝ᵥ (M *ᵥ y.1)|

lemma abs_le_one_of_sqNorm_eq_one {x : α → ℝ} (hx : sqNorm x = 1) (i : α) : |x i| ≤ 1 := by
  have : x i ^ 2 ≤ sqNorm x :=
    Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [hx] at this
  exact (sq_le_one_iff_abs_le_one _).mp this

lemma abs_dot_mulVec_le_sum (M : Matrix α β ℝ) {x : α → ℝ} {y : β → ℝ} (hx : sqNorm x = 1)
    (hy : sqNorm y = 1) : |x ⬝ᵥ (M *ᵥ y)| ≤ ∑ i, ∑ j, |M i j| := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_mul]
  calc |x i| * (|M i j| * |y j|) ≤ 1 * (|M i j| * 1) := by
        gcongr
        · exact abs_le_one_of_sqNorm_eq_one hx i
        · exact abs_le_one_of_sqNorm_eq_one hy j
    _ = |M i j| := by ring

lemma opNormRect_nonneg (M : Matrix α β ℝ) : 0 ≤ opNormRect M :=
  Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _

lemma abs_dot_le_opNormRect_of_unit (M : Matrix α β ℝ) {x : α → ℝ} {y : β → ℝ}
    (hx : sqNorm x = 1) (hy : sqNorm y = 1) : |x ⬝ᵥ (M *ᵥ y)| ≤ opNormRect M := by
  have hsum : 0 ≤ ∑ i, ∑ j, |M i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hin : ∀ x' : {x : α → ℝ // sqNorm x = 1},
      (⨆ y : {y : β → ℝ // sqNorm y = 1}, |x'.1 ⬝ᵥ (M *ᵥ y.1)|) ≤ ∑ i, ∑ j, |M i j| :=
    fun x' ↦ Real.iSup_le (fun y ↦ abs_dot_mulVec_le_sum M x'.2 y.2) hsum
  have h1 : |x ⬝ᵥ (M *ᵥ y)| ≤ ⨆ y' : {y : β → ℝ // sqNorm y = 1}, |x ⬝ᵥ (M *ᵥ y'.1)| :=
    le_ciSup (f := fun y' : {y : β → ℝ // sqNorm y = 1} ↦ |x ⬝ᵥ (M *ᵥ y'.1)|)
      ⟨∑ i, ∑ j, |M i j|, by rintro _ ⟨y', rfl⟩; exact abs_dot_mulVec_le_sum M hx y'.2⟩ ⟨y, hy⟩
  exact h1.trans (le_ciSup (f := fun x' : {x : α → ℝ // sqNorm x = 1} ↦
      ⨆ y : {y : β → ℝ // sqNorm y = 1}, |x'.1 ⬝ᵥ (M *ᵥ y.1)|)
    ⟨∑ i, ∑ j, |M i j|, by rintro _ ⟨x', rfl⟩; exact hin x'⟩ ⟨x, hx⟩)

/-- `|xᵀ M y| ≤ ‖M‖_op ‖x‖ ‖y‖`. -/
lemma abs_dot_le_opNormRect (M : Matrix α β ℝ) (x : α → ℝ) (y : β → ℝ) :
    |x ⬝ᵥ (M *ᵥ y)| ≤ opNormRect M * √(sqNorm x) * √(sqNorm y) := by
  by_cases hx : sqNorm x = 0
  · rw [(sqNorm_eq_zero_iff x).mp hx]; simp [sqNorm]
  by_cases hy : sqNorm y = 0
  · rw [(sqNorm_eq_zero_iff y).mp hy]; simp [sqNorm]
  have hcx : 0 < √(sqNorm x) := Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm hx))
  have hcy : 0 < √(sqNorm y) := Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm hy))
  have hux : sqNorm ((√(sqNorm x))⁻¹ • x) = 1 := by
    rw [sqNorm_smul, inv_pow, Real.sq_sqrt (sqNorm_nonneg _), inv_mul_cancel₀ hx]
  have huy : sqNorm ((√(sqNorm y))⁻¹ • y) = 1 := by
    rw [sqNorm_smul, inv_pow, Real.sq_sqrt (sqNorm_nonneg _), inv_mul_cancel₀ hy]
  have h := abs_dot_le_opNormRect_of_unit M hux huy
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
    abs_inv, abs_inv, abs_of_pos hcx, abs_of_pos hcy] at h
  have : |x ⬝ᵥ (M *ᵥ y)| = √(sqNorm x) * (√(sqNorm y) *
      ((√(sqNorm x))⁻¹ * ((√(sqNorm y))⁻¹ * |x ⬝ᵥ (M *ᵥ y)|))) := by
    field_simp
  rw [this]
  calc √(sqNorm x) * (√(sqNorm y) * ((√(sqNorm x))⁻¹ * ((√(sqNorm y))⁻¹ * |x ⬝ᵥ (M *ᵥ y)|)))
      ≤ √(sqNorm x) * (√(sqNorm y) * opNormRect M) := by
        gcongr
        calc (√(sqNorm x))⁻¹ * ((√(sqNorm y))⁻¹ * |x ⬝ᵥ (M *ᵥ y)|)
            = (√(sqNorm y))⁻¹ * ((√(sqNorm x))⁻¹ * |x ⬝ᵥ (M *ᵥ y)|) := by ring
          _ ≤ opNormRect M := h
    _ = opNormRect M * √(sqNorm x) * √(sqNorm y) := by ring

/-- A bound on `|xᵀ M y|` over unit vectors bounds `‖M‖_op`. -/
lemma opNormRect_le (M : Matrix α β ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y, sqNorm x = 1 → sqNorm y = 1 → |x ⬝ᵥ (M *ᵥ y)| ≤ c) : opNormRect M ≤ c :=
  Real.iSup_le (fun x ↦ Real.iSup_le (fun y ↦ h x.1 y.1 x.2 y.2) hc) hc

end OpNormRect

/-- The capped class `𝒞 = {S : |S| ≤ s̄}` of A0; the posterior of A0 is the support posterior
restricted to `𝒞` (`Scales.posterior` with this class). -/
noncomputable def capClass (p sbar : ℕ) : Finset (Finset (Fin p)) :=
  Finset.univ.filter fun S ↦ S.card ≤ sbar

namespace Truth

variable {n p : ℕ} (s : Scales) (θ : Truth n p)

/-- The concentration rate `ρ = {|S₀| + log n + s̄ log(e(p - |S₀|))}/n` of Section 3. -/
noncomputable def rho (sbar : ℕ) : ℝ :=
  (θ.supp.card + Real.log n + sbar * Real.log (Real.exp 1 * (p - θ.supp.card))) / n

/-- The cross-correlation `ϑ = max_{U ∈ 𝒰} ‖G_{S₀, U \ S₀}‖_op` between active and inactive columns
(condition E2). -/
noncomputable def crossCorr (sbar : ℕ) : ℝ :=
  ⨆ U : θ.calU sbar, opNormRect (θ.Gblk s θ.supp (U.1 \ θ.supp))

/-- The coherence `ϑ₀ = max_{j ∈ S₀} ‖G_{j, S₀ \ {j}}‖` within the true support (condition E3). -/
noncomputable def coherence : ℝ :=
  ⨆ j : θ.supp, √(∑ i ∈ θ.supp.erase j, θ.G s j i ^ 2)

end Truth

/-- A sequence of problems, one for each sample size `n`. -/
structure Problem where
  /-- The number of covariates `p`. -/
  p : ℕ → ℕ
  /-- The truth: the latent design `X₀` and the coefficient vector `β₀`. -/
  θ : ∀ n, Truth n (p n)
  /-- The cap `s̄` of A0, chosen before the data and the truth. -/
  sbar : ℕ → ℕ
  /-- The prior inclusion probability `π_n` of the Bernoulli prior. -/
  πn : ℕ → ℝ

namespace Problem

variable (P : Problem) (s : Scales)

/-- The size `|S₀|` of the true support. -/
noncomputable def s0 (n : ℕ) : ℕ := (P.θ n).supp.card

/-- The total per-variable penalty `W = Λ + ½ log n`. -/
noncomputable def W (n : ℕ) : ℝ := s.Λ (P.πn n) + Real.log n / 2

/-- The rate `ρ` at `n`. -/
noncomputable def ρ (n : ℕ) : ℝ := (P.θ n).rho (P.sbar n)

/-- The cross-correlation `ϑ` at `n`. -/
noncomputable def ϑ (n : ℕ) : ℝ := (P.θ n).crossCorr s (P.sbar n)

/-- The coherence `ϑ₀` within the true support at `n`. -/
noncomputable def ϑ₀ (n : ℕ) : ℝ := (P.θ n).coherence s

/-- Condition A1: `1 ≤ |S₀| ≤ s̄ < p`, `|S₀| + s̄ ≤ n` and `p - |S₀| → ∞`. -/
def A1 : Prop :=
  (∀ᶠ n in atTop, 1 ≤ P.s0 n ∧ P.s0 n ≤ P.sbar n ∧ P.sbar n < P.p n ∧ P.s0 n + P.sbar n ≤ n) ∧
    Tendsto (fun n ↦ (P.p n : ℝ) - P.s0 n) atTop atTop

/-- Condition A2: `(|S₀| + s̄){log(e p/(|S₀| + s̄)) + log(e n)}/n → 0`. -/
def A2 : Prop :=
  Tendsto (fun n ↦ ((P.s0 n : ℝ) + P.sbar n) * (Real.log (Real.exp 1 * P.p n / (P.s0 n + P.sbar n))
    + Real.log (Real.exp 1 * n)) / n) atTop (𝓝 0)

/-- Condition B1: `Λ ≥ 0` and `|S₀|(Λ + log |S₀|)/n → 0`. -/
def B1 : Prop :=
  (∀ᶠ n in atTop, 0 ≤ s.Λ (P.πn n)) ∧
    Tendsto (fun n ↦ (P.s0 n : ℝ) * (s.Λ (P.πn n) + Real.log (P.s0 n)) / n) atTop (𝓝 0)

/-- Condition B2: `(|S₀| + log n)²/n = o(Λ + ½ log n)`. -/
def B2 : Prop :=
  (fun n ↦ ((P.s0 n : ℝ) + Real.log n) ^ 2 / n) =o[atTop] P.W s

/-- The slack `ε_add` of the addition comparison is a deterministic sequence in `(0, ½]`. -/
def Slack (εadd : ℕ → ℝ) : Prop := ∀ n, 0 < εadd n ∧ εadd n ≤ 1 / 2

/-- Condition B4: `(|S₀| + s̄) log(e n)/(n ε_add²) → 0` and `(ϑ² + ρ)/ε_add → 0`. -/
def B4 (εadd : ℕ → ℝ) : Prop :=
  Tendsto (fun n ↦ ((P.s0 n : ℝ) + P.sbar n) * Real.log (Real.exp 1 * n) / (n * εadd n ^ 2))
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (P.ϑ s n ^ 2 + P.ρ n) / εadd n) atTop (𝓝 0)

/-- Condition C1: `‖β₀‖ ≤ B` for a fixed `B`. -/
def C1 (B : ℝ) : Prop := ∀ᶠ n in atTop, √(sqNorm (P.θ n).β0) ≤ B

/-- Condition D1 (with fixed `κ ≥ 0` and a sequence `0 ≤ δ_D < τ_x²`):
`(τ_x² - δ_D) I ⪯ G_U ⪯ (τ_x² + κ) I` for every `U ∈ 𝒰`, the Loewner order written on vectors
supported on `U`. -/
def D1 (κ : ℝ) (δD : ℕ → ℝ) : Prop :=
  0 ≤ κ ∧ ∀ᶠ n in atTop, 0 ≤ δD n ∧ δD n < s.τx ^ 2 ∧
    ∀ U ∈ (P.θ n).calU (P.sbar n), ∀ v : Fin (P.p n) → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δD n) * sqNorm v ≤ v ⬝ᵥ ((P.θ n).G s *ᵥ v) ∧
        v ⬝ᵥ ((P.θ n).G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v

/-- Condition E2: `ϑ → 0`. -/
def E2 : Prop := Tendsto (P.ϑ s) atTop (𝓝 0)

/-- Condition E3: with `V = Λ + ½ log n + log |S₀|`,
`s̄² ϑ₀² = o(n V)`, `s̄² |S₀| = o(n² V)`, `s̄² (ϑ⁴ + ρ²) = o(n V)` and `s̄⁴ (ϑ² + ρ) = o(n³ V)`. -/
def E3 : Prop :=
  (fun n ↦ (P.sbar n : ℝ) ^ 2 * P.ϑ₀ s n ^ 2)
      =o[atTop] (fun n ↦ (n : ℝ) * (P.W s n + Real.log (P.s0 n))) ∧
    (fun n ↦ (P.sbar n : ℝ) ^ 2 * P.s0 n)
      =o[atTop] (fun n ↦ (n : ℝ) ^ 2 * (P.W s n + Real.log (P.s0 n))) ∧
    (fun n ↦ (P.sbar n : ℝ) ^ 2 * (P.ϑ s n ^ 4 + P.ρ n ^ 2))
      =o[atTop] (fun n ↦ (n : ℝ) * (P.W s n + Real.log (P.s0 n))) ∧
    (fun n ↦ (P.sbar n : ℝ) ^ 4 * (P.ϑ s n ^ 2 + P.ρ n))
      =o[atTop] (fun n ↦ (n : ℝ) ^ 3 * (P.W s n + Real.log (P.s0 n)))

end Problem

end BayesEIVR
