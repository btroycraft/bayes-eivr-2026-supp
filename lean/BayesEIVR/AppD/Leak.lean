import BayesEIVR.AppD.SuperAux6

/-!
# Size of the realized score bias

Paper: Appendix D (`app:supermodels`), Lemma `appD:lem:leak` (Size of the realized score bias).

Definitions: the envelope `L̄` (`Scales.Lbar`), the event `𝓔_L` (`Scales.leakEL`) and the event
`𝓔_bias = 𝓔_Lᶜ ∪ {max_{j∉S₀}|L̃_j| ≤ L̄}` (`Scales.leakEbias`); `L̃_j` is `Scales.LtildeJ` at
`b̂_{S₀} = bhat`.

Results: the deterministic bound on `𝓔_L` outside the two exceptional events of the proof
(`leak_bound_det`); `P₀{𝓔_biasᶜ} ≤ 2/n` at a fixed `n` (`leak_prob`); for the problem sequence
(`Problem.leak`): `P₀{𝓔_biasᶜ} ≤ 2/n` and `𝓔₀ ⊆ 𝓔_L` for all large `n`, and
`L̄² ≤ C{ϑ² + (|S₀| + log(np))/n}` with the explicit `C = leakC`.

Departures from the paper.
* The conditioning on `(ε, E_{S₀})` is realized by Tonelli's theorem after splitting the noise at
  the column `j` (`leakColSplit`, `leakCol_tail`, file `SuperAux4`). The chosen minimizer `bhat`
  need not be measurable; the conditional Gaussian bound is applied to the measurable version
  `leakMin` (file `SuperAux5`), which equals `b̂_{S₀}` on `𝓔_L`. The paper's "Borel selection" is
  not needed. Probabilities of the non-measurable events are outer-measure bounds, as for
  `baseEvent_compl_le`.
* The Gaussian tail is applied at level `log(2n(p - |S₀|))`, which gives `1/(2n(p - |S₀|))` for the
  third term; the total bound `3/(2n)` is stated as `2/n`. When `n(p - |S₀|) = 1` the chi-square
  level `log(n(p - |S₀|))` is `0` and the bound `1` is used.
* The fixed-`n` probability bound assumes `G_{jj} ≤ τ_x² + κ` and
  `|G_{j,S₀}x| ≤ ϑ‖x‖` for `j ∉ S₀` (consequences of D1 and of the definition of `ϑ` when
  `s̄ ≥ 1`), `|S₀| ≥ 1` and `|S₀| < p`; the problem version derives them from A1 and D1.
* The bound on `L̄²` holds for `n ≥ 1`, `1 ≤ |S₀| < p` and `np ≥ 2` with the explicit constant
  `C = 4(α²(B + r)/λ₋)² max{1, τ_z²(τ_x² + κ), 2τ_z²(τ_x² + κ) + 4τ_z²c_H/α²}`,
  `c_H = α²(τ_x² + κ + τ_z²) + 1`;
  it uses `log(n(p - |S₀|)) ≤ log(np)` and `log(2n(p - |S₀|)) ≤ 2 log(np)`.
-/

open MeasureTheory ProbabilityTheory Matrix Filter

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ}

/-- The envelope `L̄` of Lemma `appD:lem:leak`:
`L̄ = (α²(B + r)/λ₋)[ϑ + τ_z(τ_x² + κ)^{1/2}{|S₀|^{1/2} + (2 log(n(p - |S₀|)))^{1/2}}/n^{1/2}
  + (τ_z{α²(τ_x² + κ + τ_z²) + 1}^{1/2}/α){2 log(2n(p - |S₀|))/n}^{1/2}]`. -/
noncomputable def Lbar (θ : Truth n p) (sbar : ℕ) (B κ ε₀ r : ℝ) : ℝ :=
  s.α ^ 2 * (B + r) / s.lamMinus ε₀ B *
    (θ.crossCorr s sbar
      + s.τz * √(s.τx ^ 2 + κ) * (√(θ.supp.card : ℝ)
          + √(2 * Real.log (n * ((p : ℝ) - θ.supp.card)))) / √(n : ℝ)
      + s.τz * √(s.α ^ 2 * (s.τx ^ 2 + κ + s.τz ^ 2) + 1) / s.α
          * √(2 * Real.log (2 * n * ((p : ℝ) - θ.supp.card)) / n))

/-- The event `𝓔_L` of Lemma `appD:lem:leak` (determined by `(ε, E_{S₀})`): `J_{S₀}` has the
unique global minimizer `b̂_{S₀}`, `‖b̂_{S₀}‖ ≤ B + r`, `∇²J_{S₀}(b̂_{S₀}) ⪰ λ₋I` and
`λ₁(H_{S₀}) ≤ α²(τ_x² + κ + τ_z²) + 1`. -/
def leakEL (θ : Truth n p) (B κ ε₀ r : ℝ) : Set (Noise n p) :=
  {ω | s.IsMinimizer (s.data θ ω) θ.supp (s.bhat (s.data θ ω) θ.supp) ∧
    (∀ b, s.IsMinimizer (s.data θ ω) θ.supp b → b = s.bhat (s.data θ ω) θ.supp) ∧
    √(sqNorm (s.bhat (s.data θ ω) θ.supp)) ≤ B + r ∧
    (∀ k : θ.supp → ℝ, s.lamMinus ε₀ B * sqNorm k ≤
      k ⬝ᵥ (s.hess (s.data θ ω) θ.supp (s.bhat (s.data θ ω) θ.supp) *ᵥ k)) ∧
    (∀ k : θ.supp → ℝ, k ⬝ᵥ (s.H (s.data θ ω) θ.supp *ᵥ k) ≤
      (s.α ^ 2 * (s.τx ^ 2 + κ + s.τz ^ 2) + 1) * sqNorm k)}

/-- The event `𝓔_bias = 𝓔_Lᶜ ∪ {max_{j∉S₀}|L̃_j| ≤ L̄}` of Lemma `appD:lem:leak`. -/
def leakEbias (θ : Truth n p) (sbar : ℕ) (B κ ε₀ r : ℝ) : Set (Noise n p) :=
  (s.leakEL θ B κ ε₀ r)ᶜ ∪ {ω | ∀ j ∉ θ.supp,
    |s.LtildeJ (s.data θ ω) θ.supp (s.bhat (s.data θ ω) θ.supp) j| ≤ s.Lbar θ sbar B κ ε₀ r}

/-- `‖X_{0,j}‖² = nσ²G_{jj}`. -/
lemma leak_sqNorm_col (θ : Truth n p) (hn : 0 < n) (j : Fin p) :
    sqNorm (fun i ↦ θ.X0 i j) = n * s.σ ^ 2 * θ.G s j j := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hσ := s.σ_pos.ne'
  simp only [sqNorm, Truth.G, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    smul_eq_mul]
  field_simp

set_option maxHeartbeats 1000000 in
-- one long chain of estimates
/-- The deterministic part of the proof of Lemma `appD:lem:leak`: on `𝓔_L`, for `j ∉ S₀`, outside
the chi-square event of the second term and the Gaussian event of the third term,
`|L̃_j| ≤ L̄` (for every `j`; the restriction `j ∉ S₀` enters only the probability bounds). Here
`G_{jj} ≤ τ_x² + κ`, `|G_{j,S₀}x| ≤ ϑ‖x‖` and `n(p - |S₀|) ≥ 1`. -/
theorem leak_bound_det (hn : 0 < n) {θ : Truth n p} {sbar : ℕ} {B κ ε₀ r : ℝ} (hε₀ : 0 < ε₀)
    {ω : Noise n p} (hω : ω ∈ s.leakEL θ B κ ε₀ r) {j : Fin p}
    (hG : θ.G s j j ≤ s.τx ^ 2 + κ)
    (hϑ : ∀ x : θ.supp → ℝ, |∑ l : θ.supp, θ.G s j l * x l| ≤ θ.crossCorr s sbar * √(sqNorm x))
    (hN : 1 ≤ n * ((p : ℝ) - θ.supp.card))
    (h2 : √(sqNorm (fun l : θ.supp ↦ ∑ k, ω.2 k l * θ.X0 k j)) ≤
      √(sqNorm (fun i ↦ θ.X0 i j)) * (√(θ.supp.card : ℝ)
        + √(2 * Real.log (n * ((p : ℝ) - θ.supp.card)))))
    (h3 : |∑ i, s.leakV θ θ.supp ω i * ω.2 i j| ≤
      √(2 * (∑ i, s.leakV θ θ.supp ω i ^ 2) * Real.log (2 * n * ((p : ℝ) - θ.supp.card)))) :
    |s.LtildeJ (s.data θ ω) θ.supp (s.bhat (s.data θ ω) θ.supp) j| ≤ s.Lbar θ sbar B κ ε₀ r := by
  obtain ⟨hmin, huniq, hbn, hQ, hHb⟩ := hω
  set S0 := θ.supp with hS0
  set D := s.data θ ω with hD
  set b := s.bhat D S0 with hb
  set Q := s.hess D S0 b with hQdef
  set w := Q⁻¹ *ᵥ b with hw
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := s.σ_pos; have hα := s.α_pos; have hτz := s.τz_pos
  have hlm := s.lamMinus_pos hε₀ B
  set lm := s.lamMinus ε₀ B with hlmdef
  set K0 := (B + r) / lm with hK0
  have hBr : 0 ≤ B + r := (Real.sqrt_nonneg _).trans hbn
  have hK00 : 0 ≤ K0 := by positivity
  have hwK : √(sqNorm w) ≤ K0 :=
    (leak_inv_norm hlm hQ b).trans (div_le_div_of_nonneg_right hbn hlm.le)
  have hw0 := Real.sqrt_nonneg (sqNorm w)
  set ϑ := θ.crossCorr s sbar with hϑdef
  have hϑ0 : 0 ≤ ϑ := Real.iSup_nonneg fun _ ↦ opNormRect_nonneg _
  set cH := s.α ^ 2 * (s.τx ^ 2 + κ + s.τz ^ 2) + 1 with hcH
  have hGjj : 0 ≤ θ.G s j j := by
    have := θ.dot_G_nonneg s (Pi.single j 1); simpa using this
  have hκG : 0 ≤ s.τx ^ 2 + κ := hGjj.trans hG
  have hcH0 : 0 ≤ cH := by positivity
  set x2 := Real.log (n * ((p : ℝ) - S0.card)) with hx2def
  set x3 := Real.log (2 * n * ((p : ℝ) - S0.card)) with hx3def
  have hx3 : 0 ≤ x3 := Real.log_nonneg (by linarith)
  -- the decomposition
  have hdec := s.leak_decomp hn θ ω S0 w j
  have hLt : s.LtildeJ D S0 b j = s.α ^ 2 / (n * s.σ ^ 2) *
      ∑ k, D.Z k j * ∑ l : S0, D.Z k l * w l := rfl
  rw [hLt, hdec]
  -- the first term
  have hT1 : |s.α ^ 2 * ∑ l : S0, θ.G s j l * w l| ≤ s.α ^ 2 * (ϑ * K0) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((hϑ w).trans (mul_le_mul_of_nonneg_left hwK hϑ0))
      (by positivity)
  -- the second term
  have hcol : √(sqNorm (fun i ↦ θ.X0 i j)) ≤ s.σ * √(n : ℝ) * √(s.τx ^ 2 + κ) := by
    rw [s.leak_sqNorm_col θ hn j]
    calc √(n * s.σ ^ 2 * θ.G s j j) ≤ √(n * s.σ ^ 2 * (s.τx ^ 2 + κ)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hG (by positivity))
      _ = s.σ * √(n : ℝ) * √(s.τx ^ 2 + κ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul' _ (sq_nonneg _),
            Real.sqrt_sq hσ.le]; ring
  set a2 := √(S0.card : ℝ) + √(2 * x2) with ha2
  have ha20 : 0 ≤ a2 := by positivity
  have hv2 : √(sqNorm (fun l : S0 ↦ ∑ k, ω.2 k l * θ.X0 k j)) ≤
      s.σ * √(n : ℝ) * √(s.τx ^ 2 + κ) * a2 :=
    h2.trans (mul_le_mul_of_nonneg_right hcol ha20)
  have hT2 : |s.α ^ 2 * s.τz / (n * s.σ) * ∑ l : S0, (∑ k, ω.2 k l * θ.X0 k j) * w l| ≤
      s.α ^ 2 * s.τz / (n * s.σ) * (s.σ * √(n : ℝ) * √(s.τx ^ 2 + κ) * a2 * K0) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := abs_dot_le (fun l : S0 ↦ ∑ k, ω.2 k l * θ.X0 k j) w
    refine this.trans (mul_le_mul hv2 hwK hw0 (by positivity))
  -- the third term
  have hVeq : s.leakV θ S0 ω = D.ZS S0 *ᵥ w := by
    have hM := s.leakMin_eq hn θ S0 ω hmin huniq
    funext i
    simp only [leakV, hM, mulVec, dotProduct, Data.ZS]
    rfl
  have hVsq : ∑ i, s.leakV θ S0 ω i ^ 2 ≤ n * s.σ ^ 2 / s.α ^ 2 * cH * sqNorm w := by
    have h1 := s.dot_H_eq D S0 w
    have h2' := hHb w
    have e : ∑ i, s.leakV θ S0 ω i ^ 2 = sqNorm (D.ZS S0 *ᵥ w) := by rw [hVeq]; rfl
    rw [e]
    have e2 : sqNorm (D.ZS S0 *ᵥ w) = n * s.σ ^ 2 / s.α ^ 2 * (w ⬝ᵥ (s.H D S0 *ᵥ w)) := by
      rw [h1]; field_simp
    rw [e2, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2' (by positivity)
  have hV : √(2 * (∑ i, s.leakV θ S0 ω i ^ 2) * x3) ≤
      √(2 * x3) * (s.σ * √(n : ℝ) / s.α * √cH * K0) := by
    have hsw : sqNorm w ≤ K0 ^ 2 := (sqNorm_le_sq_iff hK00).mpr hwK
    have h1 : 2 * (∑ i, s.leakV θ S0 ω i ^ 2) * x3 ≤
        (2 * x3) * (n * s.σ ^ 2 / s.α ^ 2 * cH * K0 ^ 2) := by
      have := mul_le_mul_of_nonneg_left hsw (by positivity : (0 : ℝ) ≤ n * s.σ ^ 2 / s.α ^ 2 * cH)
      nlinarith [mul_le_mul_of_nonneg_left (hVsq.trans this) (by positivity : (0 : ℝ) ≤ 2 * x3)]
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity)]
    congr 1
    have e5 : (s.σ * √(n : ℝ) / s.α * √cH * K0) ^ 2
        = s.σ ^ 2 * √(n : ℝ) ^ 2 / s.α ^ 2 * √cH ^ 2 * K0 ^ 2 := by ring
    rw [show n * s.σ ^ 2 / s.α ^ 2 * cH * K0 ^ 2 = (s.σ * √(n : ℝ) / s.α * √cH * K0) ^ 2 by
      rw [e5, Real.sq_sqrt hn'.le, Real.sq_sqrt hcH0]; ring]
    exact Real.sqrt_sq (by positivity)
  have hT3 : |s.α ^ 2 * s.τz / (n * s.σ) * ∑ k, ω.2 k j * ∑ l : S0, D.Z k l * w l| ≤
      s.α ^ 2 * s.τz / (n * s.σ) * (√(2 * x3) * (s.σ * √(n : ℝ) / s.α * √cH * K0)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e : ∑ k, ω.2 k j * ∑ l : S0, D.Z k l * w l = ∑ i, s.leakV θ S0 ω i * ω.2 i j := by
      rw [hVeq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mulVec, dotProduct, Data.ZS]
      ring
    rw [e]
    exact h3.trans hV
  -- assembly
  set t1 := s.α ^ 2 * ∑ l : S0, θ.G s j l * w l
  set t2 := s.α ^ 2 * s.τz / (n * s.σ) * ∑ l : S0, (∑ k, ω.2 k l * θ.X0 k j) * w l
  set t3 := s.α ^ 2 * s.τz / (n * s.σ) * ∑ k, ω.2 k j * ∑ l : S0, D.Z k l * w l
  have hsum : |t1 + t2 + t3| ≤ |t1| + |t2| + |t3| :=
    (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  refine hsum.trans ((add_le_add (add_le_add hT1 hT2) hT3).trans (le_of_eq ?_))
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  have e3 : √(2 * x3 / n) = √(2 * x3) / √(n : ℝ) := Real.sqrt_div' _ hn'.le
  unfold Lbar
  rw [← hS0, e3, hK0, ha2, hcH, hϑdef, hlmdef, hx2def]
  field_simp
  linear_combination ((B + r) * (s.α * (s.τz * √(s.τx ^ 2 + κ) * (√(S0.card : ℝ)
    + √(2 * Real.log (n * ((p : ℝ) - S0.card))))) + s.τz * √(2 * x3)
    * √(s.α ^ 2 * (s.τx ^ 2 + κ + s.τz ^ 2) + 1)) / s.lamMinus ε₀ B) * hsn2

set_option maxHeartbeats 1000000 in
-- the union bound over the inactive columns
/-- Lemma `appD:lem:leak`, probability bound at a fixed `n`: `P₀{𝓔_biasᶜ} ≤ 2/n` (in fact
`≤ 3/(2n)`), when `n ≥ 1`, `1 ≤ |S₀| < p`, `G_{jj} ≤ τ_x² + κ` and `|G_{j,S₀}x| ≤ ϑ‖x‖` for every
`j ∉ S₀`. The bound is on the outer measure; no measurability of `𝓔_bias` is needed.

Status: proved. -/
theorem leak_prob (hn : 0 < n) {θ : Truth n p} {sbar : ℕ} {B κ ε₀ r : ℝ} (hε₀ : 0 < ε₀)
    (hS0 : 0 < θ.supp.card) (hp : θ.supp.card < p)
    (hG : ∀ j ∉ θ.supp, θ.G s j j ≤ s.τx ^ 2 + κ)
    (hϑ : ∀ j ∉ θ.supp, ∀ x : θ.supp → ℝ,
      |∑ l : θ.supp, θ.G s j l * x l| ≤ θ.crossCorr s sbar * √(sqNorm x)) :
    noiseLaw n p (s.leakEbias θ sbar B κ ε₀ r)ᶜ ≤ ENNReal.ofReal (2 / n) := by
  set S0 := θ.supp with hS0def
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hps : (1 : ℝ) ≤ (p : ℝ) - S0.card := by
    have : S0.card + 1 ≤ p := hp
    have : ((S0.card : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
    linarith
  set N := (n : ℝ) * ((p : ℝ) - S0.card) with hNdef
  have hN1 : 1 ≤ N := by nlinarith
  have hN0 : 0 < N := by linarith
  have hN2 : 2 * (n : ℝ) * ((p : ℝ) - S0.card) = 2 * N := by rw [hNdef]; ring
  -- the exceptional events
  let B2 : Fin p → Set (Noise n p) := fun j ↦ {ω | √(sqNorm (fun i ↦ θ.X0 i j)) *
    (√(S0.card : ℝ) + √(2 * Real.log N)) < √(sqNorm (fun l : S0 ↦ ∑ k, ω.2 k l * θ.X0 k j))}
  let V' : (j : Fin p) → (Fin n → ℝ) × (Fin n → {l : Fin p // l ≠ j} → ℝ) → Fin n → ℝ :=
    fun j x ↦ s.leakV θ S0 (leakEmbed j x)
  let B3 : Fin p → Set (Noise n p) := fun j ↦ {ω | √(2 * (∑ i, V' j (leakColSplit j ω).1 i ^ 2)
    * Real.log (2 * N)) < |∑ i, V' j (leakColSplit j ω).1 i * ω.2 i j|}
  -- the inclusion
  have hsub : (s.leakEbias θ sbar B κ ε₀ r)ᶜ ⊆ ⋃ j ∈ S0ᶜ, (B2 j ∪ B3 j) := by
    intro ω hω
    simp only [leakEbias, Set.compl_union, compl_compl, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨hEL, j, hj, hLj⟩ := hω
    refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_compl.2 hj)) ?_
    by_contra hc
    simp only [Set.mem_union, not_or] at hc
    obtain ⟨hc2, hc3⟩ := hc
    have hVeq : V' j (leakColSplit j ω).1 = s.leakV θ S0 ω := by
      obtain ⟨e1, e2⟩ := leakEmbed_split j ω
      exact s.leakV_congr θ S0 e1 fun i l ↦ e2 i l fun h ↦ hj (h ▸ l.2)
    have h2 : √(sqNorm (fun l : S0 ↦ ∑ k, ω.2 k l * θ.X0 k j)) ≤
        √(sqNorm (fun i ↦ θ.X0 i j)) * (√(S0.card : ℝ) + √(2 * Real.log N)) := not_lt.mp hc2
    have h3 : |∑ i, V' j (leakColSplit j ω).1 i * ω.2 i j| ≤
        √(2 * (∑ i, V' j (leakColSplit j ω).1 i ^ 2) * Real.log (2 * N)) := not_lt.mp hc3
    rw [hVeq] at h3
    rw [← hN2] at h3
    exact hLj (s.leak_bound_det hn hε₀ hEL (hG j hj) (hϑ j hj) hN1 h2 h3)
  -- the probabilities
  have hP2 : ∀ j, noiseLaw n p (B2 j) ≤ ENNReal.ofReal (1 / N) := by
    intro j
    rcases lt_or_ge 1 N with h | h
    · have := leak_B2 S0 hS0 (fun i ↦ θ.X0 i j) (Real.log_pos h)
      rwa [Real.exp_neg, Real.exp_log hN0, ← one_div] at this
    · have hN : N = 1 := le_antisymm h hN1
      rw [hN, div_one, ENNReal.ofReal_one]
      exact prob_le_one
  have hP3 : ∀ j, noiseLaw n p (B3 j) ≤ ENNReal.ofReal (1 / (2 * N)) := by
    intro j
    have hV : Measurable (V' j) := (s.measurable_leakV θ S0).comp (measurable_leakEmbed j)
    have := leakCol_tail j (V' j) hV (Real.log_pos (by linarith : (1 : ℝ) < 2 * N))
    rwa [Real.exp_neg, Real.exp_log (by positivity), ← one_div] at this
  calc noiseLaw n p (s.leakEbias θ sbar B κ ε₀ r)ᶜ
      ≤ noiseLaw n p (⋃ j ∈ S0ᶜ, (B2 j ∪ B3 j)) := measure_mono hsub
    _ ≤ ∑ j ∈ S0ᶜ, noiseLaw n p (B2 j ∪ B3 j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ S0ᶜ, (ENNReal.ofReal (1 / N) + ENNReal.ofReal (1 / (2 * N))) :=
        Finset.sum_le_sum fun j _ ↦ (measure_union_le _ _).trans (add_le_add (hP2 j) (hP3 j))
    _ = ENNReal.ofReal (((p : ℝ) - S0.card) * (1 / N + 1 / (2 * N))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_add (by positivity)
          (by positivity), Finset.card_compl, Fintype.card_fin,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_sub hp.le]
    _ ≤ ENNReal.ofReal (2 / n) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hNdef]
        have hn0 : (0 : ℝ) < n := by linarith
        have hps0 : (0 : ℝ) < (p : ℝ) - S0.card := by linarith
        rw [show ((p : ℝ) - S0.card) * (1 / (n * ((p : ℝ) - S0.card))
            + 1 / (2 * (n * ((p : ℝ) - S0.card)))) = 3 / (2 * n) by field_simp; ring]
        rw [div_le_div_iff₀ (by positivity) hn0]
        nlinarith

/-- D1 bounds the diagonal of `G` off `S₀`: `G_{jj} ≤ τ_x² + κ` for `j ∉ S₀` when `s̄ ≥ 1`. -/
lemma leak_hG {θ : Truth n p} {sbar : ℕ} {κ : ℝ} (hsbar : 1 ≤ sbar)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v) {j : Fin p} (hj : j ∉ θ.supp) :
    θ.G s j j ≤ s.τx ^ 2 + κ := by
  classical
  have hU : insert j θ.supp ∈ θ.calU sbar := by
    refine Truth.mem_calU.2 ⟨Finset.subset_insert _ _, ?_⟩
    rw [Finset.insert_sdiff_of_notMem _ hj, Finset.sdiff_self, insert_empty_eq,
      Finset.card_singleton]
    exact hsbar
  have h := hD1 _ hU (Pi.single j 1) fun i hi ↦ by
    rw [Pi.single_apply, ite_eq_right_iff]
    intro h; exact absurd (h ▸ Finset.mem_insert_self j θ.supp) hi
  have hs : sqNorm (Pi.single j (1 : ℝ) : Fin p → ℝ) = 1 := by
    simp [sqNorm, Pi.single_apply]
  rw [hs] at h
  simpa using h

/-- The cross-correlation bounds the column `G_{j,S₀}`: `|G_{j,S₀}x| ≤ ϑ‖x‖` for `j ∉ S₀` when
`s̄ ≥ 1`. -/
lemma leak_hϑ {θ : Truth n p} {sbar : ℕ} (hsbar : 1 ≤ sbar) {j : Fin p} (hj : j ∉ θ.supp)
    (x : θ.supp → ℝ) :
    |∑ l : θ.supp, θ.G s j l * x l| ≤ θ.crossCorr s sbar * √(sqNorm x) := by
  classical
  set U := insert j θ.supp with hUdef
  have hsd : U \ θ.supp = {j} := by
    rw [hUdef, Finset.insert_sdiff_of_notMem _ hj, Finset.sdiff_self, insert_empty_eq]
  have hU : U ∈ θ.calU sbar := by
    refine Truth.mem_calU.2 ⟨Finset.subset_insert _ _, ?_⟩
    rw [hsd, Finset.card_singleton]; exact hsbar
  have hle : opNormRect (θ.Gblk s θ.supp (U \ θ.supp)) ≤ θ.crossCorr s sbar :=
    le_ciSup (f := fun U : θ.calU sbar ↦ opNormRect (θ.Gblk s θ.supp (U.1 \ θ.supp)))
      (Set.finite_range _).bddAbove ⟨U, hU⟩
  set y : ↥(U \ θ.supp) → ℝ := fun _ ↦ 1
  have hy : sqNorm y = 1 := by
    simp only [sqNorm, y, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hsd,
      Finset.card_singleton, nsmul_eq_mul, Nat.cast_one, mul_one]
  have hdot : x ⬝ᵥ (θ.Gblk s θ.supp (U \ θ.supp) *ᵥ y) = ∑ l : θ.supp, θ.G s j l * x l := by
    simp only [dotProduct, mulVec, Truth.Gblk, Matrix.submatrix_apply, y, mul_one]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_coe_sort (U \ θ.supp) (fun d ↦ θ.G s l d), hsd, Finset.sum_singleton]
    have := congrFun (congrFun (θ.G_transpose s) j) l
    rw [Matrix.transpose_apply] at this
    rw [this]; ring
  have h := abs_dot_le_opNormRect (θ.Gblk s θ.supp (U \ θ.supp)) x y
  rw [hdot, hy, Real.sqrt_one, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))

/-- The explicit constant of Lemma `appD:lem:leak`, last claim:
`C = 4(α²(B + r)/λ₋)² max{1, τ_z²(τ_x² + κ), 2τ_z²(τ_x² + κ) + 4τ_z²c_H/α²}`,
`c_H = α²(τ_x² + κ + τ_z²) + 1`. -/
noncomputable def leakC (B κ ε₀ r : ℝ) : ℝ :=
  4 * (s.α ^ 2 * (B + r) / s.lamMinus ε₀ B) ^ 2 *
    max (max 1 (s.τz ^ 2 * (s.τx ^ 2 + κ)))
      (2 * s.τz ^ 2 * (s.τx ^ 2 + κ)
        + 4 * s.τz ^ 2 * (s.α ^ 2 * (s.τx ^ 2 + κ + s.τz ^ 2) + 1) / s.α ^ 2)

/-- `(a + b + c + d)² ≤ 4(a² + b² + c² + d²)`. -/
lemma leak_sq4 (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
    sq_nonneg (b - d), sq_nonneg (c - d)]

/-- Lemma `appD:lem:leak`, last claim, at a fixed `n`: `L̄² ≤ C{ϑ² + (|S₀| + log(np))/n}` with
`C = leakC`, for `n ≥ 1`, `|S₀| < p`, `np ≥ 2` and `κ ≥ 0`.

Status: proved. -/
theorem Lbar_sq_le (hn : 0 < n) {θ : Truth n p} {sbar : ℕ} {B κ ε₀ r : ℝ} (hκ : 0 ≤ κ)
    (hp : θ.supp.card < p) (hnp : 2 ≤ (n : ℝ) * p) :
    s.Lbar θ sbar B κ ε₀ r ^ 2 ≤ s.leakC B κ ε₀ r *
      (θ.crossCorr s sbar ^ 2 + ((θ.supp.card : ℝ) + Real.log (n * p)) / n) := by
  set S0 := θ.supp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hα := s.α_pos; have hτz := s.τz_pos
  have hps : (1 : ℝ) ≤ (p : ℝ) - S0.card := by
    have : S0.card + 1 ≤ p := hp
    have : ((S0.card : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
    linarith
  set N := (n : ℝ) * ((p : ℝ) - S0.card) with hNdef
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hNp : N ≤ n * p := by
    rw [hNdef]; have := (Nat.cast_nonneg S0.card : (0 : ℝ) ≤ S0.card); nlinarith
  set L := Real.log (n * p) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hx2 : Real.log N ≤ L := Real.log_le_log (by linarith) hNp
  have hx20 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hx3 : Real.log (2 * N) ≤ 2 * L := by
    rw [hL, ← Real.log_rpow (by linarith)]
    refine Real.log_le_log (by linarith) ?_
    rw [show ((n : ℝ) * p) ^ (2 : ℝ) = (n * p) * (n * p) by
      rw [Real.rpow_two]; ring]
    nlinarith
  have hx30 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  set c := s.τx ^ 2 + κ with hc
  have hc0 : 0 ≤ c := by positivity
  set cH := s.α ^ 2 * (s.τx ^ 2 + κ + s.τz ^ 2) + 1 with hcH
  have hcH0 : 0 ≤ cH := by positivity
  set K := s.α ^ 2 * (B + r) / s.lamMinus ε₀ B
  set ϑ := θ.crossCorr s sbar
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  -- the four terms
  set t2 := s.τz * √c * √(S0.card : ℝ) / √(n : ℝ)
  set t3 := s.τz * √c * √(2 * Real.log N) / √(n : ℝ)
  set t4 := s.τz * √cH / s.α * √(2 * Real.log (2 * N) / n)
  have hLb : s.Lbar θ sbar B κ ε₀ r = K * (ϑ + t2 + t3 + t4) := by
    unfold Lbar
    rw [← hNdef, show 2 * (n : ℝ) * ((p : ℝ) - S0.card) = 2 * N by rw [hNdef]; ring]
    congr 1
    simp only [t2, t3, t4]
    ring
  have e2 : t2 ^ 2 = s.τz ^ 2 * c * (S0.card / n) := by
    simp only [t2]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hc0, Real.sq_sqrt (Nat.cast_nonneg _), hsn2]
    ring
  have e3 : t3 ^ 2 = 2 * s.τz ^ 2 * c * (Real.log N / n) := by
    simp only [t3]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hc0, Real.sq_sqrt (by positivity), hsn2]
    ring
  have e4 : t4 ^ 2 = 2 * s.τz ^ 2 * cH / s.α ^ 2 * (Real.log (2 * N) / n) := by
    simp only [t4]
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hcH0, Real.sq_sqrt (by positivity)]
    ring
  set M := max (max 1 (s.τz ^ 2 * c)) (2 * s.τz ^ 2 * c + 4 * s.τz ^ 2 * cH / s.α ^ 2)
  have hM1 : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM2 : s.τz ^ 2 * c ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM3 : 2 * s.τz ^ 2 * c + 4 * s.τz ^ 2 * cH / s.α ^ 2 ≤ M := le_max_right _ _
  have hsum : ϑ ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2 ≤ M * (ϑ ^ 2 + (S0.card + L) / n) := by
    rw [e2, e3, e4]
    have hk : 0 ≤ (S0.card : ℝ) / n := by positivity
    have hl : Real.log N / n ≤ L / n := div_le_div_of_nonneg_right hx2 hn'.le
    have hl3 : Real.log (2 * N) / n ≤ 2 * (L / n) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hx3 hn'.le
    have hLn : 0 ≤ L / n := by positivity
    have hA : 0 ≤ s.τz ^ 2 * c := by positivity
    have hB' : 0 ≤ s.τz ^ 2 * cH / s.α ^ 2 := by positivity
    have h1 : ϑ ^ 2 ≤ M * ϑ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hM1
    have h2 : s.τz ^ 2 * c * (S0.card / n) ≤ M * (S0.card / n) :=
      mul_le_mul_of_nonneg_right hM2 hk
    have h3 : 2 * s.τz ^ 2 * c * (Real.log N / n) + 2 * s.τz ^ 2 * cH / s.α ^ 2 *
        (Real.log (2 * N) / n) ≤ M * (L / n) := by
      have h4 : 2 * s.τz ^ 2 * c * (Real.log N / n) ≤ 2 * s.τz ^ 2 * c * (L / n) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      have h5 : 2 * s.τz ^ 2 * cH / s.α ^ 2 * (Real.log (2 * N) / n) ≤
          2 * s.τz ^ 2 * cH / s.α ^ 2 * (2 * (L / n)) :=
        mul_le_mul_of_nonneg_left hl3 (by positivity)
      have h6 := mul_le_mul_of_nonneg_right hM3 hLn
      have e : 2 * s.τz ^ 2 * c * (L / n) + 2 * s.τz ^ 2 * cH / s.α ^ 2 * (2 * (L / n))
          = (2 * s.τz ^ 2 * c + 4 * s.τz ^ 2 * cH / s.α ^ 2) * (L / n) := by ring
      linarith
    have e5 : M * (ϑ ^ 2 + (S0.card + L) / n) = M * ϑ ^ 2 + M * (S0.card / n) + M * (L / n) := by
      ring
    rw [e5]
    linarith
  rw [hLb, mul_pow]
  have h4 := leak_sq4 ϑ t2 t3 t4
  have hC : s.leakC B κ ε₀ r = 4 * K ^ 2 * M := rfl
  rw [hC]
  calc K ^ 2 * (ϑ + t2 + t3 + t4) ^ 2 ≤ K ^ 2 * (4 * (ϑ ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2)) :=
        mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _ ≤ K ^ 2 * (4 * (M * (ϑ ^ 2 + (S0.card + L) / n))) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = _ := by ring

end Scales

namespace Problem

variable {P : Problem} {s : Scales}

/-- Lemma `appD:lem:leak` (Size of the realized score bias), for the problem sequence. Assume
A1, A2, C1, Condition `cond:calibration` and E1. Then for all large `n`:
`P₀{𝓔_biasᶜ} ≤ 2/n`; `𝓔₀ ⊆ 𝓔_L` (`𝓔₀` the base event at `x = log n`); and
`L̄² ≤ C{ϑ² + (|S₀| + log(np))/n}` with `C = leakC`. The first claim uses only A1 and D1, the
last only A1 and `κ ≥ 0`.

Status: proved. -/
theorem leak (hA1 : P.A1) (hA2 : P.A2) {B κ ε₀ r r₃ CF : ℝ} {δD : ℕ → ℝ} (hC1 : P.C1 B)
    (hcal : P.Calibration s B κ ε₀ r r₃ δD) (hE1 : P.E1 s CF) :
    (∀ᶠ n in atTop, noiseLaw n (P.p n) (s.leakEbias (P.θ n) (P.sbar n) B κ ε₀ r)ᶜ ≤
      ENNReal.ofReal (2 / n)) ∧
    (∀ᶠ n in atTop, s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n) ⊆
      s.leakEL (P.θ n) B κ ε₀ r) ∧
    ∀ᶠ n in atTop, s.Lbar (P.θ n) (P.sbar n) B κ ε₀ r ^ 2 ≤
      s.leakC B κ ε₀ r * (P.ϑ s n ^ 2 + ((P.s0 n : ℝ) + Real.log (n * P.p n)) / n) := by
  have hcal' := hcal
  obtain ⟨hε, -, hr, -, hD1, hD23⟩ := hcal
  have hκ : 0 ≤ κ := hD1.1
  have hA1n := hA1.1
  have hn2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hA1n, hD1.2, hn2] with n hn hD hn2'
    obtain ⟨hs1, hss, hsp, -⟩ := hn
    have hsbar : 1 ≤ P.sbar n := hs1.trans hss
    exact s.leak_prob (by omega) hε (by unfold s0 at hs1; omega)
      (by unfold s0 at hss; omega)
      (fun j hj ↦ s.leak_hG hsbar (fun U hU v hv ↦ (hD.2.2 U hU v hv).2) hj)
      (fun j hj x ↦ s.leak_hϑ hsbar hj x)
  · have hev := (event hA1 hA2 hC1 hcal' hE1).1
    have hgeo := eventually_geoHyp hA1 hA2 hC1 hD1 hr hε (hD23.mono fun _ h ↦ h.1)
    filter_upwards [hev, hgeo] with n hR hg ω hω
    have hn := hg.hn
    have hRω := hR ω hω
    have hS0 : (P.θ n).supp ∈ (P.θ n).calU (P.sbar n) := Truth.supp_mem_calU _ _
    obtain ⟨⟨hmin, huniq, hd0, hb0, -⟩, -⟩ := hRω.2 _ hS0
    refine ⟨hmin, huniq, hb0, fun k ↦ (s.supHess_bounds hn hRω hS0 (by linarith [hr.1]) k).1,
      fun k ↦ ?_⟩
    have hdev := Scales.abs_quad_H_dev hg hω hS0 k
    have hq := Scales.quad_popH (s := s) (θ := P.θ n) (P.θ n).supp k
    have hD1k := (hg.hD1 _ hS0 (extZero k) (fun j hj ↦ extZero_of_not_mem k hj)).2
    rw [sqNorm_extZero] at hD1k
    have he := hg.eps_nonneg hω
    have h10 := hg.h10
    have hω0 := s.ω_pos
    have hk := sqNorm_nonneg k
    have hωe : s.ω * P.epsMom s κ B n ≤ 1 := by linarith
    have h1 := (abs_le.1 hdev).2
    have h2 : k ⬝ᵥ (s.popH (P.θ n) (P.θ n).supp *ᵥ k) ≤
        s.α ^ 2 * (s.τx ^ 2 + κ + s.τz ^ 2) * sqNorm k := by
      rw [hq]
      have := mul_le_mul_of_nonneg_left hD1k (sq_nonneg s.α)
      nlinarith
    have h3 : s.ω * P.epsMom s κ B n * sqNorm k ≤ sqNorm k := by nlinarith
    nlinarith
  · filter_upwards [hA1n, hn2] with n hn hn2'
    obtain ⟨-, hss, hsp, -⟩ := hn
    have hnp : (2 : ℝ) ≤ n * P.p n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2'
      have : (1 : ℝ) ≤ P.p n := by
        have : 1 ≤ P.p n := by omega
        exact_mod_cast this
      nlinarith
    exact s.Lbar_sq_le (by omega) hκ (by unfold s0 at hss; omega) hnp

end Problem

end BayesEIVR
