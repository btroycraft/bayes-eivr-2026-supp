import BayesEIVR.AppE.DecompAux5

/-!
# The Gaussian part of the true-model fit

Paper: Appendix E, subsection `appE:sec:evidence`, Lemma `appE:lem:decomp` (Gaussian part of the
true-model fit), with its proof. Helpers: `AppE/DecompAux1.lean` (Gaussian laws of orthogonal
linear forms, `IsCentGauss`), `AppE/DecompAux2.lean` (definitions, orthogonal rotation of the
noise), `AppE/DecompAux3.lean` (part (a)), `AppE/DecompAux4.lean` (part (b)),
`AppE/DecompAux5.lean` (the event `𝓔_G(x)`).

Definitions (fixed `n`, truth `θ`, functions of the noise `ω`): `e⋆ = eStar`, `z_e = zE`,
`χ_e = chiE`, `Σ⋆ = SigmaStar`, `𝐞 = ebold`, `r⋆ = rStar`, `𝐚 = abold` (`= 0` on `{𝐞 = 0}`,
`abold_of_ebold_eq_zero`), `ℓ_e = ellE`, `δ_e = deltaE`, `ξ^G = xiG`, `𝐮 = uvec`, `𝐮^G = uG`,
`1 + αω‖β⋆‖² = decVar`, `𝓔_G(x) = eventG`. `H = ∇²E₀[J_{S₀}](β⋆)` is `popHess θ θ.supp β⋆`
(`iteratedFDeriv_two_popJ_diag`), and `H⁻¹Ψ⋆H⁻¹` is `sandwich`.

Lemma `appE:lem:decomp`.
- (a) `decomp_a`: `v(β⋆)n^{1/2}∇J_{S₀}(β⋆) = ξ^G + ℓ_eβ⋆ + ατ_z r⋆^{1/2}δ_e𝐚` for every noise value
  (`n ≥ 1`).
- (b) `decomp_b`: `e⋆ ∼ N(0, (1+αω‖β⋆‖²)I_n)` (`law_eStar`, the law `decLawG` is the product of
  `N(0, 1+αω‖β⋆‖²)`); `𝐚 ∼ N(0, Σ⋆)` (`isCentGauss_abold`, and explicitly `𝐚 ∼ F_♯N(0, I)`
  with `FFᵀ = Σ⋆`, `law_abold`); `𝐚` independent of `e⋆` (`indep_eStar_abold`; joint law
  `law_pair`); `ξ^G ∼ N(0, v(β⋆)²Ψ⋆)` (`isCentGauss_xiG`); `𝐮^G ∼ N(0, H⁻¹Ψ⋆H⁻¹)`
  (`isCentGauss_uG`, and for each `t`, `tᵀ𝐮^G ∼ N(0, tᵀH⁻¹Ψ⋆H⁻¹t)`, `law_lin_uG`).
- (c) `eventG_compl_le`: `P₀{𝓔_G(x)ᶜ} ≤ 5e^{-x}`; `Problem.decomp_c`: for all large `n`, for every
  `x ∈ (0, n]`, on `𝓔₀ ∩ 𝓔_G(x)`, `‖𝐮 - 𝐮^G‖ ≤ c₂(x^{1/2} + x/n^{1/2} + (|S₀| + log n)/n^{1/2})`
  with the explicit constant `c₂ = decompC2 B κ ε₀ r`. The deterministic step at a fixed `n` is
  `decomp_c_core`.

Representation of `N(0, Σ)` on `ℝ^k`: `IsCentGauss μ Σ` (`AppE/DecompAux1.lean`): for every `t`, the
image of `μ` under `x ↦ tᵀx` is `gaussianReal 0 (tᵀΣt)`; for a probability measure this
determines `μ` (`IsCentGauss.ext`, Cramér–Wold). Laws of random vectors are images of `noiseLaw`.

Explicit constants (`R = B + r`, `C₀ = 1 + αωR²`, `Q = (τ_x² + κ)(B + αR)²`, `λ₋ = lamMinus ε₀ B`):
`K₀ = (2C₀Q)^{1/2} + 2C₀` (`decompK0`), `K₁ = {3ωR/2 + 3ατ_z(C₀ + Q)^{1/2}}/λ₋` (`decompK1`),
`c₂ = c₁ + K₀K₁` with `c₁ = dirC1 B κ ε₀` of `appB:lem:dir`(a) (`decompC2`). They depend only on
the scales, `B`, `κ`, `ε₀` and `r`.

Departures.
- (a): the mean `E₀[v(β⋆)∇J_{S₀}(β⋆)] = 0` is used through the explicit stationarity
  `∇E₀[J_{S₀}](β⋆) = 0`; stated for `n ≥ 1`.
- (b): the conditioning on `e⋆` is a measure-preserving orthogonal (Householder) rotation of each
  noise row followed by Tonelli's theorem; `Σ⋆^{1/2}` is replaced by `F = I - γbbᵀ`,
  `FFᵀ = Σ⋆`. All laws assume `n ≥ 1`.
- (c): the three bounds have probabilities `e^{-x}`, `2e^{-x}`, `e^{-x}` (total
  `4e^{-x} ≤ 5e^{-x}`); the probability bound holds for all `x > 0`. The deterministic bound
  uses `H ⪰ 2λ₋I` (from D2 through `identification`) and `‖𝐚‖ ≤ 3n^{1/2}` in place of
  `(1 + √2)n^{1/2}`. Its "for all large `n`" threshold is that of `Problem.dir_a` together with
  `|S₀| ≤ n` (A1), independent of `x`.

Status: proved.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- `K₀ = (2C₀Q)^{1/2} + 2C₀`, `C₀ = 1 + αω(B + r)²`, `Q = (τ_x² + κ)(B + α(B + r))²`: on
`𝓔_G(x)`, `|z_e| + |χ_e| ≤ K₀(x^{1/2} + x/n^{1/2})`. -/
noncomputable def decompK0 (B κ r : ℝ) : ℝ :=
  √(2 * (1 + s.α * s.ω * (B + r) ^ 2) * ((s.τx ^ 2 + κ) * (B + s.α * (B + r)) ^ 2))
    + 2 * (1 + s.α * s.ω * (B + r) ^ 2)

/-- `K₁ = {3ω(B + r)/2 + 3ατ_z(C₀ + Q)^{1/2}}/λ₋`. -/
noncomputable def decompK1 (B κ ε₀ r : ℝ) : ℝ :=
  (3 * s.ω * (B + r) / 2 + 3 * s.α * s.τz *
      √(1 + s.α * s.ω * (B + r) ^ 2 + (s.τx ^ 2 + κ) * (B + s.α * (B + r)) ^ 2)) /
    s.lamMinus ε₀ B

/-- The constant `c₂ = c₁ + K₀K₁` of `appE:lem:decomp`(c), `c₁ = dirC1 B κ ε₀`. -/
noncomputable def decompC2 (B κ ε₀ r : ℝ) : ℝ :=
  s.dirC1 B κ ε₀ + s.decompK0 B κ r * s.decompK1 B κ ε₀ r

lemma decompK0_nonneg (B κ r : ℝ) : 0 ≤ s.decompK0 B κ r := by
  have := s.α_pos; have := s.ω_pos
  unfold decompK0; positivity

lemma decompK1_nonneg {B κ ε₀ r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hε : 0 < ε₀) :
    0 ≤ s.decompK1 B κ ε₀ r := by
  have := s.α_pos; have := s.ω_pos; have := s.τz_pos; have := s.lamMinus_pos hε B
  unfold decompK1; positivity

/-- `|√w - 1| ≤ |w - 1|` for `w ≥ 0`. -/
lemma abs_sqrt_sub_one_le {w : ℝ} (hw : 0 ≤ w) : |√w - 1| ≤ |w - 1| := by
  have hs := Real.sqrt_nonneg w
  have e : w - 1 = (√w - 1) * (√w + 1) := by
    rw [show (√w - 1) * (√w + 1) = √w * √w - 1 by ring, Real.mul_self_sqrt hw]
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < √w + 1)]
  nlinarith [abs_nonneg (√w - 1)]

/-- `|δ_e| ≤ (|χ_e| + 2|z_e|)/n^{1/2}`. -/
lemma abs_deltaE_le (hn : 0 < n) (ω : Noise n p) :
    |s.deltaE θ ω| ≤ (|s.chiE θ ω| + 2 * |s.zE θ ω|) / √(n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr1 := s.one_le_rStar θ hn
  have hr : 0 < s.rStar θ := lt_of_lt_of_le one_pos hr1
  have ht : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hnr : 0 < (n : ℝ) * s.rStar θ := by positivity
  set w := sqNorm (s.ebold θ ω) / (n * s.rStar θ)
  have hw : 0 ≤ w := div_nonneg (sqNorm_nonneg _) hnr.le
  have hd : s.deltaE θ ω = √w - 1 := by
    rw [deltaE, Real.sqrt_div (sqNorm_nonneg _)]
  have hw1 : w - 1 = (s.chiE θ ω - 2 * s.zE θ ω) / (√(n : ℝ) * s.rStar θ) := by
    simp only [w]
    rw [s.sqNorm_ebold' θ hn]
    set t := √(n : ℝ) with htdef
    have htn : (n : ℝ) = t ^ 2 := by rw [htdef, Real.sq_sqrt hn'.le]
    rw [htn]
    field_simp
    ring
  rw [hd]
  refine (abs_sqrt_sub_one_le hw).trans ?_
  rw [hw1, abs_div, abs_of_pos (by positivity : 0 < √(n : ℝ) * s.rStar θ)]
  rw [div_le_div_iff₀ (by positivity) ht]
  have h1 : |s.chiE θ ω - 2 * s.zE θ ω| ≤ |s.chiE θ ω| + 2 * |s.zE θ ω| := by
    have := abs_sub (s.chiE θ ω) (2 * s.zE θ ω)
    rwa [abs_mul, abs_two] at this
  have h0 : 0 ≤ |s.chiE θ ω| + 2 * |s.zE θ ω| := by positivity
  calc |s.chiE θ ω - 2 * s.zE θ ω| * √(n : ℝ)
      ≤ (|s.chiE θ ω| + 2 * |s.zE θ ω|) * √(n : ℝ) := by gcongr
    _ ≤ (|s.chiE θ ω| + 2 * |s.zE θ ω|) * (√(n : ℝ) * s.rStar θ) := by
        gcongr; nlinarith

/-- `|ℓ_e| ≤ 3ω(|z_e| + |χ_e|)`. -/
lemma abs_ellE_le (ω : Noise n p) :
    |s.ellE θ ω| ≤ 3 * s.ω * (|s.zE θ ω| + |s.chiE θ ω|) := by
  have hα := s.α_pos; have hα1 := s.α_lt_one; have hω := s.ω_pos
  have hv1 := s.one_le_v (s.betaStar θ)
  have hv := s.v_pos (s.betaStar θ)
  have hc1 := s.one_le_decVar θ
  have hc := s.decVar_pos θ
  have h1 : |2 * s.ω / s.v (s.betaStar θ) - s.α * s.ω / s.decVar θ| ≤ 3 * s.ω := by
    have a1 : 0 ≤ 2 * s.ω / s.v (s.betaStar θ) := by positivity
    have a2 : 2 * s.ω / s.v (s.betaStar θ) ≤ 2 * s.ω := div_le_self (by positivity) hv1
    have b1 : 0 ≤ s.α * s.ω / s.decVar θ := by positivity
    have b2 : s.α * s.ω / s.decVar θ ≤ s.ω := by
      rw [div_le_iff₀ hc]
      exact (mul_le_of_le_one_left hω.le hα1.le).trans (le_mul_of_one_le_right hω.le hc1)
    rw [abs_le]; constructor <;> linarith
  have h2 : |s.ω * (s.α / s.decVar θ - 1 / s.v (s.betaStar θ))| ≤ 3 * s.ω := by
    have a1 : 0 ≤ s.α / s.decVar θ := by positivity
    have a2 : s.α / s.decVar θ ≤ 1 := div_le_one_of_le₀ (hα1.le.trans hc1) hc.le
    have b1 : 0 ≤ 1 / s.v (s.betaStar θ) := by positivity
    have b2 : 1 / s.v (s.betaStar θ) ≤ 1 := div_le_one_of_le₀ hv1 hv.le
    rw [abs_mul, abs_of_pos hω]
    have : |s.α / s.decVar θ - 1 / s.v (s.betaStar θ)| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith
    have := mul_le_mul_of_nonneg_left this hω.le
    linarith
  calc |s.ellE θ ω| ≤ |2 * s.ω / s.v (s.betaStar θ) - s.α * s.ω / s.decVar θ| * |s.zE θ ω|
        + |s.ω * (s.α / s.decVar θ - 1 / s.v (s.betaStar θ))| * |s.chiE θ ω| := by
        rw [ellE, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 3 * s.ω * |s.zE θ ω| + 3 * s.ω * |s.chiE θ ω| := by
        gcongr
    _ = 3 * s.ω * (|s.zE θ ω| + |s.chiE θ ω|) := by ring

/-- On `𝓔_G(x)`: `|z_e| + |χ_e| ≤ K₀(x^{1/2} + x/n^{1/2})`, given `1 + αω‖β⋆‖² ≤ C₀` and
`0 ≤ q⋆ ≤ Q`. -/
lemma sum_abs_le_of_eventG {B κ r x : ℝ} {ω : Noise n p} (hx : 0 < x)
    (hcC : s.decVar θ ≤ 1 + s.α * s.ω * (B + r) ^ 2) (hq0 : 0 ≤ s.qStar θ)
    (hq : s.qStar θ ≤ (s.τx ^ 2 + κ) * (B + s.α * (B + r)) ^ 2) (hG : ω ∈ s.eventG θ x) :
    |s.zE θ ω| + |s.chiE θ ω| ≤ s.decompK0 B κ r * (√x + x / √(n : ℝ)) := by
  obtain ⟨hz, hchi, -⟩ := hG
  set C0 := 1 + s.α * s.ω * (B + r) ^ 2
  set Q := (s.τx ^ 2 + κ) * (B + s.α * (B + r)) ^ 2
  have hc0 := (s.decVar_pos θ).le
  have hC0 : 0 ≤ C0 := hc0.trans hcC
  have hQ0 : 0 ≤ Q := hq0.trans hq
  have hz' : |s.zE θ ω| ≤ √(2 * C0 * Q) * √x := by
    refine hz.trans ?_
    rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg zero_le_two hC0) hQ0)]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ hx.le)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcC zero_le_two) hq hq0
      (mul_nonneg zero_le_two hC0)
  have hchi' : |s.chiE θ ω| ≤ C0 * (2 * √x + 2 * x / √(n : ℝ)) :=
    hchi.trans (mul_le_mul_of_nonneg_right hcC (by positivity))
  have hK : s.decompK0 B κ r = √(2 * C0 * Q) + 2 * C0 := rfl
  rw [hK]
  have h0 : 0 ≤ √(2 * C0 * Q) * (x / √(n : ℝ)) := by positivity
  have e : (√(2 * C0 * Q) + 2 * C0) * (√x + x / √(n : ℝ)) =
      √(2 * C0 * Q) * √x + C0 * (2 * √x + 2 * x / √(n : ℝ)) +
        √(2 * C0 * Q) * (x / √(n : ℝ)) := by ring
  rw [e]
  linarith

/-- `u - u^G = n^{1/2}R - v(β⋆)⁻¹ℓ_eH⁻¹β⋆ - v(β⋆)⁻¹ατ_z r⋆^{1/2}δ_eH⁻¹𝐚`, the display
`appE:eq:uG`, given the fit identity `b̂ - β⋆ = -H⁻¹∇J_{S₀}(β⋆) + R`. -/
lemma uvec_sub_uG (hn : 0 < n) {ω : Noise n p} (Rv : θ.supp → ℝ)
    (hfit : s.bhat (s.data θ ω) θ.supp - s.betaStar θ =
      -((s.popHess θ θ.supp (s.betaStar θ))⁻¹ *ᵥ s.grad (s.data θ ω) θ.supp (s.betaStar θ))
        + Rv) :
    s.uvec θ ω - s.uG θ ω = √(n : ℝ) • Rv
      - ((s.v (s.betaStar θ))⁻¹ * s.ellE θ ω) •
          ((s.popHess θ θ.supp (s.betaStar θ))⁻¹ *ᵥ s.betaStar θ)
      - ((s.v (s.betaStar θ))⁻¹ * (s.α * s.τz * √(s.rStar θ) * s.deltaE θ ω)) •
          ((s.popHess θ θ.supp (s.betaStar θ))⁻¹ *ᵥ s.abold θ ω) := by
  have hv := (s.v_pos (s.betaStar θ)).ne'
  set H := s.popHess θ θ.supp (s.betaStar θ)
  have hg : √(n : ℝ) • s.grad (s.data θ ω) θ.supp (s.betaStar θ) =
      (s.v (s.betaStar θ))⁻¹ • (s.xiG θ ω + s.ellE θ ω • s.betaStar θ
        + (s.α * s.τz * √(s.rStar θ) * s.deltaE θ ω) • s.abold θ ω) := by
    rw [← s.decomp_a θ hn ω, smul_smul, ← mul_assoc, inv_mul_cancel₀ hv, one_mul]
  have hu : s.uvec θ ω = -(H⁻¹ *ᵥ (√(n : ℝ) • s.grad (s.data θ ω) θ.supp (s.betaStar θ)))
      + √(n : ℝ) • Rv := by
    rw [uvec, hfit, smul_add, mulVec_smul, smul_neg]
  rw [hu, hg, uG]
  simp only [mulVec_smul, mulVec_add, smul_add, smul_smul]
  module

/-- Lemma `appE:lem:decomp`(c), deterministic step at a fixed `n`: if `H ⪰ 2λ₋I`,
`‖β⋆‖ ≤ B + r`, `q⋆ ≤ (τ_x² + κ)(B + α(B + r))²`, `|S₀| ≤ n`, `0 < x ≤ n`, `ω ∈ 𝓔_G(x)` and
`b̂ - β⋆ = -H⁻¹∇J_{S₀}(β⋆) + R` with `‖R‖ ≤ ρ`, then
`‖𝐮 - 𝐮^G‖ ≤ n^{1/2}ρ + K₀K₁(x^{1/2} + x/n^{1/2})`.

Status: proved. -/
theorem decomp_c_core (hn : 0 < n) {B κ ε₀ r x ρ : ℝ} {ω : Noise n p} (hB0 : 0 ≤ B)
    (hr0 : 0 ≤ r) (hε : 0 < ε₀)
    (hH : ∀ k, 2 * s.lamMinus ε₀ B * sqNorm k ≤
      k ⬝ᵥ (s.popHess θ θ.supp (s.betaStar θ) *ᵥ k))
    (hβ : √(sqNorm (s.betaStar θ)) ≤ B + r)
    (hq : s.qStar θ ≤ (s.τx ^ 2 + κ) * (B + s.α * (B + r)) ^ 2)
    (hs0 : (θ.supp.card : ℝ) ≤ n) (hx : 0 < x) (hxn : x ≤ n) (hG : ω ∈ s.eventG θ x)
    (Rv : θ.supp → ℝ)
    (hfit : s.bhat (s.data θ ω) θ.supp - s.betaStar θ =
      -((s.popHess θ θ.supp (s.betaStar θ))⁻¹ *ᵥ s.grad (s.data θ ω) θ.supp (s.betaStar θ))
        + Rv)
    (hRv : √(sqNorm Rv) ≤ ρ) :
    √(sqNorm (s.uvec θ ω - s.uG θ ω)) ≤
      √(n : ℝ) * ρ + s.decompK0 B κ r * s.decompK1 B κ ε₀ r * (√x + x / √(n : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hα := s.α_pos; have hα1 := s.α_lt_one; have hω := s.ω_pos; have hτ := s.τz_pos
  have hlm := s.lamMinus_pos hε B
  have hv1 := s.one_le_v (s.betaStar θ)
  have hv := s.v_pos (s.betaStar θ)
  have hc1 := s.one_le_decVar θ
  have hq0 := s.qStar_nonneg_of_pos θ hn
  set H := s.popHess θ θ.supp (s.betaStar θ)
  set R := B + r
  set C0 := 1 + s.α * s.ω * R ^ 2
  set Q := (s.τx ^ 2 + κ) * (B + s.α * R) ^ 2
  set lm := s.lamMinus ε₀ B
  have hR0 : 0 ≤ R := by positivity
  have hQ0 : 0 ≤ Q := hq0.trans hq
  -- inverse bound
  obtain ⟨-, -, -, hinv⟩ := coercive_inv (by positivity : 0 < 2 * lm) hH
  -- `c₀ ≤ C₀`, `r⋆ ≤ C₀ + Q`
  have hNb : sqNorm (s.betaStar θ) ≤ R ^ 2 := Scales.sqNorm_le_of_sqrt_le' hβ
  have hcC : s.decVar θ ≤ C0 := by
    simp only [decVar, C0]; gcongr
  have hrC : s.rStar θ ≤ C0 + Q := by rw [rStar]; linarith
  -- the bounds on `𝓔_G(x)`
  have hZ := s.sum_abs_le_of_eventG θ hx hcC hq0 hq hG
  obtain ⟨-, -, ha⟩ := hG
  set Z := |s.zE θ ω| + |s.chiE θ ω|
  have hell : |s.ellE θ ω| ≤ 3 * s.ω * Z := s.abs_ellE_le θ ω
  -- `|δ_e| ≤ 2Z/n^{1/2}`
  have hdel : |s.deltaE θ ω| ≤ 2 * Z / √(n : ℝ) := by
    refine (s.abs_deltaE_le θ hn ω).trans ?_
    gcongr
    simp only [Z]; linarith [abs_nonneg (s.chiE θ ω), abs_nonneg (s.zE θ ω)]
  -- `‖𝐚‖ ≤ 3n^{1/2}`
  have ha3 : √(sqNorm (s.abold θ ω)) ≤ 3 * √(n : ℝ) := by
    refine ha.trans ?_
    have h1 : √(θ.supp.card : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt hs0
    have h2 : √(2 * x) ≤ 2 * √(n : ℝ) := by
      rw [show 2 * √(n : ℝ) = √(4 * n) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  -- the identity and the triangle inequality
  rw [s.uvec_sub_uG θ hn Rv hfit]
  set c := s.α * s.τz * √(s.rStar θ)
  have hc0 : 0 ≤ c := by positivity
  have hcC : c ≤ s.α * s.τz * √(C0 + Q) := by
    simp only [c]; gcongr
  have hvi : 0 < (s.v (s.betaStar θ))⁻¹ := inv_pos.2 hv
  have hvi1 : (s.v (s.betaStar θ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1
  have t1 : √(sqNorm (√(n : ℝ) • Rv)) ≤ √(n : ℝ) * ρ := by
    rw [sqrt_sqNorm_smul, abs_of_pos ht]; gcongr
  have t2 : √(sqNorm (((s.v (s.betaStar θ))⁻¹ * s.ellE θ ω) • (H⁻¹ *ᵥ s.betaStar θ))) ≤
      3 * s.ω * Z * (R / (2 * lm)) := by
    rw [sqrt_sqNorm_smul, abs_mul, abs_of_pos hvi]
    have hb := (hinv (s.betaStar θ)).trans (div_le_div_of_nonneg_right hβ (by positivity))
    calc (s.v (s.betaStar θ))⁻¹ * |s.ellE θ ω| * √(sqNorm (H⁻¹ *ᵥ s.betaStar θ))
        ≤ 1 * (3 * s.ω * Z) * (R / (2 * lm)) := by gcongr
      _ = _ := by ring
  have t3 : √(sqNorm (((s.v (s.betaStar θ))⁻¹ * (c * s.deltaE θ ω)) •
      (H⁻¹ *ᵥ s.abold θ ω))) ≤ 3 * (s.α * s.τz * √(C0 + Q)) * Z / lm := by
    rw [sqrt_sqNorm_smul, abs_mul, abs_of_pos hvi, abs_mul, abs_of_nonneg hc0]
    have hb := (hinv (s.abold θ ω)).trans (div_le_div_of_nonneg_right ha3 (by positivity))
    have hZ0 : 0 ≤ Z := by positivity
    calc (s.v (s.betaStar θ))⁻¹ * (c * |s.deltaE θ ω|) * √(sqNorm (H⁻¹ *ᵥ s.abold θ ω))
        ≤ 1 * ((s.α * s.τz * √(C0 + Q)) * (2 * Z / √(n : ℝ))) * (3 * √(n : ℝ) / (2 * lm)) := by
          gcongr
      _ = 3 * (s.α * s.τz * √(C0 + Q)) * Z / lm := by field_simp
  set A1 := √(n : ℝ) • Rv
  set A2 := ((s.v (s.betaStar θ))⁻¹ * s.ellE θ ω) • (H⁻¹ *ᵥ s.betaStar θ)
  set A3 := ((s.v (s.betaStar θ))⁻¹ * (c * s.deltaE θ ω)) • (H⁻¹ *ᵥ s.abold θ ω)
  have htri : √(sqNorm (A1 - A2 - A3)) ≤
      √(sqNorm A1) + √(sqNorm A2) + √(sqNorm A3) :=
    (sqrt_sqNorm_sub_le (A1 - A2) A3).trans (add_le_add (sqrt_sqNorm_sub_le A1 A2) le_rfl)
  refine htri.trans ?_
  have hK1 : s.decompK1 B κ ε₀ r = (3 * s.ω * R / 2 + 3 * s.α * s.τz * √(C0 + Q)) / lm := rfl
  have hfin : 3 * s.ω * Z * (R / (2 * lm)) + 3 * (s.α * s.τz * √(C0 + Q)) * Z / lm =
      s.decompK1 B κ ε₀ r * Z := by
    rw [hK1]; field_simp
  have hK1n : 0 ≤ s.decompK1 B κ ε₀ r := s.decompK1_nonneg hB0 hr0 hε
  have : s.decompK1 B κ ε₀ r * Z ≤
      s.decompK0 B κ r * s.decompK1 B κ ε₀ r * (√x + x / √(n : ℝ)) := by
    rw [mul_comm (s.decompK0 B κ r), mul_assoc]
    exact mul_le_mul_of_nonneg_left hZ hK1n
  linarith

end Scales

namespace Problem

variable {P : Problem} {s : Scales}

lemma dirC1_nonneg {B κ ε₀ : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε₀) :
    0 ≤ s.dirC1 B κ ε₀ := by
  have hlm := s.lamMinus_pos hε B
  have hM3 : 0 ≤ s.M3 B κ := by
    have := s.matchedC1_pos B; have := s.mismatchC1_nonneg (B := B) hκ
    simp only [Scales.M3, Scales.idC2]; linarith
  have := s.ω_pos
  unfold Scales.dirC1; positivity

/-- Lemma `appE:lem:decomp`(c), second claim. Assume A1, A2, C1, D1, the radius condition,
`ε₀ > 0` and D2 for all large `n`. For all large `n` (a threshold independent of `x`), for every
`x ∈ (0, n]`, on `𝓔₀ ∩ 𝓔_G(x)` (`𝓔₀ = baseEvent` at level `log n`),
`‖𝐮 - 𝐮^G‖ ≤ c₂(x^{1/2} + x/n^{1/2} + (|S₀| + log n)/n^{1/2})` with the explicit constant
`c₂ = decompC2 B κ ε₀ r`, which depends only on the scales, `B`, `κ`, `ε₀` and `r`.

Status: proved. -/
theorem decomp_c (hA1 : P.A1) (hA2 : P.A2) {B κ r ε₀ : ℝ} {δD : ℕ → ℝ}
    (hC1 : P.C1 B) (hD1 : P.D1 s κ δD) (hr : s.RadiusCond B r) (hε : 0 < ε₀)
    (hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 0 < x → x ≤ n →
      ∀ ω ∈ s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n) ∩ s.eventG (P.θ n) x,
        √(sqNorm (s.uvec (P.θ n) ω - s.uG (P.θ n) ω)) ≤
          s.decompC2 B κ ε₀ r * (√x + x / √(n : ℝ) + (P.s0 n + Real.log n) / √(n : ℝ)) := by
  obtain ⟨n0, hn0⟩ := hC1.exists
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hn0
  have hr0 : 0 ≤ r := hr.1.le
  filter_upwards [P.dir_a hA1 hA2 hC1 hD1 hr hε hD2, eventually_geoHyp hA1 hA2 hC1 hD1 hr hε hD2,
    hA1.1] with n hdir h hA x hx hxn ω hω
  have hn := h.hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  obtain ⟨-, -, hfit, hRv⟩ := hdir ω hω.1
  -- `H ⪰ 2λ₋ I`
  obtain ⟨-, ⟨hlamD, -⟩, -⟩ :=
    s.identification (P.θ n) hn h.hB h.hκ h.hδ0 h.hδ h.hD1 h.hr h.hε h.hD2
  have hS : (P.θ n).supp ∈ (P.θ n).calU (P.sbar n) :=
    Truth.mem_calU.mpr ⟨subset_refl _, by simp⟩
  have hH : ∀ k, 2 * s.lamMinus ε₀ B * sqNorm k ≤
      k ⬝ᵥ (s.popHess (P.θ n) (P.θ n).supp (s.betaStar (P.θ n)) *ᵥ k) := by
    intro k
    have h1 := (s.hess_pad_bounds (P.θ n) hn h.hB h.hκ h.hδ0 h.hδ h.hD1 h.hr h.hε h.hD2 hS k).1
    rw [Scales.pad_self] at h1
    have hlam2 : 2 * s.lamMinus ε₀ B ≤ s.lamD (P.θ n) B κ (δD n) r := by
      refine le_trans (le_of_eq ?_) hlamD
      unfold Scales.lamMinus; field_simp; ring
    have := mul_le_mul_of_nonneg_right hlam2 (sqNorm_nonneg k)
    linarith
  obtain ⟨hβ, -, -, hq⟩ :=
    s.betaStar_bounds (P.θ n) hn h.hB h.hκ h.hδ0 h.hδ h.hD1 h.hr h.hε h.hD2
  have hs0 : ((P.θ n).supp.card : ℝ) ≤ n := by
    have := hA.2.2.2
    simp only [Problem.s0] at this
    exact_mod_cast le_trans (Nat.le_add_right _ _) this
  have hcore := s.decomp_c_core (P.θ n) hn hB0 hr0 hε hH hβ hq hs0 hx hxn hω.2 _ hfit hRv
  refine hcore.trans ?_
  have hK0 := s.decompK0_nonneg B κ r
  have hK1 := s.decompK1_nonneg (κ := κ) hB0 hr0 hε
  have hc1 := dirC1_nonneg (s := s) (B := B) h.hκ hε
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hs0' : (0 : ℝ) ≤ P.s0 n + Real.log n := by positivity
  have e1 : √(n : ℝ) * (s.dirC1 B κ ε₀ * ((P.s0 n + Real.log n) / n)) =
      s.dirC1 B κ ε₀ * ((P.s0 n + Real.log n) / √(n : ℝ)) := by
    set a := (P.s0 n : ℝ) + Real.log n
    set t := √(n : ℝ) with htdef
    have htn : (n : ℝ) = t ^ 2 := by rw [htdef, Real.sq_sqrt hn'.le]
    rw [htn]
    field_simp
  rw [e1]
  have hxs : 0 ≤ √x + x / √(n : ℝ) := by positivity
  have hls : 0 ≤ (P.s0 n + Real.log n) / √(n : ℝ) := by positivity
  simp only [Scales.decompC2]
  nlinarith [mul_nonneg hK0 hK1, mul_nonneg (mul_nonneg hK0 hK1) hls, mul_nonneg hc1 hxs]

end Problem

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- Lemma `appE:lem:decomp`(b), collected: for `n ≥ 1`, `e⋆ ∼ N(0, (1+αω‖β⋆‖²)I_n)`,
`𝐚 ∼ N(0, Σ⋆)` with `𝐚` independent of `e⋆`, `ξ^G ∼ N(0, v(β⋆)²Ψ⋆)` and
`𝐮^G ∼ N(0, H⁻¹Ψ⋆H⁻¹)`, `H = ∇²E₀[J_{S₀}](β⋆)`.

Status: proved. -/
theorem decomp_b (hn : 0 < n) :
    (noiseLaw n p).map (s.eStar θ) = s.decLawG θ ∧
    IsCentGauss ((noiseLaw n p).map (s.abold θ)) (s.SigmaStar θ) ∧
    IndepFun (s.eStar θ) (s.abold θ) (noiseLaw n p) ∧
    IsCentGauss ((noiseLaw n p).map (s.xiG θ)) (s.v (s.betaStar θ) ^ 2 • s.PsiStar θ) ∧
    IsCentGauss ((noiseLaw n p).map (s.uG θ)) (s.sandwich θ) :=
  ⟨s.law_eStar θ hn, s.isCentGauss_abold θ hn, s.indep_eStar_abold θ hn,
    s.isCentGauss_xiG θ hn, s.isCentGauss_uG θ hn⟩

end Scales

end BayesEIVR
