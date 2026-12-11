import BayesEIVR.AppE.SumAux7

/-!
# The omission part of the capped sum: the omission evidence

Paper: Appendix E, proof of Proposition `appE:prop:sum` (main.tex 5273-5682), the omission evidence
`appE:eq:evidence`: on `𝓔_co ∩ 𝓔_G`, every local `S` (`Θ_S ≤ ε_Θ`) satisfies
`(1 - ε^{om})nΘ_S ≥ D_{S₀\S} - (ε_add/2)nγ_A`, with
`D_O = ½(1 - ε^{tc})(√(2|O|Δ_O) + ζ_O - λ₊^{1/2}ε^G)₊²`, `ζ_O = w_Oᵀ𝐮^G_O` and
`1 - ε^{tc} = (1 - ε^{om})f_Θf₁f₂(1 - ε^{sh})`.

Definitions: `w_O` (`osumW`), its extension by zero to `S₀` (`osumWext`), `ζ_O` (`osumZeta`),
`D_O` (`osumDO`), the factors `f_Θ = 1 - (20ωε + M₃(2ε_Θ/λ₋)^{1/2})/λ₋` (`osumFTh`),
`f₁ = (1 + λ₊ε^∪/λ₋²)⁻¹` (`osumF1`), `f₂ = (1 + λ₊K_ξ²ϑ²/λ₋³)⁻¹` (`osumF2`,
`K_ξ = α² + 2αω(B + r){α(B + r) + B}` is `osumKxi`), and the shift rate
`ε_ψ = 4{(ϑ' + 20ωε)² + 2(2ω(B + r)λ₊ + M₃)²γ_max/λ₋}/λ₋³` (`osumEpsPsi`), with
`n‖δ_O‖² ≤ ε_ψ nγ_A`.

Departures. `f_Θ` is that of the gap bound `appE:eq:gap` in the form of `AppE/SumAux4.lean`;
`ε_ψ` is the constant of the shift bound in the form of `AppE/SumAux3.lean`; `f₂` uses
`λ_D ≥ λ₋` and `λ₊ - 1 ≤ λ₊` as in the paper. `ε^G` is any bound on `‖𝐮 - 𝐮^G‖`.
-/

open MeasureTheory Matrix Filter Topology Set

namespace BayesEIVR

namespace Scales

variable (s : Scales)

/-- `K_ξ = α² + 2αω(B + r){α(B + r) + B}`. -/
noncomputable def osumKxi (B r : ℝ) : ℝ :=
  s.α ^ 2 + 2 * s.α * s.ω * (B + r) * (s.α * (B + r) + B)

/-- `f_Θ = 1 - (20ωε + M₃(2ε_Θ/λ₋)^{1/2})/λ₋`. -/
noncomputable def osumFTh (B κ ε₀ ε εΘ : ℝ) : ℝ :=
  1 - (20 * s.ω * ε + s.M3 B κ * √(2 * εΘ / s.lamMinus ε₀ B)) / s.lamMinus ε₀ B

/-- `f₁ = (1 + λ₊ε^∪/λ₋²)⁻¹`, `ε^∪ = 10ωε + M₃(ε_b + (2γ_max/λ₋)^{1/2})`. -/
noncomputable def osumF1 (B κ ε₀ ε εb gmax : ℝ) : ℝ :=
  (1 + s.lamPlus B κ * (10 * s.ω * ε + s.M3 B κ * (εb + √(2 * gmax / s.lamMinus ε₀ B))) /
    s.lamMinus ε₀ B ^ 2)⁻¹

/-- `f₂ = (1 + λ₊K_ξ²ϑ²/λ₋³)⁻¹`. -/
noncomputable def osumF2 (B κ ε₀ r ϑ : ℝ) : ℝ :=
  (1 + s.lamPlus B κ * s.osumKxi B r ^ 2 * ϑ ^ 2 / s.lamMinus ε₀ B ^ 3)⁻¹

/-- `ε_ψ = 4{(ϑ' + 20ωε)² + 2(2ω(B + r)λ₊ + M₃)²γ_max/λ₋}/λ₋³`. -/
noncomputable def osumEpsPsi (B κ ε₀ r ϑ ε gmax : ℝ) : ℝ :=
  4 * ((s.osumThp ϑ ε + 20 * s.ω * ε) ^ 2 +
    2 * (2 * s.ω * (B + r) * s.lamPlus B κ + s.M3 B κ) ^ 2 * gmax / s.lamMinus ε₀ B) /
      s.lamMinus ε₀ B ^ 3

variable {n p : ℕ} (θ : Truth n p)

/-- `w_O = {({∇²E₀[J_{S₀}](β⋆)}⁻¹)_{OO}}⁻¹β⋆_O/(2|O|Δ_O/n)^{1/2}`. -/
noncomputable def osumW (O : Finset (Fin p)) : {j : θ.supp // (j : Fin p) ∈ O} → ℝ :=
  (√(2 * O.card * s.DeltaO θ O / n))⁻¹ • (s.omissionCurv₀ θ O *ᵥ s.betaStarO θ O)

/-- `w_O` extended by zero to `S₀`. -/
noncomputable def osumWext (O : Finset (Fin p)) : θ.supp → ℝ :=
  joinP (fun j : θ.supp ↦ (j : Fin p) ∈ O) (s.osumW θ O) 0

/-- `ζ_O = w_Oᵀ𝐮^G_O`. -/
noncomputable def osumZeta (O : Finset (Fin p)) (ω : Noise n p) : ℝ :=
  s.osumWext θ O ⬝ᵥ s.uG θ ω

/-- `D_O = ½c(√(2|O|Δ_O) + ζ - λ^{1/2}ε^G)₊²` with the factor `c = 1 - ε^{tc}`. -/
noncomputable def osumDO (c εG lp : ℝ) (k : ℕ) (Δ ζ : ℝ) : ℝ :=
  c / 2 * max (√(2 * k * Δ) + ζ - √lp * εG) 0 ^ 2

variable {s θ}

namespace OsumCtx

variable {sbar : ℕ} {B κ δ ε₀ r ε gmax : ℝ} {ω : Noise n p}
  (C : s.OsumCtx θ sbar B κ δ ε₀ r ε gmax ω)
include C

/-- `ξ_A ≤ K_ξϑ` for `A ⊆ S₀ᶜ`, `|A| ≤ s̄` (proof of `appE:eq:evidence`). -/
lemma xi_le {A : Finset (Fin p)} (hA : A ⊆ θ.suppᶜ) (hAs : A.card ≤ sbar) :
    s.xiA θ B r A ≤ θ.crossCorr s sbar * s.osumKxi B r := by
  classical
  have g := C.geo
  have hr := C.r_pos
  have hB := C.B_nonneg
  have hα := s.α_pos
  have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast C.hn
  have hU := osum_mem_calU θ hAs
  have hAd : Disjoint θ.supp A := Finset.disjoint_left.2 fun a ha haA ↦
    (Finset.mem_compl.1 (hA haA)) ha
  have hUA : (θ.supp ∪ A) \ θ.supp = A := by
    rw [Finset.union_sdiff_left]; exact Finset.sdiff_eq_self_of_disjoint hAd.symm
  set ϑ := θ.crossCorr s sbar
  have hG : opNormRect (θ.Gblk s θ.supp A) ≤ ϑ := by
    have := le_ciSup (f := fun U : θ.calU sbar ↦ opNormRect (θ.Gblk s θ.supp (U.1 \ θ.supp)))
      (Set.finite_range _).bddAbove ⟨_, hU⟩
    simp only at this
    rwa [hUA] at this
  have hϑ0 : 0 ≤ ϑ := (opNormRect_nonneg _).trans hG
  -- the residual `αβ⋆ - β_{0,S₀}`
  set res : θ.supp → ℝ := s.α • s.betaStar θ - restr θ.supp θ.β0
  obtain ⟨⟨-, -, hhD, hhD4⟩, -, -⟩ :=
    s.identification θ g.hn g.hB g.hκ g.hδ0 g.hδ g.hD1 g.hr g.hε g.hD2
  have hβ : √(sqNorm (s.betaStar θ)) ≤ B + r := by
    have h1 := sqrt_sqNorm_add_le (s.betaStar θ - restr θ.supp θ.β0) (restr θ.supp θ.β0)
    rw [sub_add_cancel, sqNorm_restr (θ.β0_zero_off (subset_refl _))] at h1
    linarith [g.hB]
  have hres : √(sqNorm res) ≤ s.α * (B + r) + B := by
    refine (sqrt_sqNorm_sub_le _ _).trans ?_
    rw [sqrt_sqNorm_smul, abs_of_pos hα, sqNorm_restr (θ.β0_zero_off (subset_refl _))]
    have := mul_le_mul_of_nonneg_left hβ hα.le
    linarith [g.hB]
  -- `y = G_{A,S₀}res`
  set y : A → ℝ := fun j ↦ ∑ k : θ.supp, θ.G s j k * res k
  have hLy : ∑ j ∈ A, s.scoreBias θ j ^ 2 = n * sqNorm y := by
    rw [sqNorm, Finset.mul_sum, ← Finset.sum_coe_sort A]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [scoreBias, y, res, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, restr]
    rw [mul_pow, Real.sq_sqrt hn'.le]
  have hyy : sqNorm y = res ⬝ᵥ (θ.Gblk s θ.supp A *ᵥ y) := by
    have h1 : ∀ k : A, y k ^ 2 = ∑ j : θ.supp, res j * (θ.G s j k * y k) := by
      intro k
      rw [sq, show y k * y k = (∑ j : θ.supp, θ.G s k j * res j) * y k from rfl,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show θ.G s (k : Fin p) j = θ.G s j k from
        congrFun (congrFun (θ.G_transpose s) j) k]
      ring
    simp only [sqNorm, h1, dotProduct, mulVec, Truth.Gblk, submatrix_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
  have hy : √(sqNorm y) ≤ ϑ * √(sqNorm res) := by
    have h1 := abs_dot_le_opNormRect (θ.Gblk s θ.supp A) res y
    rw [← hyy, abs_of_nonneg (sqNorm_nonneg _)] at h1
    have h2 : √(sqNorm y) * √(sqNorm y) ≤ ϑ * √(sqNorm res) * √(sqNorm y) := by
      rw [Real.mul_self_sqrt (sqNorm_nonneg _)]
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (sqNorm y)) with h0 | hpos
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right h2 hpos
  have hL : √(∑ j ∈ A, s.scoreBias θ j ^ 2) / √(n : ℝ) ≤ ϑ * (s.α * (B + r) + B) := by
    rw [hLy, Real.sqrt_mul hn'.le, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hn').ne']
    exact hy.trans (mul_le_mul_of_nonneg_left hres hϑ0)
  unfold xiA osumKxi
  have k1 := mul_le_mul_of_nonneg_left hG (sq_nonneg s.α)
  have k2 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2 * s.α * s.ω * (B + r))
  have e : 2 * s.α * s.ω * (B + r) * √(∑ j ∈ A, s.scoreBias θ j ^ 2) / √(n : ℝ) =
      2 * s.α * s.ω * (B + r) * (√(∑ j ∈ A, s.scoreBias θ j ^ 2) / √(n : ℝ)) := by ring
  rw [e]
  nlinarith

end OsumCtx

end Scales

end BayesEIVR
