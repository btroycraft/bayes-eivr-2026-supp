import BayesEIVR.AppD.Phi

/-!
# A calibrated design: fixed-`n` helpers for Lemma `appF:lem:calibrated`

Paper: Appendix F (`appF:sec:regimes`), Lemma `appF:lem:calibrated` (A calibrated design),
main.tex 5792-5835.

This file proves the fixed-`n` claims of Lemma `appF:lem:calibrated` when `G_U = τ_x² I` for every
`U ∈ 𝒰`:
* `Scales.calDesignKh`, `Scales.calDesignC1`, `Scales.calDesignC2`: explicit closed-form constants
  depending only on the scales and on `B, ε₀, r`;
* `Scales.calDesign_hD_le`: `h_D ≤ K_h / n` when `G_{S₀} = τ_x² I`;
* `Scales.calDesign_a_fixed`: part (a), bounding the residual-variance ratio and the
  score-variance-to-working-curvature ratio at `g = τ_x²`;
* `Scales.calDesign_b_fixed`: part (b), proving `ϑ = 0`, `L_j = 0` for `j ∉ S₀`,
  `g⁻ = g⁺ = τ_x²`, and the lower bound `q⋆ ≥ τ_x²(1 - α)² b² / 4`.

Departures from the paper:
* The constants `K_h`, `C₁`, `C₂` for the `O(1/n)` errors are explicit closed forms defined
  unconditionally (taking the value `0` outside `0 < ε₀ ∧ 0 ≤ B ∧ 0 < r`).
-/

open Matrix

namespace BayesEIVR

namespace Scales

variable (s : Scales)

/-- Localization constant `K_h = 2(1 + ω B²) B / (ε₀ α τ_x² σ² τ_β²)` for `h_D ≤ K_h / n` in a
calibrated active block (proof of Lemma `appF:lem:calibrated`). -/
noncomputable def calDesignKh (B ε₀ : ℝ) : ℝ :=
  if 0 < ε₀ ∧ 0 ≤ B then
    2 * (1 + s.ω * B ^ 2) * B / (ε₀ * s.α * s.τx ^ 2 * s.σ ^ 2 * s.τβ ^ 2)
  else 0

/-- Constant `C₁ = {ω(2B + r) + α τ_x² r} K_h` for `|R/v(β⋆) - 1| ≤ C₁ / n` in Lemma
`appF:lem:calibrated`(a). -/
noncomputable def calDesignC1 (B ε₀ r : ℝ) : ℝ :=
  if 0 < ε₀ ∧ 0 ≤ B ∧ 0 < r then
    (s.ω * (2 * B + r) + s.α * s.τx ^ 2 * r) * s.calDesignKh B ε₀
  else 0

/-- Constant `C₂ = 2(ω/τ_x²)(1 + α⁻¹) C₁` for the `O(1/n)` error in the variance-to-curvature ratio
in Lemma `appF:lem:calibrated`(a). -/
noncomputable def calDesignC2 (B ε₀ r : ℝ) : ℝ :=
  2 * (s.ω / s.τx ^ 2) * (1 + s.α⁻¹) * s.calDesignC1 B ε₀ r

lemma calDesignKh_nonneg (B ε₀ : ℝ) : 0 ≤ s.calDesignKh B ε₀ := by
  unfold calDesignKh
  split_ifs with h
  · obtain ⟨hε, hB⟩ := h
    have := s.ω_pos; have := s.α_pos; have := s.τx_pos; have := s.σ_pos; have := s.τβ_pos
    positivity
  · exact le_rfl

lemma calDesignC1_nonneg (B ε₀ r : ℝ) : 0 ≤ s.calDesignC1 B ε₀ r := by
  unfold calDesignC1
  split_ifs with h
  · obtain ⟨hε, hB, hr⟩ := h
    have := s.ω_pos; have := s.α_pos; have := s.τx_pos; have := s.calDesignKh_nonneg B ε₀
    positivity
  · exact le_rfl

lemma calDesignC2_nonneg (B ε₀ r : ℝ) : 0 ≤ s.calDesignC2 B ε₀ r := by
  unfold calDesignC2
  have := s.ω_pos; have := s.α_pos; have := s.τx_pos; have := s.calDesignC1_nonneg B ε₀ r
  positivity

/-- In a calibrated active block `G_{S₀} = τ_x² I`, the calibration error and mismatch quadratic
vanish, and `h_D ≤ calDesignKh / n`. -/
lemma calDesign_hD_le {n p : ℕ} (θ : Truth n p) (hn : 0 < n) {B κ δ ε₀ r : ℝ}
    (hB : √(sqNorm θ.β0) ≤ B) (hε : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r)
    (hGS : θ.Gblk s θ.supp θ.supp = s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ)) :
    s.calErr θ = 0 ∧ θ.QU s θ.supp (s.betaStar θ) = 0 ∧
      s.hD θ B κ δ r ≤ s.calDesignKh B ε₀ / n := by
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  have hAU : θ.AU s θ.supp = 0 := by
    unfold Truth.AU; rw [hGS, sub_self]
  have hcal0 : s.calErr θ = 0 := by
    unfold calErr
    rw [hAU, zero_mulVec, show sqNorm (0 : θ.supp → ℝ) = 0 by simp [sqNorm], Real.sqrt_zero]
  have hQ0 : θ.QU s θ.supp (s.betaStar θ) = 0 := by
    unfold Truth.QU
    rw [hGS, sub_self, zero_mulVec, dotProduct_zero]
  refine ⟨hcal0, hQ0, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hω := s.ω_pos; have hα := s.α_pos; have hτ := s.τx_pos
  have hσ := s.σ_pos; have hτβ := s.τβ_pos
  have hlam : 0 < ε₀ * (s.α * s.τx ^ 2) / (2 * (1 + s.ω * B ^ 2)) := by positivity
  have h1 : s.hD θ B κ δ r = (B / (n * s.σ ^ 2 * s.τβ ^ 2)) / s.lamD θ B κ δ r := by
    unfold hD; rw [hcal0, mul_zero, zero_add]
  rw [h1]
  have hle := div_le_div_of_nonneg_left (by positivity : 0 ≤ B / (n * s.σ ^ 2 * s.τβ ^ 2))
    hlam hD2.2.1
  refine hle.trans_eq ?_
  unfold calDesignKh
  rw [ite_eq_left ⟨hε, hB0⟩]
  field_simp [hε.ne', hα.ne', hτ.ne', hσ.ne', hτβ.ne', hn'.ne']

/-- Lemma `appF:lem:calibrated`(a) at a fixed `n ≥ 1`: in a calibrated active block
`G_{S₀} = τ_x² I`, with `R = 1 + αω‖β⋆‖² + q⋆`, `e = R / v(β⋆) - 1`, we have `|e| ≤ C₁ / n`; and
when `ω |e| / (α τ_x²) ≤ ½`, the score-variance-to-working-curvature ratio at `g = τ_x²` differs
from `1 - α(1 - α)ω‖β⋆‖² / v(β⋆)` by at most `C₂ / n`. -/
lemma calDesign_a_fixed {n p sbar : ℕ} (θ : Truth n p) (hn : 0 < n) {B κ δ ε₀ r : ℝ}
    (hB : √(sqNorm θ.β0) ≤ B) (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hr : s.RadiusCond B r) (hε : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r)
    (hGS : θ.Gblk s θ.supp θ.supp = s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ)) :
    |(1 + s.α * s.ω * sqNorm (s.betaStar θ) + s.qStar θ) / s.v (s.betaStar θ) - 1| ≤
        s.calDesignC1 B ε₀ r / n ∧
      (s.ω * (s.calDesignC1 B ε₀ r / n) / (s.α * s.τx ^ 2) ≤ 1 / 2 →
        |(s.α * s.ω * (1 + s.α * s.ω * sqNorm (s.betaStar θ) + s.qStar θ) +
            s.α ^ 2 * (1 + s.α * s.ω * sqNorm (s.betaStar θ)) * s.τx ^ 2) /
          (s.v (s.betaStar θ) * (s.α ^ 2 * s.τx ^ 2 + s.α * s.ω) +
            s.ω * ((1 - s.α) * s.ω * sqNorm (s.betaStar θ) - s.qStar θ)) -
          (1 - s.α * (1 - s.α) * s.ω * sqNorm (s.betaStar θ) / s.v (s.betaStar θ))| ≤
          s.calDesignC2 B ε₀ r / n) := by
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  have hr0 : 0 < r := hr.1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hω := s.ω_pos; have hα := s.α_pos; have hα1 := s.α_lt_one; have hτ := s.τx_pos
  obtain ⟨-, hQ0, hhD_le⟩ := s.calDesign_hD_le θ hn hB hε hD2 hGS
  obtain ⟨⟨-, -, hdist, hDr⟩, -, -⟩ := s.identification θ hn hB hκ hδ0 hδ hD1 hr hε hD2
  obtain ⟨hR1, hR2⟩ := s.identities_a θ hn
  set R := 1 + s.α * s.ω * sqNorm (s.betaStar θ) + s.qStar θ
  set v := s.v (s.betaStar θ)
  set e := R / v - 1
  have hv1 : 1 ≤ v := s.one_le_v _
  have hv0 : 0 < v := s.v_pos _
  have hReq : R = s.v θ.β0 + s.α * s.τx ^ 2 * sqNorm (s.betaStar θ - restr θ.supp θ.β0) := by
    have : R = s.v θ.β0 + s.α * s.τx ^ 2 * sqNorm (s.betaStar θ - restr θ.supp θ.β0) +
        θ.QU s θ.supp (s.betaStar θ) := by rw [← hR1, hR2]
    rw [this, hQ0, add_zero]
  set x := √(sqNorm θ.β0)
  set y := √(sqNorm (s.betaStar θ))
  set d := √(sqNorm (s.betaStar θ - restr θ.supp θ.β0))
  have hx_eq : √(sqNorm (restr θ.supp θ.β0)) = x := by
    rw [sqNorm_restr (θ.β0_zero_off subset_rfl)]
  have hxy_abs : |x - y| ≤ d := by
    have h1 : y ≤ x + d := by
      have := sqrt_sqNorm_add_le (restr θ.supp θ.β0) (s.betaStar θ - restr θ.supp θ.β0)
      rw [add_sub_cancel, hx_eq] at this; exact this
    have h2 : x ≤ y + d := by
      have := sqrt_sqNorm_add_le (s.betaStar θ) (restr θ.supp θ.β0 - s.betaStar θ)
      rw [add_sub_cancel, hx_eq, Scales.sqNorm_sub_comm'] at this; exact this
    rw [abs_le]; constructor <;> linarith
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hhD0 : 0 ≤ s.hD θ B κ δ r := hd0.trans hdist
  have hxy_sum : x + y ≤ 2 * B + r := by
    have h1 : y ≤ x + d := by
      have := sqrt_sqNorm_add_le (restr θ.supp θ.β0) (s.betaStar θ - restr θ.supp θ.β0)
      rw [add_sub_cancel, hx_eq] at this; exact this
    linarith
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hsq_diff : |sqNorm θ.β0 - sqNorm (s.betaStar θ)| ≤ s.hD θ B κ δ r * (2 * B + r) := by
    have heq : sqNorm θ.β0 - sqNorm (s.betaStar θ) = (x - y) * (x + y) := by
      have hx2 : x ^ 2 = sqNorm θ.β0 := Real.sq_sqrt (sqNorm_nonneg _)
      have hy2 : y ^ 2 = sqNorm (s.betaStar θ) := Real.sq_sqrt (sqNorm_nonneg _)
      nlinarith
    rw [heq, abs_mul, abs_of_nonneg (add_nonneg hx0 hy0)]
    exact mul_le_mul (hxy_abs.trans hdist) hxy_sum (add_nonneg hx0 hy0) hhD0
  have hd2_le : sqNorm (s.betaStar θ - restr θ.supp θ.β0) ≤ r * s.hD θ B κ δ r := by
    have h1 : sqNorm (s.betaStar θ - restr θ.supp θ.β0) = d ^ 2 :=
      (Real.sq_sqrt (sqNorm_nonneg _)).symm
    rw [h1]
    have h2 : d ^ 2 ≤ s.hD θ B κ δ r ^ 2 := pow_le_pow_left₀ hd0 hdist 2
    nlinarith
  have hRv : |R - v| ≤ s.calDesignC1 B ε₀ r / n := by
    have hsplit : R - v = s.ω * (sqNorm θ.β0 - sqNorm (s.betaStar θ)) +
        s.α * s.τx ^ 2 * sqNorm (s.betaStar θ - restr θ.supp θ.β0) := by
      rw [hReq]; unfold v Scales.v; ring
    rw [hsplit]
    have h1 : |s.ω * (sqNorm θ.β0 - sqNorm (s.betaStar θ))| ≤
        s.ω * (s.hD θ B κ δ r * (2 * B + r)) := by
      rw [abs_mul, abs_of_pos hω]
      exact mul_le_mul_of_nonneg_left hsq_diff hω.le
    have h2 : |s.α * s.τx ^ 2 * sqNorm (s.betaStar θ - restr θ.supp θ.β0)| ≤
        s.α * s.τx ^ 2 * (r * s.hD θ B κ δ r) := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (sqNorm_nonneg _))]
      exact mul_le_mul_of_nonneg_left hd2_le (by positivity)
    have h3 : (s.ω * (2 * B + r) + s.α * s.τx ^ 2 * r) * s.hD θ B κ δ r ≤
        s.calDesignC1 B ε₀ r / n := by
      unfold calDesignC1
      rw [ite_eq_left ⟨hε, hB0, hr0⟩, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hhD_le (by positivity)
    calc |s.ω * (sqNorm θ.β0 - sqNorm (s.betaStar θ)) +
          s.α * s.τx ^ 2 * sqNorm (s.betaStar θ - restr θ.supp θ.β0)|
        ≤ |s.ω * (sqNorm θ.β0 - sqNorm (s.betaStar θ))| +
          |s.α * s.τx ^ 2 * sqNorm (s.betaStar θ - restr θ.supp θ.β0)| := abs_add_le _ _
      _ ≤ (s.ω * (2 * B + r) + s.α * s.τx ^ 2 * r) * s.hD θ B κ δ r := by linarith
      _ ≤ s.calDesignC1 B ε₀ r / n := h3
  have he_le : |e| ≤ s.calDesignC1 B ε₀ r / n := by
    have heq : e = (R - v) / v := by simp only [e]; rw [sub_div, div_self hv0.ne']
    rw [heq, abs_div, abs_of_pos hv0]
    exact (div_le_self (abs_nonneg _) hv1).trans hRv
  refine ⟨he_le, fun hhalf ↦ ?_⟩
  have hid : s.α ^ 2 * s.τx ^ 2 + s.α * s.ω = s.α * s.τx ^ 2 := by
    obtain ⟨h1, h2, -⟩ := s.identities
    linarith
  set b2 := sqNorm (s.betaStar θ)
  set u := s.α * (1 - s.α) * s.ω * b2 / v
  have hq_eq : s.qStar θ = v * e + (1 - s.α) * s.ω * b2 := by
    have hR_eq : R = v * (1 + e) := by simp only [e]; field_simp [hv0.ne']; ring
    have hv_eq : v = 1 + s.ω * b2 := rfl
    have : 1 + s.α * s.ω * b2 + s.qStar θ = v * (1 + e) := hR_eq
    linarith
  have hden_ge : 1 / 2 ≤ 1 - s.ω * e / (s.α * s.τx ^ 2) := by
    have h1 : s.ω * e / (s.α * s.τx ^ 2) ≤ s.ω * |e| / (s.α * s.τx ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self e) hω.le) (by positivity)
    have h2 : s.ω * |e| / (s.α * s.τx ^ 2) ≤ s.ω * (s.calDesignC1 B ε₀ r / n) / (s.α * s.τx ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he_le hω.le) (by positivity)
    linarith
  have hden_pos : 0 < 1 - s.ω * e / (s.α * s.τx ^ 2) := by linarith
  have hdiff_eq :
      (s.α * s.ω * (1 + s.α * s.ω * b2 + s.qStar θ) + s.α ^ 2 * (1 + s.α * s.ω * b2) * s.τx ^ 2) /
        (v * (s.α ^ 2 * s.τx ^ 2 + s.α * s.ω) + s.ω * ((1 - s.α) * s.ω * b2 - s.qStar θ)) -
        (1 - u) =
      (s.ω / s.τx ^ 2) * (1 + (1 - u) / s.α) * e / (1 - s.ω * e / (s.α * s.τx ^ 2)) := by
    rw [hq_eq, hid]
    have hv_eq : v = 1 + s.ω * b2 := rfl
    have h1 : v * (s.α * s.τx ^ 2) + s.ω * ((1 - s.α) * s.ω * b2 - (v * e + (1 - s.α) * s.ω * b2)) =
        s.α * s.τx ^ 2 * v * (1 - s.ω * e / (s.α * s.τx ^ 2)) := by
      field_simp [hα.ne', hτ.ne']; ring
    have h2 : s.α * s.ω * (1 + s.α * s.ω * b2 + (v * e + (1 - s.α) * s.ω * b2)) +
        s.α ^ 2 * (1 + s.α * s.ω * b2) * s.τx ^ 2 =
        s.α * s.τx ^ 2 * v * (1 - u + s.ω * e / s.τx ^ 2) := by
      have hu_mul : s.α * s.τx ^ 2 * v * (1 - u + s.ω * e / s.τx ^ 2) =
          s.α * s.τx ^ 2 * v - s.α ^ 2 * s.τx ^ 2 * (1 - s.α) * s.ω * b2 +
            s.α * s.ω * v * e := by
        simp only [u]; field_simp [hv0.ne', hτ.ne']
      rw [hu_mul, hv_eq]
      linear_combination (1 + s.ω * b2) * hid
    rw [h1, h2, mul_div_mul_left _ _ (by positivity : s.α * s.τx ^ 2 * v ≠ 0)]
    have hsub_ne : s.τx ^ 2 * s.α - s.ω * e ≠ 0 := by
      have h1' : s.ω * e / (s.α * s.τx ^ 2) < 1 := by linarith only [hden_pos]
      have h2' := (div_lt_one (by positivity : 0 < s.α * s.τx ^ 2)).1 h1'
      linarith only [h2']
    field_simp [hden_pos.ne', hα.ne', hτ.ne', hsub_ne]
    ring
  rw [hdiff_eq, abs_div, abs_of_pos hden_pos]
  have h1α : 0 ≤ 1 - s.α := by linarith only [hα1]
  have hb20 : 0 ≤ b2 := sqNorm_nonneg _
  have hu0 : 0 ≤ u := by simp only [u]; positivity
  have hu1 : u ≤ 1 := by
    simp only [u]
    rw [div_le_one hv0]
    have hwb : s.ω * b2 ≤ v := by change s.ω * b2 ≤ 1 + s.ω * b2; linarith
    have hαprod : s.α * (1 - s.α) ≤ 1 := by nlinarith only [hα, hα1]
    have hwb0 : 0 ≤ s.ω * b2 := mul_nonneg hω.le hb20
    nlinarith only [hαprod, hwb, hwb0]
  have h1u : 0 ≤ 1 - u := by linarith
  have hfac : 0 ≤ s.ω / s.τx ^ 2 * (1 + (1 - u) / s.α) := by positivity
  rw [abs_mul, abs_of_nonneg hfac]
  have hfac_le : s.ω / s.τx ^ 2 * (1 + (1 - u) / s.α) ≤ s.ω / s.τx ^ 2 * (1 + s.α⁻¹) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (1 - u) / s.α ≤ 1 / s.α := div_le_div_of_nonneg_right (by linarith) hα.le
    rw [one_div] at this; linarith
  calc s.ω / s.τx ^ 2 * (1 + (1 - u) / s.α) * |e| / (1 - s.ω * e / (s.α * s.τx ^ 2))
      ≤ s.ω / s.τx ^ 2 * (1 + s.α⁻¹) * (s.calDesignC1 B ε₀ r / n) / (1 / 2) :=
        div_le_div₀ (by have := s.calDesignC1_nonneg B ε₀ r; positivity)
          (mul_le_mul hfac_le he_le (abs_nonneg _) (by positivity)) (by norm_num) hden_ge
    _ = s.calDesignC2 B ε₀ r / n := by unfold calDesignC2; ring

/-- Lemma `appF:lem:calibrated`(b) at a fixed `n ≥ 1`: if `G_U = τ_x² I` for every `U ∈ 𝒰` and
`1 ≤ |S₀| ≤ s̄ < p`, then `ϑ = 0`, `L_j = 0` for all `j ∉ S₀`, `g⁻ = g⁺ = τ_x²`, and if
`‖β₀‖ ≥ b > 0` with `α h_D ≤ (1 - α) b / 2` then `q⋆ ≥ τ_x²(1 - α)² b² / 4`. -/
lemma calDesign_b_fixed {n p sbar : ℕ} (θ : Truth n p) (hn : 0 < n) (hs0 : 1 ≤ θ.supp.card)
    (hss : θ.supp.card ≤ sbar) (hsp : sbar < p) {B κ δ ε₀ r b : ℝ}
    (hB : √(sqNorm θ.β0) ≤ B) (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hr : s.RadiusCond B r) (hε : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r)
    (hG : ∀ U ∈ θ.calU sbar, θ.Gblk s U U = s.τx ^ 2 • (1 : Matrix U U ℝ))
    (hb : 0 < b) (hβb : b ≤ √(sqNorm θ.β0))
    (hhD : s.α * s.hD θ B κ δ r ≤ (1 - s.α) * b / 2) :
    θ.crossCorr s sbar = 0 ∧
      (∀ j ∉ θ.supp, s.scoreBias θ j = 0) ∧
      θ.gMinus s sbar = s.τx ^ 2 ∧
      θ.gPlus s sbar = s.τx ^ 2 ∧
      s.τx ^ 2 * (1 - s.α) ^ 2 * b ^ 2 / 4 ≤ s.qStar θ := by
  have hGoff : ∀ U ∈ θ.calU sbar, ∀ i ∈ U, ∀ j ∈ U, i ≠ j → θ.G s i j = 0 := by
    intro U hU i hi j hj hij
    have h := congrFun (congrFun (hG U hU) ⟨i, hi⟩) ⟨j, hj⟩
    simp only [Truth.Gblk, submatrix_apply, Matrix.smul_apply, smul_eq_mul] at h
    have hne : (⟨i, hi⟩ : U) ≠ ⟨j, hj⟩ := fun he ↦ hij (congrArg Subtype.val he)
    rw [one_apply_ne hne, mul_zero] at h
    exact h
  -- `ϑ = 0`
  have hϑ : θ.crossCorr s sbar = 0 := by
    refine le_antisymm ?_ (Real.iSup_nonneg fun _ ↦ opNormRect_nonneg _)
    refine Real.iSup_le (fun U ↦ opNormRect_le _ le_rfl fun x y _ _ ↦ ?_) le_rfl
    have h0 : θ.Gblk s θ.supp (U.1 \ θ.supp) = 0 := by
      ext i j
      have hUS := (Truth.mem_calU.1 U.2).1
      have hiU : (i : Fin p) ∈ U.1 := hUS i.2
      have hjU : (j : Fin p) ∈ U.1 := (Finset.mem_sdiff.1 j.2).1
      have hne : (i : Fin p) ≠ j := fun h ↦ (Finset.mem_sdiff.1 j.2).2 (h ▸ i.2)
      exact hGoff U.1 U.2 i hiU j hjU hne
    rw [h0, zero_mulVec, dotProduct_zero, abs_zero]
  -- `L_j = 0` for `j ∉ S₀`
  have hL : ∀ j ∉ θ.supp, s.scoreBias θ j = 0 := by
    intro j hj
    set U := insert j θ.supp
    have hU : U ∈ θ.calU sbar := by
      refine Truth.mem_calU.2 ⟨Finset.subset_insert j θ.supp, ?_⟩
      have hdiff : U \ θ.supp = {j} := by
        ext k; simp only [U, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hk, hk'⟩
          · rfl
          · exact absurd hk hk'
        · rintro rfl; exact ⟨Or.inl rfl, hj⟩
      rw [hdiff, Finset.card_singleton]; omega
    unfold scoreBias
    have hsum : ∑ k : θ.supp, θ.G s j k * (s.α * s.betaStar θ k - θ.β0 k) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : j ≠ k := fun h ↦ hj (h ▸ k.2)
      rw [hGoff U hU j (Finset.mem_insert_self j _) k (Finset.mem_insert_of_mem k.2) hne, zero_mul]
    rw [hsum, mul_zero]
  -- `g⁻ = g⁺ = τ_x²`
  have hRay : ∀ x ∈ θ.inactiveRayleigh s sbar, x = s.τx ^ 2 := by
    classical
    rintro x ⟨v, hv0, hv, hc, rfl⟩
    set A := Finset.univ.filter (v · ≠ 0)
    have hU : θ.supp ∪ A ∈ θ.calU sbar := by
      refine Truth.mem_calU.2 ⟨Finset.subset_union_left, le_trans (Finset.card_le_card ?_) hc⟩
      intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_union] at hk
      exact hk.1.resolve_left hk.2
    have hoff : ∀ j ∉ θ.supp ∪ A, v j = 0 := by
      intro j hj; by_contra h
      exact hj (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩))
    have hq := (quad_restr (θ.G s) hoff).symm
    have hsq := sqNorm_restr hoff
    rw [show (θ.G s).submatrix Subtype.val Subtype.val =
        θ.Gblk s (θ.supp ∪ A) (θ.supp ∪ A) from rfl,
      hG _ hU, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← sqNorm_eq_dot, hsq] at hq
    rw [hq, mul_div_cancel_right₀ _ (sqNorm_pos hv0).ne']
  have hne := θ.inactiveRayleigh_nonempty s (hs0.trans hss) (lt_of_le_of_lt hss hsp)
  have hgM : θ.gMinus s sbar = s.τx ^ 2 := by
    refine le_antisymm ?_ (le_csInf hne fun x hx ↦ (hRay x hx).ge)
    obtain ⟨x, hx⟩ := hne
    exact (csInf_le (θ.inactiveRayleigh_bddBelow s sbar) hx).trans (hRay x hx).le
  have hgP : θ.gPlus s sbar = s.τx ^ 2 := by
    refine le_antisymm (csSup_le hne fun x hx ↦ (hRay x hx).le) ?_
    obtain ⟨x, hx⟩ := hne
    exact (hRay x hx).ge.trans (le_csSup (θ.inactiveRayleigh_bddAbove s sbar) hx)
  -- `q⋆ ≥ τ_x² (1 - α)² b² / 4`
  have hq : s.τx ^ 2 * (1 - s.α) ^ 2 * b ^ 2 / 4 ≤ s.qStar θ := by
    obtain ⟨⟨-, -, hdist, -⟩, -, -⟩ := s.identification θ hn hB hκ hδ0 hδ hD1 hr hε hD2
    have hGS := hG _ (θ.supp_mem_calU sbar)
    have hq_eq : s.qStar θ = s.τx ^ 2 * sqNorm (restr θ.supp θ.β0 - s.α • s.betaStar θ) := by
      unfold qStar
      rw [hGS, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← sqNorm_eq_dot]
    have hsplit : (1 - s.α) • restr θ.supp θ.β0 =
        (restr θ.supp θ.β0 - s.α • s.betaStar θ) +
          s.α • (s.betaStar θ - restr θ.supp θ.β0) := by
      funext k; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    have htri := sqrt_sqNorm_add_le (restr θ.supp θ.β0 - s.α • s.betaStar θ)
      (s.α • (s.betaStar θ - restr θ.supp θ.β0))
    rw [← hsplit, sqrt_sqNorm_smul, sqrt_sqNorm_smul, abs_of_pos (by linarith [s.α_lt_one]),
      abs_of_pos s.α_pos, sqNorm_restr (θ.β0_zero_off subset_rfl)] at htri
    have h1 : (1 - s.α) * b / 2 ≤ √(sqNorm (restr θ.supp θ.β0 - s.α • s.betaStar θ)) := by
      have ha : (1 - s.α) * b ≤ (1 - s.α) * √(sqNorm θ.β0) :=
        mul_le_mul_of_nonneg_left hβb (by linarith [s.α_lt_one])
      have hb' : s.α * √(sqNorm (s.betaStar θ - restr θ.supp θ.β0)) ≤ s.α * s.hD θ B κ δ r :=
        mul_le_mul_of_nonneg_left hdist s.α_pos.le
      linarith
    have h1α : 0 < 1 - s.α := by linarith [s.α_lt_one]
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [Real.sq_sqrt (sqNorm_nonneg _)] at hsq
    rw [hq_eq]
    have hτ2 : 0 ≤ s.τx ^ 2 := sq_nonneg _
    have h2 := mul_le_mul_of_nonneg_left hsq hτ2
    linarith [show s.τx ^ 2 * ((1 - s.α) * b / 2) ^ 2 =
      s.τx ^ 2 * (1 - s.α) ^ 2 * b ^ 2 / 4 by ring]
  exact ⟨hϑ, hL, hgM, hgP, hq⟩

end Scales

end BayesEIVR
