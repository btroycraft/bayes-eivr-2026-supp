import BayesEIVR.AppA.NestedAux3

/-!
# Tools for the relative nested bound, IV: moments of the core

Paper: Appendix A, proof of Theorem `appA:thm:nested`, the paragraph "We now bound the moments of
the core" (parts (a)-(c)) and the bound `appA:eq:W` on the mean-score correction.

With `h = b' - b̂_{S'}` under the core measure `ν_c`, `core_moments` bounds `E‖h‖²`,
`E[(uᵀh)²]` (the operator norm of `E[hhᵀ]`) and `E‖h‖³` through the Brascamp–Lieb bounds and
the mean identity; `core_score` bounds the difference between the mean score
`z = E_{ν_c}[s(b')]` and `ŝ = s(b̂_{S'})`, tested against a vector `y` of the added block.
-/

open MeasureTheory Set Matrix

namespace BayesEIVR

attribute [local fun_prop] Continuous.dotProduct Continuous.matrix_mulVec

namespace Scales

variable {s : Scales} {n p : ℕ} {D : Data n p} {S' S : Finset (Fin p)}
  {c : S' → ℝ} {r lm lp M3 M4 Bbar Cy Θ : ℝ} {bh : S' → ℝ}

/-- `δ̄ = 2|S'|/(nλ₋)`, a bound on the trace of the covariance bound of the core. -/
noncomputable def delta2 (n k' : ℕ) (lm : ℝ) : ℝ := 2 * (k' : ℝ) / (n * lm)

/-- `μ̄`, the bound on the mean displacement of the core. -/
noncomputable def muBar (n k' : ℕ) (lm lp M3 r₁ : ℝ) : ℝ :=
  2 / lm * (M3 * delta2 n k' lm + NestedHyp.Tbd n k' lm lp r₁ / n)

/-- `κ̄`, the bound on `|κ_{S'}(b̂_{S'})|`. -/
noncomputable def kapBar (s : Scales) (Bbar Cy : ℝ) : ℝ :=
  s.ω * (1 + Cy) + (1 + s.ω * Bbar ^ 2) / (s.σ ^ 2 * s.τβ ^ 2)

/-- `C₃`, the bound on `‖Q₃‖_op`: a polynomial in `λ₊`, `B̄`, `C_y`, `ω` and `(σ²τ_β²)⁻¹`. -/
noncomputable def nestC3 (s : Scales) (lp Bbar Cy : ℝ) : ℝ :=
  2 * s.ω * (3 * s.ω + 3 * kapBar s Bbar Cy + 6 * (1 + s.ω * Bbar ^ 2) / (s.σ ^ 2 * s.τβ ^ 2)
    + 3 * ((1 + s.ω * Bbar ^ 2) * lp + kapBar s Bbar Cy)
    + (8 * s.ω ^ 2 + 12 * s.ω / (s.σ ^ 2 * s.τβ ^ 2)) * Bbar ^ 2)

namespace NestedHyp

variable (H : s.NestedHyp D S' S c r lm lp M3 M4 Bbar Cy Θ bh)
include H

/-- Parts (b) and (c) of the log-concave fact for the core measure, centered at its mean `m`:
`E[(uᵀ(b' - m))²] ≤ 2‖u‖²/(nλ₋)`, `E‖b' - m‖² ≤ δ̄` and `E‖b' - m‖³ ≤ 5 δ̄^{3/2}`. -/
lemma core_bl (hn : 0 < n) (h : S' ⊆ S) (hlm : 0 < lm) (hM3 : 0 ≤ M3)
    (hS' : 1 ≤ S'.card) {r₁ : ℝ} (hr₁0 : 0 < r₁)
    (hr₁ : r₁ ≤ r / 3) (hε : M3 * r₁ ≤ lm / 2) :
    (∀ u : S' → ℝ, lcMean (eball bh r₁) (s.Vc D S')
        (fun x ↦ (u ⬝ᵥ (x - lcMeanVec (eball bh r₁) (s.Vc D S'))) ^ 2)
          ≤ 2 / (n * lm) * sqNorm u) ∧
    lcMean (eball bh r₁) (s.Vc D S')
        (fun x ↦ sqNorm (x - lcMeanVec (eball bh r₁) (s.Vc D S'))) ≤ delta2 n S'.card lm ∧
    lcMean (eball bh r₁) (s.Vc D S')
        (fun x ↦ √(sqNorm (x - lcMeanVec (eball bh r₁) (s.Vc D S'))) ^ 3)
          ≤ 5 * (delta2 n S'.card lm * √(delta2 n S'.card lm)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < r := by linarith
  set K := eball bh r₁ with hKdef
  set V := s.Vc D S' with hVdef
  set A := s.hess D S' bh with hAdef
  set k := S'.card with hk
  set δ := delta2 n k lm with hδ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hS'
  have hδ0 : 0 < δ := by rw [hδ, delta2]; positivity
  have hK : IsCompact K := isCompact_eball bh r₁
  have hKc : Convex ℝ K := convex_eball bh r₁
  have hK0 : 0 < volume K := volume_eball_pos bh hr₁0
  have hV2 : ContDiff ℝ 2 V := (s.contDiff_Vc D S' hn).of_le le_top
  have hbh0 : √(sqNorm (bh - bh)) ≤ r / 2 := by simp [sqNorm]; linarith
  have hAb := fun u ↦ H.hess_S' hn h hbh0 u
  have hAT : Aᵀ = A := s.hess_transpose D S' bh
  set A2 : Matrix S' S' ℝ := ((n : ℝ) / 2) • A with hA2def
  have hA2T : A2ᵀ = A2 := by rw [hA2def, transpose_smul, hAT]
  have hA2low : ∀ x : S' → ℝ, (n * lm / 2) * sqNorm x ≤ x ⬝ᵥ A2 *ᵥ x := by
    intro x
    simp only [hA2def, smul_mulVec, dotProduct_smul, smul_eq_mul]
    nlinarith [(hAb x).1]
  have hμ2 : (0 : ℝ) < n * lm / 2 := by positivity
  have hA2 : A2.PosDef := (posDef_iff_quad hA2T).mpr fun x hx ↦
    lt_of_lt_of_le (mul_pos hμ2 (sqNorm_pos hx)) (hA2low x)
  have hVA : ∀ x ∈ K, ∀ u, u ⬝ᵥ A2 *ᵥ u ≤ iteratedFDeriv ℝ 2 V x ![u, u] := by
    intro x hx u
    rw [hVdef, s.iteratedFDeriv_two_Vc D S' hn]
    have h1 := H.core_hess_lower hn h hlm hM3 hr₁0.le (by linarith) hx u
    have h2 : M3 * r₁ / lm ≤ 1 / 2 := by rw [div_le_iff₀ hlm]; linarith
    have h3 : 0 ≤ u ⬝ᵥ (A *ᵥ u) := (mul_nonneg hlm.le (sqNorm_nonneg u)).trans (hAb u).1
    simp only [hA2def, smul_mulVec, dotProduct_smul, smul_eq_mul]
    change (n : ℝ) / 2 * (u ⬝ᵥ A *ᵥ u) ≤ n * (u ⬝ᵥ (s.hess D S' x *ᵥ u))
    have h4 : 1 / 2 * (u ⬝ᵥ (A *ᵥ u)) ≤ u ⬝ᵥ (s.hess D S' x *ᵥ u) := by nlinarith
    nlinarith
  have hdet : IsUnit A2.det := hA2.det_pos.ne'.isUnit
  obtain ⟨htr0, htr, -⟩ := trace_inv_bounds hA2 hμ2 hA2low
  have htr' : A2⁻¹.trace ≤ δ := by
    rw [Fintype.card_coe] at htr
    have e : (k : ℝ) / (n * lm / 2) = δ := by rw [hδ, delta2]; field_simp
    linarith
  refine ⟨fun u ↦ ?_, (brascamp_lieb_sqNorm hK hKc hK0 hV2 hA2 hVA).trans htr', ?_⟩
  · have h1 := brascamp_lieb_cov hK hKc hK0 hV2 hA2 hVA u
    have h2 := quad_inv_le hμ2 hA2low hdet u
    have e : sqNorm u / (n * lm / 2) = 2 / (n * lm) * sqNorm u := by field_simp
    linarith
  · have h1 := brascamp_lieb_moment_three hK hKc hK0 hV2 hA2 hVA
    have h2 : A2⁻¹.trace ^ (3 / 2 : ℝ) ≤ δ ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow htr0 htr' (by norm_num)
    have h4 : δ ^ (3 / 2 : ℝ) = δ * √δ := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hδ0, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have h5 : (5 : ℝ) ^ (3 / 4 : ℝ) ≤ 5 := by
      have := Real.rpow_le_rpow_of_exponent_le (x := (5 : ℝ)) (by norm_num)
        (show (3 / 4 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    calc _ ≤ (5 : ℝ) ^ (3 / 4 : ℝ) * A2⁻¹.trace ^ (3 / 2 : ℝ) := h1
      _ ≤ 5 * δ ^ (3 / 2 : ℝ) :=
          mul_le_mul h5 h2 (Real.rpow_nonneg htr0 _) (by norm_num)
      _ = _ := by rw [h4]

omit H in
/-- The mean of `b' - b̂_{S'}` under the core measure, tested against `u`. -/
lemma core_mean_dot (hn : 0 < n) {r₁ : ℝ} (hr₁0 : 0 < r₁) (u : S' → ℝ) :
    lcMean (eball bh r₁) (s.Vc D S') (fun x ↦ u ⬝ᵥ (x - bh))
      = u ⬝ᵥ (lcMeanVec (eball bh r₁) (s.Vc D S') - bh) := by
  have hK : IsCompact (eball bh r₁) := isCompact_eball bh r₁
  have hK0 : 0 < volume (eball bh r₁) := volume_eball_pos bh hr₁0
  have hVc : Continuous (s.Vc D S') := s.continuous_Vc D S' hn
  have e : (fun x : S' → ℝ ↦ u ⬝ᵥ (x - bh)) = fun x ↦ (u ⬝ᵥ x) - u ⬝ᵥ bh := by
    funext x; rw [dotProduct_sub]
  rw [e, lcMean_sub hK hK0 hVc (by fun_prop) continuous_const, lcMean_dot hK hVc,
    lcMean_const hK hK0 hVc, dotProduct_sub]

/-- `E‖h‖² ≤ 2δ̄ + 2‖μ‖²` for `h = b' - b̂_{S'}` with mean `μ`. -/
lemma core_m2_mean (hn : 0 < n) (h : S' ⊆ S) (hlm : 0 < lm) (hM3 : 0 ≤ M3)
    (hS' : 1 ≤ S'.card) {r₁ : ℝ} (hr₁0 : 0 < r₁) (hr₁ : r₁ ≤ r / 3)
    (hε : M3 * r₁ ≤ lm / 2) :
    lcMean (eball bh r₁) (s.Vc D S') (fun x ↦ sqNorm (x - bh))
      ≤ 2 * delta2 n S'.card lm
        + 2 * sqNorm (lcMeanVec (eball bh r₁) (s.Vc D S') - bh) := by
  obtain ⟨-, hsq, -⟩ := H.core_bl hn h hlm hM3 hS' hr₁0 hr₁ hε
  set K := eball bh r₁ with hKdef
  set V := s.Vc D S' with hVdef
  have hK : IsCompact K := isCompact_eball bh r₁
  have hK0 : 0 < volume K := volume_eball_pos bh hr₁0
  have hVc : Continuous V := s.continuous_Vc D S' hn
  set m := lcMeanVec K V with hm
  have hdecomp : ∀ x : S' → ℝ, x - bh = (x - m) + (m - bh) := fun x ↦ by abel
  have h1 := lcMean_mono hK hVc (f := fun x ↦ sqNorm (x - bh))
    (g := fun x ↦ 2 * sqNorm (m - bh) + 2 * sqNorm (x - m) + 0 * sqNorm (x - m))
    (by fun_prop) (by fun_prop) fun x _ ↦ by
      rw [hdecomp x]; linarith [sqNorm_add_le_two (x - m) (m - bh)]
  rw [lcMean_lin hK hK0 hVc (by fun_prop) (by fun_prop)] at h1
  linarith

/-- The mean displacement of the core: `‖μ‖ ≤ μ̄` (from the mean identity `appA:eq:mean`). -/
lemma core_mean (hn : 0 < n) (h : S' ⊆ S) (hlm : 0 < lm) (hlp : 0 < lp) (hM3 : 0 ≤ M3)
    (hbh : s.IsMinimizer D S' bh) (hS' : 1 ≤ S'.card) {r₁ : ℝ} (hr₁0 : 0 < r₁)
    (hr₁ : r₁ ≤ r / 3) (hε : M3 * r₁ ≤ lm / 2) (hχ : 4 * (S'.card : ℝ) ≤ n * lp * r₁ ^ 2) :
    √(sqNorm (lcMeanVec (eball bh r₁) (s.Vc D S') - bh)) ≤ muBar n S'.card lm lp M3 r₁ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < r := by linarith
  have hm2 := H.core_m2_mean hn h hlm hM3 hS' hr₁0 hr₁ hε
  have hμdot := fun u ↦ core_mean_dot (s := s) (D := D) (bh := bh) hn hr₁0 u
  set K := eball bh r₁ with hKdef
  set V := s.Vc D S' with hVdef
  set A := s.hess D S' bh with hAdef
  set k := S'.card with hk
  set δ := delta2 n k lm with hδ
  set Tb := Tbd n k lm lp r₁ with hTb
  set μb := muBar n k lm lp M3 r₁ with hμb
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hS'
  have hδ0 : 0 < δ := by rw [hδ, delta2]; positivity
  have hTb0 : 0 ≤ Tb := Tbd_nonneg n k lm lp hr₁0.le
  have hμb0 : 0 ≤ μb := by rw [hμb, muBar]; positivity
  have hK : IsCompact K := isCompact_eball bh r₁
  have hK0 : 0 < volume K := volume_eball_pos bh hr₁0
  have hVc : Continuous V := s.continuous_Vc D S' hn
  have hbh0 : √(sqNorm (bh - bh)) ≤ r / 2 := by simp [sqNorm]; linarith
  have hAb := fun u ↦ H.hess_S' hn h hbh0 u
  set μ := lcMeanVec K V - bh with hμ
  have hxK : ∀ x ∈ K, √(sqNorm (x - bh)) ≤ r₁ := fun x hx ↦ (sqNorm_le_sq_iff hr₁0.le).mp hx
  have hμr : √(sqNorm μ) ≤ r₁ := by
    refine sqrt_sqNorm_le_of_dot hr₁0.le fun w ↦ ?_
    rw [dotProduct_comm, ← hμdot w]
    have := lcMean_abs_le hK hVc (f := fun x ↦ w ⬝ᵥ (x - bh))
      (g := fun _ ↦ r₁ * √(sqNorm w)) (by fun_prop) continuous_const fun x hx ↦ by
        have h1 := abs_dot_le w (x - bh)
        have h2 := mul_le_mul_of_nonneg_left (hxK x hx) (Real.sqrt_nonneg (sqNorm w))
        linarith
    rwa [lcMean_const hK hK0 hVc] at this
  have hgrad := s.grad_eq_zero_of_isMinimizer D S' hn hbh
  set ν := √(sqNorm μ) with hν
  have hν0 : 0 ≤ ν := Real.sqrt_nonneg _
  have hν2 : ν ^ 2 = sqNorm μ := Real.sq_sqrt (sqNorm_nonneg _)
  have hq : μ ⬝ᵥ (A *ᵥ μ) = lcMean K V (fun x ↦ (A *ᵥ μ) ⬝ᵥ (x - bh)) := by
    rw [hμdot, dotProduct_comm]
  have hT := H.core_boundary hn h hlm hlp hbh hS' hr₁0 hr₁ hχ μ
  have hR : |lcMean K V (fun x ↦ (A *ᵥ μ) ⬝ᵥ (x - bh) - s.grad D S' x ⬝ᵥ μ)|
      ≤ M3 / 2 * ν * (2 * δ + 2 * sqNorm μ) := by
    have h1 := lcMean_abs_le hK hVc
      (f := fun x ↦ (A *ᵥ μ) ⬝ᵥ (x - bh) - s.grad D S' x ⬝ᵥ μ)
      (g := fun x ↦ 0 + M3 / 2 * ν * sqNorm (x - bh) + 0 * sqNorm (x - bh))
      (((by fun_prop : Continuous fun x : S' → ℝ ↦ (A *ᵥ μ) ⬝ᵥ (x - bh))).sub
        ((s.continuous_grad D S').dotProduct continuous_const))
      (by fun_prop) fun x hx ↦ by
        have h2 := s.grad_taylor2_le D S' hn bh (x - bh) μ (M := M3) fun t ht ↦
          H.d3_S' hn h ((sqrt_sqNorm_seg_le bh (x - bh) ht).trans
            ((hxK x hx).trans (by linarith)))
        rw [add_sub_cancel, hgrad, zero_dotProduct, sub_zero,
          Real.sq_sqrt (sqNorm_nonneg _), dotProduct_comm (x - bh)] at h2
        rw [abs_sub_comm]
        linarith
    rw [lcMean_lin hK hK0 hVc (by fun_prop) (by fun_prop)] at h1
    have h3 : 0 ≤ M3 / 2 * ν := by positivity
    have h4 := mul_le_mul_of_nonneg_left hm2 h3
    linarith
  rw [lcMean_sub hK hK0 hVc (by fun_prop)
    ((s.continuous_grad D S').dotProduct continuous_const), ← hq] at hR
  have h5 : lm * ν ^ 2 ≤ μ ⬝ᵥ (A *ᵥ μ) := by rw [hν2]; exact (hAb μ).1
  have h6 : μ ⬝ᵥ (A *ᵥ μ) ≤ Tb / n * ν + M3 / 2 * ν * (2 * δ + 2 * ν ^ 2) := by
    rw [hν2]
    have := (abs_le.mp hR).2
    have := (abs_le.mp hT).2
    linarith
  have h7 : M3 * ν ≤ lm / 2 := (mul_le_mul_of_nonneg_left hμr hM3).trans hε
  rcases hν0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact hμb0
  · have h8 : lm * ν ≤ Tb / n + M3 * δ + M3 * ν * ν := by
      have e6 : Tb / n * ν + M3 / 2 * ν * (2 * δ + 2 * ν ^ 2)
          = (Tb / n + M3 * δ + M3 * ν * ν) * ν := by ring
      have e5 : lm * ν ^ 2 = lm * ν * ν := by ring
      have : lm * ν * ν ≤ (Tb / n + M3 * δ + M3 * ν * ν) * ν := by
        rw [← e6, ← e5]; exact h5.trans h6
      exact le_of_mul_le_mul_right this hpos
    have h9 : lm / 2 * ν ≤ Tb / n + M3 * δ := by
      have := mul_le_mul_of_nonneg_right h7 hν0
      linarith
    rw [hμb, muBar]
    have e : 2 / lm * (M3 * δ + Tb / n) = (Tb / n + M3 * δ) / (lm / 2) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith

/-- Moments of the core (parts (b) and (c) of the core moment bounds in the proof of
`appA:thm:nested`): bounds on `E‖h‖²`, `E[(uᵀh)²]` and `E‖h‖³` for `h = b' - b̂_{S'}`. -/
lemma core_moments (hn : 0 < n) (h : S' ⊆ S) (hlm : 0 < lm) (hlp : 0 < lp) (hM3 : 0 ≤ M3)
    (hbh : s.IsMinimizer D S' bh) (hS' : 1 ≤ S'.card) {r₁ : ℝ} (hr₁0 : 0 < r₁)
    (hr₁ : r₁ ≤ r / 3) (hε : M3 * r₁ ≤ lm / 2) (hχ : 4 * (S'.card : ℝ) ≤ n * lp * r₁ ^ 2) :
    lcMean (eball bh r₁) (s.Vc D S') (fun x ↦ sqNorm (x - bh))
        ≤ 2 * delta2 n S'.card lm + 2 * muBar n S'.card lm lp M3 r₁ ^ 2 ∧
    (∀ u : S' → ℝ, lcMean (eball bh r₁) (s.Vc D S') (fun x ↦ (u ⬝ᵥ (x - bh)) ^ 2)
        ≤ (4 / (n * lm) + 2 * muBar n S'.card lm lp M3 r₁ ^ 2) * sqNorm u) ∧
    lcMean (eball bh r₁) (s.Vc D S') (fun x ↦ √(sqNorm (x - bh)) ^ 3)
        ≤ 4 * (5 * (delta2 n S'.card lm * √(delta2 n S'.card lm))
          + muBar n S'.card lm lp M3 r₁ ^ 3) := by
  obtain ⟨hcov, -, h3m⟩ := H.core_bl hn h hlm hM3 hS' hr₁0 hr₁ hε
  have hm2 := H.core_m2_mean hn h hlm hM3 hS' hr₁0 hr₁ hε
  have hμbound := H.core_mean hn h hlm hlp hM3 hbh hS' hr₁0 hr₁ hε hχ
  set K := eball bh r₁ with hKdef
  set V := s.Vc D S' with hVdef
  set δ := delta2 n S'.card lm with hδ
  set μb := muBar n S'.card lm lp M3 r₁ with hμb
  have hK : IsCompact K := isCompact_eball bh r₁
  have hK0 : 0 < volume K := volume_eball_pos bh hr₁0
  have hVc : Continuous V := s.continuous_Vc D S' hn
  set m := lcMeanVec K V with hm
  set μ := m - bh with hμ
  have hμb0 : 0 ≤ μb := (Real.sqrt_nonneg _).trans hμbound
  have hμsq : sqNorm μ ≤ μb ^ 2 := (sqNorm_le_sq_iff hμb0).mpr hμbound
  have hdecomp : ∀ x : S' → ℝ, x - bh = (x - m) + μ := fun x ↦ by rw [hμ]; abel
  refine ⟨by linarith, fun u ↦ ?_, ?_⟩
  · have h1 := lcMean_mono hK hVc (f := fun x ↦ (u ⬝ᵥ (x - bh)) ^ 2)
      (g := fun x ↦ 2 * (u ⬝ᵥ μ) ^ 2 + 2 * (u ⬝ᵥ (x - m)) ^ 2 + 0 * (u ⬝ᵥ (x - m)) ^ 2)
      (by fun_prop) (by fun_prop) fun x _ ↦ by
        rw [hdecomp x, dotProduct_add]
        nlinarith [sq_nonneg (u ⬝ᵥ (x - m) - u ⬝ᵥ μ)]
    rw [lcMean_lin hK hK0 hVc (by fun_prop) (by fun_prop)] at h1
    have h2 := dot_sq_le u μ
    have h3 := hcov u
    have h4 : sqNorm u * sqNorm μ ≤ sqNorm u * μb ^ 2 :=
      mul_le_mul_of_nonneg_left hμsq (sqNorm_nonneg u)
    have e : (4 / (n * lm) + 2 * μb ^ 2) * sqNorm u
        = 2 * (2 / (n * lm) * sqNorm u) + 2 * (sqNorm u * μb ^ 2) := by ring
    rw [e]
    linarith
  · have hpt : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
      intro a b ha hb
      nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]
    have h1 := lcMean_mono hK hVc (f := fun x ↦ √(sqNorm (x - bh)) ^ 3)
      (g := fun x ↦ 4 * √(sqNorm μ) ^ 3 + 4 * √(sqNorm (x - m)) ^ 3
        + 0 * √(sqNorm (x - m)) ^ 3)
      (by fun_prop) (by fun_prop) fun x _ ↦ by
        have h2 : √(sqNorm (x - bh)) ≤ √(sqNorm (x - m)) + √(sqNorm μ) := by
          rw [hdecomp x]; exact sqrt_sqNorm_add_le _ _
        have h3 : √(sqNorm (x - bh)) ^ 3 ≤ (√(sqNorm (x - m)) + √(sqNorm μ)) ^ 3 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 3
        have h4 := hpt _ _ (Real.sqrt_nonneg (sqNorm (x - m))) (Real.sqrt_nonneg (sqNorm μ))
        linarith
    rw [lcMean_lin hK hK0 hVc (by fun_prop) (by fun_prop)] at h1
    have h5 : √(sqNorm μ) ^ 3 ≤ μb ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hμbound 3
    linarith

/-! ### The matrix `Q₃` -/

lemma Cy_nonneg (hn : 0 < n) : 0 ≤ Cy := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := s.σ_pos
  have h1 : 0 ≤ Cy * (n * s.σ ^ 2) := by
    have := (sqNorm_nonneg D.Y).trans H.n4
    linarith [mul_assoc Cy (n : ℝ) (s.σ ^ 2)]
  exact nonneg_of_mul_nonneg_left h1 (by positivity)

/-- `‖Q₃‖_op ≤ C₃` at `b̂_{S'}` (the bound after `appA:eq:nest-v`). -/
lemma abs_Q3_le (hn : 0 < n) (h : S' ⊆ S) (hr : 0 < r) (hlp : 0 < lp)
    (hbh : s.IsMinimizer D S' bh) (u w : S' → ℝ) :
    |u ⬝ᵥ (s.Q3 D S' bh *ᵥ w)| ≤ nestC3 s lp Bbar Cy * (√(sqNorm u) * √(sqNorm w)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hω := s.ω_pos
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  have hCy := H.Cy_nonneg hn
  have hB0 := H.Bbar_nonneg
  have hB := H.sqNorm_bh_le
  set στ := s.σ ^ 2 * s.τβ ^ 2 with hστ
  have hστ0 : 0 < στ := by positivity
  set v := s.v bh with hv
  have hv1 : 1 ≤ v := s.one_le_v bh
  have hvb : v ≤ 1 + s.ω * Bbar ^ 2 := by
    rw [hv, Scales.v]; nlinarith
  set vb := 1 + s.ω * Bbar ^ 2 with hvbdef
  have hvb1 : 1 ≤ vb := by rw [hvbdef]; nlinarith [sq_nonneg Bbar]
  set kb := kapBar s Bbar Cy with hkb
  -- `0 ≤ r/v ≤ C_y`
  have hrv0 : 0 ≤ s.r D S' bh / v := div_nonneg (s.r_nonneg D S' bh) (by linarith)
  have hrv : s.r D S' bh / v ≤ Cy := by
    have h1 := hbh 0
    rw [s.J_zero D S', s.J_eq D S' bh] at h1
    have h2 : 0 ≤ Real.log (s.v bh) := Real.log_nonneg (s.one_le_v bh)
    have h3 : 0 ≤ sqNorm bh / (2 * n * s.σ ^ 2 * s.τβ ^ 2) :=
      div_nonneg (sqNorm_nonneg _) (by positivity)
    have h4 : sqNorm D.Y / (2 * n * s.σ ^ 2) ≤ Cy / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := H.n4
      linarith
    have h5 : s.r D S' bh / (2 * s.v bh) = s.r D S' bh / v / 2 := by
      rw [hv]; field_simp
    linarith
  -- `|κ| ≤ κ̄`
  have hvn0 : 0 ≤ v / (n * s.σ ^ 2 * s.τβ ^ 2) := div_nonneg (by linarith) (by positivity)
  have hvn : v / (n * s.σ ^ 2 * s.τβ ^ 2) ≤ vb / στ := by
    rw [div_le_div_iff₀ (by positivity) hστ0, hστ]
    have h1 : v * (s.σ ^ 2 * s.τβ ^ 2) ≤ vb * (s.σ ^ 2 * s.τβ ^ 2) :=
      mul_le_mul_of_nonneg_right hvb hστ0.le
    have h2 : vb * (s.σ ^ 2 * s.τβ ^ 2) ≤ vb * (s.σ ^ 2 * s.τβ ^ 2) * n :=
      le_mul_of_one_le_right (by positivity) hn1
    nlinarith
  have hκ : |s.κ D S' bh| ≤ kb := by
    have e : s.κ D S' bh = s.ω * (1 - s.r D S' bh / v) + v / (n * s.σ ^ 2 * s.τβ ^ 2) := rfl
    rw [e, hkb, kapBar, abs_le]
    constructor
    · nlinarith [mul_nonneg hω.le hrv0, mul_le_mul_of_nonneg_left hrv hω.le,
        div_nonneg (by linarith : (0 : ℝ) ≤ vb) hστ0.le]
    · nlinarith [mul_nonneg hω.le hrv0, mul_nonneg hω.le hCy]
  have hkb0 : 0 ≤ kb := (abs_nonneg _).trans hκ
  -- `0 ⪯ H_{S'} ⪯ λ_H I`
  set lH := vb * lp + kb with hlH
  have hlH0 : 0 ≤ lH := by positivity
  have hbh0 : √(sqNorm (bh - bh)) ≤ r / 2 := by simp [sqNorm]; linarith
  have hHup : ∀ x : S' → ℝ, x ⬝ᵥ (s.H D S' *ᵥ x) ≤ lH * sqNorm x := by
    intro x
    have h1 := (s.hess_at_min_ge D S' hn hbh x).1
    rw [s.quad_Hk] at h1
    have h2 := (H.hess_S' hn h hbh0 x).2
    have hq := sqNorm_nonneg x
    have h3 : x ⬝ᵥ (s.H D S' *ᵥ x) + s.κ D S' bh * sqNorm x ≤ v * (lp * sqNorm x) := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < v)] at h1
      have := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ v)
      linarith
    have h4 : v * (lp * sqNorm x) ≤ vb * (lp * sqNorm x) :=
      mul_le_mul_of_nonneg_right hvb (by positivity)
    have h5 : -(s.κ D S' bh * sqNorm x) ≤ kb * sqNorm x := by
      have := mul_le_mul_of_nonneg_right
        (by linarith [(abs_le.mp hκ).1] : -s.κ D S' bh ≤ kb) hq
      linarith
    rw [hlH]; linarith
  have hHbil := abs_bilin_le (s.H_transpose D S') (s.dot_H_nonneg D S') hlH0 hHup u w
  set N := √(sqNorm u) * √(sqNorm w) with hN
  have hN0 : 0 ≤ N := by positivity
  have hdot : |u ⬝ᵥ w| ≤ N := abs_dot_le u w
  have hbb : |(u ⬝ᵥ bh) * (bh ⬝ᵥ w)| ≤ Bbar ^ 2 * N := by
    rw [abs_mul]
    have h1 := abs_dot_le u bh
    have h2 := abs_dot_le bh w
    have h3 : √(sqNorm bh) ≤ Bbar := H.n1_norm
    calc |u ⬝ᵥ bh| * |bh ⬝ᵥ w| ≤ (√(sqNorm u) * Bbar) * (Bbar * √(sqNorm w)) :=
          mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)))
            (h2.trans (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)))
            (abs_nonneg _) (by positivity)
      _ = Bbar ^ 2 * N := by rw [hN]; ring
  rw [s.quad_Q3 D S' bh u w]
  have hc1 : |3 * s.ω - 3 * s.κ D S' bh + 6 * v / (n * s.σ ^ 2 * s.τβ ^ 2)|
      ≤ 3 * s.ω + 3 * kb + 6 * vb / στ := by
    have e : 6 * v / (n * s.σ ^ 2 * s.τβ ^ 2) = 6 * (v / (n * s.σ ^ 2 * s.τβ ^ 2)) := by ring
    have e' : 6 * vb / στ = 6 * (vb / στ) := by ring
    rw [e, e', abs_le]
    constructor <;> linarith [(abs_le.mp hκ).1, (abs_le.mp hκ).2]
  have hc3 : |8 * s.ω ^ 2 / v + 12 * s.ω / (n * s.σ ^ 2 * s.τβ ^ 2)|
      ≤ 8 * s.ω ^ 2 + 12 * s.ω / στ := by
    have h1 : 8 * s.ω ^ 2 / v ≤ 8 * s.ω ^ 2 := div_le_self (by positivity) hv1
    have h2 : 12 * s.ω / (n * s.σ ^ 2 * s.τβ ^ 2) ≤ 12 * s.ω / στ := by
      rw [hστ]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [mul_pos (pow_pos hσ 2) (pow_pos hτ 2)]
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hin : |(3 * s.ω - 3 * s.κ D S' bh + 6 * v / (n * s.σ ^ 2 * s.τβ ^ 2)) * (u ⬝ᵥ w)
      - 3 * (u ⬝ᵥ (s.H D S' *ᵥ w))
      - (8 * s.ω ^ 2 / v + 12 * s.ω / (n * s.σ ^ 2 * s.τβ ^ 2)) * (u ⬝ᵥ bh) * (bh ⬝ᵥ w)|
      ≤ (3 * s.ω + 3 * kb + 6 * vb / στ) * N + 3 * (lH * N)
        + (8 * s.ω ^ 2 + 12 * s.ω / στ) * (Bbar ^ 2 * N) := by
    have t1 : |(3 * s.ω - 3 * s.κ D S' bh + 6 * v / (n * s.σ ^ 2 * s.τβ ^ 2)) * (u ⬝ᵥ w)|
        ≤ (3 * s.ω + 3 * kb + 6 * vb / στ) * N := by
      rw [abs_mul]; exact mul_le_mul hc1 hdot (abs_nonneg _) (by positivity)
    have t2 : |3 * (u ⬝ᵥ (s.H D S' *ᵥ w))| ≤ 3 * (lH * N) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    have t3 : |(8 * s.ω ^ 2 / v + 12 * s.ω / (n * s.σ ^ 2 * s.τβ ^ 2))
        * (u ⬝ᵥ bh) * (bh ⬝ᵥ w)| ≤ (8 * s.ω ^ 2 + 12 * s.ω / στ) * (Bbar ^ 2 * N) := by
      rw [mul_assoc, abs_mul]; exact mul_le_mul hc3 hbb (abs_nonneg _) (by positivity)
    have key : ∀ a b c : ℝ, |a - b - c| ≤ |a| + |b| + |c| := fun a b c ↦
      (abs_sub _ _).trans (by linarith [abs_sub a b])
    exact (key _ _ _).trans (by linarith)
  have hpre : 2 * s.ω / v ^ 2 ≤ 2 * s.ω := div_le_self (by positivity) (by nlinarith)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * s.ω / v ^ 2)]
  calc _ ≤ 2 * s.ω * ((3 * s.ω + 3 * kb + 6 * vb / στ) * N + 3 * (lH * N)
        + (8 * s.ω ^ 2 + 12 * s.ω / στ) * (Bbar ^ 2 * N)) :=
        mul_le_mul hpre hin (abs_nonneg _) (by positivity)
    _ = nestC3 s lp Bbar Cy * N := by
        rw [nestC3, ← hkb, ← hvbdef, ← hστ, hlH]; ring

end NestedHyp

end Scales

end BayesEIVR
