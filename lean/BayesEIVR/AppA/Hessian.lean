import BayesEIVR.AppA.Expansion
import BayesEIVR.Linalg
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The Hessian at a minimizer, its determinant, and the Laplace value

Paper: Appendix A, Lemma `appA:lem:hess`(ii)-(iii), displays `appA:eq:hessdet` and `appA:eq:A3`, and the
definitions of the Laplace value `Ñ_S` and of `a_S` before Lemma `appA:lem:expansion`.

At a global minimizer `∇²J_S(b̂) = {H_S + κ I}/v + ι b̂ b̂ᵀ` with `ι = 2ω{ω + 2v/(nσ²τ_β²)}/v²`, where `v = v(b̂)` and
`κ = κ_S(b̂)`. The matrix determinant lemma then gives `det ∇²J_S(b̂) = v^{-|S|} det(H_S + κ I)(1 + a_S)`.
-/

open Matrix

namespace BayesEIVR

variable {ι : Type*} [Fintype ι]

/-- A positive definite real matrix on a nonempty index type is bounded below by a positive multiple of the
identity. -/
lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg x) k), ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt hx]

lemma exists_pos_mul_le_quad_of_posDef [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : ι → ℝ, m * sqNorm x ≤ x ⬝ᵥ (M *ᵥ x) := by
  have hq : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x) := by
    have := (posDef_iff_dotProduct_mulVec.mp hM).2
    simpa only [star_trivial] using this
  set K := {x : ι → ℝ | sqNorm x = 1}
  have hcont : Continuous fun x : ι → ℝ ↦ x ⬝ᵥ (M *ᵥ x) := by
    unfold dotProduct mulVec dotProduct; fun_prop
  have hK : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_eq continuous_sqNorm continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset fun x hx ↦ ?_
      simp only [Metric.mem_closedBall, dist_zero_right]
      have := norm_sq_le_sqNorm x
      rw [hx] at this
      nlinarith [norm_nonneg x]
  obtain ⟨i⟩ := ‹Nonempty ι›
  set e : ι → ℝ := (Real.sqrt (sqNorm (fun _ : ι ↦ (1 : ℝ))))⁻¹ • fun _ ↦ 1
  have hone : (fun _ : ι ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by have := congrFun h i; simp at this
  have hnorm : ∀ x : ι → ℝ, x ≠ 0 → sqNorm ((Real.sqrt (sqNorm x))⁻¹ • x) = 1 := by
    intro x hx
    rw [sqNorm_smul, inv_pow, Real.sq_sqrt (sqNorm_nonneg x)]
    exact inv_mul_cancel₀ (sqNorm_pos hx).ne'
  have heK : e ∈ K := hnorm _ hone
  obtain ⟨x0, hx0K, hmin0⟩ := hK.exists_isMinOn ⟨e, heK⟩ hcont.continuousOn
  have hx0 : x0 ≠ 0 := by
    rintro rfl; simp [K, sqNorm] at hx0K
  refine ⟨x0 ⬝ᵥ (M *ᵥ x0), hq x0 hx0, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simp [sqNorm]
  set c := (Real.sqrt (sqNorm x))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (sqNorm_pos hx))
  have hmin := isMinOn_iff.mp hmin0 _ (hnorm x hx)
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hmin
  have hc2 : c * c * sqNorm x = 1 := by
    have := hnorm x hx; rw [sqNorm_smul] at this; rw [← this]; ring
  have h1 := mul_le_mul_of_nonneg_right hmin (sqNorm_nonneg x)
  have h2 : c * (c * (x ⬝ᵥ (M *ᵥ x))) * sqNorm x = x ⬝ᵥ (M *ᵥ x) := by
    rw [show c * (c * (x ⬝ᵥ (M *ᵥ x))) * sqNorm x = x ⬝ᵥ (M *ᵥ x) * (c * c * sqNorm x) by ring,
      hc2, mul_one]
  linarith

/-- `λ_min(H + κ I) = λ_min(H) + κ`. -/
lemma lamMin_add_smul_one [DecidableEq ι] [Nonempty ι] (M : Matrix ι ι ℝ) (k : ℝ) :
    lamMin (M + k • (1 : Matrix ι ι ℝ)) = lamMin M + k := by
  have hq : ∀ x : ι → ℝ, x ⬝ᵥ ((M + k • (1 : Matrix ι ι ℝ)) *ᵥ x)
      = x ⬝ᵥ (M *ᵥ x) + k * sqNorm x := by
    intro x
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      sqNorm_eq_dot]
  apply le_antisymm
  · have : lamMin (M + k • (1 : Matrix ι ι ℝ)) - k ≤ lamMin M := by
      apply le_lamMin
      intro x
      have := lamMin_mul_le_quad (M + k • (1 : Matrix ι ι ℝ)) x
      rw [hq] at this
      nlinarith
    linarith
  · apply le_lamMin
    intro x
    rw [hq]
    have := lamMin_mul_le_quad M x
    nlinarith

namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p) (S : Finset (Fin p))

/-- The coefficient `ι = 2ω{ω + 2v/(nσ²τ_β²)}/v²` of the rank-one term of the Hessian at a minimizer. -/
noncomputable def rankOneCoef (n : ℕ) {p : ℕ} {S : Finset (Fin p)} (b : S → ℝ) : ℝ :=
  2 * s.ω * (s.ω + 2 * s.v b / (n * s.σ ^ 2 * s.τβ ^ 2)) / s.v b ^ 2

/-- `a_S = {2ω²/v(b̂) + 4ω/(nσ²τ_β²)} b̂ᵀ{H_S + κ_S(b̂) I}⁻¹ b̂`. -/
noncomputable def aS (b : S → ℝ) : ℝ :=
  (2 * s.ω ^ 2 / s.v b + 4 * s.ω / (n * s.σ ^ 2 * s.τβ ^ 2)) *
    (b ⬝ᵥ ((s.Hk D S (s.κ D S b))⁻¹ *ᵥ b))

/-- The Laplace value `Ñ_S = (2π/n)^{|S|/2} det{∇²J_S(b̂)}^{-1/2}` of the normalized integral. -/
noncomputable def Ntilde (b : S → ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi / n) ^ S.card / Real.sqrt (s.hess D S b).det

/-- `appA:lem:hess`(ii): at every global minimizer
`∇²J_S(b̂) = {H_S + κ_S(b̂) I}/v(b̂) + ι b̂ b̂ᵀ`.

Status: proved. -/
theorem hess_at_min (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh) :
    s.hess D S bh = (s.v bh)⁻¹ • s.Hk D S (s.κ D S bh) + s.rankOneCoef n bh • vecMulVec bh bh := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos bh
  have hst := s.stationary_of_isMinimizer D S hn hbh
  have hg : s.H D S *ᵥ bh - s.g D S = -(s.κ D S bh • bh) := by
    rw [← hst, Hk_mulVec]; abel
  have h1 : vecMulVec bh (-(s.κ D S bh • bh)) = (-s.κ D S bh) • vecMulVec bh bh := by
    refine Matrix.ext fun i j ↦ ?_
    simp [vecMulVec_apply]; ring
  have h2 : vecMulVec (-(s.κ D S bh • bh)) bh = (-s.κ D S bh) • vecMulVec bh bh := by
    refine Matrix.ext fun i j ↦ ?_
    simp [vecMulVec_apply]; ring
  unfold hess
  rw [hg, h1, h2, Hk]
  match_scalars <;> simp only [κ, rankOneCoef] <;> field_simp <;> ring

/-- The quadratic form of the Hessian at a minimizer. -/
theorem quad_hess_at_min (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh) (x : S → ℝ) :
    x ⬝ᵥ (s.hess D S bh *ᵥ x) =
      x ⬝ᵥ (s.Hk D S (s.κ D S bh) *ᵥ x) / s.v bh + s.rankOneCoef n bh * (bh ⬝ᵥ x) ^ 2 := by
  rw [s.hess_at_min D S hn hbh, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dot_vecMulVec, div_eq_inv_mul,
    dotProduct_comm x bh]
  ring

lemma rankOneCoef_pos (hn : 0 < n) (b : S → ℝ) : 0 < s.rankOneCoef n b := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos b
  unfold rankOneCoef; positivity

/-- `appA:lem:hess`(ii): `∇²J_S(b̂)` is at least each of its two summands, and `{H_S + κ I}/v ⪰ 0`.

Status: proved. -/
theorem hess_at_min_ge (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh) (x : S → ℝ) :
    x ⬝ᵥ (s.Hk D S (s.κ D S bh) *ᵥ x) / s.v bh ≤ x ⬝ᵥ (s.hess D S bh *ᵥ x) ∧
      s.rankOneCoef n bh * (bh ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ (s.hess D S bh *ᵥ x) ∧
      0 ≤ x ⬝ᵥ (s.Hk D S (s.κ D S bh) *ᵥ x) / s.v bh := by
  have h1 : 0 ≤ x ⬝ᵥ (s.Hk D S (s.κ D S bh) *ᵥ x) / s.v bh :=
    div_nonneg (s.quad_nonneg_of_isMinimizer D S hn hbh x) (s.v_pos bh).le
  have h2 : 0 ≤ s.rankOneCoef n bh * (bh ⬝ᵥ x) ^ 2 :=
    mul_nonneg (s.rankOneCoef_pos S hn bh).le (sq_nonneg _)
  rw [s.quad_hess_at_min D S hn hbh]
  exact ⟨by linarith, by linarith, h1⟩

lemma hess_transpose (b : S → ℝ) : (s.hess D S b)ᵀ = s.hess D S b := by
  unfold hess
  simp only [transpose_add, transpose_sub, transpose_smul, transpose_one, H_transpose,
    transpose_vecMulVec]
  rw [add_comm (vecMulVec (s.H D S *ᵥ b - s.g D S) b)]

variable [Nonempty S]

/-- `appA:lem:hess`(iii): if `H_S + κ_S(b̂) I ≻ 0`, then `∇²J_S(b̂) ≻ 0` and
`λ_min{∇²J_S(b̂)} ≥ {λ_min(H_S) + κ_S(b̂)}/v(b̂)`.

Status: proved. -/
theorem hess_posDef_and_lamMin (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh)
    (hpd : (s.Hk D S (s.κ D S bh)).PosDef) :
    (s.hess D S bh).PosDef ∧
      (lamMin (s.H D S) + s.κ D S bh) / s.v bh ≤ lamMin (s.hess D S bh) := by
  have hv := s.v_pos bh
  have hlow : ∀ x : S → ℝ, (lamMin (s.H D S) + s.κ D S bh) / s.v bh * sqNorm x ≤
      x ⬝ᵥ (s.hess D S bh *ᵥ x) := by
    intro x
    have h1 := (s.hess_at_min_ge D S hn hbh x).1
    have h2 := lamMin_mul_le_quad (s.Hk D S (s.κ D S bh)) x
    rw [Hk, lamMin_add_smul_one] at h2
    rw [div_mul_eq_mul_div]
    exact le_trans (div_le_div_of_nonneg_right h2 hv.le) (by rwa [Hk] at h1)
  refine ⟨?_, le_lamMin hlow⟩
  rw [posDef_iff_quad (s.hess_transpose D S bh)]
  intro x hx
  obtain ⟨m, hm, hmq⟩ := exists_pos_mul_le_quad_of_posDef hpd
  have := (s.hess_at_min_ge D S hn hbh x).1
  have h2 := hmq x
  have : 0 < x ⬝ᵥ (s.Hk D S (s.κ D S bh) *ᵥ x) / s.v bh :=
    div_pos (lt_of_lt_of_le (mul_pos hm (sqNorm_pos hx)) h2) hv
  linarith

/-- `appA:lem:hess`(iii), display `appA:eq:hessdet`: if `H_S + κ_S(b̂) I ≻ 0`, then
`det ∇²J_S(b̂) = v(b̂)^{-|S|} det(H_S + κ_S(b̂) I)(1 + a_S)`.

Status: proved. -/
theorem det_hess_at_min (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh)
    (hpd : (s.Hk D S (s.κ D S bh)).PosDef) :
    (s.hess D S bh).det =
      (s.v bh)⁻¹ ^ S.card * (s.Hk D S (s.κ D S bh)).det * (1 + s.aS D S bh) := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos bh
  set A := s.Hk D S (s.κ D S bh)
  have hA : IsUnit A.det := (isUnit_iff_isUnit_det _).mp (Matrix.PosDef.isUnit hpd)
  have hP : IsUnit ((s.v bh)⁻¹ • A).det := by
    rw [det_smul]; exact (IsUnit.pow _ (isUnit_iff_ne_zero.mpr (inv_ne_zero hv.ne'))).mul hA
  have hPinv : ((s.v bh)⁻¹ • A)⁻¹ = s.v bh • A⁻¹ := by
    apply inv_eq_left_inv
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hv.ne', one_smul, nonsing_inv_mul _ hA]
  have hsv : s.rankOneCoef n bh • vecMulVec bh bh = vecMulVec (s.rankOneCoef n bh • bh) bh := by
    refine Matrix.ext fun i j ↦ ?_
    simp [vecMulVec_apply, mul_assoc]
  rw [s.hess_at_min D S hn hbh, hsv, vecMulVec_eq Unit, det_add_mul _ _ hP, det_smul,
    Fintype.card_coe]
  congr 1
  rw [det_unique, hPinv, Matrix.mul_assoc, ← replicateCol_mulVec, Matrix.add_apply,
    Matrix.one_apply_eq, replicateRow_mul_replicateCol_apply]
  unfold aS rankOneCoef
  rw [smul_mulVec, mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- `appA:lem:hess`(iii), display `appA:eq:hessdet`:
`Ñ_S = (2π v(b̂)/n)^{|S|/2} det(H_S + κ_S(b̂) I)^{-1/2} (1 + a_S)^{-1/2}`.

Status: proved. -/
theorem Ntilde_eq (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh)
    (hpd : (s.Hk D S (s.κ D S bh)).PosDef) :
    s.Ntilde D S bh = Real.sqrt (2 * Real.pi * s.v bh / n) ^ S.card
      / Real.sqrt (s.Hk D S (s.κ D S bh)).det / Real.sqrt (1 + s.aS D S bh) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos bh
  have hdetA : 0 < (s.Hk D S (s.κ D S bh)).det := hpd.det_pos
  have hdetH : 0 < (s.hess D S bh).det := (s.hess_posDef_and_lamMin D S hn hbh hpd).1.det_pos
  have h1a : 0 < 1 + s.aS D S bh := by
    have := s.det_hess_at_min D S hn hbh hpd
    rw [this] at hdetH
    have hp : 0 < (s.v bh)⁻¹ ^ S.card * (s.Hk D S (s.κ D S bh)).det := by positivity
    exact (pos_iff_pos_of_mul_pos hdetH).mp hp
  unfold Ntilde
  rw [s.det_hess_at_min D S hn hbh hpd, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    sqrt_pow_eq (inv_nonneg.mpr hv.le), Real.sqrt_inv,
    show 2 * Real.pi * s.v bh / n = 2 * Real.pi / n * s.v bh by ring,
    Real.sqrt_mul (by positivity), mul_pow]
  have : 0 < Real.sqrt (s.v bh) := Real.sqrt_pos.mpr hv
  field_simp
  rw [← mul_pow, one_div, inv_mul_cancel₀ this.ne', one_pow]

/-- `appA:lem:hess`(iii), display `appA:eq:A3`:
`a_S ≤ {2ω + 4(v(b̂) - 1)/(nσ²τ_β²)} / {λ_min(H_S) + κ_S(b̂)}`.

Status: proved. -/
theorem aS_le (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh)
    (hpd : (s.Hk D S (s.κ D S bh)).PosDef) :
    s.aS D S bh ≤ (2 * s.ω + 4 * (s.v bh - 1) / (n * s.σ ^ 2 * s.τβ ^ 2))
      / (lamMin (s.H D S) + s.κ D S bh) := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos bh
  set A := s.Hk D S (s.κ D S bh) with hA_def
  have hA : IsUnit A.det := (isUnit_iff_isUnit_det _).mp (Matrix.PosDef.isUnit hpd)
  set μ := lamMin (s.H D S) + s.κ D S bh with hμ_def
  have hAμ : lamMin A = μ := by rw [hA_def, Hk, lamMin_add_smul_one]
  have hlow : ∀ x : S → ℝ, μ * sqNorm x ≤ x ⬝ᵥ (A *ᵥ x) := by
    intro x
    have := lamMin_mul_le_quad A x
    rwa [hAμ] at this
  have hμ : 0 < μ := by
    obtain ⟨m, hm, hmq⟩ := exists_pos_mul_le_quad_of_posDef hpd
    have : m ≤ lamMin A := le_lamMin hmq
    linarith
  have hinv := quad_inv_le hμ hlow hA bh
  have hcoef : 0 ≤ 2 * s.ω ^ 2 / s.v bh + 4 * s.ω / (n * s.σ ^ 2 * s.τβ ^ 2) := by positivity
  have hb2 : sqNorm bh = (s.v bh - 1) / s.ω := sqNorm_eq_v s S bh
  have hv1 : 1 ≤ s.v bh := s.one_le_v bh
  unfold aS
  calc (2 * s.ω ^ 2 / s.v bh + 4 * s.ω / (n * s.σ ^ 2 * s.τβ ^ 2)) * (bh ⬝ᵥ (A⁻¹ *ᵥ bh))
      ≤ (2 * s.ω ^ 2 / s.v bh + 4 * s.ω / (n * s.σ ^ 2 * s.τβ ^ 2)) * (sqNorm bh / μ) :=
        mul_le_mul_of_nonneg_left hinv hcoef
    _ = (2 * s.ω * ((s.v bh - 1) / s.v bh) + 4 * (s.v bh - 1) / (n * s.σ ^ 2 * s.τβ ^ 2)) / μ := by
        rw [hb2]; field_simp
    _ ≤ (2 * s.ω + 4 * (s.v bh - 1) / (n * s.σ ^ 2 * s.τβ ^ 2)) / μ := by
        apply div_le_div_of_nonneg_right _ hμ.le
        have h : (s.v bh - 1) / s.v bh ≤ 1 := by rw [div_le_one hv]; linarith
        nlinarith

end Scales

end BayesEIVR
