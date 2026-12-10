import BayesEIVR.AppC.Matched
import BayesEIVR.AppC.Criterion

/-!
# The mismatch remainder

Paper: Appendix C, Lemma `appC:lem:mismatch` (Mismatch remainder), with the mismatch energy
`e_D` of Condition D2 (before `appC:eq:constants`).

Fix `n, p`, the truth `θ`, a support `U ⊇ S₀` (the paper's `U ∈ 𝒰`; the cap plays no role) and
`β₀ = restr U θ.β0 ∈ ℝ^U`. The remainder of `appC:eq:split` is `Q_U(b)/(2v(b))` with the
mismatch quadratic `Q_U = θ.QU s U` of `AppC/Criterion.lean`. The hypotheses are C1 as
`√(sqNorm θ.β0) ≤ B` and D1 on `U` as `(τ_x² - δ)‖v‖² ≤ vᵀGv ≤ (τ_x² + κ)‖v‖²` for `v ∈ ℝ^p`
vanishing off `U` (the shape of `hD1` in `moments`, with the lower bound added); it gives
`-δ‖x‖² ≤ xᵀ(G_U - τ_x²I)x ≤ κ‖x‖²` on `ℝ^U` (`AU_quad_bounds`). The mismatch energy is
`eD = (1 - α)²{β₀ᵀGβ₀ - (τ_x² - δ)‖β₀‖²}` on `ℝ^p`, equal to the block form
`(1 - α)² β_{0,S₀}ᵀ{G_{S₀} - (τ_x² - δ)I}β_{0,S₀}` (`eD_eq_blk`).

Results: (a) `QU_ge`, `QU_div_ge`; (b) `QU_le`, `QU_self`, `QU_le_of_dist`; (c) `hess_QU_bounds`;
(d) `opBound_three_QU`. Part (b) uses the seminorm `x ↦ {xᵀ(G_U - (τ_x² - δ)I)x}^{1/2}` and its
triangle inequality (`psd_sqrt_add_le`, via Cauchy–Schwarz for semidefinite forms). Parts (c) and
(d) write `Q_U(b) = (1, b)ᵀ M (1, b)` with `M = quadM 0 α (G_U - τ_x²I) β₀` (`AppC/Matched.lean`),
so `Q_U/(2v)` is `qf M s` of `AppB/Transfer.lean`, whose tensors are explicit; (c) is the
paper's identity `D²{Q_U/(2v)}[h, h] = yᵀ(G_U - τ_x²I)y/v - ωQ_U‖h‖²/v²` with
`y = αh + 2ω⟨b, h⟩(β₀ - αb)/v` (the paper's `y` times `v^{1/2}`).

Departures: the constant of (d) is explicit, `mismatchC1 s B κ = 144 ω^{3/2}(κ + τ_x²)(B² + α²/ω)`,
and (d) holds for every `b` (the paper restricts to `‖b - β₀‖ ≤ 1`); (d) uses `δ ≤ τ_x²` but not
`δ ≥ 0`. Operator norms are Euclidean (`OpBound`), and Loewner bounds are stated on
`D²f(b)[h, h]`.
-/

open Matrix

namespace BayesEIVR

section Forms

variable {ι : Type*} [Fintype ι]

lemma dot_mulVec_symm' {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (x y : ι → ℝ) :
    y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ y) := by
  have : y ᵥ* A = A *ᵥ y := by
    conv_lhs => rw [← hA]
    exact vecMul_transpose A y
  rw [dotProduct_mulVec, this, dotProduct_comm]

/-- Cauchy–Schwarz for a positive semidefinite symmetric form. -/
lemma psd_cauchy_schwarz {P : Matrix ι ι ℝ} (hP : Pᵀ = P) (hpos : ∀ z, 0 ≤ z ⬝ᵥ (P *ᵥ z))
    (x y : ι → ℝ) : (x ⬝ᵥ (P *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (P *ᵥ x)) * (y ⬝ᵥ (P *ᵥ y)) := by
  have h : ∀ t : ℝ, 0 ≤ (y ⬝ᵥ (P *ᵥ y)) * (t * t) + 2 * (x ⬝ᵥ (P *ᵥ y)) * t +
      x ⬝ᵥ (P *ᵥ x) := by
    intro t
    have := hpos (x + t • y)
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, dot_mulVec_symm' hP x y] at this
    nlinarith
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

/-- The triangle inequality for the seminorm of a positive semidefinite symmetric form. -/
lemma psd_sqrt_add_le {P : Matrix ι ι ℝ} (hP : Pᵀ = P) (hpos : ∀ z, 0 ≤ z ⬝ᵥ (P *ᵥ z))
    (x y : ι → ℝ) :
    √((x + y) ⬝ᵥ (P *ᵥ (x + y))) ≤ √(x ⬝ᵥ (P *ᵥ x)) + √(y ⬝ᵥ (P *ᵥ y)) := by
  have hx := hpos x
  have hy := hpos y
  have hcs := psd_cauchy_schwarz hP hpos x y
  have hxy : x ⬝ᵥ (P *ᵥ y) ≤ √(x ⬝ᵥ (P *ᵥ x)) * √(y ⬝ᵥ (P *ᵥ y)) := by
    rw [← Real.sqrt_mul hx]
    exact Real.le_sqrt_of_sq_le hcs
  have e : (x + y) ⬝ᵥ (P *ᵥ (x + y)) =
      x ⬝ᵥ (P *ᵥ x) + 2 * (x ⬝ᵥ (P *ᵥ y)) + y ⬝ᵥ (P *ᵥ y) := by
    simp only [mulVec_add, add_dotProduct, dotProduct_add, dot_mulVec_symm' hP x y]; ring
  rw [Real.sqrt_le_iff, e]
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  nlinarith

/-- A symmetric form with `|zᵀAz| ≤ c ‖z‖²` satisfies `|xᵀAy| ≤ c ‖x‖ ‖y‖`. -/
lemma abs_bilin_le_of_quad {A : Matrix ι ι ℝ} (hA : Aᵀ = A) {c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ z, |z ⬝ᵥ (A *ᵥ z)| ≤ c * sqNorm z) (x y : ι → ℝ) :
    |x ⬝ᵥ (A *ᵥ y)| ≤ c * √(sqNorm x) * √(sqNorm y) := by
  have hop : opNormSym A ≤ c :=
    Real.iSup_le (fun z ↦ by have := hq z.1; rwa [z.2, mul_one] at this) hc
  refine (abs_bilin_le_opNormSym hA x y).trans ?_
  gcongr

end Forms

/-- The explicit constant `c₁` of Lemma `appC:lem:mismatch`(d):
`c₁ = 72 ω^{3/2} e` with `e = 2(κ + τ_x²)(B² + α²/ω)`, that is
`c₁ = 144 ω^{3/2} (κ + τ_x²)(B² + α²/ω)`. It depends only on `τ_x, τ_z, B, κ`. -/
noncomputable def Scales.mismatchC1 (s : Scales) (B κ : ℝ) : ℝ :=
  72 * √s.ω ^ 3 * (2 * (κ + s.τx ^ 2) * (B ^ 2 + s.α ^ 2 / s.ω))

namespace Truth

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- The block `G_U - τ_x² I` on `ℝ^U`. -/
noncomputable def AU (U : Finset (Fin p)) : Matrix U U ℝ :=
  θ.Gblk s U U - s.τx ^ 2 • (1 : Matrix U U ℝ)

lemma AU_transpose (U : Finset (Fin p)) : (θ.AU s U)ᵀ = θ.AU s U := by
  rw [AU, transpose_sub, transpose_smul, transpose_one, Gblk, transpose_submatrix, G_transpose]

lemma QU_eq_AU (U : Finset (Fin p)) (b : U → ℝ) :
    θ.QU s U b = (restr U θ.β0 - s.α • b) ⬝ᵥ (θ.AU s U *ᵥ (restr U θ.β0 - s.α • b)) := rfl

/-- The mismatch energy `e_D = (1 - α)² β_{0,S₀}ᵀ{G_{S₀} - (τ_x² - δ)I}β_{0,S₀}`, written on `ℝ^p`
as `(1 - α)² {β₀ᵀGβ₀ - (τ_x² - δ)‖β₀‖²}` (equal to the block form by `eD_eq_blk`). -/
noncomputable def eD (δ : ℝ) : ℝ :=
  (1 - s.α) ^ 2 * (θ.β0 ⬝ᵥ (θ.G s *ᵥ θ.β0) - (s.τx ^ 2 - δ) * sqNorm θ.β0)

lemma β0_zero_off {U : Finset (Fin p)} (hU : θ.supp ⊆ U) : ∀ j ∉ U, θ.β0 j = 0 :=
  fun _ hj ↦ θ.β0_eq_zero_of_not_mem fun h ↦ hj (hU h)

/-- The two forms of `e_D`: on `ℝ^p` and on the block `S₀`.

Status: proved. -/
theorem eD_eq_blk (δ : ℝ) : θ.eD s δ = (1 - s.α) ^ 2 * (restr θ.supp θ.β0 ⬝ᵥ
    ((θ.Gblk s θ.supp θ.supp - (s.τx ^ 2 - δ) • (1 : Matrix θ.supp θ.supp ℝ)) *ᵥ
      restr θ.supp θ.β0)) := by
  have h0 := θ.β0_zero_off (subset_refl θ.supp)
  rw [eD, dot_sub_smul_one, Gblk, quad_restr _ h0, sqNorm_restr h0]

/-- Condition D1 on `U` as `-δ‖x‖² ≤ xᵀ(G_U - τ_x² I)x ≤ κ‖x‖²` for `x ∈ ℝ^U`.

Status: proved. -/
theorem AU_quad_bounds {U : Finset (Fin p)} {δ κ : ℝ}
    (hD1 : ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v) (x : U → ℝ) :
    -δ * sqNorm x ≤ x ⬝ᵥ (θ.AU s U *ᵥ x) ∧ x ⬝ᵥ (θ.AU s U *ᵥ x) ≤ κ * sqNorm x := by
  have hz : ∀ j ∉ U, extZero x j = 0 := fun j hj ↦ extZero_of_not_mem x hj
  have hq := quad_restr (θ.G s) hz
  rw [restr_extZero] at hq
  obtain ⟨h1, h2⟩ := hD1 (extZero x) hz
  rw [sqNorm_extZero] at h1 h2
  rw [AU, dot_sub_smul_one, Gblk, hq]
  constructor <;> linarith

lemma quad_smul' {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (c : ℝ) (z : ι → ℝ) :
    (c • z) ⬝ᵥ (M *ᵥ (c • z)) = c ^ 2 * (z ⬝ᵥ (M *ᵥ z)) := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

lemma sqNorm_restr_le {U : Finset (Fin p)} (hU : θ.supp ⊆ U) {B : ℝ}
    (hB : √(sqNorm θ.β0) ≤ B) : sqNorm (restr U θ.β0) ≤ B ^ 2 := by
  rw [sqNorm_restr (θ.β0_zero_off hU)]
  exact Scales.sqNorm_le_of_sqrt_le' hB

/-- `‖β₀ - αb‖² ≤ 2 v(b) (B² + α²/ω)`. -/
lemma sqNorm_resid_le {U : Finset (Fin p)} (hU : θ.supp ⊆ U) {B : ℝ}
    (hB : √(sqNorm θ.β0) ≤ B) (b : U → ℝ) :
    sqNorm (restr U θ.β0 - s.α • b) ≤ 2 * s.v b * (B ^ 2 + s.α ^ 2 / s.ω) := by
  have h1 := Scales.sqNorm_add_le_two (restr U θ.β0) (-(s.α • b))
  rw [← sub_eq_add_neg, show -(s.α • b) = (-s.α) • b by rw [neg_smul], sqNorm_smul] at h1
  have h2 := θ.sqNorm_restr_le hU hB
  have hω := s.ω_pos
  have hc : s.α ^ 2 / s.ω * s.ω = s.α ^ 2 := div_mul_cancel₀ _ hω.ne'
  have hb := sqNorm_nonneg b
  have hq : 0 ≤ s.α ^ 2 / s.ω := div_nonneg (sq_nonneg _) hω.le
  rw [Scales.v]
  nlinarith [mul_nonneg (mul_nonneg hω.le hb) (sq_nonneg B)]

/-- Lemma `appC:lem:mismatch`(a), first claim: under D1 on `U`,
`Q_U(b) ≥ -δ ‖β₀ - αb‖²` for every `b`.

Status: proved. -/
theorem QU_ge {U : Finset (Fin p)} {δ κ : ℝ}
    (hD1 : ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v) (b : U → ℝ) :
    -δ * sqNorm (restr U θ.β0 - s.α • b) ≤ θ.QU s U b :=
  (θ.AU_quad_bounds s hD1 _).1

/-- Lemma `appC:lem:mismatch`(a), second claim: under C1, D1 on `U ⊇ S₀` and `δ ≥ 0`,
`Q_U(b)/(2v(b)) ≥ -δ (B² + α²/ω)` for every `b`.

Status: proved. -/
theorem QU_div_ge {U : Finset (Fin p)} (hU : θ.supp ⊆ U) {B δ κ : ℝ}
    (hB : √(sqNorm θ.β0) ≤ B)
    (hD1 : ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v) (hδ0 : 0 ≤ δ) (b : U → ℝ) :
    -δ * (B ^ 2 + s.α ^ 2 / s.ω) ≤ θ.QU s U b / (2 * s.v b) := by
  have hv := s.v_pos b
  rw [le_div_iff₀ (by linarith)]
  have h1 := θ.QU_ge s hD1 b
  have h2 := mul_le_mul_of_nonneg_left (θ.sqNorm_resid_le s hU hB b) hδ0
  nlinarith

/-- Positive semidefiniteness of `G_U - (τ_x² - δ)I = A_U + δI`. -/
lemma AU_add_psd {U : Finset (Fin p)} {δ κ : ℝ}
    (hD1 : ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v) (z : U → ℝ) :
    0 ≤ z ⬝ᵥ ((θ.AU s U + δ • (1 : Matrix U U ℝ)) *ᵥ z) ∧
      z ⬝ᵥ ((θ.AU s U + δ • (1 : Matrix U U ℝ)) *ᵥ z) ≤ (κ + δ) * sqNorm z := by
  have h := θ.AU_quad_bounds s hD1 z
  rw [add_mulVec, dotProduct_add, dot_smul_one_mulVec, ← sqNorm_eq_dot]
  constructor <;> linarith [h.1, h.2]

/-- `β_{0,U}ᵀ(G_U - τ_x²I)β_{0,U} = β₀ᵀGβ₀ - τ_x²‖β₀‖²` for `U ⊇ S₀`. -/
lemma AU_quad_β0 {U : Finset (Fin p)} (hU : θ.supp ⊆ U) :
    restr U θ.β0 ⬝ᵥ (θ.AU s U *ᵥ restr U θ.β0) =
      θ.β0 ⬝ᵥ (θ.G s *ᵥ θ.β0) - s.τx ^ 2 * sqNorm θ.β0 := by
  have h0 := θ.β0_zero_off hU
  rw [AU, dot_sub_smul_one, Gblk, quad_restr _ h0, sqNorm_restr h0]

/-- Lemma `appC:lem:mismatch`(b), first chain: under D1 on `U ⊇ S₀` and `δ ≥ 0`, for every `b`,
`Q_U(b) ≤ Q_U(b) + δ‖β₀ - αb‖² ≤ {e_D^{1/2} + α(κ + δ)^{1/2}‖b - β₀‖}²`.

Status: proved. -/
theorem QU_le {U : Finset (Fin p)} (hU : θ.supp ⊆ U) {δ κ : ℝ}
    (hD1 : ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v) (hδ0 : 0 ≤ δ) (b : U → ℝ) :
    θ.QU s U b ≤ θ.QU s U b + δ * sqNorm (restr U θ.β0 - s.α • b) ∧
      θ.QU s U b + δ * sqNorm (restr U θ.β0 - s.α • b) ≤
        (√(θ.eD s δ) + s.α * √(κ + δ) * √(sqNorm (b - restr U θ.β0))) ^ 2 := by
  refine ⟨le_add_of_nonneg_right (mul_nonneg hδ0 (sqNorm_nonneg _)), ?_⟩
  set P := θ.AU s U + δ • (1 : Matrix U U ℝ)
  have hP : Pᵀ = P := by
    rw [transpose_add, θ.AU_transpose, transpose_smul, transpose_one]
  have hpos : ∀ z, 0 ≤ z ⬝ᵥ (P *ᵥ z) := fun z ↦ (θ.AU_add_psd s hD1 z).1
  set b0 := restr U θ.β0
  set x := b0 - s.α • b
  have hx : θ.QU s U b + δ * sqNorm x = x ⬝ᵥ (P *ᵥ x) := by
    rw [QU_eq_AU, add_mulVec, dotProduct_add, dot_smul_one_mulVec, ← sqNorm_eq_dot]
  have hsplit : x = (1 - s.α) • b0 + (-s.α) • (b - b0) := by
    funext j; simp only [x, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have htri := psd_sqrt_add_le hP hpos ((1 - s.α) • b0) ((-s.α) • (b - b0))
  rw [← hsplit, quad_smul', quad_smul'] at htri
  have he : (1 - s.α) ^ 2 * (b0 ⬝ᵥ (P *ᵥ b0)) = θ.eD s δ := by
    rw [add_mulVec, dotProduct_add, dot_smul_one_mulVec, ← sqNorm_eq_dot,
      θ.AU_quad_β0 s hU, sqNorm_restr (θ.β0_zero_off hU), eD]
    ring
  rw [he] at htri
  have hd : √((-s.α) ^ 2 * ((b - b0) ⬝ᵥ (P *ᵥ (b - b0)))) ≤
      s.α * √(κ + δ) * √(sqNorm (b - b0)) := by
    have hle := (θ.AU_add_psd s hD1 (b - b0)).2
    have hα := s.α_pos
    rw [neg_sq, mul_assoc, ← Real.sqrt_mul' _ (sqNorm_nonneg _), ← Real.sqrt_sq hα.le,
      ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hα.le]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
  have hfin := htri.trans (add_le_add le_rfl hd)
  rw [hx, ← Real.sq_sqrt (hpos x)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hfin 2

/-- Lemma `appC:lem:mismatch`(b), the value at `β₀`: for `U ⊇ S₀`,
`Q_U(β₀) = (1 - α)² β_{0,S₀}ᵀ(G_{S₀} - τ_x²I)β_{0,S₀} ≤ e_D`, and `e_D ≥ 0` under D1.

Status: proved. -/
theorem QU_self {U : Finset (Fin p)} (hU : θ.supp ⊆ U) {δ κ : ℝ}
    (hD1 : ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v) (hδ0 : 0 ≤ δ) :
    θ.QU s U (restr U θ.β0) = (1 - s.α) ^ 2 * (restr θ.supp θ.β0 ⬝ᵥ
      ((θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ)) *ᵥ
        restr θ.supp θ.β0)) ∧
      θ.QU s U (restr U θ.β0) ≤ θ.eD s δ ∧ 0 ≤ θ.eD s δ := by
  have h0 := θ.β0_zero_off (subset_refl θ.supp)
  have hq : θ.QU s U (restr U θ.β0) =
      (1 - s.α) ^ 2 * (θ.β0 ⬝ᵥ (θ.G s *ᵥ θ.β0) - s.τx ^ 2 * sqNorm θ.β0) := by
    rw [QU_eq_AU, show restr U θ.β0 - s.α • restr U θ.β0 = (1 - s.α) • restr U θ.β0 by
      rw [sub_smul, one_smul], quad_smul', θ.AU_quad_β0 s hU]
  have hblk : restr θ.supp θ.β0 ⬝ᵥ
      ((θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ)) *ᵥ
        restr θ.supp θ.β0) = θ.β0 ⬝ᵥ (θ.G s *ᵥ θ.β0) - s.τx ^ 2 * sqNorm θ.β0 := by
    rw [dot_sub_smul_one, Gblk, quad_restr _ h0, sqNorm_restr h0]
  have hlo := (hD1 θ.β0 (θ.β0_zero_off hU)).1
  have hβ := sqNorm_nonneg θ.β0
  refine ⟨by rw [hq, hblk], ?_, ?_⟩
  · rw [hq, eD]
    nlinarith [mul_nonneg (sq_nonneg (1 - s.α)) (mul_nonneg hδ0 hβ)]
  · rw [eD]
    exact mul_nonneg (sq_nonneg _) (by linarith)

/-- Lemma `appC:lem:mismatch`(b), the case `‖b - β₀‖ ≤ r`:
`Q_U(b) + δ‖β₀ - αb‖² ≤ {e_D^{1/2} + αr(κ + δ)^{1/2}}²`.

Status: proved. -/
theorem QU_le_of_dist {U : Finset (Fin p)} (hU : θ.supp ⊆ U) {δ κ r : ℝ}
    (hD1 : ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v) (hδ0 : 0 ≤ δ) {b : U → ℝ}
    (hb : √(sqNorm (b - restr U θ.β0)) ≤ r) :
    θ.QU s U b + δ * sqNorm (restr U θ.β0 - s.α • b) ≤
      (√(θ.eD s δ) + s.α * r * √(κ + δ)) ^ 2 := by
  refine (θ.QU_le s hU hD1 hδ0 b).2.trans ?_
  have hα := s.α_pos
  have h1 : s.α * √(κ + δ) * √(sqNorm (b - restr U θ.β0)) ≤ s.α * r * √(κ + δ) := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hα.le) (Real.sqrt_nonneg _)
  exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl h1) 2

/-- The matrix of `Q_U(b) = (β₀ - αb)ᵀ A_U (β₀ - αb)` on `Option U`. -/
noncomputable def mismatchM (U : Finset (Fin p)) : Matrix (Option U) (Option U) ℝ :=
  quadM 0 s.α (θ.AU s U) (restr U θ.β0)

lemma mismatchM_transpose (U : Finset (Fin p)) : (θ.mismatchM s U)ᵀ = θ.mismatchM s U :=
  quadM_transpose _ _ _ _ (θ.AU_transpose s U)

/-- `Q_U/(2v) = a/(2v)` with `a = (1, b)ᵀ M (1, b)`. -/
lemma QU_div_eq_qf (U : Finset (Fin p)) :
    (fun b ↦ θ.QU s U b / (2 * s.v b)) = qf (θ.mismatchM s U) s := by
  funext b
  rw [qf, mismatchM, qA0_quadM, zero_add, QU_eq_AU]
  have := (s.v_pos b).ne'
  field_simp

/-- Lemma `appC:lem:mismatch`(c): under C1, D1 on `U ⊇ S₀`, `δ ≥ 0`, `κ ≥ 0` and `‖b‖ ≤ B + 1`,
with `K = α + 2ω(B + 1)(B + α(B + 1))`, for every direction `h`,
`-[ω{Q_U(b) + δ‖β₀ - αb‖²}/v(b)² + δK²] ‖h‖² ≤ D²{Q_U/(2v)}(b)[h, h]` and
`D²{Q_U/(2v)}(b)[h, h] ≤ {κK² + ωδ(B + α(B + 1))²} ‖h‖²`.

Status: proved. -/
theorem hess_QU_bounds {U : Finset (Fin p)} (hU : θ.supp ⊆ U) {B δ κ : ℝ}
    (hB : √(sqNorm θ.β0) ≤ B)
    (hD1 : ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v) (hδ0 : 0 ≤ δ) (hκ : 0 ≤ κ)
    {b : U → ℝ} (hb : √(sqNorm b) ≤ B + 1) (h : U → ℝ) :
    -(s.ω * (θ.QU s U b + δ * sqNorm (restr U θ.β0 - s.α • b)) / s.v b ^ 2 +
        δ * (s.α + 2 * s.ω * (B + 1) * (B + s.α * (B + 1))) ^ 2) * sqNorm h ≤
      iteratedFDeriv ℝ 2 (fun b ↦ θ.QU s U b / (2 * s.v b)) b ![h, h] ∧
    iteratedFDeriv ℝ 2 (fun b ↦ θ.QU s U b / (2 * s.v b)) b ![h, h] ≤
      (κ * (s.α + 2 * s.ω * (B + 1) * (B + s.α * (B + 1))) ^ 2 +
        s.ω * δ * (B + s.α * (B + 1)) ^ 2) * sqNorm h := by
  have hA := θ.AU_transpose s U
  have hα := s.α_pos
  have hω := s.ω_pos
  have hv1 := s.one_le_v b
  have hv0 : 0 < s.v b := s.v_pos b
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  rw [θ.QU_div_eq_qf s U, iteratedFDeriv_two_qf s (θ.mismatchM_transpose s U)]
  simp only [qD2, f2expr, mismatchM, qA0_quadM, qA1_quadM, qA2_quadM, zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, QU_eq_AU]
  set A := θ.AU s U
  set x := restr U θ.β0 - s.α • b
  set β := b ⬝ᵥ h
  set v := s.v b
  set K := s.α + 2 * s.ω * (B + 1) * (B + s.α * (B + 1))
  set c := B + s.α * (B + 1)
  set y := s.α • h + (2 * s.ω * β / v) • x
  have key : s.α ^ 2 * (h ⬝ᵥ (A *ᵥ h)) * v⁻¹ -
      2 * s.ω * (-s.α * (x ⬝ᵥ (A *ᵥ h)) * β + -s.α * (x ⬝ᵥ (A *ᵥ h)) * β) * v⁻¹ ^ 2 -
      s.ω * (x ⬝ᵥ (A *ᵥ x)) * (h ⬝ᵥ h) * v⁻¹ ^ 2 +
      4 * s.ω ^ 2 * (x ⬝ᵥ (A *ᵥ x)) * β * β * v⁻¹ ^ 3 =
      (y ⬝ᵥ (A *ᵥ y)) / v - s.ω * (x ⬝ᵥ (A *ᵥ x)) * sqNorm h / v ^ 2 := by
    simp only [y, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, dot_mulVec_symm' hA x h, sqNorm_eq_dot]
    field_simp
    ring
  rw [key]
  -- norms
  have hnb : √(sqNorm (restr U θ.β0)) ≤ B := by
    rw [sqNorm_restr (θ.β0_zero_off hU)]; exact hB
  have hxn : √(sqNorm x) ≤ c := by
    refine (sqrt_sqNorm_sub_le _ _).trans ?_
    rw [sqrt_sqNorm_smul, abs_of_pos hα]
    exact add_le_add hnb (mul_le_mul_of_nonneg_left hb hα.le)
  have hβ : |β| ≤ (B + 1) * √(sqNorm h) :=
    (abs_dot_le b h).trans (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))
  have hyn : √(sqNorm y) ≤ K * √(sqNorm h) := by
    refine (sqrt_sqNorm_add_le _ _).trans ?_
    rw [sqrt_sqNorm_smul, sqrt_sqNorm_smul, abs_of_pos hα, abs_div, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * s.ω), abs_of_pos hv0]
    have h1 : 2 * s.ω * |β| / v ≤ 2 * s.ω * ((B + 1) * √(sqNorm h)) := by
      rw [div_le_iff₀ hv0]
      have := mul_le_mul_of_nonneg_left hβ (by positivity : (0 : ℝ) ≤ 2 * s.ω)
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * s.ω) (abs_nonneg β)]
    have h2 := mul_le_mul h1 hxn (Real.sqrt_nonneg _) (by positivity)
    have : K * √(sqNorm h) = s.α * √(sqNorm h) + 2 * s.ω * ((B + 1) * √(sqNorm h)) * c := by
      simp only [K, c]; ring
    rw [this]; linarith
  have hK : 0 ≤ K := by positivity
  have hS : sqNorm y ≤ K ^ 2 * sqNorm h := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hyn 2
    rwa [mul_pow, Real.sq_sqrt (sqNorm_nonneg _), Real.sq_sqrt (sqNorm_nonneg _)] at this
  have hX : sqNorm x ≤ c ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hxn 2
    rwa [Real.sq_sqrt (sqNorm_nonneg _)] at this
  obtain ⟨hyl, hyu⟩ := θ.AU_quad_bounds s hD1 y
  have hxl := (θ.AU_quad_bounds s hD1 x).1
  have hH := sqNorm_nonneg h
  have hSn := sqNorm_nonneg y
  have hXn := sqNorm_nonneg x
  set Y := y ⬝ᵥ (A *ᵥ y)
  set Q := x ⬝ᵥ (A *ᵥ x)
  have hv2 : 1 ≤ v ^ 2 := one_le_pow₀ hv1
  constructor
  · have l1 : -(δ * K ^ 2) * sqNorm h ≤ Y / v := by
      rw [le_div_iff₀ hv0]
      have e1 : δ * sqNorm y ≤ δ * (K ^ 2 * sqNorm h) := mul_le_mul_of_nonneg_left hS hδ0
      have e2 : δ * (K ^ 2 * sqNorm h) ≤ δ * (K ^ 2 * sqNorm h) * v :=
        le_mul_of_one_le_right (by positivity) hv1
      linarith
    have l2 : -(s.ω * (Q + δ * sqNorm x) / v ^ 2) * sqNorm h ≤ -(s.ω * Q * sqNorm h / v ^ 2) := by
      have : s.ω * (Q + δ * sqNorm x) / v ^ 2 * sqNorm h - s.ω * Q * sqNorm h / v ^ 2 =
          s.ω * δ * sqNorm x * sqNorm h / v ^ 2 := by ring
      have : 0 ≤ s.ω * δ * sqNorm x * sqNorm h / v ^ 2 := by positivity
      linarith
    have e : -(s.ω * (Q + δ * sqNorm x) / v ^ 2 + δ * K ^ 2) * sqNorm h =
        -(s.ω * (Q + δ * sqNorm x) / v ^ 2) * sqNorm h + -(δ * K ^ 2) * sqNorm h := by ring
    rw [e]
    linarith
  · have u1 : Y / v ≤ κ * K ^ 2 * sqNorm h := by
      rw [div_le_iff₀ hv0]
      have e1 : κ * sqNorm y ≤ κ * (K ^ 2 * sqNorm h) := mul_le_mul_of_nonneg_left hS hκ
      have e2 : κ * (K ^ 2 * sqNorm h) ≤ κ * (K ^ 2 * sqNorm h) * v :=
        le_mul_of_one_le_right (by positivity) hv1
      linarith
    have u2 : -(s.ω * Q * sqNorm h / v ^ 2) ≤ s.ω * δ * c ^ 2 * sqNorm h := by
      have e1 : -Q ≤ δ * c ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hX hδ0]
      have e2 : s.ω * (-Q) * sqNorm h ≤ s.ω * (δ * c ^ 2) * sqNorm h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hω.le) hH
      have e3 : 0 ≤ s.ω * (δ * c ^ 2) * sqNorm h := by positivity
      have e4 : s.ω * (δ * c ^ 2) * sqNorm h / v ^ 2 ≤ s.ω * (δ * c ^ 2) * sqNorm h :=
        div_le_self e3 hv2
      have e5 : -(s.ω * Q * sqNorm h / v ^ 2) = s.ω * (-Q) * sqNorm h / v ^ 2 := by ring
      rw [e5]
      calc s.ω * (-Q) * sqNorm h / v ^ 2 ≤ s.ω * (δ * c ^ 2) * sqNorm h / v ^ 2 :=
            div_le_div_of_nonneg_right e2 (by positivity)
        _ ≤ s.ω * (δ * c ^ 2) * sqNorm h := e4
        _ = _ := by ring
    have : Y / v - s.ω * Q * sqNorm h / v ^ 2 ≤
        κ * K ^ 2 * sqNorm h + s.ω * δ * c ^ 2 * sqNorm h := by linarith
    linarith

/-- Lemma `appC:lem:mismatch`(d): under C1, D1 on `U ⊇ S₀`, `δ ≤ τ_x²` and `κ ≥ 0`,
`‖D³{Q_U/(2v)}(b)‖_op ≤ c₁` with the explicit `c₁ = mismatchC1 s B κ`
`= 144 ω^{3/2} (κ + τ_x²)(B² + α²/ω)`, which depends only on `τ_x, τ_z, B, κ` (not on `n, p, U`).

Departures: the constant is explicit (from `qf_bounds` of `AppB/Transfer.lean` with
`|A₀| ≤ e v`, `|A₁(h)| ≤ e v^{1/2} ω^{1/2} ‖h‖`, `|A₂(h, k)| ≤ e ω ‖h‖ ‖k‖`,
`e = 2(κ + τ_x²)(B² + α²/ω)`); the bound holds for every `b`, not only on `‖b - β₀‖ ≤ 1`.
Operator norms are Euclidean (`OpBound`).

Status: proved. -/
theorem opBound_three_QU {U : Finset (Fin p)} (hU : θ.supp ⊆ U) {B δ κ : ℝ}
    (hB : √(sqNorm θ.β0) ≤ B)
    (hD1 : ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v) (hδ : δ ≤ s.τx ^ 2)
    (hκ : 0 ≤ κ) (b : U → ℝ) :
    OpBound 3 (fun b ↦ θ.QU s U b / (2 * s.v b)) b (s.mismatchC1 B κ) := by
  have hA := θ.AU_transpose s U
  have hα := s.α_pos
  have hω := s.ω_pos
  have hτ : 0 < s.τx ^ 2 := pow_pos s.τx_pos 2
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  set c' := κ + s.τx ^ 2
  have hc' : 0 ≤ c' := by positivity
  have hbil : ∀ z w : U → ℝ, |z ⬝ᵥ (θ.AU s U *ᵥ w)| ≤ c' * √(sqNorm z) * √(sqNorm w) := by
    refine abs_bilin_le_of_quad hA hc' fun z ↦ ?_
    obtain ⟨h1, h2⟩ := θ.AU_quad_bounds s hD1 z
    have hz := sqNorm_nonneg z
    rw [abs_le]; constructor <;> nlinarith
  set m := B ^ 2 + s.α ^ 2 / s.ω
  obtain ⟨q, hq0, hαq⟩ : ∃ q, 0 < q ∧ s.α = q * √s.ω :=
    ⟨s.α / √s.ω, div_pos hα (Real.sqrt_pos.2 hω), by field_simp⟩
  have hsω := Real.sqrt_pos.2 hω
  have hω2 : s.ω = √s.ω ^ 2 := (Real.sq_sqrt hω.le).symm
  have hm : m = B ^ 2 + q ^ 2 := by
    simp only [m]; rw [hαq, mul_pow, ← hω2]; field_simp
  have hnb : √(sqNorm (restr U θ.β0)) ≤ B := by
    rw [sqNorm_restr (θ.β0_zero_off hU)]; exact hB
  have h0 : ∀ x, |qA0 (θ.mismatchM s U) x| ≤ 2 * c' * m * s.v x := by
    intro x
    rw [mismatchM, qA0_quadM, zero_add]
    have := hbil (restr U θ.β0 - s.α • x) (restr U θ.β0 - s.α • x)
    rw [mul_assoc, Real.mul_self_sqrt (sqNorm_nonneg _)] at this
    have h2 := mul_le_mul_of_nonneg_left (θ.sqNorm_resid_le s hU hB x) hc'
    refine this.trans (h2.trans (le_of_eq ?_))
    ring
  have h1 : ∀ x h, |qA1 (θ.mismatchM s U) x h| ≤
      2 * c' * m * √(s.v x) * √s.ω * √(sqNorm h) := by
    intro x h
    rw [mismatchM, qA1_quadM, abs_mul, abs_neg, abs_of_pos hα]
    have hb := hbil (restr U θ.β0 - s.α • x) h
    have hxn : √(sqNorm (restr U θ.β0 - s.α • x)) ≤ B + s.α * √(sqNorm x) := by
      refine (sqrt_sqNorm_sub_le _ _).trans ?_
      rw [sqrt_sqNorm_smul, abs_of_pos hα]; linarith
    set nx := √(sqNorm x)
    set sv := √(s.v x)
    set sω := √s.ω
    have hsv : 1 ≤ sv := Real.one_le_sqrt.2 (s.one_le_v x)
    have hxv : sω * nx ≤ sv := by
      rw [← Real.sqrt_mul hω.le]
      exact Real.sqrt_le_sqrt (by simp only [Scales.v]; linarith)
    have hnx : 0 ≤ nx := Real.sqrt_nonneg _
    -- `α (B + α nx) ≤ 2 m sω sv`
    have key : s.α * (B + s.α * nx) ≤ 2 * m * sω * sv := by
      rw [hm, hαq]
      have e1 : q * sω * B ≤ (B ^ 2 + q ^ 2) * sω * sv := by
        have : q * B ≤ B ^ 2 + q ^ 2 := by nlinarith [sq_nonneg (q - B)]
        have := mul_le_mul_of_nonneg_left this hsω.le
        nlinarith [mul_le_mul_of_nonneg_left hsv
          (mul_nonneg (by positivity : (0 : ℝ) ≤ B ^ 2 + q ^ 2) hsω.le)]
      have e2 : q * sω * (q * sω * nx) ≤ (B ^ 2 + q ^ 2) * sω * sv := by
        have : q * sω * (q * sω * nx) = q ^ 2 * sω * (sω * nx) := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_left hxv (by positivity : (0 : ℝ) ≤ q ^ 2 * sω)
        nlinarith [mul_nonneg (sq_nonneg B) (mul_nonneg hsω.le (by linarith : (0 : ℝ) ≤ sv))]
      nlinarith
    have hN := Real.sqrt_nonneg (sqNorm h)
    calc s.α * |(restr U θ.β0 - s.α • x) ⬝ᵥ (θ.AU s U *ᵥ h)|
        ≤ s.α * (c' * √(sqNorm (restr U θ.β0 - s.α • x)) * √(sqNorm h)) :=
          mul_le_mul_of_nonneg_left hb hα.le
      _ ≤ s.α * (c' * (B + s.α * nx) * √(sqNorm h)) := by gcongr
      _ = c' * (s.α * (B + s.α * nx)) * √(sqNorm h) := by ring
      _ ≤ c' * (2 * m * sω * sv) * √(sqNorm h) := by gcongr
      _ = 2 * c' * m * sv * sω * √(sqNorm h) := by ring
  have h2 : ∀ h k, |qA2 (θ.mismatchM s U) h k| ≤
      2 * c' * m * s.ω * √(sqNorm h) * √(sqNorm k) := by
    intro h k
    rw [mismatchM, qA2_quadM, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hb := hbil h k
    have hαm : s.α ^ 2 ≤ 2 * m * s.ω := by
      rw [hm, hαq, mul_pow, ← hω2]
      nlinarith [mul_nonneg (sq_nonneg B) hω.le]
    calc s.α ^ 2 * |h ⬝ᵥ (θ.AU s U *ᵥ k)| ≤ s.α ^ 2 * (c' * √(sqNorm h) * √(sqNorm k)) :=
          mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ ≤ 2 * m * s.ω * (c' * √(sqNorm h) * √(sqNorm k)) := by gcongr
      _ = _ := by ring
  rw [θ.QU_div_eq_qf s U]
  have := (qf_bounds s (θ.mismatchM_transpose s U) h0 h1 h2 b).2.2.2
  refine this.mono (le_of_eq ?_)
  rw [Scales.mismatchC1]

end Truth

end BayesEIVR
