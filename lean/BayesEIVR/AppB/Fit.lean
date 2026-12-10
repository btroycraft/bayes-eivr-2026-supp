import BayesEIVR.AppB.Geometry

/-!
# The fit of the true support, directional tails, curvature margin, fourth derivatives

Paper: Appendix B, subsections `appB:sec:fit` and `appB:sec:event`: Lemma `appB:lem:fit`
(Fit of the true support), Lemma `appB:lem:dir` (Fit identity and directional tails),
Proposition `appB:prop:K` (Curvature margin) and Lemma `appB:lem:M4` (Fourth derivatives).

As in `AppB/Geometry.lean`, each result is proved at a fixed `n` under `GeoHyp` (the hypotheses of
`appB:thm:geometry` and the requirements absorbed by "for all large `n`"), on the base event at a
level `x`, and then for a problem sequence for all large `n` on the base event `𝓔₀` (`x = log n`).

- `appB:lem:fit`: `fit_fixed`, `Problem.fit`, with the explicit constant `c₁ = fitC1 B κ r`
  (Lipschitz constant of `E₀[r_U]/v` on `{‖b‖ ≤ B + r}`, `E0_r_div_v_lip`) and
  `ε_b = epsBx` (`= Problem.epsB` at `x = log n`).
- `appB:lem:dir`(a): `𝐇 = ∫₀¹ ∇²J_{S₀}(β⋆ + s(b̂ - β⋆)) ds` is `Hbar`, defined entrywise from the
  Hessian matrix `hess`; `Hbar_bilin` (its bilinear form is the integral of `D²J`) and
  `Hbar_mulVec` (`𝐇(b₁ - b₀) = ∇J(b₁) - ∇J(b₀)`). The Hessian tensor is the bilinear form of
  `hess` (`iteratedFDeriv_two_J_bilin`). Inverses are Mathlib's `Matrix.inv`; both `𝐇` and
  `∇²E₀[J_{S₀}](β⋆)` (`popHess`) are coercive, hence invertible (`coercive_inv`). Results:
  `dir_a_fixed`, `Problem.dir_a`, with the explicit constant `c₁ = dirC1 B κ ε₀`.
- `appB:lem:dir`(b): `dir_tail`, with the explicit constant `c₂ = dirC2 B κ r`, from
  `quad_tail` (Lemma `appB:lem:quad` with `ℓ_y² ≤ max{1, αω}‖y‖²` and `m_y ≤ (B + α)‖y‖`).
- `appB:prop:K`: `propK_fixed`, `Problem.propK`, with the explicit constant
  `c₁ = propKC1 B κ r`; the localization `‖b̂_T - β_{0,T}‖ ≤ r₃` under E1 comes from
  `Problem.eventually_bhat_near`.
- `appB:lem:M4`: `M4_fixed`, `Problem.fourth_deriv`, with the explicit constant `M₄ = M4reg B κ r`.

Conventions and departures.
- "`ε_res ≲ ε_b`", "a constant `c₁`", "a constant `M₄`" are explicit closed forms (they enter later
  definitions). In `appB:lem:dir`(a) the constant `dirC1` also depends on `ε₀` (through `λ₋`);
  at a fixed `n` the bound on the second term of `appB:eq:fitid` is `(10ωe₀ + M₃ε_b)ε_b/(2λ₋)`.
- `appB:lem:fit` at a fixed `n` assumes `ε_b ≤ r/4` (true for all large `n`, `ε_b → 0`).
  `E₀[r_{S₀}](β⋆)` is the expectation `Scales.E0`.
- `appB:lem:dir`(a) also records `𝐇(b̂ - β⋆) = -ξ`. Loewner bounds are written on quadratic forms.
- `appB:lem:dir`(b) holds for every `U ⊇ S₀` satisfying the upper bound of D1, not only `U ∈ 𝒰`;
  `D_h f(b)` is `iteratedFDeriv ℝ 1 f b (fun _ ↦ h)`, and the probability is the outer measure of
  the explicit bad set (no measurability needed). `c₂` depends only on `τ_x, τ_z, B, κ, r`.
- `appB:prop:K` is stated on quadratic forms of `H_T + κ_T(b̂_T)I` (`Hk`). The upper bound uses
  `κ_T(b̂_T) ≤ ω + v(b̂_T)/(nσ²τ_β²)` (`r_T ≥ 0`) in place of the paper's bound on `|κ_T|`.
  At a fixed `n` it assumes D3, `‖b̂_T - β_{0,T}‖ ≤ r₃` on `𝒰` and `2ωε ≤ ½ε₀ατ_x²`.
- `appB:lem:M4` uses `‖b‖ ≤ B + r` (from `‖b - β_{0,T}‖ ≤ r`) in place of `B + 3r/2`, and holds
  for the line derivative `d4J` and the tensor `iteratedFDeriv ℝ 4` along the diagonal.
-/
open MeasureTheory Matrix Filter Topology

namespace BayesEIVR

/-! ### Elementary bounds -/

section Elem

variable {ι : Type*} [Fintype ι]

/-- `|‖a‖² - ‖b‖²| ≤ ‖a - b‖ (‖a‖ + ‖b‖)`. -/
lemma abs_sqNorm_sub_sqNorm_le (a b : ι → ℝ) :
    |sqNorm a - sqNorm b| ≤ √(sqNorm (a - b)) * (√(sqNorm a) + √(sqNorm b)) := by
  have e : sqNorm a - sqNorm b = (a - b) ⬝ᵥ (a + b) := by
    simp only [sqNorm_eq_dot, sub_dotProduct, dotProduct_add, dotProduct_comm b a]; ring
  rw [e]
  exact (abs_dot_le _ _).trans
    (mul_le_mul_of_nonneg_left (sqrt_sqNorm_add_le a b) (Real.sqrt_nonneg _))

end Elem

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-! ### Lemma `appB:lem:fit` -/

/-- The constant `c₁` of Lemma `appB:lem:fit`, with `R = B + r` and `c = τ_x² + κ`:
`c₁ = 2αc(B + αR) + 2αωR + 2ωR{1 + c(B + αR)² + αωR²}`. It bounds the Lipschitz constant of
`E₀[r_U]/v` on `{‖b‖ ≤ B + r}`. -/
noncomputable def fitC1 (B κ r : ℝ) : ℝ :=
  2 * s.α * (s.τx ^ 2 + κ) * (B + s.α * (B + r)) + 2 * s.α * s.ω * (B + r)
    + 2 * s.ω * (B + r) *
      (1 + (s.τx ^ 2 + κ) * (B + s.α * (B + r)) ^ 2 + s.α * s.ω * (B + r) ^ 2)

/-- The tolerance `ε_b = 2ω^{1/2} e₀(x)/λ₋` at level `x` (`appB:eq:tolerances`; at `x = log n` it is
`Problem.epsB`). -/
noncomputable def epsBx (κ B ε₀ x : ℝ) : ℝ :=
  2 * √s.ω * s.tol θ κ B x 0 / s.lamMinus ε₀ B

lemma norm_resid_vec_le {U : Finset (Fin p)} {B R : ℝ} (hB : √(sqNorm θ.β0) ≤ B) {b : U → ℝ}
    (hb : √(sqNorm b) ≤ R) : √(sqNorm (θ.β0 - s.α • extZero b)) ≤ B + s.α * R := by
  refine (sqrt_sqNorm_sub_le _ _).trans (add_le_add hB ?_)
  rw [sqrt_sqNorm_smul, sqNorm_extZero, abs_of_pos s.α_pos]
  exact mul_le_mul_of_nonneg_left hb s.α_pos.le

/-- The Cauchy–Schwarz inequality for `G` on vectors supported on `U`, under the upper bound of
D1. -/
lemma abs_dot_G_le {U : Finset (Fin p)} {c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) → v ⬝ᵥ (θ.G s *ᵥ v) ≤ c * sqNorm v)
    {x y : Fin p → ℝ} (hx : ∀ j ∉ U, x j = 0) (hy : ∀ j ∉ U, y j = 0) :
    |x ⬝ᵥ (θ.G s *ᵥ y)| ≤ c * √(sqNorm x) * √(sqNorm y) := by
  have h := psd_cauchy_schwarz (θ.G_transpose s) (θ.dot_G_nonneg s) x y
  have h1 := hq x hx
  have h2 := hq y hy
  have h0y := θ.dot_G_nonneg s y
  have hcx : 0 ≤ c * sqNorm x := mul_nonneg hc (sqNorm_nonneg _)
  have e : (c * sqNorm x) * (c * sqNorm y) = (c * √(sqNorm x) * √(sqNorm y)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (sqNorm_nonneg _), Real.sq_sqrt (sqNorm_nonneg _)]; ring
  rw [← Real.sqrt_sq_eq_abs]
  calc √((x ⬝ᵥ (θ.G s *ᵥ y)) ^ 2) ≤ √((c * sqNorm x) * (c * sqNorm y)) :=
        Real.sqrt_le_sqrt (h.trans (mul_le_mul h1 h2 h0y hcx))
    _ = c * √(sqNorm x) * √(sqNorm y) := by
        rw [e]; exact Real.sqrt_sq (by positivity)

/-- The Lipschitz bound behind Lemma `appB:lem:fit`: for `U ⊇ S₀` and `‖b₀‖, ‖b₁‖ ≤ B + r`,
`|E₀[r_U](b₁)/v(b₁) - E₀[r_U](b₀)/v(b₀)| ≤ c₁ ‖b₁ - b₀‖` with `c₁ = fitC1`.

Status: proved. -/
theorem E0_r_div_v_lip (hn : 0 < n) {U : Finset (Fin p)} (hU : θ.supp ⊆ U) {B κ r : ℝ}
    (hB : √(sqNorm θ.β0) ≤ B) (hκ : 0 ≤ κ) (hr : 0 ≤ r)
    (hD1 : ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    {b₀ b₁ : U → ℝ} (h₀ : √(sqNorm b₀) ≤ B + r) (h₁ : √(sqNorm b₁) ≤ B + r) :
    |s.E0 θ (fun D ↦ s.r D U b₁) / s.v b₁ - s.E0 θ (fun D ↦ s.r D U b₀) / s.v b₀| ≤
      s.fitC1 B κ r * √(sqNorm (b₁ - b₀)) := by
  have hα := s.α_pos
  have hω := s.ω_pos
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  set c := s.τx ^ 2 + κ with hc_def
  have hc : 0 ≤ c := by positivity
  set R := B + r with hR
  have hR0 : 0 ≤ R := by positivity
  set x₀ := θ.β0 - s.α • extZero b₀
  set x₁ := θ.β0 - s.α • extZero b₁
  have hsupp : ∀ b : U → ℝ, ∀ j ∉ U, (θ.β0 - s.α • extZero b) j = 0 := fun b j hj ↦ by
    simp [extZero_of_not_mem b hj, θ.β0_zero_off hU j hj]
  have hx₀ : √(sqNorm x₀) ≤ B + s.α * R := s.norm_resid_vec_le θ hB h₀
  have hx₁ : √(sqNorm x₁) ≤ B + s.α * R := s.norm_resid_vec_le θ hB h₁
  set d := √(sqNorm (b₁ - b₀)) with hd_def
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  -- the quadratic part
  have hdx : x₁ - x₀ = -(s.α • extZero (b₁ - b₀)) := by
    funext j
    by_cases hj : j ∈ U
    · simp only [x₀, x₁, extZero, hj, dite_true, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul]; ring
    · simp only [x₀, x₁, extZero, hj, dite_false, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul]; ring
  have hsym := dot_mulVec_symm' (θ.G_transpose s) x₁ x₀
  have eQ : x₁ ⬝ᵥ (θ.G s *ᵥ x₁) - x₀ ⬝ᵥ (θ.G s *ᵥ x₀) =
      (x₁ - x₀) ⬝ᵥ (θ.G s *ᵥ (x₁ + x₀)) := by
    simp only [mulVec_add, dotProduct_add, sub_dotProduct]
    linarith
  have hsd : ∀ j ∉ U, (x₁ - x₀) j = 0 := fun j hj ↦ by
    simp [hsupp b₀ j hj, hsupp b₁ j hj, x₀, x₁]
  have hss : ∀ j ∉ U, (x₁ + x₀) j = 0 := fun j hj ↦ by
    have a := hsupp b₀ j hj; have b := hsupp b₁ j hj
    simp only [Pi.add_apply]
    rw [show x₁ j = (θ.β0 - s.α • extZero b₁) j from rfl,
      show x₀ j = (θ.β0 - s.α • extZero b₀) j from rfl, a, b, add_zero]
  have hQ := s.abs_dot_G_le θ hc hD1 hsd hss
  have hnd : √(sqNorm (x₁ - x₀)) = s.α * d := by
    rw [hdx, show sqNorm (-(s.α • extZero (b₁ - b₀))) = sqNorm (s.α • extZero (b₁ - b₀)) by
      simp [sqNorm], sqrt_sqNorm_smul, sqNorm_extZero, abs_of_pos hα]
  have hns : √(sqNorm (x₁ + x₀)) ≤ 2 * (B + s.α * R) :=
    (sqrt_sqNorm_add_le _ _).trans (by linarith)
  have hQ' : |x₁ ⬝ᵥ (θ.G s *ᵥ x₁) - x₀ ⬝ᵥ (θ.G s *ᵥ x₀)| ≤
      c * (s.α * d) * (2 * (B + s.α * R)) := by
    rw [eQ]
    refine hQ.trans ?_
    rw [hnd]
    exact mul_le_mul_of_nonneg_left hns (by positivity)
  -- the norm parts
  have hN := abs_sqNorm_sub_sqNorm_le b₁ b₀
  have hN' : |sqNorm b₁ - sqNorm b₀| ≤ d * (2 * R) := by
    refine hN.trans (mul_le_mul_of_nonneg_left (by linarith) hd0)
  -- assemble
  set A₀ := s.E0 θ (fun D ↦ s.r D U b₀)
  set A₁ := s.E0 θ (fun D ↦ s.r D U b₁)
  have eA₀ : A₀ = 1 + x₀ ⬝ᵥ (θ.G s *ᵥ x₀) + s.α * s.ω * sqNorm b₀ := s.E0_r θ hn U b₀
  have eA₁ : A₁ = 1 + x₁ ⬝ᵥ (θ.G s *ᵥ x₁) + s.α * s.ω * sqNorm b₁ := s.E0_r θ hn U b₁
  have hA₀ : 0 ≤ A₀ := le_trans zero_le_one (s.one_le_E0_r θ hn U b₀)
  have hA₀le : A₀ ≤ 1 + c * (B + s.α * R) ^ 2 + s.α * s.ω * R ^ 2 := by
    have q1 := hD1 x₀ (hsupp b₀)
    have q2 := Scales.sqNorm_le_of_sqrt_le' hx₀
    have q3 := Scales.sqNorm_le_of_sqrt_le' h₀
    have := mul_le_mul_of_nonneg_left q2 hc
    have := mul_le_mul_of_nonneg_left q3 (mul_nonneg hα.le hω.le)
    rw [eA₀]; linarith
  have hdA : |A₁ - A₀| ≤ 2 * s.α * c * (B + s.α * R) * d + 2 * s.α * s.ω * R * d := by
    have e : A₁ - A₀ = (x₁ ⬝ᵥ (θ.G s *ᵥ x₁) - x₀ ⬝ᵥ (θ.G s *ᵥ x₀)) +
        s.α * s.ω * (sqNorm b₁ - sqNorm b₀) := by rw [eA₀, eA₁]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (mul_pos hα hω)]
    have := mul_le_mul_of_nonneg_left hN' (mul_nonneg hα.le hω.le)
    nlinarith
  have hdV : |s.v b₀ - s.v b₁| ≤ 2 * s.ω * R * d := by
    have e : s.v b₀ - s.v b₁ = -(s.ω * (sqNorm b₁ - sqNorm b₀)) := by
      simp only [Scales.v]; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hω]
    nlinarith
  have hv₀ := s.one_le_v b₀
  have hv₁ := s.one_le_v b₁
  have key : A₁ / s.v b₁ - A₀ / s.v b₀ =
      (A₁ - A₀) / s.v b₁ + A₀ * (s.v b₀ - s.v b₁) / (s.v b₀ * s.v b₁) := by
    field_simp; ring
  rw [key]
  have t1 : |(A₁ - A₀) / s.v b₁| ≤ |A₁ - A₀| := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < s.v b₁)]
    exact div_le_self (abs_nonneg _) hv₁
  have t2 : |A₀ * (s.v b₀ - s.v b₁) / (s.v b₀ * s.v b₁)| ≤ A₀ * |s.v b₀ - s.v b₁| := by
    have hvv : 1 ≤ s.v b₀ * s.v b₁ := one_le_mul_of_one_le_of_one_le hv₀ hv₁
    rw [abs_div, abs_mul, abs_of_nonneg hA₀, abs_of_pos (by linarith : (0 : ℝ) < s.v b₀ * s.v b₁)]
    exact div_le_self (mul_nonneg hA₀ (abs_nonneg _)) hvv
  have t3 : A₀ * |s.v b₀ - s.v b₁| ≤
      (1 + c * (B + s.α * R) ^ 2 + s.α * s.ω * R ^ 2) * (2 * s.ω * R * d) :=
    mul_le_mul hA₀le hdV (abs_nonneg _) (by positivity)
  have hf : s.fitC1 B κ r * d = 2 * s.α * c * (B + s.α * R) * d + 2 * s.α * s.ω * R * d +
      (1 + c * (B + s.α * R) ^ 2 + s.α * s.ω * R ^ 2) * (2 * s.ω * R * d) := by
    simp only [fitC1, hc_def, hR]; ring
  rw [hf]
  refine (abs_add_le _ _).trans ?_
  linarith

lemma fitC1_nonneg {B κ r : ℝ} (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hr : 0 ≤ r) : 0 ≤ s.fitC1 B κ r := by
  have := s.α_pos; have := s.ω_pos
  unfold fitC1; positivity

variable {s θ}

/-- On the base event, the transfer bounds for `U = T = S₀` hold with the tolerance `e₀(x)`. -/
lemma baseEvent_transfer_supp {sbar : ℕ} {κ B x : ℝ} (hn : 0 < n) {ω : Noise n p}
    (hω : ω ∈ s.baseEvent θ sbar κ B x) (b : θ.supp → ℝ) :
    |s.Jdev θ (s.data θ ω) θ.supp b| ≤ s.tol θ κ B x 0 / 2 ∧
      OpBound 1 (s.Jdev θ (s.data θ ω) θ.supp) b (2 * √s.ω * s.tol θ κ B x 0) ∧
      OpBound 2 (s.Jdev θ (s.data θ ω) θ.supp) b (10 * s.ω * s.tol θ κ B x 0) ∧
      OpBound 3 (s.Jdev θ (s.data θ ω) θ.supp) b (72 * √s.ω ^ 3 * s.tol θ κ B x 0) ∧
      |s.r (s.data θ ω) θ.supp b - s.E0 θ (fun D ↦ s.r D θ.supp b)| ≤
        s.tol θ κ B x 0 * s.v b := by
  have := s.baseEvent_transfer θ hn hω (θ.supp_mem_calU sbar) (subset_refl _) b
  simpa only [Finset.sdiff_self, Finset.card_empty] using this

/-- On the base event, `e₀(x) ≥ 0`. -/
lemma tol_zero_nonneg_of_mem {sbar : ℕ} {κ B x : ℝ} {ω : Noise n p}
    (hω : ω ∈ s.baseEvent θ sbar κ B x) : 0 ≤ s.tol θ κ B x 0 := by
  have := (hω _ (θ.supp_mem_calU sbar) _ (subset_refl _)).1
  simp only [Finset.sdiff_self, Finset.card_empty] at this
  exact (opNormSym_nonneg _).trans this

/-- Lemma `appB:lem:fit` (Fit of the true support) at a fixed `n`, under `GeoHyp` and
`ε_b ≤ r/4` (both hold for all large `n`, `Problem.fit`). On the base event at level `x`, with
`e₀ = e₀(x)`, `ε_b = 2ω^{1/2}e₀/λ₋` and `b̂ = b̂_{S₀}`: `‖b̂ - β⋆‖ ≤ ε_b`,
`‖b̂ - β_{0,S₀}‖ ≤ r/2`, `|v(b̂) - v(β⋆)| ≤ 2ω(B + r)ε_b`,
`|r_{S₀}(b̂)/v(b̂) - E₀[r_{S₀}](β⋆)/v(β⋆)| ≤ e₀ + c₁ε_b` with `c₁ = fitC1`, and
`v(b̂) ≥ max{1, v(β⋆) - 2ω(B + r)ε_b}`.

Status: proved. -/
theorem fit_fixed {sbar : ℕ} {B κ δ ε₀ r x ε : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {ω : Noise n p} (hω : ω ∈ s.baseEvent θ sbar κ B x) (hεb : s.epsBx θ κ B ε₀ x ≤ r / 4) :
    √(sqNorm (s.bhat (s.data θ ω) θ.supp - s.betaStar θ)) ≤ s.epsBx θ κ B ε₀ x ∧
      √(sqNorm (s.bhat (s.data θ ω) θ.supp - restr θ.supp θ.β0)) ≤ r / 2 ∧
      |s.v (s.bhat (s.data θ ω) θ.supp) - s.v (s.betaStar θ)| ≤
        2 * s.ω * (B + r) * s.epsBx θ κ B ε₀ x ∧
      |s.r (s.data θ ω) θ.supp (s.bhat (s.data θ ω) θ.supp) / s.v (s.bhat (s.data θ ω) θ.supp)
          - s.E0 θ (fun D ↦ s.r D θ.supp (s.betaStar θ)) / s.v (s.betaStar θ)| ≤
        s.tol θ κ B x 0 + s.fitC1 B κ r * s.epsBx θ κ B ε₀ x ∧
      max 1 (s.v (s.betaStar θ) - 2 * s.ω * (B + r) * s.epsBx θ κ B ε₀ x) ≤
        s.v (s.bhat (s.data θ ω) θ.supp) := by
  set D := s.data θ ω
  set S := θ.supp
  set bs := s.betaStar θ
  set m := s.bhat D S
  set e0 := s.tol θ κ B x 0
  set lm := s.lamMinus ε₀ B
  set εb := s.epsBx θ κ B ε₀ x with hεb_def
  have hS : S ∈ θ.calU sbar := θ.supp_mem_calU sbar
  obtain ⟨⟨-, -, hhD, hhD4⟩, -, -⟩ :=
    s.identification θ h.hn h.hB h.hκ h.hδ0 h.hδ h.hD1 h.hr h.hε h.hD2
  have hr0 := h.hr.1
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans h.hB
  have hβ0 : √(sqNorm (restr S θ.β0)) ≤ B := by
    rw [sqNorm_restr (θ.β0_zero_off (subset_refl _))]; exact h.hB
  have hbsr : √(sqNorm (bs - restr S θ.β0)) ≤ r / 4 := hhD.trans hhD4
  obtain ⟨hbm, -, hbr, hbn, -⟩ := geometry_c h hω S hS
  have tr := fun b ↦ baseEvent_transfer_supp (θ := θ) (sbar := sbar) h.hn hω b
  have he0 : 0 ≤ e0 := tol_zero_nonneg_of_mem hω
  have hlm := s.lamMinus_pos h.hε B
  -- step 1: strong convexity
  set d := m - bs
  have hJ := s.contDiff_J D S h.hn
  have hφ' := hasDerivAt_line_two hJ bs d
  have hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, lm * sqNorm d ≤
      iteratedFDeriv ℝ 2 (s.J D S) (bs + t • d) ![d, d] := fun t ht ↦
    (((geometry_b h hω S hS).1 _ (seg_mem_ball (hbsr.trans (by linarith)) hbr.le ht)).1 d).1
  have hinc := deriv_increment_ge hφ' hK
  have hm1 : bs + (1 : ℝ) • d = m := by simp [d]
  have h1 : iteratedFDeriv ℝ 1 (s.J D S) (bs + (1 : ℝ) • d) (fun _ ↦ d) = 0 := by
    rw [hm1, s.iteratedFDeriv_one_J D S h.hn, s.grad_eq_zero_of_isMinimizer D S h.hn hbm,
      zero_dotProduct]
  have h0 : iteratedFDeriv ℝ 1 (s.J D S) (bs + (0 : ℝ) • d) (fun _ ↦ d) =
      iteratedFDeriv ℝ 1 (s.Jdev θ D S) bs (fun _ ↦ d) := by
    rw [zero_smul, add_zero, s.iteratedFDeriv_J_split θ h.hn]
    have hp := hasDerivAt_line_one (s.contDiff_popJ θ h.hn S) bs d 0
    rw [zero_smul, add_zero] at hp
    rw [hp.unique (s.hasDerivAt_E0_J_line_zero θ h.hn S bs d), s.popGrad_betaStar θ h.hn,
      zero_dotProduct, zero_add]
  have hdev : |iteratedFDeriv ℝ 1 (s.Jdev θ D S) bs (fun _ ↦ d)| ≤
      2 * √s.ω * e0 * √(sqNorm d) := by
    have := (tr bs).2.1 (fun _ ↦ d); rwa [Fin.prod_univ_one] at this
  rw [h0, h1] at hinc
  set t := √(sqNorm d)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htt : sqNorm d = t * t := (Real.mul_self_sqrt (sqNorm_nonneg _)).symm
  have hkey : lm * (t * t) ≤ (2 * √s.ω * e0) * t := by
    rw [← htt]; have := (abs_le.1 hdev).1; linarith
  have hd : t ≤ εb := by
    rw [hεb_def, epsBx, le_div_iff₀ hlm]
    rcases eq_or_lt_of_le ht0 with h00 | hpos
    · rw [← h00, zero_mul]; positivity
    · have := le_of_mul_le_mul_left (by linarith : t * (lm * t) ≤ t * (2 * √s.ω * e0)) hpos
      linarith
  -- step 2
  have hd2 : √(sqNorm (m - restr S θ.β0)) ≤ r / 2 := by
    have e : m - restr S θ.β0 = d + (bs - restr S θ.β0) := by simp [d]
    rw [e]; exact (sqrt_sqNorm_add_le _ _).trans (by linarith)
  -- step 3
  have hbsn : √(sqNorm bs) ≤ B + r := by
    have e : bs = (bs - restr S θ.β0) + restr S θ.β0 := by abel
    rw [e]; exact (sqrt_sqNorm_add_le _ _).trans (by linarith)
  have hω0 := s.ω_pos
  have hεb0 : 0 ≤ εb := ht0.trans hd
  have hv : |s.v m - s.v bs| ≤ 2 * s.ω * (B + r) * εb := by
    have e : s.v m - s.v bs = s.ω * (sqNorm m - sqNorm bs) := by simp only [Scales.v]; ring
    rw [e, abs_mul, abs_of_pos hω0]
    have := abs_sqNorm_sub_sqNorm_le m bs
    have h2 : √(sqNorm (m - bs)) * (√(sqNorm m) + √(sqNorm bs)) ≤ εb * (2 * (B + r)) :=
      mul_le_mul hd (by linarith) (by positivity) hεb0
    nlinarith
  -- step 4
  have hlip := s.E0_r_div_v_lip θ h.hn (subset_refl S) h.hB h.hκ hr0.le
    (fun v hv ↦ (h.hD1 S hS v hv).2) hbsn hbn
  have hc1 := s.fitC1_nonneg hB0 h.hκ hr0.le
  have hres : |s.r D S m / s.v m - s.E0 θ (fun D ↦ s.r D S bs) / s.v bs| ≤
      e0 + s.fitC1 B κ r * εb := by
    have hvm := s.one_le_v m
    have e : s.r D S m / s.v m - s.E0 θ (fun D ↦ s.r D S bs) / s.v bs =
        (s.r D S m - s.E0 θ (fun D ↦ s.r D S m)) / s.v m +
        (s.E0 θ (fun D ↦ s.r D S m) / s.v m - s.E0 θ (fun D ↦ s.r D S bs) / s.v bs) := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hlip.trans ?_))
    · rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < s.v m), div_le_iff₀ (by linarith)]
      exact (tr m).2.2.2.2
    · exact mul_le_mul_of_nonneg_left hd hc1
  refine ⟨hd, hd2, hv, hres, max_le (s.one_le_v m) ?_⟩
  have := (abs_le.1 hv).1
  linarith

/-! ### Lemma `appB:lem:dir`(b): directional tails -/

variable (s θ)

/-- The constant `C = 2M^{1/2}(B + α){2(τ_x² + κ)}^{1/2} + 2M`, `M = max{1, αω}`, with which
`appB:eq:quad` gives `|yᵀV_U y| ≤ C‖y‖²{(z/n)^{1/2} + z/n}` (proof of `appB:lem:dir`(b)). -/
noncomputable def quadC0 (B κ : ℝ) : ℝ :=
  2 * √(max 1 (s.α * s.ω)) * (B + s.α) * √(2 * (s.τx ^ 2 + κ)) + 2 * max 1 (s.α * s.ω)

/-- The constant `c₂` of Lemma `appB:lem:dir`(b), with `R = B + r`:
`c₂ = C{(2 + R)²/2 + ωR(1 + R²)}`, `C = quadC0`. -/
noncomputable def dirC2 (B κ r : ℝ) : ℝ :=
  s.quadC0 B κ * ((2 + (B + r)) ^ 2 / 2 + s.ω * (B + r) * (1 + (B + r) ^ 2))

/-- The constant `c₁` of Lemma `appB:lem:dir`(a), with `c = 2ω^{1/2}/λ₋` and
`M = 1 + (τ_x² + κ)^{1/2}(B + τ_z^{-1})`: `c₁ = (10ω + M₃c)c(48M)²/(2λ₋)`. -/
noncomputable def dirC1 (B κ ε₀ : ℝ) : ℝ :=
  (10 * s.ω + s.M3 B κ * (2 * √s.ω / s.lamMinus ε₀ B)) * (2 * √s.ω / s.lamMinus ε₀ B) /
    (2 * s.lamMinus ε₀ B) * (48 * (1 + √(s.τx ^ 2 + κ) * (B + s.τz⁻¹))) ^ 2

lemma quadC0_nonneg {B κ : ℝ} (hB : 0 ≤ B) : 0 ≤ s.quadC0 B κ := by
  have := s.α_pos
  unfold quadC0; positivity

lemma sqNorm_option {T : Type*} [Fintype T] (y : Option T → ℝ) :
    sqNorm y = y none ^ 2 + sqNorm (ytail y) := by
  simp [sqNorm, Fintype.sum_option, ytail]

/-- The form of `appB:eq:quad` used in the proof of `appB:lem:dir`(b): outside probability
`4e^{-z}`, `|yᵀV_U y| ≤ C‖y‖²{(z/n)^{1/2} + z/n}` with `C = quadC0`.

Status: proved. -/
theorem quad_tail (hn : 0 < n) {U : Finset (Fin p)} (hU : θ.supp ⊆ U) {B κ : ℝ}
    (hB : √(sqNorm θ.β0) ≤ B)
    (hD1 : ∀ x : Fin p → ℝ, (∀ j ∉ U, x j = 0) →
      x ⬝ᵥ (θ.G s *ᵥ x) ≤ (s.τx ^ 2 + κ) * sqNorm x)
    (y : Option U → ℝ) {z : ℝ} (hz : 0 < z) :
    noiseLaw n p {ω | s.quadC0 B κ * sqNorm y * (√(z / n) + z / n) <
        |y ⬝ᵥ (s.V θ (s.data θ ω) U *ᵥ y)|} ≤ ENNReal.ofReal (4 * Real.exp (-z)) := by
  refine (measure_mono fun ω hω ↦ ?_).trans (s.quad_concentration θ hn hU hD1 y hz)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_le_of_lt ?_ hω
  have hα := s.α_pos
  have hω0 := s.ω_pos
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  set M := max 1 (s.α * s.ω)
  set N := sqNorm y
  have hN : N = y none ^ 2 + sqNorm (ytail y) := sqNorm_option y
  have hN0 : 0 ≤ N := sqNorm_nonneg y
  have hyt := sqNorm_nonneg (ytail y)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMa : s.α * s.ω ≤ M := le_max_right _ _
  -- `ℓ_y ≤ M^{1/2} ‖y‖`
  have hell : s.ell y ≤ √M * √N := by
    rw [ell, ← Real.sqrt_mul (by linarith)]
    refine Real.sqrt_le_sqrt ?_
    rw [hN]
    have := mul_le_mul_of_nonneg_right hMa hyt
    have := mul_le_mul_of_nonneg_right hM1 (sq_nonneg (y none))
    nlinarith
  -- `m_y ≤ (B + α)‖y‖`
  have hmis : s.mis θ U y ≤ (B + s.α) * √N := by
    rw [mis]
    refine (sqrt_sqNorm_sub_le _ _).trans ?_
    rw [sqrt_sqNorm_smul, sqrt_sqNorm_smul, abs_of_pos hα]
    have h0 : |y none| ≤ √N := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by rw [hN]; linarith)
    have h1 : √(sqNorm (ytail y)) ≤ √N := Real.sqrt_le_sqrt (by rw [hN]; nlinarith)
    have h2 : √(sqNorm (restr U θ.β0)) ≤ B := by
      rw [sqNorm_restr (θ.β0_zero_off hU)]; exact hB
    have := mul_le_mul h0 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have := mul_le_mul_of_nonneg_left h1 hα.le
    nlinarith
  have hl0 : 0 ≤ s.ell y := Real.sqrt_nonneg _
  have hm0 : 0 ≤ s.mis θ U y := Real.sqrt_nonneg _
  have hc0 : 0 ≤ √(2 * (s.τx ^ 2 + κ)) := Real.sqrt_nonneg _
  have ht0 : 0 ≤ √(z / n) := Real.sqrt_nonneg _
  have ht1 : 0 ≤ z / n := by positivity
  have hsN : √N * √N = N := Real.mul_self_sqrt hN0
  have hsM : 0 ≤ √M := Real.sqrt_nonneg _
  have hlm : s.ell y * s.mis θ U y ≤ √M * (B + s.α) * N := by
    have := mul_le_mul hell hmis hm0 (by positivity)
    have e : √M * √N * ((B + s.α) * √N) = √M * (B + s.α) * N := by
      rw [show √M * √N * ((B + s.α) * √N) = √M * (B + s.α) * (√N * √N) by ring, hsN]
    linarith
  have hl2 : s.ell y ^ 2 ≤ M * N := by
    have := pow_le_pow_left₀ hl0 hell 2
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hN0] at this
    exact this
  have e1 : 2 * s.ell y * s.mis θ U y * √(2 * (s.τx ^ 2 + κ)) * √(z / n) ≤
      2 * (√M * (B + s.α) * N) * √(2 * (s.τx ^ 2 + κ)) * √(z / n) := by
    have := mul_le_mul_of_nonneg_right hlm (mul_nonneg hc0 ht0)
    nlinarith
  have e2 : s.ell y ^ 2 * (2 * √(z / n) + 2 * z / n) ≤ M * N * (2 * √(z / n) + 2 * z / n) :=
    mul_le_mul_of_nonneg_right hl2 (by positivity)
  have e3 : s.quadC0 B κ * N * (√(z / n) + z / n) =
      2 * (√M * (B + s.α) * N) * √(2 * (s.τx ^ 2 + κ)) * (√(z / n) + z / n) +
        M * N * (2 * √(z / n) + 2 * z / n) := by
    simp only [quadC0, M]; ring
  have e4 : 2 * (√M * (B + s.α) * N) * √(2 * (s.τx ^ 2 + κ)) * √(z / n) ≤
      2 * (√M * (B + s.α) * N) * √(2 * (s.τx ^ 2 + κ)) * (√(z / n) + z / n) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [e3]
  linarith

/-- Lemma `appB:lem:dir`(b) (Directional tails). Let `U ⊇ S₀` satisfy the upper bound of D1 (every
`U ∈ 𝒰` does under D1), let `b, h ∈ ℝ^U` be deterministic with `‖b‖ ≤ B + r`, `‖β₀‖ ≤ B`, and
`z > 0`. Then
`P₀{|D_h(J_U - E₀[J_U])(b)| > c₂‖h‖{(z/n)^{1/2} + z/n}} ≤ 12e^{-z}` with the explicit constant
`c₂ = dirC2 B κ r`, which depends only on `τ_x, τ_z, B, κ, r`.

Proof as in the paper: `J_U - E₀[J_U] = wᵀVw/(2v)` with `w = (1, b)`, so
`D_h(J_U - E₀[J_U])(b) = eᵀVw/v - ω(bᵀh)wᵀVw/v²` with `e = (0, h)`, and
`4‖h‖eᵀVw = y₊ᵀVy₊ - y₋ᵀVy₋` with `y_± = ‖h‖w ± e`; the three quadratic forms are bounded by
`quad_tail`, each outside probability `4e^{-z}`.

Status: proved. -/
theorem dir_tail (hn : 0 < n) {U : Finset (Fin p)} (hU : θ.supp ⊆ U) {B κ r : ℝ}
    (hB : √(sqNorm θ.β0) ≤ B)
    (hD1 : ∀ x : Fin p → ℝ, (∀ j ∉ U, x j = 0) →
      x ⬝ᵥ (θ.G s *ᵥ x) ≤ (s.τx ^ 2 + κ) * sqNorm x)
    (b h : U → ℝ) (hb : √(sqNorm b) ≤ B + r) {z : ℝ} (hz : 0 < z) :
    noiseLaw n p {ω | s.dirC2 B κ r * √(sqNorm h) * (√(z / n) + z / n) <
        |iteratedFDeriv ℝ 1 (s.Jdev θ (s.data θ ω) U) b (fun _ ↦ h)|} ≤
      ENNReal.ofReal (12 * Real.exp (-z)) := by
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  have hR0 : 0 ≤ B + r := (Real.sqrt_nonneg _).trans hb
  have hω0 := s.ω_pos
  set R := B + r
  set Φ := √(z / n) + z / n
  have hΦ : 0 ≤ Φ := by positivity
  set C := s.quadC0 B κ
  have hC : 0 ≤ C := s.quadC0_nonneg hB0
  set w : Option U → ℝ := ext1 b
  set e : Option U → ℝ := ext0 h
  set a := √(sqNorm h)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  set yp := a • w + e
  set ym := a • w - e
  set A : (Option U → ℝ) → Set (Noise n p) := fun y ↦
    {ω | C * sqNorm y * Φ < |y ⬝ᵥ (s.V θ (s.data θ ω) U *ᵥ y)|}
  have hA : ∀ y, noiseLaw n p (A y) ≤ ENNReal.ofReal (4 * Real.exp (-z)) := fun y ↦
    s.quad_tail θ hn hU hB hD1 y hz
  -- norms
  have hw : sqNorm w = 1 + sqNorm b := by
    rw [sqNorm_option]
    show (ext1 b) none ^ 2 + sqNorm (ytail (ext1 b)) = 1 + sqNorm b
    rw [show ytail (ext1 b) = b from rfl]; simp [ext1]
  have he : sqNorm e = a ^ 2 := by
    rw [sqNorm_option, Real.sq_sqrt (sqNorm_nonneg _)]
    show (ext0 h) none ^ 2 + sqNorm (ytail (ext0 h)) = sqNorm h
    rw [show ytail (ext0 h) = h from rfl]; simp [ext0]
  have hb2 : sqNorm b ≤ R ^ 2 := Scales.sqNorm_le_of_sqrt_le' hb
  have hwR : √(sqNorm w) ≤ 1 + R := by
    rw [Real.sqrt_le_left (by positivity), hw]; nlinarith
  have hy : ∀ y ∈ [yp, ym], sqNorm y ≤ a ^ 2 * (2 + R) ^ 2 := by
    have hea : √(sqNorm e) = a := by rw [he, Real.sqrt_sq ha]
    have hwa : √(sqNorm (a • w)) ≤ a * (1 + R) := by
      rw [sqrt_sqNorm_smul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left hwR ha
    intro y hy
    have hy' : √(sqNorm y) ≤ a * (2 + R) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact (sqrt_sqNorm_add_le _ _).trans (by linarith)
      · exact (sqrt_sqNorm_sub_le _ _).trans (by linarith)
    have := Scales.sqNorm_le_of_sqrt_le' hy'
    rwa [mul_pow] at this
  have hsub : {ω | s.dirC2 B κ r * a * Φ <
      |iteratedFDeriv ℝ 1 (s.Jdev θ (s.data θ ω) U) b (fun _ ↦ h)|} ⊆ A yp ∪ A ym ∪ A w := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or, A, Set.mem_ofPred_eq, not_lt] at hnot hω
    obtain ⟨⟨hp, hm⟩, hww⟩ := hnot
    set V := s.V θ (s.data θ ω) U
    have hV := s.V_transpose θ hn (s.data θ ω) U
    rw [s.Jdev_eq θ hn, iteratedFDeriv_one_qf s hV] at hω
    simp only [qD1, f1expr] at hω
    set A1 := qA1 V b h
    set A0 := qA0 V b
    have hA1 : |A1| ≤ C * a * (2 + R) ^ 2 * Φ / 2 := by
      have hpol : 4 * a * A1 = yp ⬝ᵥ (V *ᵥ yp) - ym ⬝ᵥ (V *ᵥ ym) := by
        simp only [A1, qA1, yp, ym, mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add,
          dotProduct_sub, add_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, w, e]
        rw [dot_mulVec_comm_of_symm hV (ext0 h) (ext1 b)]
        ring
      have b1 := (hp.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hy yp (by simp)) hC) hΦ))
      have b2 := (hm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hy ym (by simp)) hC) hΦ))
      have h4 : 4 * a * |A1| ≤ 2 * (C * (a ^ 2 * (2 + R) ^ 2) * Φ) := by
        rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * a), ← abs_mul, hpol]
        exact (abs_sub _ _).trans (by linarith)
      rcases eq_or_lt_of_le ha with h0 | hpos
      · have hh : h = 0 := (sqNorm_eq_zero_iff h).1
          ((Real.sqrt_eq_zero (sqNorm_nonneg _)).1 h0.symm)
        have h00 : ext0 (0 : U → ℝ) = 0 := by funext i; cases i <;> rfl
        have : A1 = 0 := by
          show qA1 V b h = 0
          rw [hh, qA1, h00, mulVec_zero, dotProduct_zero]
        rw [this, abs_zero, ← h0]; simp
      · have h4' : (4 * a) * |A1| ≤ (4 * a) * (C * a * (2 + R) ^ 2 * Φ / 2) :=
          h4.trans (le_of_eq (by ring))
        exact le_of_mul_le_mul_left h4' (by positivity)
    have hA0 : |A0| ≤ C * (1 + R ^ 2) * Φ := by
      refine hww.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) hΦ)
      rw [hw]; linarith
    have hbh : |b ⬝ᵥ h| ≤ R * a := (abs_dot_le b h).trans (mul_le_mul_of_nonneg_right hb ha)
    have hv := s.one_le_v b
    set g := (s.v b)⁻¹
    have hg0 : 0 ≤ g := inv_nonneg.2 (by linarith)
    have hg1 : g ≤ 1 := inv_le_one_of_one_le₀ hv
    have hg2 : g ^ 2 ≤ 1 := pow_le_one₀ hg0 hg1
    have t1 : |A1 * g| ≤ C * a * (2 + R) ^ 2 * Φ / 2 := by
      rw [abs_mul, abs_of_nonneg hg0]
      exact (mul_le_of_le_one_right (abs_nonneg _) hg1).trans hA1
    have t2 : |s.ω * A0 * (b ⬝ᵥ h) * g ^ 2| ≤ s.ω * (C * (1 + R ^ 2) * Φ) * (R * a) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hω0, abs_of_nonneg (by positivity : 0 ≤ g ^ 2)]
      have := mul_le_mul (mul_le_mul_of_nonneg_left hA0 hω0.le) hbh (abs_nonneg _)
        (by positivity)
      exact (mul_le_of_le_one_right (by positivity) hg2).trans this
    have hfin : |A1 * g - s.ω * A0 * (b ⬝ᵥ h) * g ^ 2| ≤ s.dirC2 B κ r * a * Φ := by
      refine (abs_sub _ _).trans ?_
      have e : s.dirC2 B κ r * a * Φ =
          C * a * (2 + R) ^ 2 * Φ / 2 + s.ω * (C * (1 + R ^ 2) * Φ) * (R * a) := by
        simp only [dirC2, C, R]; ring
      rw [e]; linarith
    linarith
  calc noiseLaw n p _ ≤ noiseLaw n p (A yp ∪ A ym ∪ A w) := measure_mono hsub
    _ ≤ noiseLaw n p (A yp) + noiseLaw n p (A ym) + noiseLaw n p (A w) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (4 * Real.exp (-z)) + ENNReal.ofReal (4 * Real.exp (-z)) +
          ENNReal.ofReal (4 * Real.exp (-z)) := add_le_add (add_le_add (hA _) (hA _)) (hA _)
    _ = ENNReal.ofReal (12 * Real.exp (-z)) := by
        have h4 : (0 : ℝ) ≤ 4 * Real.exp (-z) := by positivity
        rw [← ENNReal.ofReal_add h4 h4, ← ENNReal.ofReal_add (by positivity) h4]
        ring_nf

end Scales

/-! ### A coercive matrix and its inverse -/

section Coercive

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `c‖k‖² ≤ kᵀMk` for all `k` with `c > 0`, then `M` is invertible, `M M⁻¹ = M⁻¹ M = 1`
and `‖M⁻¹y‖ ≤ ‖y‖/c`. -/
lemma coercive_inv {M : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hM : ∀ k, c * sqNorm k ≤ k ⬝ᵥ (M *ᵥ k)) :
    IsUnit M.det ∧ M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 ∧ ∀ y, √(sqNorm (M⁻¹ *ᵥ y)) ≤ √(sqNorm y) / c := by
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have := hM v
    rw [hMv, dotProduct_zero] at this
    have h1 : sqNorm v = 0 := le_antisymm (by
      by_contra hneg; push Not at hneg; nlinarith) (sqNorm_nonneg v)
    exact hv ((sqNorm_eq_zero_iff v).1 h1)
  refine ⟨hdet, Matrix.mul_nonsing_inv M hdet, Matrix.nonsing_inv_mul M hdet, fun y ↦ ?_⟩
  set z := M⁻¹ *ᵥ y
  have hz : M *ᵥ z = y := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, one_mulVec]
  have h1 := hM z
  rw [hz] at h1
  have h2 := (abs_dot_le z y)
  set a := √(sqNorm z)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have haa : sqNorm z = a * a := (Real.mul_self_sqrt (sqNorm_nonneg _)).symm
  rw [le_div_iff₀ hc]
  rcases eq_or_lt_of_le ha with h0 | hpos
  · rw [← h0, zero_mul]; exact Real.sqrt_nonneg _
  · have : a * (a * c) ≤ a * √(sqNorm y) := by
      rw [haa] at h1; have := (abs_le.1 h2).2; nlinarith
    exact le_of_mul_le_mul_left this hpos

end Coercive

namespace Scales

variable (s : Scales) {n p : ℕ}

/-! ### Lemma `appB:lem:dir`(a): the averaged Hessian -/

/-- `D²J_S(x)[u, w] = uᵀ ∇²J_S(x) w`: the Hessian tensor is the bilinear form of `hess`.

Status: proved. -/
theorem iteratedFDeriv_two_J_bilin (hn : 0 < n) (D : Data n p) (S : Finset (Fin p))
    (x u w : S → ℝ) :
    iteratedFDeriv ℝ 2 (s.J D S) x ![u, w] = u ⬝ᵥ (s.hess D S x *ᵥ w) := by
  set L := fderiv ℝ (fderiv ℝ (s.J D S)) x
  have e : ∀ a b, iteratedFDeriv ℝ 2 (s.J D S) x ![a, b] = L a b := fun a b ↦ by
    rw [iteratedFDeriv_two_apply]; rfl
  have hsym : L u w = L w u := by
    rw [← e, ← e]
    have := iteratedFDeriv_symm (s.contDiff_J D S hn) x ![w, u] (Equiv.swap 0 1)
    rw [← this]
    congr 1
    funext i; fin_cases i <;> rfl
  have hd : ∀ a, L a a = a ⬝ᵥ (s.hess D S x *ᵥ a) := fun a ↦ by
    rw [← e, ← iteratedFDeriv_two_diag, s.iteratedFDeriv_two_J D S hn]
  have hhk := hd (u + w)
  simp only [map_add, add_apply] at hhk
  rw [hd u, hd w, hsym] at hhk
  have hM := dot_mulVec_symm' (s.hess_transpose D S x) u w
  rw [e]
  simp only [mulVec_add, dotProduct_add, add_dotProduct] at hhk
  linarith

lemma hess_apply_eq (hn : 0 < n) (D : Data n p) (S : Finset (Fin p)) (x : S → ℝ) (i j : S) :
    s.hess D S x i j =
      iteratedFDeriv ℝ 2 (s.J D S) x ![Pi.single i 1, Pi.single j 1] := by
  rw [s.iteratedFDeriv_two_J_bilin hn]
  simp [dotProduct, mulVec, Pi.single_apply]

lemma continuous_D2J_line (hn : 0 < n) (D : Data n p) (S : Finset (Fin p)) (b d u w : S → ℝ) :
    Continuous fun t : ℝ ↦ iteratedFDeriv ℝ 2 (s.J D S) (b + t • d) ![u, w] :=
  (continuous_eval_const _).comp (((s.contDiff_J D S hn).continuous_iteratedFDeriv le_top).comp
    (continuous_const.add (continuous_id.smul continuous_const)))

lemma dot_mulVec_eq_sum {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (u w : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ w) = ∑ i, u i * ∑ j, M i j * w j := by
  simp [dotProduct, mulVec]

/-- The averaged Hessian `𝐇 = ∫₀¹ ∇²J_S(b₀ + s(b₁ - b₀)) ds` of Lemma `appB:lem:dir`(a), defined
entrywise from the Hessian matrix `hess`. -/
noncomputable def Hbar (D : Data n p) (S : Finset (Fin p)) (b₀ b₁ : S → ℝ) : Matrix S S ℝ :=
  fun i j ↦ ∫ t in (0 : ℝ)..1, s.hess D S (b₀ + t • (b₁ - b₀)) i j

/-- `uᵀ𝐇w = ∫₀¹ D²J_S(b₀ + t(b₁ - b₀))[u, w] dt`.

Status: proved. -/
theorem Hbar_bilin (hn : 0 < n) (D : Data n p) (S : Finset (Fin p)) (b₀ b₁ u w : S → ℝ) :
    u ⬝ᵥ (s.Hbar D S b₀ b₁ *ᵥ w) =
      ∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ 2 (s.J D S) (b₀ + t • (b₁ - b₀)) ![u, w] := by
  have hc : ∀ i j, Continuous fun t : ℝ ↦ s.hess D S (b₀ + t • (b₁ - b₀)) i j := fun i j ↦
    (s.continuous_D2J_line hn D S b₀ (b₁ - b₀) _ _).congr fun t ↦
      (s.hess_apply_eq hn D S _ i j).symm
  have hci : ∀ i, Continuous fun t : ℝ ↦
      u i * ∑ j, s.hess D S (b₀ + t • (b₁ - b₀)) i j * w j := fun i ↦
    continuous_const.mul (continuous_finsetSum _ fun j _ ↦ (hc i j).mul continuous_const)
  have hcij : ∀ i j, Continuous fun t : ℝ ↦ s.hess D S (b₀ + t • (b₁ - b₀)) i j * w j :=
    fun i j ↦ (hc i j).mul continuous_const
  simp_rw [s.iteratedFDeriv_two_J_bilin hn, dot_mulVec_eq_sum]
  symm
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ (hci i).intervalIntegrable 0 1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun j _ ↦
    (hcij i j).intervalIntegrable 0 1]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_mul_const]
  rfl

/-- The fundamental theorem of calculus for the gradient:
`𝐇(b₁ - b₀) = ∇J_S(b₁) - ∇J_S(b₀)`.

Status: proved. -/
theorem Hbar_mulVec (hn : 0 < n) (D : Data n p) (S : Finset (Fin p)) (b₀ b₁ : S → ℝ) :
    s.Hbar D S b₀ b₁ *ᵥ (b₁ - b₀) = s.grad D S b₁ - s.grad D S b₀ := by
  have hJ := s.contDiff_J D S hn
  have key : ∀ u, u ⬝ᵥ (s.Hbar D S b₀ b₁ *ᵥ (b₁ - b₀)) = u ⬝ᵥ (s.grad D S b₁ - s.grad D S b₀) := by
    intro u
    rw [s.Hbar_bilin hn]
    have hsw : ∀ t : ℝ, iteratedFDeriv ℝ 2 (s.J D S) (b₀ + t • (b₁ - b₀)) ![u, b₁ - b₀] =
        iteratedFDeriv ℝ 2 (s.J D S) (b₀ + t • (b₁ - b₀)) (Fin.cons (b₁ - b₀) fun _ ↦ u) := by
      intro t
      have e : (Fin.cons (b₁ - b₀) fun _ ↦ u : Fin 2 → S → ℝ) = ![b₁ - b₀, u] := by
        funext k; fin_cases k <;> rfl
      rw [e, s.iteratedFDeriv_two_J_bilin hn, s.iteratedFDeriv_two_J_bilin hn,
        dot_mulVec_symm' (s.hess_transpose D S _)]
    simp_rw [hsw]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_iteratedFDeriv_line hJ 1 b₀ (b₁ - b₀) (fun _ ↦ u) t)
      ((((s.continuous_D2J_line hn D S b₀ (b₁ - b₀) u (b₁ - b₀)).congr hsw)).intervalIntegrable
        0 1)]
    have h1 : b₀ + (1 : ℝ) • (b₁ - b₀) = b₁ := by simp
    rw [h1, zero_smul, add_zero, s.iteratedFDeriv_one_J D S hn, s.iteratedFDeriv_one_J D S hn,
      dotProduct_sub, dotProduct_comm u, dotProduct_comm u]
  funext i
  have := key (Pi.single i 1)
  simpa [dotProduct, Pi.single_apply] using this

end Scales

namespace Scales

variable {s : Scales} {n p : ℕ} {θ : Truth n p}

/-- On the base event, for `T = S₀`: `|D²J_{S₀}(b)[u, w] - D²E₀[J_{S₀}](b')[u, w]| ≤
(10ωe₀ + M₃‖b - b'‖)‖u‖‖w‖`, the Hessian transfer at the tolerance `e₀(x)` followed by the
mean-value theorem (as in `appB:thm:geometry`(b)). -/
lemma hess_dev_supp {sbar : ℕ} {B κ δ ε₀ r x ε : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {ω : Noise n p} (hω : ω ∈ s.baseEvent θ sbar κ B x) (b b' u w : θ.supp → ℝ) :
    |iteratedFDeriv ℝ 2 (s.J (s.data θ ω) θ.supp) b ![u, w] -
        iteratedFDeriv ℝ 2 (s.popJ θ θ.supp) b' ![u, w]| ≤
      (10 * s.ω * s.tol θ κ B x 0 + s.M3 B κ * √(sqNorm (b - b'))) * √(sqNorm u) *
        √(sqNorm w) := by
  have hS := θ.supp_mem_calU sbar
  have hpop3 : ∀ b, OpBound 3 (s.popJ θ θ.supp) b (s.idC2 B κ) := fun b ↦
    s.opBound_three_popJ θ h.hn h.hB (subset_refl _) (h.hD1 _ hS) h.hδ h.hκ b
  have hm := abs_iteratedFDeriv_two_sub_le (s.contDiff_popJ θ h.hn θ.supp) hpop3 b b' u w
  have hd := (baseEvent_transfer_supp h.hn hω b).2.2.1 ![u, w]
  rw [prod_fin_two_sqrt] at hd
  rw [s.iteratedFDeriv_J_split θ h.hn]
  have e : iteratedFDeriv ℝ 2 (s.popJ θ θ.supp) b ![u, w] +
      iteratedFDeriv ℝ 2 (s.Jdev θ (s.data θ ω) θ.supp) b ![u, w]
      - iteratedFDeriv ℝ 2 (s.popJ θ θ.supp) b' ![u, w] =
      iteratedFDeriv ℝ 2 (s.Jdev θ (s.data θ ω) θ.supp) b ![u, w] +
        (iteratedFDeriv ℝ 2 (s.popJ θ θ.supp) b ![u, w]
          - iteratedFDeriv ℝ 2 (s.popJ θ θ.supp) b' ![u, w]) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hc : s.idC2 B κ ≤ s.M3 B κ := by rw [M3]; linarith
  have hpr : 0 ≤ √(sqNorm (b - b')) * √(sqNorm u) * √(sqNorm w) := by positivity
  have := mul_le_mul_of_nonneg_right hc hpr
  nlinarith

/-- Lemma `appB:lem:dir`(a) (Fit identity) at a fixed `n`, under `GeoHyp` and `ε_b ≤ r/4`. On the
base event at level `x`, with `b̂ = b̂_{S₀}`, `ξ = ∇J_{S₀}(β⋆)`,
`𝐇 = ∫₀¹ ∇²J_{S₀}(β⋆ + s(b̂ - β⋆)) ds` (`Hbar`) and `H⋆ = ∇²E₀[J_{S₀}](β⋆)` (`popHess`):
`𝐇 ⪰ λ₋I`, `𝐇(b̂ - β⋆) = -ξ`, the identity `appB:eq:fitid`
`b̂ - β⋆ = -H⋆⁻¹ξ + H⋆⁻¹(𝐇 - H⋆)𝐇⁻¹ξ`, and the bound
`‖H⋆⁻¹(𝐇 - H⋆)𝐇⁻¹ξ‖ ≤ (10ωe₀ + M₃ε_b)ε_b/(2λ₋)` on its second term, `e₀ = e₀(x)`.

Status: proved. -/
theorem dir_a_fixed {sbar : ℕ} {B κ δ ε₀ r x ε : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {ω : Noise n p} (hω : ω ∈ s.baseEvent θ sbar κ B x) (hεb : s.epsBx θ κ B ε₀ x ≤ r / 4) :
    (∀ k, s.lamMinus ε₀ B * sqNorm k ≤ k ⬝ᵥ
      (s.Hbar (s.data θ ω) θ.supp (s.betaStar θ) (s.bhat (s.data θ ω) θ.supp) *ᵥ k)) ∧
    s.Hbar (s.data θ ω) θ.supp (s.betaStar θ) (s.bhat (s.data θ ω) θ.supp) *ᵥ
        (s.bhat (s.data θ ω) θ.supp - s.betaStar θ) =
      -s.grad (s.data θ ω) θ.supp (s.betaStar θ) ∧
    s.bhat (s.data θ ω) θ.supp - s.betaStar θ =
      -((s.popHess θ θ.supp (s.betaStar θ))⁻¹ *ᵥ s.grad (s.data θ ω) θ.supp (s.betaStar θ)) +
        (s.popHess θ θ.supp (s.betaStar θ))⁻¹ *ᵥ
          ((s.Hbar (s.data θ ω) θ.supp (s.betaStar θ) (s.bhat (s.data θ ω) θ.supp)
              - s.popHess θ θ.supp (s.betaStar θ)) *ᵥ
            ((s.Hbar (s.data θ ω) θ.supp (s.betaStar θ) (s.bhat (s.data θ ω) θ.supp))⁻¹ *ᵥ
              s.grad (s.data θ ω) θ.supp (s.betaStar θ))) ∧
    √(sqNorm ((s.popHess θ θ.supp (s.betaStar θ))⁻¹ *ᵥ
          ((s.Hbar (s.data θ ω) θ.supp (s.betaStar θ) (s.bhat (s.data θ ω) θ.supp)
              - s.popHess θ θ.supp (s.betaStar θ)) *ᵥ
            ((s.Hbar (s.data θ ω) θ.supp (s.betaStar θ) (s.bhat (s.data θ ω) θ.supp))⁻¹ *ᵥ
              s.grad (s.data θ ω) θ.supp (s.betaStar θ))))) ≤
      (10 * s.ω * s.tol θ κ B x 0 + s.M3 B κ * s.epsBx θ κ B ε₀ x) * s.epsBx θ κ B ε₀ x /
        (2 * s.lamMinus ε₀ B) := by
  set D := s.data θ ω
  set S := θ.supp
  set bs := s.betaStar θ
  set m := s.bhat D S
  set e0 := s.tol θ κ B x 0
  set lm := s.lamMinus ε₀ B
  set εb := s.epsBx θ κ B ε₀ x
  set H := s.Hbar D S bs m
  set Hp := s.popHess θ S bs
  set ξ := s.grad D S bs
  have hS : S ∈ θ.calU sbar := θ.supp_mem_calU sbar
  obtain ⟨⟨-, -, hhD, hhD4⟩, ⟨hlam, hpb⟩, -⟩ :=
    s.identification θ h.hn h.hB h.hκ h.hδ0 h.hδ h.hD1 h.hr h.hε h.hD2
  have hlm := s.lamMinus_pos h.hε B
  have hlam2 : 2 * lm ≤ s.lamD θ B κ δ r := by
    refine le_trans (le_of_eq ?_) hlam
    simp only [lm, lamMinus]; field_simp; ring
  have hr0 := h.hr.1
  have hbsr : √(sqNorm (bs - restr S θ.β0)) ≤ r := hhD.trans (hhD4.trans (by linarith))
  obtain ⟨hbm, -, hbr, -, -⟩ := geometry_c h hω S hS
  have hd : √(sqNorm (m - bs)) ≤ εb := (fit_fixed h hω hεb).1
  have he0 : 0 ≤ e0 := tol_zero_nonneg_of_mem hω
  -- (i) the averaged Hessian is coercive
  have hHge : ∀ k, lm * sqNorm k ≤ k ⬝ᵥ (H *ᵥ k) := by
    intro k
    rw [s.Hbar_bilin h.hn]
    have := intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const (μ := volume))
      ((s.continuous_D2J_line h.hn D S bs (m - bs) k k).intervalIntegrable 0 1)
      (fun t ht ↦ (((geometry_b h hω S hS).1 _ (seg_mem_ball hbsr hbr.le ht)).1 k).1)
    simpa using this
  -- (ii) stationarity
  have hHd : H *ᵥ (m - bs) = -ξ := by
    rw [s.Hbar_mulVec h.hn, s.grad_eq_zero_of_isMinimizer D S h.hn hbm, zero_sub]
  obtain ⟨-, -, hHH', -⟩ := coercive_inv hlm hHge
  have hHp : ∀ k, (2 * lm) * sqNorm k ≤ k ⬝ᵥ (Hp *ᵥ k) := by
    intro k
    have h1 := ((hpb S hS bs hbsr).1 k).1
    rw [s.iteratedFDeriv_two_popJ θ h.hn] at h1
    exact (mul_le_mul_of_nonneg_right hlam2 (sqNorm_nonneg k)).trans h1
  obtain ⟨-, -, hpp', hpinv⟩ := coercive_inv (by positivity : (0 : ℝ) < 2 * lm) hHp
  -- (iii) the identity
  have hHinvξ : H⁻¹ *ᵥ ξ = -(m - bs) := by
    have : ξ = -(H *ᵥ (m - bs)) := by rw [hHd, neg_neg]
    rw [this, mulVec_neg, mulVec_mulVec, hHH', one_mulVec]
  have e1 : (H - Hp) *ᵥ (H⁻¹ *ᵥ ξ) = ξ + Hp *ᵥ (m - bs) := by
    rw [hHinvξ, sub_mulVec, mulVec_neg, mulVec_neg, hHd]; abel
  have e2 : Hp⁻¹ *ᵥ (ξ + Hp *ᵥ (m - bs)) = Hp⁻¹ *ᵥ ξ + (m - bs) := by
    rw [mulVec_add, mulVec_mulVec, hpp', one_mulVec]
  refine ⟨hHge, hHd, ?_, ?_⟩
  · rw [e1, e2]; abel
  -- (iv) the remainder
  set y := ξ + Hp *ᵥ (m - bs)
  set K := (10 * s.ω * e0 + s.M3 B κ * √(sqNorm (m - bs))) * √(sqNorm (m - bs))
  have hM3 : 0 ≤ s.M3 B κ := by
    have := s.matchedC1_pos B; have := s.mismatchC1_nonneg (B := B) h.hκ
    simp only [M3, idC2]; linarith
  have hK0 : 0 ≤ K := by have := s.ω_pos; positivity
  have hy : √(sqNorm y) ≤ K := by
    refine sqrt_sqNorm_le_of_dot hK0 fun u ↦ ?_
    have hyu : y ⬝ᵥ u = -(u ⬝ᵥ (H *ᵥ (m - bs)) - u ⬝ᵥ (Hp *ᵥ (m - bs))) := by
      simp only [y, H, hHd, add_dotProduct, dotProduct_neg]
      rw [dotProduct_comm ξ u, dotProduct_comm (Hp *ᵥ (m - bs)) u]; ring
    rw [hyu, abs_neg]
    set c := iteratedFDeriv ℝ 2 (s.popJ θ S) bs ![u, m - bs]
    have hc : u ⬝ᵥ (Hp *ᵥ (m - bs)) = c := (s.iteratedFDeriv_two_popJ θ h.hn S bs u _).symm
    have hint : u ⬝ᵥ (H *ᵥ (m - bs)) - c = ∫ t in (0 : ℝ)..1,
        (iteratedFDeriv ℝ 2 (s.J D S) (bs + t • (m - bs)) ![u, m - bs] - c) := by
      rw [s.Hbar_bilin h.hn, intervalIntegral.integral_sub
        ((s.continuous_D2J_line h.hn D S bs (m - bs) u _).intervalIntegrable 0 1)
        intervalIntegrable_const, intervalIntegral.integral_const]
      simp
    rw [hc, hint]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := K * √(sqNorm u)) (f := fun t ↦
        iteratedFDeriv ℝ 2 (s.J D S) (bs + t • (m - bs)) ![u, m - bs] - c) (fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs]
      refine (hess_dev_supp h hω _ bs u (m - bs)).trans ?_
      have ht1 : √(sqNorm (bs + t • (m - bs) - bs)) ≤ √(sqNorm (m - bs)) := by
        rw [add_sub_cancel_left, sqrt_sqNorm_smul, abs_of_pos ht.1]
        exact mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2
      have := mul_le_mul_of_nonneg_left ht1 hM3
      have hu0 := Real.sqrt_nonneg (sqNorm u)
      have hd0 := Real.sqrt_nonneg (sqNorm (m - bs))
      simp only [K]
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add (le_refl (10 * s.ω * e0)) this) hu0) hd0
      nlinarith)
    rw [Real.norm_eq_abs] at hb
    simpa using hb
  have hR := hpinv y
  rw [e1]
  refine hR.trans ?_
  rw [div_le_div_iff_of_pos_right (by positivity)]
  refine hy.trans ?_
  have hd0 := Real.sqrt_nonneg (sqNorm (m - bs))
  have := s.ω_pos
  exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hM3)) hd hd0
    (by have := hd0.trans hd; positivity)

/-! ### Proposition `appB:prop:K` (Curvature margin) -/

variable (s) in
/-- The constant `c₁` of Proposition `appB:prop:K`:
`c₁ = α²(τ_x² + κ + τ_z²) + 1 + ω + {1 + ω(B + r)²}/(σ²τ_β²)`. It enters the regularity event. -/
noncomputable def propKC1 (B κ r : ℝ) : ℝ :=
  s.α ^ 2 * (s.τx ^ 2 + κ + s.τz ^ 2) + 1 + s.ω + (1 + s.ω * (B + r) ^ 2) / (s.σ ^ 2 * s.τβ ^ 2)

/-- `kᵀ E₀[H_T] k = α²(k̃ᵀGk̃ + τ_z²‖k‖²)`, `k̃ = (k, 0)`. -/
lemma quad_popH (T : Finset (Fin p)) (k : T → ℝ) :
    k ⬝ᵥ (s.popH θ T *ᵥ k) =
      s.α ^ 2 * (extZero k ⬝ᵥ (θ.G s *ᵥ extZero k) + s.τz ^ 2 * sqNorm k) := by
  rw [s.popH_eq_submatrix θ T, dot_submatrix_mulVec]
  simp only [smul_mulVec, add_mulVec, one_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
  rw [← sqNorm_eq_dot, sqNorm_extZero]

/-- On the base event, `|kᵀ(H_T - E₀[H_T])k| ≤ ωε‖k‖²` for `T ∈ 𝒰`. -/
lemma abs_quad_H_dev {sbar : ℕ} {B κ δ ε₀ r x ε : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {ω : Noise n p} (hω : ω ∈ s.baseEvent θ sbar κ B x) {T : Finset (Fin p)}
    (hT : T ∈ θ.calU sbar) (k : T → ℝ) :
    |k ⬝ᵥ (s.H (s.data θ ω) T *ᵥ k) - k ⬝ᵥ (s.popH θ T *ᵥ k)| ≤ s.ω * ε * sqNorm k := by
  have hω0 := s.ω_pos
  have hop : s.ω⁻¹ * opNormSym (s.H (s.data θ ω) T - s.popH θ T) ≤ ε :=
    (hω T hT T (subset_refl _)).2.2.2.trans (h.htol T hT)
  rw [inv_mul_le_iff₀ hω0] at hop
  have hsym : (s.H (s.data θ ω) T - s.popH θ T)ᵀ = s.H (s.data θ ω) T - s.popH θ T := by
    rw [transpose_sub, s.H_transpose, s.popH_transpose]
  have := abs_bilin_le_opNormSym hsym k k
  rw [sub_mulVec, dotProduct_sub, mul_assoc, Real.mul_self_sqrt (sqNorm_nonneg _)] at this
  exact this.trans (mul_le_mul_of_nonneg_right hop (sqNorm_nonneg _))

/-- Proposition `appB:prop:K` (Curvature margin) at a fixed `n`. Assume `GeoHyp`, D3 (with radius
`r₃`), `‖b̂_T - β_{0,T}‖ ≤ r₃` for every `T ∈ 𝒰` (which E1 gives for all large `n`), and
`2ωε ≤ ½ε₀ατ_x²`. On the base event, every `T ∈ 𝒰` satisfies
`½ε₀ατ_x² ‖k‖² ≤ kᵀ(H_T + κ_T(b̂_T)I)k ≤ c₁‖k‖²` for all `k`, with `c₁ = propKC1 B κ r`.

Status: proved. -/
theorem propK_fixed {sbar : ℕ} {B κ δ ε₀ r x ε r₃ : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {ω : Noise n p} (hω : ω ∈ s.baseEvent θ sbar κ B x) (hD3 : s.D3 θ B κ ε₀ δ r r₃)
    (hloc : ∀ T ∈ θ.calU sbar,
      √(sqNorm (s.bhat (s.data θ ω) T - restr T θ.β0)) ≤ r₃)
    (hsmall : 2 * s.ω * ε ≤ ε₀ * s.α * s.τx ^ 2 / 2) :
    ∀ T ∈ θ.calU sbar, ∀ k : T → ℝ,
      ε₀ * s.α * s.τx ^ 2 / 2 * sqNorm k ≤
          k ⬝ᵥ (s.Hk (s.data θ ω) T (s.κ (s.data θ ω) T (s.bhat (s.data θ ω) T)) *ᵥ k) ∧
        k ⬝ᵥ (s.Hk (s.data θ ω) T (s.κ (s.data θ ω) T (s.bhat (s.data θ ω) T)) *ᵥ k) ≤
          s.propKC1 B κ r * sqNorm k := by
  intro T hT k
  set D := s.data θ ω
  set m := s.bhat D T
  have hTsub : θ.supp ⊆ T := (Truth.mem_calU.1 hT).1
  have hω0 := s.ω_pos
  have hα := s.α_pos
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans h.hB
  have hk0 := sqNorm_nonneg k
  have he := h.eps_nonneg hω
  have hid := s.identities.1
  rw [s.quad_Hk]
  have hdev := abs_quad_H_dev h hω hT k
  have hq := quad_popH (s := s) (θ := θ) T k
  have hD1k := h.hD1 T hT (extZero k) (fun j hj ↦ extZero_of_not_mem k hj)
  rw [sqNorm_extZero] at hD1k
  obtain ⟨hbm, -, hbr, hbn, hvle, -⟩ := geometry_c h hω T hT
  have hv1 := s.one_le_v m
  have hn' : (0 : ℝ) < n := by exact_mod_cast h.hn
  constructor
  · -- the lower bound
    set dv := m - restr T θ.β0
    have hdv : √(sqNorm dv) ≤ r₃ := hloc T hT
    have hr3 : 0 ≤ r₃ := (Real.sqrt_nonneg _).trans hdv
    -- `kᵀ E₀[H_T] k ≥ (ατ_x² - α²δ)‖k‖²`
    have hpopH : (s.α * s.τx ^ 2 - s.α ^ 2 * δ) * sqNorm k ≤ k ⬝ᵥ (s.popH θ T *ᵥ k) := by
      rw [hq]
      have := mul_le_mul_of_nonneg_left hD1k.1 (sq_nonneg s.α)
      have e : (s.α * s.τx ^ 2 - s.α ^ 2 * δ) * sqNorm k =
          s.α ^ 2 * ((s.τx ^ 2 - δ) * sqNorm k) + s.α ^ 2 * (s.τz ^ 2 * sqNorm k) := by
        rw [← hid]; ring
      rw [e, mul_add]
      linarith
    -- `κ_T(b̂) ≥ -ω(E₀[r_T](b̂)/v(b̂) - 1) - ωε`
    have hrt := (s.baseEvent_transfer θ h.hn hω hT (subset_refl T) m).2.2.2.2
    have hrt' : s.r D T m ≤ s.E0 θ (fun D ↦ s.r D T m) + ε * s.v m := by
      have := (abs_le.1 hrt).2
      have := mul_le_mul_of_nonneg_right (h.htol T hT) (le_trans zero_le_one hv1)
      linarith
    -- `E₀[r_T](b̂) - v(b̂) ≤ Y`
    set Y := (√(θ.eD s δ) + s.α * √(κ + δ) * r₃) ^ 2 + s.α * s.τx ^ 2 * r₃ ^ 2 +
      2 * s.ω * B * r₃
    have hE : s.E0 θ (fun D ↦ s.r D T m) = s.v θ.β0 + s.α * s.τx ^ 2 * sqNorm dv + θ.QU s T m := by
      rw [s.E0_r_U θ h.hn, s.popr_eq_v θ h.hn hTsub]
    have hQ := (θ.QU_le s hTsub (h.hD1 T hT) h.hδ0 m).2
    have hQ0 := (θ.QU_le s hTsub (h.hD1 T hT) h.hδ0 m).1
    have hvdiff : s.v θ.β0 - s.v m ≤ 2 * s.ω * B * √(sqNorm dv) := by
      have em : m = restr T θ.β0 + (1 : ℝ) • dv := by simp [dv]
      have hv := s.v_restr θ hTsub
      rw [← hv, em]
      simp only [Scales.v, sqNorm_add_smul]
      have hb := abs_dot_le (restr T θ.β0) dv
      have hβ : √(sqNorm (restr T θ.β0)) ≤ B := by
        rw [sqNorm_restr (θ.β0_zero_off hTsub)]; exact h.hB
      have h1 := mul_le_mul_of_nonneg_right hβ (Real.sqrt_nonneg (sqNorm dv))
      have h2 := (abs_le.1 hb).1
      have h3 : -(restr T θ.β0 ⬝ᵥ dv) ≤ B * √(sqNorm dv) := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hω0.le
      have h5 := mul_nonneg hω0.le (sqNorm_nonneg dv)
      nlinarith
    have hX : s.E0 θ (fun D ↦ s.r D T m) - s.v m ≤ Y := by
      have h1 : (√(θ.eD s δ) + s.α * √(κ + δ) * √(sqNorm (m - restr T θ.β0))) ^ 2 ≤
          (√(θ.eD s δ) + s.α * √(κ + δ) * r₃) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hdv (mul_nonneg hα.le (Real.sqrt_nonneg (κ + δ)))
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 : sqNorm dv ≤ r₃ ^ 2 := Scales.sqNorm_le_of_sqrt_le' hdv
      have h3 := mul_le_mul_of_nonneg_left hdv (by positivity : 0 ≤ 2 * s.ω * B)
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ s.α * s.τx ^ 2)
      rw [hE]
      simp only [Y]
      linarith
    have hY0 : 0 ≤ Y := by positivity
    have hXv : (s.E0 θ (fun D ↦ s.r D T m) - s.v m) / s.v m ≤ Y := by
      rcases le_or_gt (s.E0 θ (fun D ↦ s.r D T m) - s.v m) 0 with hneg | hpos
      · exact (div_nonpos_of_nonpos_of_nonneg hneg (by linarith)).trans hY0
      · exact (div_le_self hpos.le hv1).trans hX
    have hκ : -(s.ω * Y) - s.ω * ε ≤ s.κ D T m := by
      unfold Scales.κ
      have hslab : 0 ≤ s.v m / (n * s.σ ^ 2 * s.τβ ^ 2) := by
        have := s.v_pos m; positivity
      have hdiv : s.r D T m / s.v m ≤ s.E0 θ (fun D ↦ s.r D T m) / s.v m + ε := by
        rw [div_add' _ _ _ (s.v_pos m).ne', div_le_div_iff_of_pos_right (s.v_pos m)]
        exact hrt'
      have e : s.E0 θ (fun D ↦ s.r D T m) / s.v m =
          1 + (s.E0 θ (fun D ↦ s.r D T m) - s.v m) / s.v m := by
        field_simp; ring
      rw [e] at hdiv
      have h3 : s.r D T m / s.v m ≤ 1 + Y + ε := by linarith
      have := mul_le_mul_of_nonneg_left h3 hω0.le
      linarith
    have hD3a := hD3.1
    have hdevl := (abs_le.1 hdev).1
    have k1 := mul_le_mul_of_nonneg_right hκ hk0
    have k2 : ε₀ * s.α * s.τx ^ 2 - 2 * s.ω * ε ≤
        s.α * s.τx ^ 2 - s.α ^ 2 * δ - s.ω * Y - 2 * s.ω * ε := by
      linarith [hD3.1]
    have k3 := mul_le_mul_of_nonneg_right k2 hk0
    have k4 : ε₀ * s.α * s.τx ^ 2 / 2 ≤ ε₀ * s.α * s.τx ^ 2 - 2 * s.ω * ε := by linarith
    have k5 := mul_le_mul_of_nonneg_right k4 hk0
    have e1 : (-(s.ω * Y) - s.ω * ε) * sqNorm k + (s.α * s.τx ^ 2 - s.α ^ 2 * δ) * sqNorm k -
        s.ω * ε * sqNorm k = (s.α * s.τx ^ 2 - s.α ^ 2 * δ - s.ω * Y - 2 * s.ω * ε) * sqNorm k :=
      by ring
    linarith
  · -- the upper bound
    have hpopH : k ⬝ᵥ (s.popH θ T *ᵥ k) ≤ s.α ^ 2 * (s.τx ^ 2 + κ + s.τz ^ 2) * sqNorm k := by
      rw [hq]
      have := mul_le_mul_of_nonneg_left hD1k.2 (sq_nonneg s.α)
      have e : s.α ^ 2 * (s.τx ^ 2 + κ + s.τz ^ 2) * sqNorm k =
          s.α ^ 2 * ((s.τx ^ 2 + κ) * sqNorm k) + s.α ^ 2 * (s.τz ^ 2 * sqNorm k) := by ring
      rw [e, mul_add]
      linarith
    have hωε : s.ω * ε ≤ 1 := by
      have := h.h10; have := mul_nonneg hω0.le he; linarith
    have hκ : s.κ D T m ≤ s.ω + (1 + s.ω * (B + r) ^ 2) / (s.σ ^ 2 * s.τβ ^ 2) := by
      unfold Scales.κ
      have h1 : s.ω * (1 - s.r D T m / s.v m) ≤ s.ω := by
        have := div_nonneg (s.r_nonneg D T m) (s.v_pos m).le
        nlinarith
      have h2 : s.v m / (n * s.σ ^ 2 * s.τβ ^ 2) ≤
          (1 + s.ω * (B + r) ^ 2) / (s.σ ^ 2 * s.τβ ^ 2) := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.hn
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := s.v_pos m
        have a1 : s.v m * (s.σ ^ 2 * s.τβ ^ 2) ≤ (1 + s.ω * (B + r) ^ 2) * (s.σ ^ 2 * s.τβ ^ 2) :=
          mul_le_mul_of_nonneg_right hvle (by positivity)
        have a2 : (1 + s.ω * (B + r) ^ 2) * (s.σ ^ 2 * s.τβ ^ 2) ≤
            (1 + s.ω * (B + r) ^ 2) * (n * s.σ ^ 2 * s.τβ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [mul_pos (pow_pos hσ 2) (pow_pos hτ 2)]
        linarith
      linarith
    have k1 := mul_le_mul_of_nonneg_right hκ hk0
    have hdevu := (abs_le.1 hdev).2
    have k2 := mul_le_mul_of_nonneg_right hωε hk0
    simp only [propKC1]
    have e : (s.α ^ 2 * (s.τx ^ 2 + κ + s.τz ^ 2) + 1 + s.ω +
        (1 + s.ω * (B + r) ^ 2) / (s.σ ^ 2 * s.τβ ^ 2)) * sqNorm k =
        s.α ^ 2 * (s.τx ^ 2 + κ + s.τz ^ 2) * sqNorm k + 1 * sqNorm k +
          (s.ω + (1 + s.ω * (B + r) ^ 2) / (s.σ ^ 2 * s.τβ ^ 2)) * sqNorm k := by ring
    rw [e]
    linarith

/-! ### Lemma `appB:lem:M4` (Fourth derivatives) -/

variable (s) in
/-- The constant `M₄` of Lemma `appB:lem:M4` (it enters the regularity event), with
`C_y = 2 + (τ_x² + κ)B²` and `R = B + r`:
`M₄ = 200ω{ω + α²(τ_x² + κ + τ_z²) + 1 + ω(1 + C_y + λ_+r²/4) + 2(1 + ωR²)/(σ²τ_β²)
+ ωRλ_+r/2}`. -/
noncomputable def M4reg (B κ r : ℝ) : ℝ :=
  200 * s.ω * (s.ω + (s.α ^ 2 * (s.τx ^ 2 + κ + s.τz ^ 2) + 1)
    + s.ω * (1 + (2 + (s.τx ^ 2 + κ) * B ^ 2) + s.lamPlus B κ * r ^ 2 / 4)
    + 2 * ((1 + s.ω * (B + r) ^ 2) / (s.σ ^ 2 * s.τβ ^ 2))
    + s.ω * (B + r) * (s.lamPlus B κ * (r / 2)))

/-- Lemma `appB:lem:M4` (Fourth derivatives) at a fixed `n`, under `GeoHyp`. On the base event,
for every `T ∈ 𝒰` with `‖b̂_T - β_{0,T}‖ ≤ r/2`, every `b` with `‖b - b̂_T‖ ≤ r/2` and every unit
`h`, `|D⁴J_T(b)[h, h, h, h]| ≤ M₄` with `M₄ = M4reg B κ r`, both for the line derivative `d4J` and
for the tensor `iteratedFDeriv ℝ 4`.

Status: proved. -/
theorem M4_fixed {sbar : ℕ} {B κ δ ε₀ r x ε : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {ω : Noise n p} (hω : ω ∈ s.baseEvent θ sbar κ B x) :
    ∀ T ∈ θ.calU sbar, √(sqNorm (s.bhat (s.data θ ω) T - restr T θ.β0)) ≤ r / 2 →
      ∀ b : T → ℝ, √(sqNorm (b - s.bhat (s.data θ ω) T)) ≤ r / 2 → ∀ k : T → ℝ, sqNorm k = 1 →
        |s.d4J (s.data θ ω) T b k 0| ≤ s.M4reg B κ r ∧
          |iteratedFDeriv ℝ 4 (s.J (s.data θ ω) T) b (fun _ ↦ k)| ≤ s.M4reg B κ r := by
  intro T hT hbT b hb k hk
  set D := s.data θ ω
  set m := s.bhat D T
  have hTsub : θ.supp ⊆ T := (Truth.mem_calU.1 hT).1
  have hω0 := s.ω_pos
  have hα := s.α_pos
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans h.hB
  have hr0 := h.hr.1
  have he := h.eps_nonneg hω
  have hn' : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.hn
  have hlm := s.lamMinus_pos h.hε B
  obtain ⟨hbm, -, -, -, -, -⟩ := geometry_c h hω T hT
  have hJ := s.contDiff_J D T h.hn
  have : Nonempty T := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [sqNorm, Finset.univ_eq_empty] at hk
  -- the ball
  have hbr : √(sqNorm (b - restr T θ.β0)) ≤ r := by
    have e : b - restr T θ.β0 = (b - m) + (m - restr T θ.β0) := by abel
    rw [e]; exact (sqrt_sqNorm_add_le _ _).trans (by linarith)
  have hmr : √(sqNorm (m - restr T θ.β0)) ≤ r := hbT.trans (by linarith)
  have hβ : √(sqNorm (restr T θ.β0)) ≤ B := by
    rw [sqNorm_restr (θ.β0_zero_off hTsub)]; exact h.hB
  have hbn : √(sqNorm b) ≤ B + r := by
    have e : b = (b - restr T θ.β0) + restr T θ.β0 := by abel
    rw [e]; exact (sqrt_sqNorm_add_le _ _).trans (by linarith)
  have hvle : s.v b ≤ 1 + s.ω * (B + r) ^ 2 := by
    have := Scales.sqNorm_le_of_sqrt_le' hbn
    unfold Scales.v; nlinarith
  have hv1 := s.one_le_v b
  set lp := s.lamPlus B κ
  have hgb := (geometry_b h hω T hT).1
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, √(sqNorm (m + t • (b - m) - restr T θ.β0)) ≤ r :=
    fun t ht ↦ seg_mem_ball hmr hbr ht
  have hlp0 : 0 ≤ lp := by
    have := ((hgb m hmr).1 k).1
    have := ((hgb m hmr).1 k).2
    rw [hk] at *; nlinarith
  -- the Hessian is bounded by `λ_+` on the ball
  have hop : ∀ y, √(sqNorm (y - restr T θ.β0)) ≤ r → OpBound 2 (s.J D T) y lp := by
    intro y hy
    refine opBound_two_of_diag hJ fun u ↦ ?_
    obtain ⟨h1, h2⟩ := (hgb y hy).1 u
    rw [iteratedFDeriv_two_diag, Real.sq_sqrt (sqNorm_nonneg u), abs_le]
    have := mul_nonneg hlm.le (sqNorm_nonneg u)
    constructor <;> linarith
  -- `‖∇J_T(b)‖ ≤ λ_+ r/2`
  have hgrad : √(sqNorm (s.grad D T b)) ≤ lp * (r / 2) := by
    have hd0 := Real.sqrt_nonneg (sqNorm (b - m))
    refine sqrt_sqNorm_le_of_dot (by positivity) fun u ↦ ?_
    have hg : s.grad D T b ⬝ᵥ u = u ⬝ᵥ (s.Hbar D T m b *ᵥ (b - m)) := by
      rw [s.Hbar_mulVec h.hn, s.grad_eq_zero_of_isMinimizer D T h.hn hbm, sub_zero,
        dotProduct_comm]
    rw [hg, s.Hbar_bilin h.hn]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := lp * √(sqNorm u) * √(sqNorm (b - m)))
      (f := fun t ↦ iteratedFDeriv ℝ 2 (s.J D T) (m + t • (b - m)) ![u, b - m])
      (fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs]
        have := hop _ (hseg t ⟨ht.1.le, ht.2⟩) ![u, b - m]
        rwa [prod_fin_two_sqrt, ← mul_assoc] at this)
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hint
    refine hint.trans ?_
    have := mul_le_mul_of_nonneg_left hb (mul_nonneg hlp0 (Real.sqrt_nonneg (sqNorm u)))
    linarith
  -- `r_T(b)/v(b) ≤ C_y + λ_+r²/4`
  obtain ⟨hY, -⟩ := geometry_a h hω
  have hJ0 : s.J D T 0 = sqNorm D.Y / (n * s.σ ^ 2) / 2 := by
    rw [J_eq, r_eq]
    simp [Scales.v, sqNorm, mulVec_zero]
  have hJ0' : s.J D T 0 ≤ (2 + (s.τx ^ 2 + κ) * B ^ 2) / 2 := by
    rw [hJ0, div_le_div_iff_of_pos_right (by norm_num), div_le_iff₀ (by positivity)]
    exact hY
  have hJm := hbm 0
  have hJb : s.J D T b ≤ s.J D T m + lp * (r / 2) ^ 2 / 2 := by
    set d := b - m
    have hφ := hasDerivAt_line_one hJ m d
    have hφ' := hasDerivAt_line_two hJ m d
    have hK : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        iteratedFDeriv ℝ 2 (s.J D T) (m + t • d) ![d, d] ≤ lp * sqNorm d :=
      fun t ht ↦ ((hgb _ (hseg t ht)).1 d).2
    have ht := taylor_upper (φ := fun t ↦ s.J D T (m + t • d)) hφ hφ' hK
    have h0 : iteratedFDeriv ℝ 1 (s.J D T) (m + (0 : ℝ) • d) (fun _ ↦ d) = 0 := by
      rw [zero_smul, add_zero, s.iteratedFDeriv_one_J D T h.hn,
        s.grad_eq_zero_of_isMinimizer D T h.hn hbm, zero_dotProduct]
    rw [h0] at ht
    simp only [zero_smul, add_zero, one_smul] at ht
    have hmd : m + d = b := by simp [d]
    rw [hmd] at ht
    have hd2 : sqNorm d ≤ (r / 2) ^ 2 := Scales.sqNorm_le_of_sqrt_le' hb
    have := mul_le_mul_of_nonneg_left hd2 hlp0
    linarith
  have hrv0 : 0 ≤ s.r D T b / s.v b := div_nonneg (s.r_nonneg D T b) (s.v_pos b).le
  have hrv : s.r D T b / s.v b ≤ (2 + (s.τx ^ 2 + κ) * B ^ 2) + lp * r ^ 2 / 4 := by
    have hJe := s.J_eq D T b
    have hlog : 0 ≤ Real.log (s.v b) := Real.log_nonneg hv1
    have hsl : 0 ≤ sqNorm b / (2 * n * s.σ ^ 2 * s.τβ ^ 2) := by
      have := sqNorm_nonneg b; positivity
    have e : s.r D T b / (2 * s.v b) = s.r D T b / s.v b / 2 := by
      rw [div_div, mul_comm]
    rw [e] at hJe
    nlinarith
  -- `|κ_T(b)|`
  set N := (1 + s.ω * (B + r) ^ 2) / (s.σ ^ 2 * s.τβ ^ 2)
  have hslab : s.v b / (n * s.σ ^ 2 * s.τβ ^ 2) ≤ N := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have a1 : s.v b * (s.σ ^ 2 * s.τβ ^ 2) ≤ (1 + s.ω * (B + r) ^ 2) * (s.σ ^ 2 * s.τβ ^ 2) :=
      mul_le_mul_of_nonneg_right hvle (by positivity)
    have a2 : (1 + s.ω * (B + r) ^ 2) * (s.σ ^ 2 * s.τβ ^ 2) ≤
        (1 + s.ω * (B + r) ^ 2) * (n * s.σ ^ 2 * s.τβ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [mul_pos (pow_pos hσ 2) (pow_pos hτ 2)]
    linarith
  have hslab0 : 0 ≤ s.v b / (n * s.σ ^ 2 * s.τβ ^ 2) := by have := s.v_pos b; positivity
  have hκ : |s.κ D T b| ≤
      s.ω * (1 + (2 + (s.τx ^ 2 + κ) * B ^ 2) + lp * r ^ 2 / 4) + N := by
    unfold Scales.κ
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hω0, abs_of_nonneg hslab0]
    have : |1 - s.r D T b / s.v b| ≤ 1 + (2 + (s.τx ^ 2 + κ) * B ^ 2) + lp * r ^ 2 / 4 := by
      rw [abs_le]; constructor <;> linarith
    have := mul_le_mul_of_nonneg_left this hω0.le
    linarith
  -- `λ_1(H_T)`
  have hlmax : lamMax (s.H D T) ≤ s.α ^ 2 * (s.τx ^ 2 + κ + s.τz ^ 2) + 1 := by
    refine lamMax_le fun u ↦ ?_
    have hdev := abs_quad_H_dev h hω hT u
    have hq := quad_popH (s := s) (θ := θ) T u
    have hD1u := h.hD1 T hT (extZero u) (fun j hj ↦ extZero_of_not_mem u hj)
    rw [sqNorm_extZero] at hD1u
    have hωε : s.ω * ε ≤ 1 := by
      have := h.h10; have := mul_nonneg hω0.le he; linarith
    have h1 := mul_le_mul_of_nonneg_left hD1u.2 (sq_nonneg s.α)
    have h2 := mul_le_mul_of_nonneg_right hωε (sqNorm_nonneg u)
    have e : (s.α ^ 2 * (s.τx ^ 2 + κ + s.τz ^ 2) + 1) * sqNorm u =
        s.α ^ 2 * ((s.τx ^ 2 + κ) * sqNorm u) + s.α ^ 2 * (s.τz ^ 2 * sqNorm u) +
          1 * sqNorm u := by ring
    rw [e]
    have := (abs_le.1 hdev).2
    rw [hq, mul_add] at this
    linarith
  -- assemble
  have hd4 := s.abs_d4J_le D T h.hn b k hk
  set X := s.ω + lamMax (s.H D T) + |s.κ D T b| + s.v b / (n * s.σ ^ 2 * s.τβ ^ 2)
    + s.ω * √(sqNorm b) * √(sqNorm (s.grad D T b))
  have hX0 : 0 ≤ X := by
    have h1 := lamMax_nonneg (s.dot_H_nonneg D T)
    have h2 := abs_nonneg (s.κ D T b)
    have h4 : 0 ≤ s.ω * √(sqNorm b) * √(sqNorm (s.grad D T b)) := by positivity
    simp only [X]; linarith
  have hXle : X ≤ s.ω + (s.α ^ 2 * (s.τx ^ 2 + κ + s.τz ^ 2) + 1)
      + s.ω * (1 + (2 + (s.τx ^ 2 + κ) * B ^ 2) + lp * r ^ 2 / 4) + 2 * N
      + s.ω * (B + r) * (lp * (r / 2)) := by
    have h5 : s.ω * √(sqNorm b) * √(sqNorm (s.grad D T b)) ≤ s.ω * (B + r) * (lp * (r / 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hbn hω0.le) hgrad (Real.sqrt_nonneg _)
        (by positivity)
    simp only [X]; linarith
  have hcoef : 200 * s.ω / s.v b ^ 2 ≤ 200 * s.ω := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ s.v b ^ 2 := one_le_pow₀ hv1
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 200 * s.ω)
    linarith
  have hfin : |s.d4J D T b k 0| ≤ s.M4reg B κ r := by
    refine hd4.trans ?_
    have := mul_le_mul hcoef hXle hX0 (by positivity)
    refine this.trans (le_of_eq ?_)
    simp only [M4reg, lp, N]
  exact ⟨hfin, by rw [s.iteratedFDeriv_four_J D T h.hn]; exact hfin⟩

end Scales

namespace Problem

variable {P : Problem} {s : Scales}

lemma epsB_eq (κ B ε₀ : ℝ) (n : ℕ) :
    P.epsB s κ B ε₀ n = s.epsBx (P.θ n) κ B ε₀ (Real.log n) := rfl

/-- Lemma `appB:lem:fit` (Fit of the true support). Assume A1, A2, C1, D1, the radius condition,
`ε₀ > 0` and D2 for all large `n`, and put `ε_res = e₀(log n) + c₁ε_b` with the explicit constant
`c₁ = fitC1 B κ r`, which depends only on the scales, `B`, `κ` and `r`. For all large `n`, on the
base event `𝓔₀` (`x = log n`), with `b̂ = b̂_{S₀}`: `‖b̂ - β⋆‖ ≤ ε_b`, `‖b̂ - β_{0,S₀}‖ ≤ r/2`,
`|v(b̂) - v(β⋆)| ≤ 2ω(B + r)ε_b`, `|r_{S₀}(b̂)/v(b̂) - E₀[r_{S₀}](β⋆)/v(β⋆)| ≤ ε_res`, and
`v(b̂) ≥ max{1, v(β⋆) - 2ω(B + r)ε_b}`.

Status: proved. -/
theorem fit (hA1 : P.A1) (hA2 : P.A2) {B κ r ε₀ : ℝ} {δD : ℕ → ℝ}
    (hC1 : P.C1 B) (hD1 : P.D1 s κ δD) (hr : s.RadiusCond B r) (hε : 0 < ε₀)
    (hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r) :
    ∀ᶠ n in atTop, ∀ ω ∈ s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n),
      √(sqNorm (s.bhat (s.data (P.θ n) ω) (P.θ n).supp - s.betaStar (P.θ n))) ≤
          P.epsB s κ B ε₀ n ∧
        √(sqNorm (s.bhat (s.data (P.θ n) ω) (P.θ n).supp - restr (P.θ n).supp (P.θ n).β0)) ≤
          r / 2 ∧
        |s.v (s.bhat (s.data (P.θ n) ω) (P.θ n).supp) - s.v (s.betaStar (P.θ n))| ≤
          2 * s.ω * (B + r) * P.epsB s κ B ε₀ n ∧
        |s.r (s.data (P.θ n) ω) (P.θ n).supp (s.bhat (s.data (P.θ n) ω) (P.θ n).supp) /
              s.v (s.bhat (s.data (P.θ n) ω) (P.θ n).supp)
            - s.E0 (P.θ n) (fun D ↦ s.r D (P.θ n).supp (s.betaStar (P.θ n))) /
              s.v (s.betaStar (P.θ n))| ≤
          s.tol (P.θ n) κ B (Real.log n) 0 + s.fitC1 B κ r * P.epsB s κ B ε₀ n ∧
        max 1 (s.v (s.betaStar (P.θ n)) - 2 * s.ω * (B + r) * P.epsB s κ B ε₀ n) ≤
          s.v (s.bhat (s.data (P.θ n) ω) (P.θ n).supp) := by
  obtain ⟨n0, hn0⟩ := hC1.exists
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hn0
  obtain ⟨-, -, -, hb⟩ := orders_b s hA1 hA2 (κ := κ) hε hB0
  have hsmall := hb.eventually (Iic_mem_nhds (by linarith [hr.1] : (0 : ℝ) < r / 4))
  filter_upwards [eventually_geoHyp hA1 hA2 hC1 hD1 hr hε hD2, hsmall] with n h hεb
  intro ω hω
  exact Scales.fit_fixed h hω hεb

/-- Lemma `appB:lem:dir`(a) (Fit identity). Assume A1, A2, C1, D1, the radius condition, `ε₀ > 0`
and D2 for all large `n`. For all large `n`, on the base event `𝓔₀` (`x = log n`), with
`b̂ = b̂_{S₀}`, `ξ = ∇J_{S₀}(β⋆)`, `𝐇 = ∫₀¹ ∇²J_{S₀}(β⋆ + s(b̂ - β⋆)) ds` (`Hbar`) and
`H⋆ = ∇²E₀[J_{S₀}](β⋆)` (`popHess`): `𝐇 ⪰ λ₋I`, `𝐇(b̂ - β⋆) = -ξ`, the identity `appB:eq:fitid`,
and the second term of `appB:eq:fitid` has norm at most `c₁(|S₀| + log n)/n` with the explicit
constant `c₁ = dirC1 B κ ε₀`.

Status: proved. -/
theorem dir_a (hA1 : P.A1) (hA2 : P.A2) {B κ r ε₀ : ℝ} {δD : ℕ → ℝ}
    (hC1 : P.C1 B) (hD1 : P.D1 s κ δD) (hr : s.RadiusCond B r) (hε : 0 < ε₀)
    (hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r) :
    ∀ᶠ n in atTop, ∀ ω ∈ s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n),
      (∀ k, s.lamMinus ε₀ B * sqNorm k ≤ k ⬝ᵥ (s.Hbar (s.data (P.θ n) ω) (P.θ n).supp
        (s.betaStar (P.θ n)) (s.bhat (s.data (P.θ n) ω) (P.θ n).supp) *ᵥ k)) ∧
      s.Hbar (s.data (P.θ n) ω) (P.θ n).supp (s.betaStar (P.θ n))
          (s.bhat (s.data (P.θ n) ω) (P.θ n).supp) *ᵥ
          (s.bhat (s.data (P.θ n) ω) (P.θ n).supp - s.betaStar (P.θ n)) =
        -s.grad (s.data (P.θ n) ω) (P.θ n).supp (s.betaStar (P.θ n)) ∧
      s.bhat (s.data (P.θ n) ω) (P.θ n).supp - s.betaStar (P.θ n) =
        -((s.popHess (P.θ n) (P.θ n).supp (s.betaStar (P.θ n)))⁻¹ *ᵥ
            s.grad (s.data (P.θ n) ω) (P.θ n).supp (s.betaStar (P.θ n))) +
          (s.popHess (P.θ n) (P.θ n).supp (s.betaStar (P.θ n)))⁻¹ *ᵥ
            ((s.Hbar (s.data (P.θ n) ω) (P.θ n).supp (s.betaStar (P.θ n))
                (s.bhat (s.data (P.θ n) ω) (P.θ n).supp)
              - s.popHess (P.θ n) (P.θ n).supp (s.betaStar (P.θ n))) *ᵥ
              ((s.Hbar (s.data (P.θ n) ω) (P.θ n).supp (s.betaStar (P.θ n))
                (s.bhat (s.data (P.θ n) ω) (P.θ n).supp))⁻¹ *ᵥ
                s.grad (s.data (P.θ n) ω) (P.θ n).supp (s.betaStar (P.θ n)))) ∧
      √(sqNorm ((s.popHess (P.θ n) (P.θ n).supp (s.betaStar (P.θ n)))⁻¹ *ᵥ
            ((s.Hbar (s.data (P.θ n) ω) (P.θ n).supp (s.betaStar (P.θ n))
                (s.bhat (s.data (P.θ n) ω) (P.θ n).supp)
              - s.popHess (P.θ n) (P.θ n).supp (s.betaStar (P.θ n))) *ᵥ
              ((s.Hbar (s.data (P.θ n) ω) (P.θ n).supp (s.betaStar (P.θ n))
                (s.bhat (s.data (P.θ n) ω) (P.θ n).supp))⁻¹ *ᵥ
                s.grad (s.data (P.θ n) ω) (P.θ n).supp (s.betaStar (P.θ n)))))) ≤
        s.dirC1 B κ ε₀ * ((P.s0 n + Real.log n) / n) := by
  obtain ⟨n0, hn0⟩ := hC1.exists
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hn0
  obtain ⟨-, -, -, hb⟩ := orders_b s hA1 hA2 (κ := κ) hε hB0
  obtain ⟨hρ, -, hle⟩ := orders_a hA1 hA2
  have hsmall := hb.eventually (Iic_mem_nhds (by linarith [hr.1] : (0 : ℝ) < r / 4))
  have hρ4 : ∀ᶠ n in atTop, P.ρ n ≤ 1 / 4 :=
    hρ.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [eventually_geoHyp hA1 hA2 hC1 hD1 hr hε hD2, hsmall, eventually_orders hA1,
    hle, hρ4] with n h hεb hord hlen hρn
  intro ω hω
  obtain ⟨h1, h2, h3, h4⟩ := Scales.dir_a_fixed h hω hεb
  refine ⟨h1, h2, h3, h4.trans ?_⟩
  obtain ⟨-, -, -, -, hlog, -, -, hn1⟩ := hord
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  set q := (P.s0 n + Real.log n) / n
  have hq0 : 0 ≤ q := by positivity
  have hq : q ≤ P.ρ n := by rw [div_le_iff₀ hn', mul_comm]; exact hlen.1
  have hu0 : (P.θ n).uval (Real.log n) 0 / n = 4 * q := by
    simp only [q, Truth.uval, s0, Nat.cast_zero, zero_mul, add_zero]; ring
  set M := 1 + √(s.τx ^ 2 + κ) * (B + s.τz⁻¹)
  set e0 := s.tol (P.θ n) κ B (Real.log n) 0
  have he0 : e0 ≤ 48 * M * √q :=
    s.tol_le (P.θ n) hB0 (by rw [hu0]; positivity) hu0.le (by linarith)
  have he00 : 0 ≤ e0 := s.tol_nonneg (P.θ n) hB0 (by rw [hu0]; positivity)
  have hlm := s.lamMinus_pos hε B
  set c := 2 * √s.ω / s.lamMinus ε₀ B
  have hc : 0 ≤ c := by positivity
  have hM3 : 0 ≤ s.M3 B κ := by
    have := s.matchedC1_pos B; have := s.mismatchC1_nonneg (B := B) hD1.1
    simp only [Scales.M3, Scales.idC2]; linarith
  have hεe : s.epsBx (P.θ n) κ B ε₀ (Real.log n) = c * e0 := by
    simp only [Scales.epsBx, c, e0]; ring
  rw [hεe]
  set A := (10 * s.ω + s.M3 B κ * c) * c / (2 * s.lamMinus ε₀ B)
  have hA : 0 ≤ A := by have := s.ω_pos; positivity
  have e : (10 * s.ω * e0 + s.M3 B κ * (c * e0)) * (c * e0) / (2 * s.lamMinus ε₀ B) =
      A * e0 ^ 2 := by simp only [A]; field_simp
  have hD : s.dirC1 B κ ε₀ * q = A * ((48 * M) ^ 2 * q) := by
    simp only [Scales.dirC1, A, c, M]; ring
  rw [e, hD]
  refine mul_le_mul_of_nonneg_left ?_ hA
  have := pow_le_pow_left₀ he00 he0 2
  rw [mul_pow, Real.sq_sqrt hq0] at this
  exact this

/-- Under E1, for every `η > 0`, for all large `n`, on the base event, `‖b̂_T - (β⋆, 0_A)‖ ≤ η` for
every `T ∈ 𝒰` (the argument of the final claim of `appB:thm:geometry`, with `η` for `r/4`).

Status: proved. -/
theorem eventually_bhat_near (hA1 : P.A1) (hA2 : P.A2) {B κ r ε₀ CF η : ℝ} {δD : ℕ → ℝ}
    (hC1 : P.C1 B) (hD1 : P.D1 s κ δD) (hr : s.RadiusCond B r) (hε : 0 < ε₀)
    (hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r) (hE1 : P.E1 s CF) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ ω ∈ s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n),
      ∀ T ∈ (P.θ n).calU (P.sbar n),
        √(sqNorm (s.bhat (s.data (P.θ n) ω) T - pad T (s.betaStar (P.θ n)))) ≤ η := by
  obtain ⟨n0, hn0⟩ := hC1.exists
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hn0
  obtain ⟨-, -, hmom, -⟩ := orders_b s hA1 hA2 (κ := κ) hε hB0
  obtain ⟨hρ, -, hle⟩ := orders_a hA1 hA2
  have hlam := s.lamMinus_pos hε B
  set c := max CF 0
  have hc0 : 0 ≤ c := le_max_right _ _
  have hlim : Tendsto (fun n ↦ (s.lamMinus ε₀ B)⁻¹ *
      (s.α * √(c * P.ρ n) + 2 * √s.ω * P.epsMom s κ B n)) atTop (𝓝 0) := by
    have t1 : Tendsto (fun n ↦ √(c * P.ρ n)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto _).comp (hρ.const_mul c)
      rwa [mul_zero, Real.sqrt_zero] at this
    have := ((t1.const_mul s.α).add (hmom.const_mul (2 * √s.ω))).const_mul
      (s.lamMinus ε₀ B)⁻¹
    rwa [mul_zero, mul_zero, add_zero, mul_zero] at this
  have hsmall := hlim.eventually (Iic_mem_nhds hη)
  filter_upwards [eventually_geoHyp hA1 hA2 hC1 hD1 hr hε hD2, hE1, hle, eventually_orders hA1,
    hsmall] with n h hE hρn hord hsm
  intro ω hω T hT
  set θ := P.θ n
  set ℓ := Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
  have hℓ : 1 ≤ ℓ := hord.1
  have hA : ((T \ θ.supp).card : ℝ) ≤ P.sbar n := by exact_mod_cast (Truth.mem_calU.1 hT).2
  have hL : ∀ j ∉ θ.supp, |s.scoreBias θ j| ≤ √(CF * ℓ) := by
    intro j hj
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hE j hj)
  have hd := Scales.geometry_d h hω T hT _ hL
  have hn' : (0 : ℝ) < n := by exact_mod_cast h.hn
  set a : ℝ := ((T \ θ.supp).card : ℝ) / n
  have ha : 0 ≤ a := by positivity
  have haℓ : a * ℓ ≤ P.ρ n := by
    simp only [a]
    rw [div_mul_eq_mul_div, div_le_iff₀ hn']
    have := mul_le_mul_of_nonneg_right hA (by linarith : (0 : ℝ) ≤ ℓ)
    linarith [hρn.2.1]
  have hsq : √a * √(CF * ℓ) ≤ √(c * P.ρ n) := by
    rw [← Real.sqrt_mul ha]
    refine Real.sqrt_le_sqrt ?_
    have h1 : a * (CF * ℓ) ≤ a * (c * ℓ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) ha
    have h2 : a * (c * ℓ) = c * (a * ℓ) := by ring
    have h3 := mul_le_mul_of_nonneg_left haℓ hc0
    linarith
  have hα := s.α_pos
  refine hd.trans (le_trans ?_ hsm)
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hlam.le)
  have := mul_le_mul_of_nonneg_left hsq hα.le
  rw [mul_assoc]
  linarith

/-- Proposition `appB:prop:K` (Curvature margin). Assume A1, A2, C1, Condition `cond:calibration`
(`Problem.Calibration`: D1, the radius condition, D2 and D3 with radius `r₃`) and E1. With the
explicit constant `c₁ = propKC1 B κ r`, which depends only on `σ, τ_x, τ_z, τ_β, B, κ, r`: for all
large `n`, on the base event `𝓔₀`, every `T ∈ 𝒰` satisfies
`½ε₀ατ_x² I ⪯ H_T + κ_T(b̂_T)I ⪯ c₁I`, written on the quadratic forms.

Status: proved. -/
theorem propK (hA1 : P.A1) (hA2 : P.A2) {B κ ε₀ r r₃ CF : ℝ} {δD : ℕ → ℝ} (hC1 : P.C1 B)
    (hcal : P.Calibration s B κ ε₀ r r₃ δD) (hE1 : P.E1 s CF) :
    ∀ᶠ n in atTop, ∀ ω ∈ s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n),
      ∀ T ∈ (P.θ n).calU (P.sbar n), ∀ k : T → ℝ,
        ε₀ * s.α * s.τx ^ 2 / 2 * sqNorm k ≤
            k ⬝ᵥ (s.Hk (s.data (P.θ n) ω) T
              (s.κ (s.data (P.θ n) ω) T (s.bhat (s.data (P.θ n) ω) T)) *ᵥ k) ∧
          k ⬝ᵥ (s.Hk (s.data (P.θ n) ω) T
              (s.κ (s.data (P.θ n) ω) T (s.bhat (s.data (P.θ n) ω) T)) *ᵥ k) ≤
            s.propKC1 B κ r * sqNorm k := by
  obtain ⟨hε, -, hr, hr3, hD1, hD23⟩ := hcal
  have hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r := hD23.mono fun _ h ↦ h.1
  obtain ⟨n0, hn0⟩ := hC1.exists
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hn0
  obtain ⟨-, -, hmom, -⟩ := orders_b s hA1 hA2 (κ := κ) hε hB0
  have hω0 := s.ω_pos
  have hpos : 0 < ε₀ * s.α * s.τx ^ 2 / (4 * s.ω) := by
    have := s.α_pos; have := s.τx_pos; positivity
  have hsmall := hmom.eventually (Iic_mem_nhds hpos)
  filter_upwards [eventually_geoHyp hA1 hA2 hC1 hD1 hr hε hD2, hD23,
    eventually_bhat_near hA1 hA2 hC1 hD1 hr hε hD2 hE1 (half_pos hr3), hsmall]
    with n h hD hnear hs
  intro ω hω
  refine Scales.propK_fixed h hω hD.2 (fun T hT ↦ ?_) ?_
  · have hTsub : (P.θ n).supp ⊆ T := (Truth.mem_calU.1 hT).1
    obtain ⟨⟨-, -, hhD, -⟩, -, -⟩ :=
      s.identification (P.θ n) h.hn h.hB h.hκ h.hδ0 h.hδ h.hD1 h.hr h.hε h.hD2
    have hpad : √(sqNorm (pad T (s.betaStar (P.θ n)) - restr T (P.θ n).β0)) ≤ r₃ / 2 := by
      rw [s.pad_sub_restr (P.θ n), sqNorm_pad hTsub]; exact hhD.trans hD.2.2
    have e : s.bhat (s.data (P.θ n) ω) T - restr T (P.θ n).β0 =
        (s.bhat (s.data (P.θ n) ω) T - pad T (s.betaStar (P.θ n))) +
          (pad T (s.betaStar (P.θ n)) - restr T (P.θ n).β0) := by abel
    rw [e]
    refine (sqrt_sqNorm_add_le _ _).trans ?_
    linarith [hnear ω hω T hT]
  · rw [le_div_iff₀ (by positivity)] at hs
    linarith

/-- Lemma `appB:lem:M4` (Fourth derivatives). Assume A1, A2, C1, D1, the radius condition, `ε₀ > 0`
and D2 for all large `n`. With the explicit constant `M₄ = M4reg B κ r`, which depends only on
`σ, τ_x, τ_z, τ_β, B, κ, r`: for all large `n`, on the base event `𝓔₀`, for every `T ∈ 𝒰` with
`‖b̂_T - β_{0,T}‖ ≤ r/2`, every `b` with `‖b - b̂_T‖ ≤ r/2` and every unit `h`,
`|D⁴J_T(b)[h, h, h, h]| ≤ M₄` (line derivative `d4J` and tensor form).

Status: proved. -/
theorem fourth_deriv (hA1 : P.A1) (hA2 : P.A2) {B κ r ε₀ : ℝ} {δD : ℕ → ℝ}
    (hC1 : P.C1 B) (hD1 : P.D1 s κ δD) (hr : s.RadiusCond B r) (hε : 0 < ε₀)
    (hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r) :
    ∀ᶠ n in atTop, ∀ ω ∈ s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n),
      ∀ T ∈ (P.θ n).calU (P.sbar n),
        √(sqNorm (s.bhat (s.data (P.θ n) ω) T - restr T (P.θ n).β0)) ≤ r / 2 →
        ∀ b : T → ℝ, √(sqNorm (b - s.bhat (s.data (P.θ n) ω) T)) ≤ r / 2 →
        ∀ k : T → ℝ, sqNorm k = 1 →
          |s.d4J (s.data (P.θ n) ω) T b k 0| ≤ s.M4reg B κ r ∧
            |iteratedFDeriv ℝ 4 (s.J (s.data (P.θ n) ω) T) b (fun _ ↦ k)| ≤ s.M4reg B κ r :=
  (eventually_geoHyp hA1 hA2 hC1 hD1 hr hε hD2).mono fun _ h _ hω ↦ Scales.M4_fixed h hω

end Problem

end BayesEIVR
