import BayesEIVR.AppA.Derivs
import BayesEIVR.AppA.Upper
import BayesEIVR.Gaussian
import BayesEIVR.Det

/-!
# The quartic Jensen lower bound on the normalized integral

Paper: Appendix A, Lemma `appA:lem:jensen` (Quartic Jensen lower bound), displays
`appA:eq:jensen-rate` and `appA:eq:jensen-chain`.

Let `S` be nonempty, `b̂` a global minimizer with `Q = ∇²J_S(b̂) ≻ 0`, and
`𝓑 = {h : ‖h‖² ≤ 4|S|/(n λ_min(Q))}`. For `h ∈ 𝓑`, Taylor's formula of order four along
`s ↦ J_S(b̂ + s h)` on `[0, 1]` (with `∇J_S(b̂) = 0`) gives
`J_S(b̂ + h) - min J_S ≤ ½ hᵀQh + ⅙ D³J_S(b̂)[h,h,h] + M₄ ‖h‖⁴/24`. The cubic term is odd in `h`,
so averaging the integrand at `h` and `-h` (Lebesgue measure is invariant under negation) and
`e^{-t} + e^{t} ≥ 2` remove it. With the Gaussian weight `G(h) = exp(-(n/2) hᵀQh)`, of total mass
`Ñ_S`, the elementary form `e^y ≥ e^c (1 + y - c)` of Jensen's inequality gives
`e^{n min J_S} m_S ≥ P exp(-n M₄ E/(24 P))`, where `P = ∫_𝓑 G ≥ Ñ_S (1 - χ²_{|S|}(4|S|)) > Ñ_S/2`
and `E = ∫ ‖h‖⁴ G = Ñ_S n⁻² {(tr Q⁻¹)² + 2 tr Q⁻²} ≤ Ñ_S |S|(|S|+2)/(n λ_min(Q))²`.

The paper writes the bound with conditional probabilities and expectations under
`h ∼ N(0, (nQ)⁻¹)`; here the same quantities appear as integrals against `G`, with
`P{𝓑} = P/Ñ_S` and `E[‖h‖⁴] = E/Ñ_S`. Line derivatives of order four are related to the
unit-direction quantity `D⁴J_S(b)[e,e,e,e] = s.d4J D S b e 0` by the shift and homogeneity
identities `d4J_shift` and `d4J_smul`, proved through uniqueness of derivatives.
-/

open MeasureTheory Matrix Set

namespace BayesEIVR

/-! ### Fourth-order Taylor bound on `[0, 1]` -/

/-- Taylor's formula of order four with an upper bound on the fourth derivative: if
`φ'''' ≤ K` on `[0, 1]`, then `φ(1) ≤ φ(0) + φ'(0) + φ''(0)/2 + φ'''(0)/6 + K/24`. -/
lemma taylor4_upper {φ φ₁ φ₂ φ₃ φ₄ : ℝ → ℝ} {K : ℝ} (h₀ : ∀ u, HasDerivAt φ (φ₁ u) u)
    (h₁ : ∀ u, HasDerivAt φ₁ (φ₂ u) u) (h₂ : ∀ u, HasDerivAt φ₂ (φ₃ u) u)
    (h₃ : ∀ u, HasDerivAt φ₃ (φ₄ u) u) (hK : ∀ u ∈ Icc (0 : ℝ) 1, φ₄ u ≤ K) :
    φ 1 ≤ φ 0 + φ₁ 0 + φ₂ 0 / 2 + φ₃ 0 / 6 + K / 24 := by
  set g : ℝ → ℝ := fun u ↦ φ u + φ₁ u * (1 - u) + φ₂ u * (1 - u) ^ 2 / 2
    + φ₃ u * (1 - u) ^ 3 / 6 + K * (1 - u) ^ 4 / 24 with hg_def
  have hg : ∀ u, HasDerivAt g ((φ₄ u - K) * (1 - u) ^ 3 / 6) u := by
    intro u
    have hl : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub 1
    have := ((((h₀ u).add ((h₁ u).mul hl)).add (((h₂ u).mul (hl.pow 2)).div_const 2)).add
      (((h₃ u).mul (hl.pow 3)).div_const 6)).add (((hl.pow 4).const_mul K).div_const 24)
    convert this using 1
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl,
      show (4 : ℕ) - 1 = 3 from rfl, pow_one, Pi.pow_apply]
    ring
  have hanti : AntitoneOn g (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun u _ ↦ (hg u).continuousAt.continuousWithinAt) (fun u _ ↦ (hg u).hasDerivWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    have h1 := hK u (Ioo_subset_Icc_self hu)
    have h2 : 0 ≤ (1 - u) ^ 3 := pow_nonneg (by linarith [hu.2]) 3
    have : (φ₄ u - K) * (1 - u) ^ 3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h2
    linarith
  have := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [g] at this
  norm_num at this
  linarith

/-! ### Trace bounds for the inverse of a positive definite matrix -/

section Trace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma diag_eq_quad_single (N : Matrix ι ι ℝ) (i : ι) :
    N i i = Pi.single i 1 ⬝ᵥ (N *ᵥ Pi.single i 1) := by simp

lemma sqNorm_single (i : ι) : sqNorm (Pi.single i (1 : ℝ) : ι → ℝ) = 1 := by
  simp [sqNorm, Pi.single_apply]

/-- If `A ⪰ μ I` with `μ > 0`, then `‖A⁻¹ y‖² ≤ ‖y‖²/μ²`. -/
lemma sqNorm_inv_mulVec_le {A : Matrix ι ι ℝ} {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ x : ι → ℝ, μ * sqNorm x ≤ x ⬝ᵥ (A *ᵥ x)) (hdet : IsUnit A.det) (y : ι → ℝ) :
    sqNorm (A⁻¹ *ᵥ y) ≤ sqNorm y / μ ^ 2 := by
  set x := A⁻¹ *ᵥ y
  have hy : A *ᵥ x = y := by simp [x, mulVec_mulVec, mul_nonsing_inv _ hdet]
  have h1 := h x
  rw [hy] at h1
  have h2 := dot_sq_le x y
  have hX := sqNorm_nonneg x
  have hY := sqNorm_nonneg y
  rw [le_div_iff₀ (by positivity)]
  rcases eq_or_lt_of_le hX with h0 | hpos
  · rw [← h0]; nlinarith
  · have h3 : (μ * sqNorm x) ^ 2 ≤ (x ⬝ᵥ y) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h4 : μ ^ 2 * sqNorm x * sqNorm x ≤ sqNorm y * sqNorm x := by nlinarith
    have := le_of_mul_le_mul_right h4 hpos
    linarith

/-- For positive definite `A ⪰ μ I`, `μ > 0`: `0 ≤ tr A⁻¹ ≤ d/μ` and `tr A⁻² ≤ d/μ²`,
`d = |ι|`. -/
lemma trace_inv_bounds {A : Matrix ι ι ℝ} (hA : A.PosDef) {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ x : ι → ℝ, μ * sqNorm x ≤ x ⬝ᵥ (A *ᵥ x)) :
    0 ≤ (A⁻¹).trace ∧ (A⁻¹).trace ≤ Fintype.card ι / μ ∧
      (A⁻¹ * A⁻¹).trace ≤ Fintype.card ι / μ ^ 2 := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det _).mp hA.isUnit
  have hAt : Aᵀ = A := by
    have := hA.1
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using this
  have hsymm : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hAt]
  refine ⟨?_, ?_, ?_⟩
  · unfold trace
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [diag]
    rw [diag_eq_quad_single A⁻¹ i]
    have := hA.inv.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1)
    simpa only [star_trivial] using this
  · unfold trace
    calc ∑ i, diag A⁻¹ i ≤ ∑ _i : ι, 1 / μ := Finset.sum_le_sum fun i _ ↦ by
          simp only [diag]
          rw [diag_eq_quad_single A⁻¹ i]
          have := quad_inv_le hμ h hdet (Pi.single i 1)
          rwa [sqNorm_single] at this
      _ = _ := by simp [Finset.card_univ]; ring
  · unfold trace
    calc ∑ i, diag (A⁻¹ * A⁻¹) i ≤ ∑ _i : ι, 1 / μ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          simp only [diag]
          rw [diag_eq_quad_single (A⁻¹ * A⁻¹) i, ← mulVec_mulVec, dotProduct_mulVec,
            ← mulVec_transpose,
            hsymm, ← sqNorm_eq_dot]
          have := sqNorm_inv_mulVec_le hμ h hdet (Pi.single i 1)
          rwa [sqNorm_single] at this
      _ = _ := by simp [Finset.card_univ]; ring

end Trace

namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p) (S : Finset (Fin p))

/-! ### Line derivatives of order three and four: shift and homogeneity -/

/-- The third line derivative `u ↦ D³J_S(x + u h)[h,h,h]`, written through the line quadratics
based at `x`; `d3line x h 0 = d3J x h`. -/
noncomputable def d3line (x h : S → ℝ) (u : ℝ) : ℝ :=
  F3q (s.v x) (2 * s.ω * (x ⬝ᵥ h)) (s.ω * sqNorm h) (s.r D S x)
    (2 * ((s.H D S *ᵥ x - s.g D S) ⬝ᵥ h)) (h ⬝ᵥ (s.H D S *ᵥ h)) u

lemma hasDerivAt_d3line (x h : S → ℝ) (u : ℝ) :
    HasDerivAt (s.d3line D S x h) (s.d4J D S x h u) u :=
  s.hasDerivAt_d3_line D S x h u

lemma d3line_zero (x h : S → ℝ) : s.d3line D S x h 0 = s.d3J D S x h := rfl

/-- Shift of the base point along the line: `D³` at parameter `t` from `x + u h` is `D³` at
parameter `u + t` from `x`. -/
lemma d3line_shift (hn : 0 < n) (x h : S → ℝ) (u t : ℝ) :
    s.d3line D S (x + u • h) h t = s.d3line D S x h (u + t) := by
  have h1 := s.hasDerivAt_hess_line D S hn (x + u • h) h t
  have h2 := (s.hasDerivAt_hess_line D S hn x h (u + t)).comp_const_add u t
  have heq : (fun t : ℝ ↦ h ⬝ᵥ (s.hess D S (x + u • h + t • h) *ᵥ h)) =
      fun t ↦ h ⬝ᵥ (s.hess D S (x + (u + t) • h) *ᵥ h) := by
    funext t; rw [add_smul, add_assoc]
  rw [heq] at h1
  exact h1.unique h2

/-- Shift of the base point for the fourth line derivative:
`d4J (x + u h) h t = d4J x h (u + t)`. -/
lemma d4J_shift (hn : 0 < n) (x h : S → ℝ) (u t : ℝ) :
    s.d4J D S (x + u • h) h t = s.d4J D S x h (u + t) := by
  have h1 := s.hasDerivAt_d3line D S (x + u • h) h t
  have h2 := (s.hasDerivAt_d3line D S x h (u + t)).comp_const_add u t
  have heq : s.d3line D S (x + u • h) h = fun t ↦ s.d3line D S x h (u + t) :=
    funext (s.d3line_shift D S hn x h u)
  rw [heq] at h1
  exact h1.unique h2

/-- Homogeneity of the third line derivative: `d3line x (c e) t = c³ d3line x e (c t)`. -/
lemma d3line_smul (hn : 0 < n) (x e : S → ℝ) (c t : ℝ) :
    s.d3line D S x (c • e) t = c ^ 3 * s.d3line D S x e (c * t) := by
  have h1 := s.hasDerivAt_hess_line D S hn x (c • e) t
  have h2 := ((s.hasDerivAt_hess_line D S hn x e (c * t)).comp t
    ((hasDerivAt_id t).const_mul c)).const_mul (c ^ 2)
  have heq : (fun t : ℝ ↦ (c • e) ⬝ᵥ (s.hess D S (x + t • (c • e)) *ᵥ (c • e))) =
      fun t ↦ c ^ 2 * ((fun t ↦ e ⬝ᵥ (s.hess D S (x + t • e) *ᵥ e)) ∘ (fun t ↦ c * id t)) t := by
    funext t
    simp only [Function.comp, id, smul_smul, mul_comm t c, mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    ring
  rw [heq] at h1
  have := h1.unique h2
  change s.d3line D S x (c • e) t = _ at this
  rw [this]; simp only [d3line]; ring

/-- Homogeneity of the fourth line derivative: `d4J x (c e) t = c⁴ d4J x e (c t)`. -/
lemma d4J_smul (hn : 0 < n) (x e : S → ℝ) (c t : ℝ) :
    s.d4J D S x (c • e) t = c ^ 4 * s.d4J D S x e (c * t) := by
  have h1 := s.hasDerivAt_d3line D S x (c • e) t
  have h2 := ((s.hasDerivAt_d3line D S x e (c * t)).comp t
    ((hasDerivAt_id t).const_mul c)).const_mul (c ^ 3)
  have heq : s.d3line D S x (c • e) =
      fun t ↦ c ^ 3 * (s.d3line D S x e ∘ (fun t ↦ c * id t)) t := by
    funext t; exact s.d3line_smul D S hn x e c t
  rw [heq] at h1
  rw [h1.unique h2]; ring

/-- The fourth line derivative from `x` in direction `h ≠ 0` at parameter `u` is `‖h‖⁴` times the
fourth derivative at `x + u h` in the unit direction `h/‖h‖`. -/
lemma d4J_eq_unit (hn : 0 < n) (x h : S → ℝ) (hh : h ≠ 0) (u : ℝ) :
    s.d4J D S x h u =
      sqNorm h ^ 2 * s.d4J D S (x + u • h) ((Real.sqrt (sqNorm h))⁻¹ • h) 0 ∧
      sqNorm ((Real.sqrt (sqNorm h))⁻¹ • h) = 1 := by
  have hp := sqNorm_pos hh
  set c := Real.sqrt (sqNorm h)
  have hc : 0 < c := Real.sqrt_pos.mpr hp
  have hce : c • (c⁻¹ • h) = h := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  refine ⟨?_, ?_⟩
  · have e1 : s.d4J D S x h u = s.d4J D S (x + u • h) h 0 := by
      rw [s.d4J_shift D S hn, add_zero]
    have e2 : s.d4J D S (x + u • h) h 0 = s.d4J D S (x + u • h) (c • (c⁻¹ • h)) 0 := by
      rw [hce]
    rw [e1, e2, s.d4J_smul D S hn, mul_zero, show c ^ 4 = (c ^ 2) ^ 2 by ring,
      Real.sq_sqrt hp.le]
  · rw [sqNorm_smul, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

lemma d4J_zero_dir (hn : 0 < n) (x : S → ℝ) (u : ℝ) : s.d4J D S x 0 u = 0 := by
  have := s.d4J_smul D S hn x 0 0 u
  rwa [zero_smul, zero_pow (by norm_num), zero_mul] at this

/-! ### Taylor's formula of order four at the minimizer -/

/-- Lemma `appA:lem:jensen`, Taylor step: if `D⁴J_S(b)[e,e,e,e] ≤ M₄` for unit `e` and
`‖b - b̂‖² ≤ R`, then for `‖h‖² ≤ R`,
`J_S(b̂ + h) ≤ J_S(b̂) + ½ hᵀ∇²J_S(b̂)h + ⅙ D³J_S(b̂)[h,h,h] + M₄ ‖h‖⁴/24`.

Status: proved. -/
theorem J_taylor4 (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh) {M₄ R : ℝ}
    (hM : ∀ b e : S → ℝ, sqNorm e = 1 → sqNorm (b - bh) ≤ R → s.d4J D S b e 0 ≤ M₄)
    (h : S → ℝ) (hh : sqNorm h ≤ R) :
    s.J D S (bh + h) ≤ s.J D S bh + h ⬝ᵥ (s.hess D S bh *ᵥ h) / 2 + s.d3J D S bh h / 6
      + M₄ * sqNorm h ^ 2 / 24 := by
  have hK : ∀ u ∈ Icc (0 : ℝ) 1, s.d4J D S bh h u ≤ M₄ * sqNorm h ^ 2 := by
    intro u hu
    by_cases h0 : h = 0
    · subst h0; rw [s.d4J_zero_dir D S hn]; simp [sqNorm]
    obtain ⟨he, hunit⟩ := s.d4J_eq_unit D S hn bh h h0 u
    rw [he, mul_comm]
    have hb : sqNorm (bh + u • h - bh) ≤ R := by
      rw [add_sub_cancel_left, sqNorm_smul]
      have : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      nlinarith [sqNorm_nonneg h]
    exact mul_le_mul_of_nonneg_right (hM _ _ hunit hb) (sq_nonneg _)
  have := taylor4_upper (φ := fun u ↦ s.J D S (bh + u • h))
    (φ₁ := fun u ↦ s.grad D S (bh + u • h) ⬝ᵥ h)
    (φ₂ := fun u ↦ h ⬝ᵥ (s.hess D S (bh + u • h) *ᵥ h)) (φ₃ := s.d3line D S bh h)
    (φ₄ := s.d4J D S bh h)
    (fun u ↦ s.hasDerivAt_J_line D S hn bh h u) (fun u ↦ s.hasDerivAt_grad_line D hn bh h u)
    (fun u ↦ s.hasDerivAt_hess_line D S hn bh h u) (fun u ↦ s.hasDerivAt_d3line D S bh h u) hK
  simp only [one_smul, zero_smul, add_zero] at this
  rw [s.grad_eq_zero_of_isMinimizer D S hn hbh, zero_dotProduct, d3line_zero] at this
  linarith

/-- The cubic term is odd at a minimizer: `D³J_S(b̂)[-h,-h,-h] = -D³J_S(b̂)[h,h,h]`. -/
lemma d3J_neg (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh) (h : S → ℝ) :
    s.d3J D S bh (-h) = -s.d3J D S bh h := by
  rw [s.d3J_at_min D S hn hbh, s.d3J_at_min D S hn hbh]
  simp only [dotProduct_neg, neg_dotProduct, mulVec_neg]
  ring

end Scales

lemma quad_neg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (h : ι → ℝ) :
    (-h) ⬝ᵥ (M *ᵥ -h) = h ⬝ᵥ (M *ᵥ h) := by
  simp [mulVec_neg]

lemma sqNorm_neg {ι : Type*} [Fintype ι] (h : ι → ℝ) : sqNorm (-h) = sqNorm h := by
  simp [sqNorm]

namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p) (S : Finset (Fin p))

/-! ### The lower bound -/

/-- The Gaussian normalizer with precision `nQ` is the Laplace value:
`(2π)^{|S|/2} det(nQ)^{-1/2} = Ñ_S`. -/
lemma normalizer_eq (hn : 0 < n) {bh : S → ℝ} (hQ : (s.hess D S bh).PosDef) :
    Real.sqrt (2 * Real.pi) ^ Fintype.card S / Real.sqrt ((n : ℝ) • s.hess D S bh).det =
      s.Ntilde D S bh := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hdet := hQ.det_pos
  rw [Ntilde, det_smul, Fintype.card_coe, Real.sqrt_mul' _ hdet.le, sqrt_pow_eq hn'.le,
    Real.sqrt_div' _ hn'.le, div_pow]
  have : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  field_simp

variable [Nonempty S]

lemma lamMin_hess_pos {bh : S → ℝ} (hQ : (s.hess D S bh).PosDef) :
    0 < lamMin (s.hess D S bh) := by
  obtain ⟨m, hm, hmq⟩ := exists_pos_mul_le_quad_of_posDef hQ
  exact lt_of_lt_of_le hm (le_lamMin hmq)

/-- Lemma `appA:lem:jensen` (Quartic Jensen lower bound), display `appA:eq:jensen-rate`, for any
admissible quartic constant: let `S` be nonempty, `b̂` a global minimizer with
`Q = ∇²J_S(b̂) ≻ 0`, and `M₄ ≥ 0` with `D⁴J_S(b)[e,e,e,e] ≤ M₄` for every unit `e` and every `b`
with `‖b - b̂‖² ≤ 4|S|/(n λ_min(Q))`. Then
`log(Ñ_S/(e^{n min J_S} m_S)) ≤ log 2 + M₄ |S|(|S|+2)/(12 n λ_min(Q)²)`.

Status: proved. -/
theorem jensen_lower (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh)
    (hQ : (s.hess D S bh).PosDef) {M₄ : ℝ} (hM₄ : 0 ≤ M₄)
    (hM : ∀ b e : S → ℝ, sqNorm e = 1 →
      sqNorm (b - bh) ≤ 4 * S.card / (n * lamMin (s.hess D S bh)) → s.d4J D S b e 0 ≤ M₄) :
    Real.log (s.Ntilde D S bh / (Real.exp (n * s.minJ D S) * s.m D S)) ≤
      Real.log 2 + M₄ * S.card * (S.card + 2) / (12 * n * lamMin (s.hess D S bh) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlam : 0 < lamMin (s.hess D S bh) := s.lamMin_hess_pos D S hQ
  have hnorm := s.normalizer_eq D S hn hQ
  have hN0 : 0 < s.Ntilde D S bh := by
    rw [← hnorm]
    exact div_pos (pow_pos (Real.sqrt_pos.mpr (by positivity)) _)
      (Real.sqrt_pos.mpr (hQ.smul hn').det_pos)
  have hd1 : 1 ≤ S.card := by
    obtain ⟨⟨i, hi⟩⟩ := ‹Nonempty S›
    exact Finset.card_pos.mpr ⟨i, hi⟩
  set Q := s.hess D S bh with hQdef
  set lam := lamMin Q with hlam_def
  set N := s.Ntilde D S bh with hN
  set d : ℕ := S.card with hd
  set R : ℝ := 4 * d / (n * lam) with hR
  set A : Matrix S S ℝ := (n : ℝ) • Q with hA_def
  have hA : A.PosDef := hQ.smul hn'
  have hAq : ∀ x, x ⬝ᵥ (A *ᵥ x) = n * (x ⬝ᵥ (Q *ᵥ x)) := by
    intro x; rw [hA_def, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hlowA : ∀ x : S → ℝ, (n * lam) * sqNorm x ≤ x ⬝ᵥ (A *ᵥ x) := by
    intro x; rw [hAq]; have := lamMin_mul_le_quad Q x; nlinarith
  -- the Gaussian weight `G(h) = exp(-(n/2) hᵀQh)`, of total mass `Ñ_S`
  have hqcont : Continuous fun x : S → ℝ ↦ x ⬝ᵥ (A *ᵥ x) := by
    unfold dotProduct mulVec dotProduct; fun_prop
  set G : (S → ℝ) → ℝ := fun x ↦ Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / 2) with hG
  have hGcont : Continuous G := Real.continuous_exp.comp (hqcont.neg.div_const 2)
  have hG0 : ∀ x, 0 ≤ G x := fun x ↦ (Real.exp_pos _).le
  have hGint : Integrable G := by
    have := integrable_exp_quad_add_linear A hA 0
    simpa only [zero_dotProduct, add_zero] using this
  have hZ : ∫ x, G x = N := by
    have := integral_exp_quad_add_linear A hA 0
    simp only [zero_dotProduct, add_zero, zero_div, Real.exp_zero, mul_one] at this
    rw [this, hnorm]
  -- the fourth moment `∫ ‖h‖⁴ G = Ñ_S n⁻²{(tr Q⁻¹)² + 2 tr Q⁻²} ≤ Ñ_S |S|(|S|+2)/(nλ)²`
  set W₀ := ∫ x, sqNorm x ^ 2 * G x with hW₀_def
  have hW₀int : Integrable fun x ↦ sqNorm x ^ 2 * G x := integrable_sqNorm_sq_mul_exp_quad A hA
  have hW₀0 : 0 ≤ W₀ := integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hG0 x)
  have hW₀ : W₀ ≤ N * (d * (d + 2) / (n * lam) ^ 2) := by
    have := integral_sqNorm_sq_mul_exp_quad A hA
    rw [hnorm] at this
    obtain ⟨t0, t1, t2⟩ := trace_inv_bounds hA (mul_pos hn' hlam) hlowA
    rw [Fintype.card_coe] at t1 t2
    rw [hW₀_def, this]
    apply mul_le_mul_of_nonneg_left _ hN0.le
    have : (A⁻¹).trace ^ 2 ≤ (d / (n * lam)) ^ 2 := pow_le_pow_left₀ t0 t1 2
    calc _ ≤ (d / (n * lam)) ^ 2 + 2 * (d / (n * lam) ^ 2) := by linarith
      _ = _ := by ring
  -- the ball `𝓑` has Gaussian mass `P > Ñ_S/2`
  set B : Set (S → ℝ) := {x | sqNorm x ≤ R} with hB_def
  have hBm : MeasurableSet B := measurableSet_le continuous_sqNorm.measurable measurable_const
  set P := ∫ x in B, G x with hP_def
  have hP : N / 2 < P := by
    have hsub : Bᶜ ⊆ {x | (4 * d : ℝ) < x ⬝ᵥ (A *ᵥ x)} := by
      intro x hx
      simp only [hB_def, mem_compl_iff, mem_ofPred_eq, not_le] at hx
      rw [mem_ofPred_eq]
      have h4 : n * lam * R = 4 * d := by rw [hR]; field_simp
      have h5 := mul_lt_mul_of_pos_left hx (mul_pos hn' hlam)
      linarith [hlowA x]
    have htail : ∫ x in Bᶜ, G x ≤ N * chiSqTail d (4 * d) := by
      calc ∫ x in Bᶜ, G x ≤ ∫ x in {x | (4 * d : ℝ) < x ⬝ᵥ (A *ᵥ x)}, G x :=
            setIntegral_mono_set hGint.integrableOn (ae_of_all _ hG0)
              (Filter.EventuallySubset.of_subset hsub)
        _ = N * chiSqTail d (4 * d) := by
            rw [hG, setIntegral_exp_quad_tail A hA, hnorm, Fintype.card_coe]
    have hchi := chiSqTail_four_mul_lt_half hd1
    have hsplit := integral_add_compl hBm hGint
    rw [hZ] at hsplit
    nlinarith
  have hP0 : 0 < P := by linarith
  -- Jensen's inequality in the form `e^y ≥ e^c (1 + y - c)`
  set g : (S → ℝ) → ℝ := fun x ↦ G x * Real.exp (-(n * M₄ * sqNorm x ^ 2 / 24)) with hg_def
  have hgcont : Continuous g := hGcont.mul (Real.continuous_exp.comp (by fun_prop))
  have hgint : Integrable g := by
    refine hGint.mono' hgcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG0 x) (Real.exp_pos _).le)]
    have : Real.exp (-(n * M₄ * sqNorm x ^ 2 / 24)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := sqNorm_nonneg x; simp only [neg_nonpos]; positivity)
    simpa only [hg_def, mul_one] using mul_le_mul_of_nonneg_left this (hG0 x)
  have hJ : P * Real.exp (-(n * M₄ * W₀ / (24 * P))) ≤ ∫ x in B, g x := by
    set c := -(n * M₄ * W₀ / (24 * P)) with hc
    have hpt : ∀ x, Real.exp c * ((1 - c) * G x - n * M₄ / 24 * (sqNorm x ^ 2 * G x)) ≤ g x := by
      intro x
      have h1 := Real.add_one_le_exp (-(n * M₄ * sqNorm x ^ 2 / 24) - c)
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos c)] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 (hG0 x)
      calc _ = G x * ((-(n * M₄ * sqNorm x ^ 2 / 24) - c + 1) * Real.exp c) := by ring
        _ ≤ g x := h3
    have hint1 : Integrable fun x ↦
        Real.exp c * ((1 - c) * G x - n * M₄ / 24 * (sqNorm x ^ 2 * G x)) :=
      ((hGint.const_mul _).sub (hW₀int.const_mul _)).const_mul _
    have hW : ∫ x in B, sqNorm x ^ 2 * G x ≤ W₀ :=
      setIntegral_le_integral hW₀int (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (hG0 x))
    have hlin : ∫ x in B, Real.exp c * ((1 - c) * G x - n * M₄ / 24 * (sqNorm x ^ 2 * G x)) =
        Real.exp c * ((1 - c) * P - n * M₄ / 24 * ∫ x in B, sqNorm x ^ 2 * G x) := by
      rw [integral_const_mul, integral_sub (hGint.integrableOn.const_mul _)
        (hW₀int.integrableOn.const_mul _), integral_const_mul, integral_const_mul]
    have hmono := setIntegral_mono (s := B) hint1.integrableOn hgint.integrableOn
      (fun x ↦ hpt x)
    rw [hlin] at hmono
    have hcP : c * P = -(n * M₄ * W₀ / 24) := by rw [hc]; field_simp
    have hge : P ≤ (1 - c) * P - n * M₄ / 24 * ∫ x in B, sqNorm x ^ 2 * G x := by
      have : 0 ≤ n * M₄ / 24 * (W₀ - ∫ x in B, sqNorm x ^ 2 * G x) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith
    calc P * Real.exp c
        ≤ Real.exp c * ((1 - c) * P - n * M₄ / 24 * ∫ x in B, sqNorm x ^ 2 * G x) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hge (Real.exp_pos c).le
      _ ≤ ∫ x in B, g x := hmono
  -- symmetrization: the cubic term is removed by averaging at `h` and `-h`
  have hminJ : s.minJ D S = s.J D S bh := ((s.isMinimizer_iff D S bh).mp hbh).symm
  set F : (S → ℝ) → ℝ := fun b ↦ Real.exp (n * s.minJ D S) * Real.exp (-(n * s.J D S b))
    with hF_def
  have hF : Integrable F := s.integrable_normalized D S hn
  set f : (S → ℝ) → ℝ := fun h ↦ F (bh + h) with hf_def
  have hfint : Integrable f := hF.comp_add_left bh
  have hfnint : Integrable fun h ↦ f (-h) := hfint.comp_neg
  have hf0 : ∀ h, 0 ≤ f h := fun h ↦ by positivity
  have hI : Real.exp (n * s.minJ D S) * s.m D S = ∫ h, f h := by
    rw [normalized_eq, ← integral_add_left_eq_self F bh]
  have hI2 : ∫ h, f h = ∫ h, (f h + f (-h)) / 2 := by
    rw [integral_div, integral_add hfint hfnint, integral_neg_eq_self f]; ring
  have hpt : ∀ h, B.indicator g h ≤ (f h + f (-h)) / 2 := by
    intro h
    by_cases hBh : h ∈ B
    · rw [indicator_of_mem hBh]
      have hB' : sqNorm (-h) ≤ R := by rw [sqNorm_neg]; exact hBh
      have t1 := s.J_taylor4 D S hn hbh hM h hBh
      have t2 := s.J_taylor4 D S hn hbh hM (-h) hB'
      rw [s.d3J_neg D S hn hbh, quad_neg, sqNorm_neg] at t2
      set q := h ⬝ᵥ (Q *ᵥ h)
      set k := s.d3J D S bh h
      set m4 := M₄ * sqNorm h ^ 2 / 24
      set L := -(n * (q / 2 + m4)) with hL
      set t := n * k / 6 with ht
      have e1 : Real.exp L * Real.exp (-t) ≤ f h := by
        simp only [hf_def, hF_def]
        rw [← Real.exp_add, ← Real.exp_add, hminJ]
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left t1 hn'.le
        rw [hL, ht]; linarith
      have e2 : Real.exp L * Real.exp t ≤ f (-h) := by
        simp only [hf_def, hF_def]
        rw [← Real.exp_add, ← Real.exp_add, hminJ]
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left t2 hn'.le
        rw [hL, ht]; linarith
      have e3 : g h = Real.exp L := by
        simp only [hg_def, hG]
        rw [← Real.exp_add, hAq]
        congr 1; ring
      have e4 : 2 ≤ Real.exp (-t) + Real.exp t := by
        linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
      have := mul_le_mul_of_nonneg_left e4 (Real.exp_pos L).le
      linarith
    · rw [indicator_of_notMem hBh]; linarith [hf0 h, hf0 (-h)]
  have hsym : ∫ x in B, g x ≤ Real.exp (n * s.minJ D S) * s.m D S := by
    calc ∫ x in B, g x = ∫ h, B.indicator g h := (integral_indicator hBm).symm
      _ ≤ ∫ h, (f h + f (-h)) / 2 :=
          integral_mono (hgint.indicator hBm) ((hfint.add hfnint).div_const 2) hpt
      _ = _ := by rw [hI, hI2]
  -- conclusion
  set X := Real.exp (n * s.minJ D S) * s.m D S with hX
  have hX0 : 0 < X := mul_pos (Real.exp_pos _) (s.m_pos_and_le D S hn).1
  set K := M₄ * d * (d + 2) / (12 * n * lam ^ 2) with hK
  have hcK : n * M₄ * W₀ / (24 * P) ≤ K := by
    have h1 : n * M₄ * W₀ / (24 * P) ≤ n * M₄ * W₀ / (12 * N) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h2 : n * M₄ * W₀ / (12 * N) ≤ n * M₄ * (N * (d * (d + 2) / (n * lam) ^ 2)) / (12 * N) := by
      gcongr
    refine h1.trans (h2.trans_eq ?_)
    rw [hK]; field_simp
  have hXlow : N / 2 * Real.exp (-K) ≤ X :=
    calc N / 2 * Real.exp (-K) ≤ P * Real.exp (-(n * M₄ * W₀ / (24 * P))) :=
          mul_le_mul hP.le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hP0.le
      _ ≤ X := hJ.trans hsym
  have hratio : N / X ≤ 2 * Real.exp K := by
    rw [div_le_iff₀ hX0]
    have hk : Real.exp K * Real.exp (-K) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos K]
  calc Real.log (N / X) ≤ Real.log (2 * Real.exp K) := Real.log_le_log (div_pos hN0 hX0) hratio
    _ = Real.log 2 + K := by rw [Real.log_mul (by norm_num) (Real.exp_pos K).ne', Real.log_exp]

end Scales

/-! ### The constant `M_{4,S}` and the statement of the paper -/

namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p) (S : Finset (Fin p))

lemma continuous_v' : Continuous fun b : S → ℝ ↦ s.v b := by unfold v; fun_prop

lemma continuous_r : Continuous fun b : S → ℝ ↦ s.r D S b := by unfold r resid; fun_prop

lemma continuous_κ : Continuous fun b : S → ℝ ↦ s.κ D S b := by
  unfold κ
  have hv := s.continuous_v' S
  exact (continuous_const.mul (continuous_const.sub ((s.continuous_r D S).div hv
    fun b ↦ (s.v_pos b).ne'))).add (hv.div_const _)

lemma continuous_grad : Continuous fun b : S → ℝ ↦ s.grad D S b := by
  unfold grad
  have hv := s.continuous_v' S
  have hk := s.continuous_κ D S
  have hH : Continuous fun b : S → ℝ ↦ s.H D S *ᵥ b := continuous_const.matrix_mulVec continuous_id
  exact (hv.inv₀ fun b ↦ (s.v_pos b).ne').smul
    ((hH.sub continuous_const).add (hk.smul continuous_id))

/-- The set `{D⁴J_S(b)[h,h,h,h] : ‖h‖ = 1, ‖b - b̂‖² ≤ R}` of Lemma `appA:lem:jensen`. -/
def d4Set (bh : S → ℝ) (R : ℝ) : Set ℝ :=
  {y | ∃ b e : S → ℝ, sqNorm e = 1 ∧ sqNorm (b - bh) ≤ R ∧ s.d4J D S b e 0 = y}

/-- Lemma `appA:lem:jensen`, finiteness of `M_{4,S}`: the fourth derivatives in unit directions
over a closed ball are bounded above, since by `appA:eq:M4` (`abs_d4J_le`) they are bounded by a
function continuous in `b`, which is bounded on the compact ball.

Status: proved. -/
theorem bddAbove_d4Set (hn : 0 < n) (bh : S → ℝ) (R : ℝ) : BddAbove (s.d4Set D S bh R) := by
  set K := {b : S → ℝ | sqNorm (b - bh) ≤ R}
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_sqNorm.comp (continuous_id.sub continuous_const))
        continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := bh) (r := Real.sqrt R)).subset fun b hb ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 := norm_sq_le_sqNorm (b - bh)
    have hb' : sqNorm (b - bh) ≤ R := hb
    exact (le_abs_self _).trans (Real.abs_le_sqrt (h1.trans hb'))
  have hv := s.continuous_v' S
  have hΦ : Continuous fun b : S → ℝ ↦ 200 * s.ω / s.v b ^ 2 *
      (s.ω + lamMax (s.H D S) + |s.κ D S b| + s.v b / (n * s.σ ^ 2 * s.τβ ^ 2)
        + s.ω * Real.sqrt (sqNorm b) * Real.sqrt (sqNorm (s.grad D S b))) := by
    refine (continuous_const.div (hv.pow 2) fun b ↦ pow_ne_zero 2 (s.v_pos b).ne').mul ?_
    have hk := s.continuous_κ D S
    have hg := s.continuous_grad D S
    have h1 : Continuous fun b : S → ℝ ↦ Real.sqrt (sqNorm (s.grad D S b)) :=
      Real.continuous_sqrt.comp (continuous_sqNorm.comp hg)
    have h2 : Continuous fun b : S → ℝ ↦ Real.sqrt (sqNorm b) :=
      Real.continuous_sqrt.comp continuous_sqNorm
    exact ((continuous_const.add hk.abs).add (hv.div_const _)).add
      ((continuous_const.mul h2).mul h1)
  obtain ⟨C, hC⟩ := hKc.bddAbove_image hΦ.continuousOn
  refine ⟨C, ?_⟩
  rintro y ⟨b, e, he, hb, rfl⟩
  exact (le_abs_self _).trans ((s.abs_d4J_le D S hn b e he).trans (hC ⟨b, hb, rfl⟩))

/-- `M_{4,S} = max{0, sup{D⁴J_S(b)[h,h,h,h] : ‖h‖ = 1, ‖b - b̂‖² ≤ 4|S|/(n λ_min(∇²J_S(b̂)))}}`
of Lemma `appA:lem:jensen`. -/
noncomputable def M4 (bh : S → ℝ) : ℝ :=
  max 0 (sSup (s.d4Set D S bh (4 * S.card / (n * lamMin (s.hess D S bh)))))

lemma M4_nonneg (bh : S → ℝ) : 0 ≤ s.M4 D S bh := le_max_left _ _

lemma d4J_le_M4 (hn : 0 < n) (bh b e : S → ℝ) (he : sqNorm e = 1)
    (hb : sqNorm (b - bh) ≤ 4 * S.card / (n * lamMin (s.hess D S bh))) :
    s.d4J D S b e 0 ≤ s.M4 D S bh :=
  (le_csSup (s.bddAbove_d4Set D S hn bh _) ⟨b, e, he, hb, rfl⟩).trans (le_max_right _ _)

variable [Nonempty S]

/-- Lemma `appA:lem:jensen` (Quartic Jensen lower bound), display `appA:eq:jensen-rate`, as stated
in the paper: for nonempty `S` and a global minimizer `b̂` with `∇²J_S(b̂) ≻ 0`,
`log(Ñ_S/(e^{n min J_S} m_S)) ≤ log 2 + M_{4,S} |S|(|S|+2)/(12 n λ_min{∇²J_S(b̂)}²)`.

Status: proved. -/
theorem jensen_rate (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh)
    (hQ : (s.hess D S bh).PosDef) :
    Real.log (s.Ntilde D S bh / (Real.exp (n * s.minJ D S) * s.m D S)) ≤
      Real.log 2 + s.M4 D S bh * S.card * (S.card + 2)
        / (12 * n * lamMin (s.hess D S bh) ^ 2) :=
  s.jensen_lower D S hn hbh hQ (s.M4_nonneg D S bh) fun b e he hb ↦
    s.d4J_le_M4 D S hn bh b e he hb

end Scales

end BayesEIVR
