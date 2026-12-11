import BayesEIVR.AppD.AddsumAux1
import BayesEIVR.AppD.Phi

/-!
# The addition sum: linear algebra and the gradient at the padded fit

Paper: Appendix D (`app:supermodels`), proof of Theorem `appD:thm:addsum`, the base-event
reduction (items `appD:it:base-fit`, `appD:it:base-gain`, `appD:it:base-quad`).

* Eigenbases of symmetric matrices: Parseval's identity `addParseval`, the quadratic form in the
  eigenbasis `addEig_quad`, and the completed square `addCompleteSq`.
* The bilinear form of the Hessian matrix `hess` (`addHess_dot`).
* `addGrad_le`: on the base event, `‖∇J_U(b, 0_A)‖ ≤ α(|A|/n)^{1/2}L + 2ω^{1/2}ε + λ₊‖b - β⋆‖`
  for every `b` within `r` of `β_{0,S₀}`, where `L` bounds the score biases (item
  `appD:it:base-gain`, first claim, with `b = b̂_{S₀}`).
-/

open MeasureTheory Matrix Filter

namespace BayesEIVR

/-! ### Eigenbases -/

section Eigen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Parseval's identity in an orthonormal eigenbasis: `∑ᵢ (eᵢ·u)(eᵢ·w) = u·w`. -/
lemma addParseval {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u w : ι → ℝ) :
    ∑ i, (⇑(hM.eigenvectorBasis i) ⬝ᵥ u) * (⇑(hM.eigenvectorBasis i) ⬝ᵥ w) = u ⬝ᵥ w := by
  have := (hM.eigenvectorBasis).sum_inner_mul_inner (WithLp.toLp 2 u) (WithLp.toLp 2 w)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
  rw [dotProduct_comm u w, ← this]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [dotProduct_comm (⇑(hM.eigenvectorBasis i)) w]

omit [Fintype ι] [DecidableEq ι] in
lemma addHerm_transpose {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : Mᵀ = M := by
  have := hM.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- `dᵀMd = ∑ᵢ μᵢ(eᵢ·d)²` in an orthonormal eigenbasis. -/
lemma addEig_quad {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (d : ι → ℝ) :
    d ⬝ᵥ (M *ᵥ d) = ∑ i, hM.eigenvalues i * (⇑(hM.eigenvectorBasis i) ⬝ᵥ d) ^ 2 := by
  rw [← addParseval hM d (M *ᵥ d)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have e : ⇑(hM.eigenvectorBasis i) ⬝ᵥ (M *ᵥ d) =
      hM.eigenvalues i * (⇑(hM.eigenvectorBasis i) ⬝ᵥ d) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, addHerm_transpose hM,
      hM.mulVec_eigenvectorBasis i, smul_dotProduct, smul_eq_mul]
  rw [e]; ring

/-- `‖d‖² = ∑ᵢ (eᵢ·d)²` in an orthonormal eigenbasis. -/
lemma addEig_sqNorm {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (d : ι → ℝ) :
    sqNorm d = ∑ i, (⇑(hM.eigenvectorBasis i) ⬝ᵥ d) ^ 2 := by
  rw [sqNorm_eq_dot, ← addParseval hM d d]
  simp [sq]

/-- `eᵢᵀMeᵢ = μᵢ`. -/
lemma addEig_val {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (i : ι) :
    ⇑(hM.eigenvectorBasis i) ⬝ᵥ (M *ᵥ ⇑(hM.eigenvectorBasis i)) = hM.eigenvalues i :=
  eigenvalue_quad hM i

end Eigen

/-- Completing the square: `-cx - (l/2)x² ≤ c²/(2l)` for `l > 0`. -/
lemma addCompleteSq {c x l : ℝ} (hl : 0 < l) : -(c * x) - l / 2 * x ^ 2 ≤ c ^ 2 / (2 * l) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (c + l * x)]

/-- `uᵀ(x yᵀ)w = (u·x)(y·w)`. -/
lemma addDot_vecMulVec {ι : Type*} [Fintype ι] (u x y w : ι → ℝ) :
    u ⬝ᵥ (vecMulVec x y *ᵥ w) = (u ⬝ᵥ x) * (y ⬝ᵥ w) := by
  simp only [dotProduct, mulVec, vecMulVec_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

namespace Scales

variable (s : Scales) {n p : ℕ}

/-- The bilinear form of the Hessian matrix `hess` (`appA:eq:hessgen`). -/
lemma addHess_dot (D : Data n p) (S : Finset (Fin p)) (b u w : S → ℝ) :
    u ⬝ᵥ (s.hess D S b *ᵥ w) =
      (s.v b)⁻¹ * (u ⬝ᵥ (s.H D S *ᵥ w) + s.κ D S b * (u ⬝ᵥ w))
      - 2 * s.ω / s.v b ^ 2 * ((u ⬝ᵥ b) * ((s.H D S *ᵥ b - s.g D S) ⬝ᵥ w)
          + (u ⬝ᵥ (s.H D S *ᵥ b - s.g D S)) * (b ⬝ᵥ w))
      + 2 * s.ω ^ 2 / s.v b ^ 2 * (2 * s.r D S b / s.v b - 1) * ((u ⬝ᵥ b) * (b ⬝ᵥ w)) := by
  simp only [hess, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, addDot_vecMulVec]

variable {s} {θ : Truth n p}

/-- The Hessian bounds of Theorem `appB:thm:geometry`(b) in matrix form: on the base event, for
`T ∈ 𝒰` and `‖b - β_{0,T}‖ ≤ r`, `λ₋‖z‖² ≤ zᵀ∇²J_T(b)z ≤ λ₊‖z‖²` and `‖D³J_T(b)‖_op ≤ M₃`. -/
lemma addHess_ball {sbar : ℕ} {B κ δ ε₀ r x ε : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {ω : Noise n p} (hω : ω ∈ s.baseEvent θ sbar κ B x) {T : Finset (Fin p)}
    (hT : T ∈ θ.calU sbar) {b : T → ℝ} (hb : √(sqNorm (b - restr T θ.β0)) ≤ r) :
    (∀ z : T → ℝ, s.lamMinus ε₀ B * sqNorm z ≤ z ⬝ᵥ (s.hess (s.data θ ω) T b *ᵥ z) ∧
      z ⬝ᵥ (s.hess (s.data θ ω) T b *ᵥ z) ≤ s.lamPlus B κ * sqNorm z) ∧
    OpBound 3 (s.J (s.data θ ω) T) b (s.M3 B κ) := by
  obtain ⟨h1, h2⟩ := ((geometry_b h hω) T hT).1 b hb
  refine ⟨fun z ↦ ?_, h2⟩
  have := h1 z
  rwa [← Scales.iteratedFDeriv_two_diag, s.iteratedFDeriv_two_J _ T h.hn] at this

/-- The gradient at a padded point near the fit of the true support (proof of Theorem
`appD:thm:addsum`, item `appD:it:base-gain`): on the base event, for `U ∈ 𝒰`, every `b` with
`‖b - β_{0,S₀}‖ ≤ r` and every `L ≥ |L_j|` (`j ∉ S₀`),
`‖∇J_U(b, 0_A)‖ ≤ α(|U \ S₀|/n)^{1/2}L + 2ω^{1/2}ε + λ₊‖b - β⋆‖`.

Status: proved. -/
theorem addGrad_le {sbar : ℕ} {B κ δ ε₀ r x ε : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {ω : Noise n p} (hω : ω ∈ s.baseEvent θ sbar κ B x) {U : Finset (Fin p)}
    (hU : U ∈ θ.calU sbar) {b : θ.supp → ℝ} (hb0 : √(sqNorm (b - restr θ.supp θ.β0)) ≤ r)
    {L : ℝ} (hL : ∀ j ∉ θ.supp, |s.scoreBias θ j| ≤ L) :
    √(sqNorm (s.grad (s.data θ ω) U (pad U b))) ≤
      s.α * √(((U \ θ.supp).card : ℝ) / n) * L + 2 * √s.ω * ε
        + s.lamPlus B κ * √(sqNorm (b - s.betaStar θ)) := by
  set D := s.data θ ω
  have hTsub : θ.supp ⊆ U := (Truth.mem_calU.1 hU).1
  obtain ⟨⟨-, -, hhD, hhD4⟩, -, -⟩ :=
    s.identification θ h.hn h.hB h.hκ h.hδ0 h.hδ h.hD1 h.hr h.hε h.hD2
  have hr0 := h.hr.1
  set xs := pad U (s.betaStar θ)
  set x0 := pad U b
  have hxs : √(sqNorm (xs - restr U θ.β0)) ≤ r := by
    rw [s.pad_sub_restr θ, sqNorm_pad hTsub]; linarith
  have hx0 : √(sqNorm (x0 - restr U θ.β0)) ≤ r := by
    rw [pad_sub_restr' θ, sqNorm_pad hTsub]; exact hb0
  set l := x0 - xs
  have hl : √(sqNorm l) = √(sqNorm (b - s.betaStar θ)) := by
    have e : l = pad U (b - s.betaStar θ) := pad_sub'' b (s.betaStar θ)
    rw [e, sqNorm_pad hTsub]
  have hlp := s.lamPlus_pos (B := B) h.hκ
  have hlm := s.lamMinus_pos h.hε B
  -- the increment from `xs` to `x0`
  have hOp : ∀ t ∈ Set.Icc (0 : ℝ) 1, OpBound 2 (s.J D U) (xs + t • l) (s.lamPlus B κ) := by
    intro t ht
    obtain ⟨hq, -⟩ := addHess_ball h hω hU (seg_mem_ball hxs hx0 ht)
    exact s.opBound_two_of_hess D U h.hn (fun z ↦ (mul_nonneg hlm.le (sqNorm_nonneg z)).trans
      (hq z).1) fun z ↦ (hq z).2
  have hinc : ∀ w : U → ℝ, |s.grad D U x0 ⬝ᵥ w - s.grad D U xs ⬝ᵥ w| ≤
      s.lamPlus B κ * (√(sqNorm l) * √(sqNorm w)) := by
    intro w
    have := s.grad_increment_le D U h.hn xs l w hOp
    rwa [show xs + l = x0 by simp [l]] at this
  -- the gradient at `xs`
  have hsplit : ∀ w : U → ℝ, s.grad D U xs ⬝ᵥ w =
      s.popGrad θ U xs ⬝ᵥ w + iteratedFDeriv ℝ 1 (s.Jdev θ D U) xs (fun _ ↦ w) := by
    intro w
    rw [← s.iteratedFDeriv_one_J D U h.hn, s.iteratedFDeriv_J_split θ h.hn,
      s.iteratedFDeriv_one_popJ θ h.hn]
  have hT1 := h.htol U hU
  have hω0 := s.ω_pos
  have he0 := h.eps_nonneg hω
  have hdev : ∀ w : U → ℝ, |iteratedFDeriv ℝ 1 (s.Jdev θ D U) xs (fun _ ↦ w)| ≤
      2 * √s.ω * ε * √(sqNorm w) := by
    intro w
    have := ((s.baseEvent_transfer θ h.hn hω hU (subset_refl U) xs).2.1.mono
      (by gcongr : 2 * √s.ω * s.tol θ κ B x (U \ θ.supp).card ≤ 2 * √s.ω * ε)) (fun _ ↦ w)
    rwa [Fin.prod_univ_one] at this
  -- the population gradient
  set g := s.popGrad θ U xs
  set a : ℝ := ((U \ θ.supp).card : ℝ) / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast h.hn
  have ha : 0 ≤ a := by positivity
  have hα := s.α_pos
  have hg : √(sqNorm g) ≤ s.α * √a * L := by
    have hgi : ∀ i : U, g i ^ 2 ≤
        if (i : Fin p) ∉ θ.supp then s.α ^ 2 * L ^ 2 / n else 0 := by
      intro i
      obtain ⟨g1, g2⟩ := s.grad_pad θ h.hn hTsub i
      by_cases hi : (i : Fin p) ∈ θ.supp
      · rw [show g i = 0 from g1 hi]; simp [hi]
      · rw [show g i = _ from g2 hi]
        simp only [hi, not_false_eq_true, ite_true]
        have hv := s.one_le_v (s.betaStar θ)
        have hL2 : s.scoreBias θ i ^ 2 ≤ L ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hL _ hi) 2
        have hsn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
        rw [mul_pow, div_pow, mul_pow, hsn]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hn']
        have hv2 : 1 ≤ s.v (s.betaStar θ) ^ 2 := one_le_pow₀ hv
        have hαL : 0 ≤ s.α ^ 2 * s.scoreBias θ i ^ 2 := by positivity
        have k0 : s.α ^ 2 * s.scoreBias θ i ^ 2 ≤ s.α ^ 2 * L ^ 2 :=
          mul_le_mul_of_nonneg_left hL2 (by positivity)
        have hA0 : 0 ≤ s.α ^ 2 * L ^ 2 * n := by positivity
        have k1 := mul_le_mul_of_nonneg_left hv2 hA0
        have k2 := mul_le_mul_of_nonneg_right k0 hn'.le
        nlinarith
    have hsum : sqNorm g ≤ (s.α * √a * L) ^ 2 := by
      calc sqNorm g = ∑ i : U, g i ^ 2 := rfl
        _ ≤ ∑ i : U, (if (i : Fin p) ∉ θ.supp then s.α ^ 2 * L ^ 2 / n else 0) :=
          Finset.sum_le_sum fun i _ ↦ hgi i
        _ = ∑ i ∈ U, (if i ∉ θ.supp then s.α ^ 2 * L ^ 2 / n else 0) :=
          Finset.sum_coe_sort U (fun i ↦ if i ∉ θ.supp then s.α ^ 2 * L ^ 2 / n else 0)
        _ = (U \ θ.supp).card * (s.α ^ 2 * L ^ 2 / n) := by
          rw [← Finset.sum_filter, Finset.sum_const, ← Finset.sdiff_eq_filter, nsmul_eq_mul]
        _ = (s.α * √a * L) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt ha]; simp only [a]; field_simp
    have hnn : 0 ≤ s.α * √a * L := by
      by_cases hA : (U \ θ.supp).card = 0
      · simp [a, hA]
      · obtain ⟨j, hj⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hA)
        have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL j (Finset.mem_sdiff.1 hj).2)
        positivity
    calc √(sqNorm g) ≤ √((s.α * √a * L) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = s.α * √a * L := Real.sqrt_sq hnn
  -- conclusion
  set C := s.α * √a * L + 2 * √s.ω * ε + s.lamPlus B κ * √(sqNorm (b - s.betaStar θ))
  have hgw : ∀ w : U → ℝ, |s.grad D U x0 ⬝ᵥ w| ≤ C * √(sqNorm w) := by
    intro w
    have h1 := hinc w
    have h2 := hsplit w
    have h3 := hdev w
    have h4 := abs_dot_le g w
    have h5 := mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg (sqNorm w))
    rw [hl] at h1
    have hw0 := Real.sqrt_nonneg (sqNorm w)
    rw [abs_le] at h1 h3 h4 ⊢
    constructor <;> nlinarith
  set G := s.grad D U x0
  have hG := hgw G
  rw [← sqNorm_eq_dot, abs_of_nonneg (sqNorm_nonneg _)] at hG
  set t := √(sqNorm G)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htt : sqNorm G = t * t := (Real.mul_self_sqrt (sqNorm_nonneg _)).symm
  rw [htt] at hG
  rcases eq_or_lt_of_le ht0 with h0 | hpos
  · rw [← h0]
    show 0 ≤ s.α * √a * L + 2 * √s.ω * ε + s.lamPlus B κ * √(sqNorm (b - s.betaStar θ))
    have h1 : 0 ≤ s.α * √a * L := (Real.sqrt_nonneg _).trans hg
    have h2 : 0 ≤ 2 * √s.ω * ε := mul_nonneg (by positivity) he0
    have h3 := mul_nonneg hlp.le (Real.sqrt_nonneg (sqNorm (b - s.betaStar θ)))
    linarith
  · exact le_of_mul_le_mul_left (by linarith) hpos

end Scales

end BayesEIVR
