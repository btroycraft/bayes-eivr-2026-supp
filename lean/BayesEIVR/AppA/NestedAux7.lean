import BayesEIVR.AppA.NestedAux6

/-!
# Tools for the relative nested bound, VII: the exponential moment of the score

Paper: Appendix A, proof of Theorem `appA:thm:nested`, the step from `appA:eq:nest-dec` to
`appA:eq:nest-core`.

For a fixed `d` of the added block, `F_d(b') = n s(b')ᵀd` has gradient `-n P(b') d`, and part (a)
of the log-concave fact (`lc_mgf`) gives
`E_{ν_c}[e^{F_d}] ≤ exp(n zᵀd + n/(2(1 - ε_c)) G_d²)` with the mean score `z` and
`G_d² = (1 + t) dᵀ(Q - {(𝐇₀⁻¹)_{DD}}⁻¹)d + (1 + t⁻¹)(M₃r₁)²‖d‖²/λ₋` (`mgf_fiber`). The paper
decouples the quadratic exponent `sᵀQ⁻¹s` by a Gaussian vector `ξ`; here the integral over `d`
is kept in place of that Gaussian vector, which gives the same bound without matrix square
roots. `quad_dom` is the resulting lower bound `a₂ {(𝐇₀⁻¹)_{DD}}⁻¹` on the quadratic form in `d`.
-/

open MeasureTheory Set Matrix

namespace BayesEIVR

section Mean

variable {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} {V : (ι → ℝ) → ℝ}

lemma lcMean_fintype_sum {α : Type*} [Fintype α] (hK : IsCompact K) (hV : Continuous V)
    {f : α → (ι → ℝ) → ℝ} (hf : ∀ a, Continuous (f a)) :
    lcMean K V (fun x ↦ ∑ a, f a x) = ∑ a, lcMean K V (f a) := by
  unfold lcMean lcInt
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  exact integral_finsetSum _ fun a _ ↦ integrableOn_mul_exp hK hV (hf a)

end Mean

section Cont

variable {p : ℕ} {S' S : Finset (Fin p)}

lemma continuous_pad : Continuous (pad S : (S' → ℝ) → S → ℝ) := (padL S' S).continuous

lemma continuous_padD : Continuous (padD S' : (Blk S' S → ℝ) → S → ℝ) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : (j : Fin p) ∈ S'
  · simp only [padD_mem _ j hj]; exact continuous_const
  · simp only [padD_not_mem _ j hj]; exact continuous_apply _

end Cont

/-- The quadratic form in `d` after the exponential-moment bound dominates `a₂` times the Schur
complement: with `sch = dᵀ{(𝐇₀⁻¹)_{DD}}⁻¹d`, `q₀ = dᵀQd` and `sq = ‖d‖²`. -/
lemma quad_dom {lm lp εc t a₀ q₀ sch sq M3r : ℝ} (hlm : 0 < lm) (hlp : 0 ≤ lp)
    (hεc0 : 0 ≤ εc) (hεc : εc < 1) (ht : 0 < t) (h1 : lm * sq ≤ sch)
    (h3 : q₀ ≤ lp * sq) (ha₀ : a₀ ≤ 1) (hM : M3r = εc * lm) (hsq : 0 ≤ sq) :
    (1 - ((1 + t) / (1 - εc) - a₀) * (lp / lm) - (1 + t⁻¹) * εc ^ 2 / (1 - εc)) * sch
      ≤ a₀ * q₀ - ((1 + t) * (q₀ - sch) + (1 + t⁻¹) * (M3r ^ 2 * sq / lm)) / (1 - εc) := by
  have h1ε : 0 < 1 - εc := by linarith
  set ca := (1 + t) / (1 - εc) with hca
  set cb := (1 + t⁻¹) * εc ^ 2 / (1 - εc) with hcb
  have hca1 : 1 ≤ ca := by rw [hca, le_div_iff₀ h1ε]; linarith
  have hcb0 : 0 ≤ cb := by rw [hcb]; positivity
  have hsch0 : 0 ≤ sch := (mul_nonneg hlm.le hsq).trans h1
  have e : a₀ * q₀ - ((1 + t) * (q₀ - sch) + (1 + t⁻¹) * (M3r ^ 2 * sq / lm)) / (1 - εc)
      = a₀ * q₀ - ca * (q₀ - sch) - cb * (lm * sq) := by
    rw [hca, hcb, hM]; field_simp; ring
  rw [e]
  have s1 : cb * (lm * sq) ≤ cb * sch := mul_le_mul_of_nonneg_left h1 hcb0
  have h4 : q₀ ≤ lp / lm * sch := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlm]
    have := mul_le_mul_of_nonneg_left h1 hlp
    nlinarith
  have s2 : (ca - a₀) * q₀ ≤ (ca - a₀) * (lp / lm * sch) :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  have s3 : sch ≤ ca * sch := le_mul_of_one_le_left hsch0 hca1
  have e2 : (1 - (ca - a₀) * (lp / lm) - cb) * sch
      = sch - (ca - a₀) * (lp / lm * sch) - cb * sch := by ring
  rw [e2]
  linarith

namespace Scales

variable {s : Scales} {n p : ℕ} {D : Data n p} {S' S : Finset (Fin p)}
  {c : S' → ℝ} {r lm lp M3 M4 Bbar Cy Θ : ℝ} {bh : S' → ℝ}

lemma hasDerivAt_grad_line_mixed (s : Scales) (D : Data n p) (S : Finset (Fin p)) (hn : 0 < n)
    (x l w : S → ℝ) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ s.grad D S (x + t • l) ⬝ᵥ w)
      (l ⬝ᵥ (s.hess D S (x + u • l) *ᵥ w)) u := by
  have h1 := hasDerivAt_iteratedFDeriv_line (s.contDiff_J D S hn) 1 x l (fun _ ↦ w) u
  simpa [s.iteratedFDeriv_one_J_apply D S hn, s.iteratedFDeriv_two_J_apply D S hn] using h1

/-- `G_d²`, the bound on the squared norm of the gradient of `b' ↦ s(b')ᵀd` on the core, in the
metric of `{∇²J_{S'}(b̂_{S'})}⁻¹`. -/
noncomputable def Gd2 (s : Scales) (D : Data n p) (S' S : Finset (Fin p)) (bh : S' → ℝ)
    (lm M3 r₁ t : ℝ) (d : Blk S' S → ℝ) : ℝ :=
  (1 + t) * (padD S' d ⬝ᵥ (s.hess D S (pad S bh) *ᵥ padD S' d)
      - d ⬝ᵥ (omitCurv (Dpred S' S) (s.hess D S (pad S bh)) *ᵥ d))
    + (1 + t⁻¹) * ((M3 * r₁) ^ 2 * sqNorm d / lm)

namespace NestedHyp

variable (H : s.NestedHyp D S' S c r lm lp M3 M4 Bbar Cy Θ bh)
include H

/-- On the core, the cross block of `∇²J_S(b', 0)` applied to `(δ, d)` is at most
`(G_d² δᵀ∇²J_{S'}(b̂_{S'})δ)^{1/2}`. -/
lemma cross_sq_le (hn : 0 < n) (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm) (hM3 : 0 ≤ M3)
    {r₁ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ ≤ r / 2) {t : ℝ} (ht : 0 < t) {ξ : S' → ℝ}
    (hξ : ξ ∈ eball bh r₁) (δ : S' → ℝ) (d : Blk S' S → ℝ) :
    (pad S δ ⬝ᵥ (s.hess D S (pad S ξ) *ᵥ padD S' d)) ^ 2
      ≤ Gd2 s D S' S bh lm M3 r₁ t d * (δ ⬝ᵥ (s.hess D S' bh *ᵥ δ)) := by
  have hξr : √(sqNorm (ξ - bh)) ≤ r₁ := (sqNorm_le_sq_iff hr₁0).mp hξ
  set H₀ := s.hess D S (pad S bh) with hH₀
  have hpos := fun z ↦ (H.hess0 h hr z).1
  set X := pad S δ ⬝ᵥ (H₀ *ᵥ padD S' d) with hX
  set Y := pad S δ ⬝ᵥ (s.hess D S (pad S ξ) *ᵥ padD S' d) with hY
  set qA := δ ⬝ᵥ (s.hess D S' bh *ᵥ δ) with hqA
  have hqA0 : lm * sqNorm δ ≤ qA := (H.hess_S' hn h (bh_mem bh hr) δ).1
  have hqA00 : 0 ≤ qA := (mul_nonneg hlm.le (sqNorm_nonneg δ)).trans hqA0
  set gap := padD S' d ⬝ᵥ (H₀ *ᵥ padD S' d)
    - d ⬝ᵥ (omitCurv (Dpred S' S) H₀ *ᵥ d) with hgap
  have hX2 : X ^ 2 ≤ qA * gap := by
    have := schurD_cross_sq (s.hess_transpose D S (pad S bh)) hlm hpos δ d
    rwa [s.hess_pad_dot_pad D hn h] at this
  have hgap0 : 0 ≤ gap := by
    have := (schurD_bounds (s.hess_transpose D S (pad S bh)) hlm hpos
      (fun z ↦ (H.hess0 h hr z).2) d).2.1
    rw [hgap]; linarith
  have hinc := s.hess_increment_le D S hn (pad S bh) (pad S (ξ - bh)) (pad S δ) (padD S' d)
    (M := M3) fun u hu ↦ H.n2_d3 _ (H.mem_ball h ((sqrt_sqNorm_seg_le _ _ hu).trans (by
      rw [sqNorm_pad h]; linarith)))
  rw [← pad_add, add_sub_cancel, sqNorm_pad h, sqNorm_pad h, sqNorm_padD h] at hinc
  have hΔ : |Y - X| ≤ M3 * r₁ * (√(sqNorm δ) * √(sqNorm d)) := by
    refine hinc.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hξr (by positivity)) hM3
  have hΔ2 : (Y - X) ^ 2 ≤ (M3 * r₁) ^ 2 * (sqNorm δ * sqNorm d) := by
    have h1 : (Y - X) ^ 2 ≤ (M3 * r₁ * (√(sqNorm δ) * √(sqNorm d))) ^ 2 := by
      rw [← sq_abs (Y - X)]
      exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
    have e : (M3 * r₁ * (√(sqNorm δ) * √(sqNorm d))) ^ 2
        = (M3 * r₁) ^ 2 * (√(sqNorm δ) ^ 2 * √(sqNorm d) ^ 2) := by ring
    rwa [e, Real.sq_sqrt (sqNorm_nonneg _), Real.sq_sqrt (sqNorm_nonneg _)] at h1
  have hyoung : Y ^ 2 ≤ (1 + t) * X ^ 2 + (1 + t⁻¹) * (Y - X) ^ 2 := by
    have h1 : 0 ≤ t⁻¹ * (t * X - (Y - X)) ^ 2 := by positivity
    have e : t⁻¹ * (t * X - (Y - X)) ^ 2
        = t * X ^ 2 - 2 * X * (Y - X) + t⁻¹ * (Y - X) ^ 2 := by field_simp; ring
    nlinarith
  have hδ : sqNorm δ ≤ qA / lm := by rw [le_div_iff₀ hlm]; linarith
  have h5 : (M3 * r₁) ^ 2 * (sqNorm δ * sqNorm d)
      ≤ (M3 * r₁) ^ 2 * sqNorm d / lm * qA := by
    have h6 : sqNorm δ * sqNorm d ≤ qA / lm * sqNorm d :=
      mul_le_mul_of_nonneg_right hδ (sqNorm_nonneg d)
    have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg (M3 * r₁))
    calc _ ≤ _ := h7
      _ = _ := by ring
  have ht1 : 0 ≤ 1 + t := by linarith
  have ht2 : 0 ≤ 1 + t⁻¹ := by positivity
  calc Y ^ 2 ≤ (1 + t) * X ^ 2 + (1 + t⁻¹) * (Y - X) ^ 2 := hyoung
    _ ≤ (1 + t) * (qA * gap) + (1 + t⁻¹) * ((M3 * r₁) ^ 2 * sqNorm d / lm * qA) :=
        add_le_add (mul_le_mul_of_nonneg_left hX2 ht1)
          (mul_le_mul_of_nonneg_left (hΔ2.trans h5) ht2)
    _ = _ := by rw [Gd2]; ring

lemma Gd2_nonneg (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm) {r₁ t : ℝ} (ht : 0 < t)
    (d : Blk S' S → ℝ) : 0 ≤ Gd2 s D S' S bh lm M3 r₁ t d := by
  have hgap := (schurD_bounds (s.hess_transpose D S (pad S bh)) hlm
    (fun z ↦ (H.hess0 h hr z).1) (fun z ↦ (H.hess0 h hr z).2) d).2.1
  have h1 : 0 ≤ (M3 * r₁) ^ 2 * sqNorm d / lm :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sqNorm_nonneg d)) hlm.le
  unfold Gd2
  have ht2 : 0 ≤ 1 + t⁻¹ := by positivity
  nlinarith [mul_nonneg ht2 h1]

/-- The exponential moment of the score on the core (the bound on the inner expectation of
`appA:eq:nest-dec`): `∫_𝒦 e^{-nJ_{S'}} e^{n s(b')ᵀd} ≤ Z_𝒦 exp(n zᵀd + n G_d²/(2(1 - ε_c)))`. -/
lemma mgf_fiber (hn : 0 < n) (h : S' ⊆ S) (hr : 0 < r) (hlm : 0 < lm) (hM3 : 0 ≤ M3)
    {r₁ : ℝ} (hr₁0 : 0 < r₁) (hr₁ : r₁ ≤ r / 2) (hε : M3 * r₁ ≤ lm / 2) {t : ℝ} (ht : 0 < t)
    (d : Blk S' S → ℝ) :
    lcInt (eball bh r₁) (s.Vc D S')
        (fun x ↦ Real.exp (-(n * (s.grad D S (pad S x) ⬝ᵥ padD S' d))))
      ≤ lcInt (eball bh r₁) (s.Vc D S') (fun _ ↦ 1) *
        Real.exp (n * lcMean (eball bh r₁) (s.Vc D S')
            (fun x ↦ -(s.grad D S (pad S x) ⬝ᵥ padD S' d))
          + n / (2 * (1 - M3 * r₁ / lm)) * Gd2 s D S' S bh lm M3 r₁ t d) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set K := eball bh r₁ with hKdef
  set V := s.Vc D S' with hVdef
  have hK : IsCompact K := isCompact_eball bh r₁
  have hKc : Convex ℝ K := convex_eball bh r₁
  have hK0 : 0 < volume K := volume_eball_pos bh hr₁0
  have hVc : Continuous V := s.continuous_Vc D S' hn
  have hV2 : ContDiff ℝ 2 V := (s.contDiff_Vc D S' hn).of_le le_top
  set εc := M3 * r₁ / lm with hεcdef
  have hεc0 : 0 ≤ εc := by positivity
  have hεc : εc ≤ 1 / 2 := by rw [hεcdef, div_le_iff₀ hlm]; linarith
  have h1ε : 0 < 1 - εc := by linarith
  set A := s.hess D S' bh with hA
  set As : Matrix S' S' ℝ := ((n : ℝ) * (1 - εc)) • A with hAs
  have hAb := fun u ↦ (H.hess_S' hn h (bh_mem bh hr) u).1
  have hAq0 : ∀ u : S' → ℝ, 0 ≤ u ⬝ᵥ A *ᵥ u := fun u ↦
    (mul_nonneg hlm.le (sqNorm_nonneg u)).trans (hAb u)
  have hAsq : ∀ u : S' → ℝ, u ⬝ᵥ As *ᵥ u = n * (1 - εc) * (u ⬝ᵥ A *ᵥ u) := by
    intro u; simp only [hAs, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hA0 : ∀ u : S' → ℝ, 0 ≤ u ⬝ᵥ As *ᵥ u := fun u ↦ by
    rw [hAsq]; exact mul_nonneg (by positivity) (hAq0 u)
  have hVA : ∀ x ∈ K, ∀ u, u ⬝ᵥ As *ᵥ u ≤ iteratedFDeriv ℝ 2 V x ![u, u] := by
    intro x hx u
    rw [hVdef, s.iteratedFDeriv_two_Vc D S' hn, hAsq]
    have h1 := H.core_hess_lower hn h hlm hM3 hr₁0.le hr₁ hx u
    change (n : ℝ) * (1 - εc) * (u ⬝ᵥ A *ᵥ u) ≤ n * (u ⬝ᵥ (s.hess D S' x *ᵥ u))
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hn'.le
  set g : (S' → ℝ) → ℝ := fun x ↦ s.grad D S (pad S x) ⬝ᵥ padD S' d with hg
  have hcg : Continuous g :=
    ((s.continuous_grad D S).comp continuous_pad).dotProduct continuous_const
  set F : (S' → ℝ) → ℝ := fun x ↦ -(n * g x) with hF
  have hFc : Continuous F := (continuous_const.mul hcg).neg
  set G2 := Gd2 s D S' S bh lm M3 r₁ t d with hG2
  have hG20 : 0 ≤ G2 := H.Gd2_nonneg h hr hlm ht d
  set L := n / (1 - εc) * G2 with hL
  have hL0 : 0 ≤ L := by positivity
  have hLip : ∀ x ∈ K, ∀ y ∈ K, (F x - F y) ^ 2 ≤ L * ((x - y) ⬝ᵥ As *ᵥ (x - y)) := by
    intro x hx y hy
    set δ := x - y with hδ
    set qA := δ ⬝ᵥ A *ᵥ δ with hqA
    have hder : ∀ u : ℝ, HasDerivAt
        (fun t : ℝ ↦ s.grad D S (pad S y + t • pad S δ) ⬝ᵥ padD S' d)
        (pad S δ ⬝ᵥ (s.hess D S (pad S y + u • pad S δ) *ᵥ padD S' d)) u := fun u ↦
      s.hasDerivAt_grad_line_mixed D S hn _ _ _ u
    have hbd : ∀ u ∈ Icc (0 : ℝ) 1,
        |pad S δ ⬝ᵥ (s.hess D S (pad S y + u • pad S δ) *ᵥ padD S' d)| ≤ √(G2 * qA) := by
      intro u hu
      have hξ : y + u • δ ∈ K := seg_mem_eball hy hx hu
      have e : pad S y + u • pad S δ = pad S (y + u • δ) := by rw [pad_add, pad_smul]
      rw [e]
      exact Real.abs_le_sqrt (H.cross_sq_le hn h hr hlm hM3 hr₁0.le hr₁ ht hξ δ d)
    have hinc := increment_abs hder hbd
    simp only [one_smul, zero_smul, add_zero] at hinc
    rw [← pad_add, add_sub_cancel] at hinc
    have hsq : (g x - g y) ^ 2 ≤ G2 * qA := by
      have := pow_le_pow_left₀ (abs_nonneg _) hinc 2
      rwa [sq_abs, Real.sq_sqrt (mul_nonneg hG20 (hAq0 δ))] at this
    rw [hAsq]
    have e2 : (F x - F y) ^ 2 = n ^ 2 * (g x - g y) ^ 2 := by simp only [hF]; ring
    have e3 : L * (n * (1 - εc) * qA) = n ^ 2 * (G2 * qA) := by
      simp only [hL]; field_simp
    rw [e2, e3]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have key := lc_mgf hK hKc hK0 hV2 hA0 hVA hFc hL0 hLip
  set m := lcMean K V F with hm
  have hm' : m = n * lcMean K V (fun x ↦ -g x) := by
    have e : F = fun x ↦ (n : ℝ) * (-g x) := by funext x; simp only [hF]; ring
    rw [hm, e, lcMean_const_mul]
  have hZ := lcInt_one_pos hK hK0 hVc
  have e4 : lcInt K V (fun x ↦ Real.exp (F x))
      = Real.exp m * lcInt K V (fun x ↦ Real.exp (F x - m)) := by
    unfold lcInt
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have e0 : Real.exp (F x) = Real.exp m * Real.exp (F x - m) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only
    rw [e0]; ring
  have e5 : lcInt K V (fun x ↦ Real.exp (F x - m))
      = lcMean K V (fun x ↦ Real.exp (F x - m)) * lcInt K V (fun _ ↦ 1) := by
    unfold lcMean; rw [div_mul_cancel₀ _ hZ.ne']
  have e6 : L / 2 = n / (2 * (1 - εc)) * G2 := by simp only [hL]; field_simp
  change lcInt K V (fun x ↦ Real.exp (F x)) ≤ lcInt K V (fun _ ↦ 1) *
    Real.exp (n * lcMean K V (fun x ↦ -g x) + n / (2 * (1 - εc)) * G2)
  rw [e4, e5, Real.exp_add, ← hm', ← e6]
  calc Real.exp m * (lcMean K V (fun x ↦ Real.exp (F x - m)) * lcInt K V (fun _ ↦ 1))
      ≤ Real.exp m * (Real.exp (L / 2) * lcInt K V (fun _ ↦ 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right key hZ.le) (Real.exp_pos _).le
    _ = _ := by ring

end NestedHyp

end Scales

end BayesEIVR
