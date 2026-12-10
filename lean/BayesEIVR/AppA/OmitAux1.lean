import BayesEIVR.AppA.NestedAux10

/-!
# Tools for the omission comparison, I: general facts

Paper: Appendix A, proof of Theorem `appA:thm:omit` (Omission comparison). This file collects the
facts that do not involve the criterion.

* `touch_le`: a continuous function on `[0, 1]` that is touched from above at every point by a
  differentiable function with derivative at most `B` increases by at most `B`. It replaces the
  implicit function theorem in the profile-path step (part (d) of the profile path): the profile
  value `t ↦ min_b V(b, d_t)` is touched from above by `t ↦ V(b⋆(d_{t₀}), d_t)`.
* `gauss_ball_lower`: the lower bound `(2π/c)^{k/2}/2` for the integral of
  `exp(-ℓᵀu - c‖u‖²/2)` over a ball, by pairing `u` with `-u` (the step "pairing `u` with `-u` and
  using `cosh ≥ 1`" before `appA:eq:split-o`).
* `lc_var_le`, `lc_cov_le`, `lc_cov_lin_le`, `lc_sqNorm_le`: the variance and covariance bounds of
  the log-concave fact for `Σ = μ⁻¹ I` (part (a) of the variance bounds), from the Brascamp–Lieb
  inequality.
* `sqrt_sqNorm_inv_mulVec_le` and related facts on inverses of positive definite matrices.
-/

open MeasureTheory Set Filter Topology Matrix

namespace BayesEIVR

/-! ### A function touched from above -/

/-- If `ψ` is continuous on `[0, 1]` and at every `t₀ ∈ [0, 1)` it is touched from above by a
function that is differentiable at `t₀` with derivative at most `B`, then `ψ(1) ≤ ψ(0) + B`
(used for the profile path, part (d), in the proof of `appA:thm:omit`). -/
lemma touch_le {ψ : ℝ → ℝ} {B : ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    (h : ∀ t₀ ∈ Ico (0 : ℝ) 1, ∃ χ : ℝ → ℝ, ∃ c : ℝ, c ≤ B ∧ HasDerivAt χ c t₀ ∧ χ t₀ = ψ t₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ψ t ≤ χ t) : ψ 1 ≤ ψ 0 + B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have key := image_le_of_liminf_slope_right_lt_deriv_boundary' (f := ψ) (f' := fun _ ↦ B)
    (a := 0) (b := 1) hψ ?_ (B := fun t ↦ ψ 0 + (B + ε) * t) (B' := fun _ ↦ B + ε) (by simp)
    (by fun_prop) (fun x _ ↦ ?_) (fun x _ _ ↦ by linarith) (right_mem_Icc.mpr zero_le_one)
  · simp only [mul_one] at key
    linarith
  · intro t₀ ht₀ r hr
    obtain ⟨χ, c, hc, hχ, he, hle⟩ := h t₀ ht₀
    have h1 : ∀ᶠ z in 𝓝[>] t₀, slope χ t₀ z < r :=
      ((hasDerivAt_iff_tendsto_slope.mp hχ).mono_left
        (nhdsWithin_mono _ (fun z (hz : z ∈ Ioi t₀) ↦ ne_of_gt (mem_Ioi.mp hz)))).eventually
        (Iio_mem_nhds (lt_of_le_of_lt hc hr))
    have h2 : ∀ᶠ z in 𝓝[>] t₀, z ∈ Ioc t₀ 1 := Ioc_mem_nhdsGT ht₀.2
    refine (h1.and h2).frequently.mono fun z hz ↦ lt_of_le_of_lt ?_ hz.1
    rw [slope_def_field, slope_def_field]
    have hz0 : 0 < z - t₀ := sub_pos.mpr hz.2.1
    refine div_le_div_of_nonneg_right ?_ hz0.le
    have := hle z ⟨ht₀.1.trans hz.2.1.le, hz.2.2⟩
    linarith
  · exact ((hasDerivAt_id x).const_mul (B + ε)).const_add (ψ 0) |>.hasDerivWithinAt.congr_deriv
      (by simp)

variable {ι : Type*} [Fintype ι]

/-! ### Elementary facts on the Euclidean norm -/

lemma sqNorm_neg' (u : ι → ℝ) : sqNorm (-u) = sqNorm u := by
  unfold sqNorm; simp

lemma sqNorm_sub_comm' (a b : ι → ℝ) : sqNorm (a - b) = sqNorm (b - a) := by
  rw [← sqNorm_neg' (a - b), neg_sub]

lemma sqrt_sqNorm_sub_le_add (a b : ι → ℝ) :
    √(sqNorm (a - b)) ≤ √(sqNorm a) + √(sqNorm b) := by
  have := sqrt_sqNorm_add_le a (-b)
  rwa [sqNorm_neg', ← sub_eq_add_neg] at this

lemma sqrt_sqNorm_le_add_sub (a b : ι → ℝ) :
    √(sqNorm a) ≤ √(sqNorm b) + √(sqNorm (a - b)) := by
  have := sqrt_sqNorm_add_le b (a - b)
  rwa [add_sub_cancel] at this

lemma sqrt_sqNorm_zero : √(sqNorm (0 : ι → ℝ)) = 0 := by simp [sqNorm]

/-! ### The Gaussian mass of a ball, with a linear term -/

/-- For `cρ² ≥ 4k` (`k ≥ 1` the dimension),
`∫_{‖u‖ ≤ ρ} exp(-ℓᵀu - c‖u‖²/2) du ≥ (2π/c)^{k/2}/2`: pairing `u` with `-u` removes the linear
term (the step before `appA:eq:split-o` in the proof of `appA:thm:omit`). -/
lemma gauss_ball_lower [Nonempty ι] {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hχ : 4 * (Fintype.card ι : ℝ) ≤ c * ρ ^ 2) (ℓ : ι → ℝ) :
    √(2 * Real.pi / c) ^ Fintype.card ι / 2
      ≤ ∫ u in eball (0 : ι → ℝ) ρ, Real.exp (-(ℓ ⬝ᵥ u) - c * sqNorm u / 2) := by
  set B := eball (0 : ι → ℝ) ρ with hB
  have hBc : IsCompact B := isCompact_eball _ _
  have hBm := hBc.measurableSet
  set f : (ι → ℝ) → ℝ := fun u ↦ Real.exp (-(ℓ ⬝ᵥ u) - c * sqNorm u / 2) with hf
  set cc : ℝ := 1 / c with hcc
  have hcc0 : 0 < cc := by positivity
  set g : (ι → ℝ) → ℝ := fun u ↦ Real.exp (-(sqNorm u) / (2 * cc)) with hg
  have hfc : Continuous f := by simp only [hf]; fun_prop
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hfneg : Continuous fun u ↦ f (-u) := hfc.comp continuous_neg
  have hsymm : ∀ u, u ∈ B ↔ -u ∈ B := by
    intro u
    simp only [hB, mem_eball, sub_zero, sqNorm_neg']
  have h1 : ∫ u in B, f (-u) = ∫ u in B, f u := by
    rw [← integral_indicator hBm, ← integral_indicator hBm,
      ← integral_neg_eq_self (fun u ↦ B.indicator f u) volume]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ B
    · simp only [indicator_of_mem hu, indicator_of_mem ((hsymm u).mp hu)]
    · simp only [indicator_of_notMem hu, indicator_of_notMem (fun h ↦ hu ((hsymm u).mpr h))]
  have hi1 : IntegrableOn f B := hfc.continuousOn.integrableOn_compact hBc
  have hi2 : IntegrableOn (fun u ↦ f (-u)) B := hfneg.continuousOn.integrableOn_compact hBc
  have hi3 : IntegrableOn g B := hgc.continuousOn.integrableOn_compact hBc
  have h2 : ∫ u in B, 2 * g u ≤ ∫ u in B, (f u + f (-u)) := by
    refine setIntegral_mono_on (hi3.const_mul 2) (hi1.add hi2) hBm fun u _ ↦ ?_
    have e1 : f u = Real.exp (-(ℓ ⬝ᵥ u)) * g u := by
      simp only [hf, hg, hcc, ← Real.exp_add]; congr 1; field_simp; ring
    have e2 : f (-u) = Real.exp (ℓ ⬝ᵥ u) * g u := by
      simp only [hf, hg, hcc, ← Real.exp_add, dotProduct_neg, sqNorm_neg', neg_neg]
      congr 1; field_simp; ring
    rw [e1, e2]
    have hg0 : 0 < g u := Real.exp_pos _
    have h3 : 2 ≤ Real.exp (-(ℓ ⬝ᵥ u)) + Real.exp (ℓ ⬝ᵥ u) := by
      have := Real.add_one_le_exp (ℓ ⬝ᵥ u)
      have := Real.add_one_le_exp (-(ℓ ⬝ᵥ u))
      linarith
    nlinarith
  rw [integral_add hi1 hi2, h1, integral_const_mul] at h2
  -- the Gaussian mass of the ball
  set B₀ : Set (ι → ℝ) := {y | sqNorm y ≤ ρ ^ 2} with hB₀
  have hBB : B = B₀ := by
    ext u; simp [hB, mem_eball, hB₀]
  have hgi : Integrable g := integrable_exp_neg_sqNorm_div hcc0
  have h3 := integral_add_compl hBm hgi
  have hcompl : Bᶜ = {y : ι → ℝ | ρ ^ 2 < sqNorm y} := by
    rw [hBB]; ext y; simp [hB₀, not_le]
  rw [hcompl, setIntegral_exp_neg_sqNorm_div hcc0, integral_exp_neg_sqNorm_div hcc0] at h3
  have hchi : chiSqTail (Fintype.card ι) (ρ ^ 2 / cc) < 1 / 2 := by
    have e : ρ ^ 2 / cc = c * ρ ^ 2 := by rw [hcc]; field_simp
    rw [e]
    exact lt_of_le_of_lt (chiSqTail_antitone _ hχ)
      (chiSqTail_four_mul_lt_half Fintype.card_pos)
  have hsq0 : 0 ≤ Real.sqrt (2 * Real.pi * cc) ^ Fintype.card ι := by positivity
  have h4 : Real.sqrt (2 * Real.pi * cc) ^ Fintype.card ι / 2 ≤ ∫ y in B, g y := by
    nlinarith
  have e5 : 2 * Real.pi * cc = 2 * Real.pi / c := by rw [hcc]; ring
  rw [e5] at h4
  linarith

/-! ### Inverses of positive definite matrices -/

section Inv

variable [DecidableEq ι] {M : Matrix ι ι ℝ} {μ : ℝ}

lemma mulVec_inv_mulVec (hdet : IsUnit M.det) (y : ι → ℝ) : M *ᵥ (M⁻¹ *ᵥ y) = y := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]

lemma inv_mulVec_mulVec (hdet : IsUnit M.det) (y : ι → ℝ) : M⁻¹ *ᵥ (M *ᵥ y) = y := by
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]

omit [DecidableEq ι] in
lemma dot_mulVec_symm (hM : Mᵀ = M) (x y : ι → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

/-- `‖M⁻¹y‖ ≤ ‖y‖/μ` for a symmetric `M ⪰ μ I`, `μ > 0`. -/
lemma sqrt_sqNorm_inv_mulVec_le (hM : Mᵀ = M) (hμ : 0 < μ)
    (hpos : ∀ x, μ * sqNorm x ≤ x ⬝ᵥ (M *ᵥ x)) (y : ι → ℝ) :
    √(sqNorm (M⁻¹ *ᵥ y)) ≤ √(sqNorm y) / μ := by
  have hdet := isUnit_det_of_pd hM hμ hpos
  set x := M⁻¹ *ᵥ y with hx
  have h1 := hpos x
  rw [mulVec_inv_mulVec hdet] at h1
  have h2 := abs_dot_le x y
  have h3 : μ * √(sqNorm x) ^ 2 ≤ √(sqNorm x) * √(sqNorm y) := by
    rw [Real.sq_sqrt (sqNorm_nonneg _)]
    exact h1.trans ((le_abs_self _).trans h2)
  rw [le_div_iff₀ hμ]
  rcases (Real.sqrt_nonneg (sqNorm x)).eq_or_lt with h0 | hpos'
  · rw [← h0, zero_mul]; exact Real.sqrt_nonneg _
  · have : μ * √(sqNorm x) * √(sqNorm x) ≤ √(sqNorm y) * √(sqNorm x) := by nlinarith
    have := le_of_mul_le_mul_right this hpos'
    linarith

/-- `|xᵀM⁻¹y| ≤ ‖x‖‖y‖/μ`. -/
lemma abs_dot_inv_le (hM : Mᵀ = M) (hμ : 0 < μ)
    (hpos : ∀ x, μ * sqNorm x ≤ x ⬝ᵥ (M *ᵥ x)) (x y : ι → ℝ) :
    |x ⬝ᵥ (M⁻¹ *ᵥ y)| ≤ √(sqNorm x) * √(sqNorm y) / μ := by
  have h1 := abs_dot_le x (M⁻¹ *ᵥ y)
  have h2 := sqrt_sqNorm_inv_mulVec_le hM hμ hpos y
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (sqNorm x))
  rw [mul_div_assoc]
  exact h1.trans h3

end Inv

/-! ### Variance and covariance bounds for strongly log-concave measures -/

section LC

variable {K : Set (ι → ℝ)} {V : (ι → ℝ) → ℝ} {μ : ℝ}

lemma smul_one_quad [DecidableEq ι] (x : ι → ℝ) :
    x ⬝ᵥ ((μ • (1 : Matrix ι ι ℝ)) *ᵥ x) = μ * sqNorm x := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← sqNorm_eq_dot]

omit [Fintype ι] in
lemma smul_one_posDef [Finite ι] [DecidableEq ι] (hμ : 0 < μ) :
    (μ • (1 : Matrix ι ι ℝ)).PosDef := by
  have := Fintype.ofFinite ι
  refine (posDef_iff_quad (by rw [transpose_smul, transpose_one])).mpr fun x hx ↦ ?_
  rw [smul_one_quad]
  exact mul_pos hμ (sqNorm_pos hx)

/-- Part (b) of the log-concave fact for `Σ = μ⁻¹ I`: `E[(uᵀ(x - E x))²] ≤ ‖u‖²/μ`. -/
lemma lc_cov_lin_le (hK : IsCompact K) (hKc : Convex ℝ K) (hK0 : 0 < volume K)
    (hV : ContDiff ℝ 2 V) (hμ : 0 < μ)
    (hVA : ∀ x ∈ K, ∀ h, μ * sqNorm h ≤ iteratedFDeriv ℝ 2 V x ![h, h]) (u : ι → ℝ) :
    lcMean K V (fun x ↦ (u ⬝ᵥ (x - lcMeanVec K V)) ^ 2) ≤ sqNorm u / μ := by
  classical
  have hA := smul_one_posDef (ι := ι) hμ
  have h1 := brascamp_lieb_cov hK hKc hK0 hV hA
    (fun x hx h ↦ by rw [smul_one_quad]; exact hVA x hx h) u
  have h2 := quad_inv_le hμ (fun x ↦ (smul_one_quad (μ := μ) x).ge) hA.det_pos.ne'.isUnit u
  exact h1.trans h2

/-- Part (c) of the log-concave fact for `Σ = μ⁻¹ I`: `E‖x - E x‖² ≤ k/μ`. -/
lemma lc_sqNorm_le (hK : IsCompact K) (hKc : Convex ℝ K) (hK0 : 0 < volume K)
    (hV : ContDiff ℝ 2 V) (hμ : 0 < μ)
    (hVA : ∀ x ∈ K, ∀ h, μ * sqNorm h ≤ iteratedFDeriv ℝ 2 V x ![h, h]) :
    lcMean K V (fun x ↦ sqNorm (x - lcMeanVec K V)) ≤ Fintype.card ι / μ := by
  classical
  have hA := smul_one_posDef (ι := ι) hμ
  have h1 := brascamp_lieb_sqNorm hK hKc hK0 hV hA
    (fun x hx h ↦ by rw [smul_one_quad]; exact hVA x hx h)
  obtain ⟨-, h2, -⟩ := trace_inv_bounds hA hμ (fun x ↦ (smul_one_quad (μ := μ) x).ge)
  exact h1.trans h2

/-- Part (a) of the variance bounds in the proof of `appA:thm:omit`: if `‖∇F‖ ≤ ℓ` on `K`, then
`Var_{ν_K}[F] ≤ ℓ²/μ` (the Brascamp–Lieb inequality with `Σ = μ⁻¹ I`). -/
lemma lc_var_le (hK : IsCompact K) (hKc : Convex ℝ K) (hK0 : 0 < volume K)
    (hV : ContDiff ℝ 2 V) (hμ : 0 < μ)
    (hVA : ∀ x ∈ K, ∀ h, μ * sqNorm h ≤ iteratedFDeriv ℝ 2 V x ![h, h])
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hFℓ : ∀ x ∈ K, ∀ e, |fderiv ℝ F x e| ≤ ℓ * √(sqNorm e)) :
    lcMean K V (fun x ↦ (F x - lcMean K V F) ^ 2) ≤ ℓ ^ 2 / μ := by
  classical
  have hA := smul_one_posDef (ι := ι) hμ
  have hVc : Continuous V := hV.continuous
  have h1 := brascamp_lieb hK hKc hK0 hV hA
    (fun x hx h ↦ by rw [smul_one_quad]; exact hVA x hx h) hF
  refine h1.trans ?_
  have h2 := lcMean_mono hK hVc (continuous_gradQuad hF (μ • (1 : Matrix ι ι ℝ))⁻¹)
    (continuous_const (y := ℓ ^ 2 / μ)) fun x hx ↦ by
      have h3 := quad_inv_le hμ (fun x ↦ (smul_one_quad (μ := μ) x).ge)
        hA.det_pos.ne'.isUnit (gradVec F x)
      have h4 : √(sqNorm (gradVec F x)) ≤ ℓ := by
        refine sqrt_sqNorm_le_of_dot hℓ fun w ↦ ?_
        have := clm_apply_eq_dot (fderiv ℝ F x) w
        rw [show (fun i ↦ fderiv ℝ F x (Pi.single i 1)) = gradVec F x from rfl] at this
        rw [← this]
        exact hFℓ x hx w
      have h5 : sqNorm (gradVec F x) ≤ ℓ ^ 2 := (sqNorm_le_sq_iff hℓ).mpr h4
      exact h3.trans (div_le_div_of_nonneg_right h5 hμ.le)
  rwa [lcMean_const hK hK0 hVc] at h2

/-- The covariance of `F` with a linear functional: if `‖∇F‖ ≤ ℓ` on `K`, then
`|Cov_{ν_K}[F, yᵀ(x - b₀)]| ≤ ℓ‖y‖/μ` (part (a) of the variance bounds in the proof of
`appA:thm:omit` with the Cauchy–Schwarz inequality). -/
lemma lc_cov_le (hK : IsCompact K) (hKc : Convex ℝ K) (hK0 : 0 < volume K)
    (hV : ContDiff ℝ 2 V) (hμ : 0 < μ)
    (hVA : ∀ x ∈ K, ∀ h, μ * sqNorm h ≤ iteratedFDeriv ℝ 2 V x ![h, h])
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hFℓ : ∀ x ∈ K, ∀ e, |fderiv ℝ F x e| ≤ ℓ * √(sqNorm e)) (y b₀ : ι → ℝ) :
    |lcMean K V (fun x ↦ F x * (y ⬝ᵥ (x - b₀)))
        - lcMean K V F * lcMean K V (fun x ↦ y ⬝ᵥ (x - b₀))| ≤ ℓ * √(sqNorm y) / μ := by
  classical
  have hVc : Continuous V := hV.continuous
  have hFc : Continuous F := hF.continuous
  set m := lcMeanVec K V with hm
  set EF := lcMean K V F with hEF
  have hvar := lc_var_le hK hKc hK0 hV hμ hVA hF hℓ hFℓ
  have hlin := lc_cov_lin_le hK hKc hK0 hV hμ hVA y
  -- the mean of the linear functional
  have hL : lcMean K V (fun x ↦ y ⬝ᵥ (x - b₀)) = y ⬝ᵥ (m - b₀) := by
    have e : (fun x : ι → ℝ ↦ y ⬝ᵥ (x - b₀)) = fun x ↦ (y ⬝ᵥ x) - y ⬝ᵥ b₀ := by
      funext x; rw [dotProduct_sub]
    rw [e, lcMean_sub hK hK0 hVc (by fun_prop) continuous_const, lcMean_dot hK hVc,
      lcMean_const hK hK0 hVc, dotProduct_sub]
  have hL0 : lcMean K V (fun x ↦ y ⬝ᵥ (x - m)) = 0 := by
    have e : (fun x : ι → ℝ ↦ y ⬝ᵥ (x - m)) = fun x ↦ (y ⬝ᵥ x) - y ⬝ᵥ m := by
      funext x; rw [dotProduct_sub]
    rw [e, lcMean_sub hK hK0 hVc (by fun_prop) continuous_const, lcMean_dot hK hVc,
      lcMean_const hK hK0 hVc, sub_self]
  -- the covariance as the mean of a product of centered variables
  have hprod : lcMean K V (fun x ↦ F x * (y ⬝ᵥ (x - b₀))) - EF * (y ⬝ᵥ (m - b₀))
      = lcMean K V (fun x ↦ (F x - EF) * (y ⬝ᵥ (x - m))) := by
    have e1 : (fun x : ι → ℝ ↦ F x * (y ⬝ᵥ (x - b₀)))
        = fun x ↦ (F x - EF) * (y ⬝ᵥ (x - m))
          + (0 + EF * (y ⬝ᵥ (x - m)) + (y ⬝ᵥ (m - b₀)) * F x) := by
      funext x
      have : y ⬝ᵥ (x - b₀) = y ⬝ᵥ (x - m) + y ⬝ᵥ (m - b₀) := by
        rw [← dotProduct_add]; congr 1; abel
      rw [this]; ring
    rw [e1, lcMean_add hK hK0 hVc (by fun_prop) (by fun_prop),
      lcMean_lin hK hK0 hVc (by fun_prop) hFc, hL0]
    ring
  rw [hL, hprod]
  have hcs := lcMean_mul_sq_le hK hK0 hVc (X := fun x ↦ F x - EF)
    (Y := fun x ↦ y ⬝ᵥ (x - m)) (by fun_prop) (by fun_prop)
  have hv0 : 0 ≤ lcMean K V (fun x ↦ (F x - EF) ^ 2) :=
    lcMean_nonneg hK hK0 hVc (by fun_prop) fun x _ ↦ sq_nonneg _
  have hbound : lcMean K V (fun x ↦ (F x - EF) * (y ⬝ᵥ (x - m))) ^ 2
      ≤ (ℓ * √(sqNorm y) / μ) ^ 2 := by
    refine hcs.trans ?_
    have h1 := mul_le_mul hvar hlin
      (lcMean_nonneg hK hK0 hVc (by fun_prop) fun x _ ↦ sq_nonneg _) (by positivity)
    have e : (ℓ * √(sqNorm y) / μ) ^ 2 = ℓ ^ 2 / μ * (sqNorm y / μ) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (sqNorm_nonneg _)]; field_simp
    rw [e]; exact h1
  exact abs_le_of_sq_le_sq hbound (by positivity)

end LC

end BayesEIVR
