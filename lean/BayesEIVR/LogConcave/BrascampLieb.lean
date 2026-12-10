import BayesEIVR.LogConcave.PrekopaLeindler
import BayesEIVR.Model
import BayesEIVR.OneDim

/-!
# The Brascamp–Lieb variance inequality on a compact convex set

Let `K ⊆ ℝ^ι` be compact and convex with positive volume, let `V` be of class `C²` with
`D²V(x)[h, h] ≥ hᵀAh` on `K` for a positive definite matrix `A`, and let `ν_K` be the probability
measure with density proportional to `e^{-V} 1_K`. For every `F` of class `C²`,
`Var_{ν_K}(F) ≤ E_{ν_K}[∇Fᵀ A⁻¹ ∇F]` (Brascamp and Lieb 1976; Bobkov and Ledoux 2000,
Proposition 2.1). Consequences for `h ∼ ν_K` and `x = h - E h`: `E[(uᵀx)²] ≤ uᵀA⁻¹u`,
`E‖x‖² ≤ tr A⁻¹` and `E‖x‖³ ≤ 5^{3/4} (tr A⁻¹)^{3/2}`.

Expectations are normalized integrals `E[f] = (∫_K f e^{-V}) / ∫_K e^{-V}` (`lcMean`).

Proof (Bobkov–Ledoux): Prékopa–Leindler at `t = 1/2` for `e^{εF̃ - V} 1_K`, `e^{-εF̃ - V} 1_K`
and `exp(-V + ε²Q/(2c)) 1_K`, with `F̃ = F - E F`, `Q = ∇Fᵀ A⁻¹ ∇F` and `c = 1 - εM/μ`, where
`M` bounds `D²F` on `K` and `μ` is a lower eigenvalue bound of `A` (both in the sup norm). The
pointwise hypothesis follows from strong convexity of `V` along segments, a second-order Taylor
bound for `F` and completing the square. Expanding both sides to second order in `ε` and
letting `ε → 0` gives the inequality.
-/

open MeasureTheory Set Filter Topology Matrix

namespace BayesEIVR

variable {ι : Type*} [Fintype ι]

/-! ### Normalized integrals -/

/-- The unnormalized integral `∫_K f e^{-V}`. -/
noncomputable def lcInt (K : Set (ι → ℝ)) (V f : (ι → ℝ) → ℝ) : ℝ :=
  ∫ x in K, f x * Real.exp (-V x)

/-- The expectation `E_{ν_K}[f] = (∫_K f e^{-V}) / ∫_K e^{-V}` under `ν_K ∝ e^{-V} 1_K`. -/
noncomputable def lcMean (K : Set (ι → ℝ)) (V f : (ι → ℝ) → ℝ) : ℝ :=
  lcInt K V f / lcInt K V (fun _ ↦ 1)

/-- The mean vector `E_{ν_K}[h]`. -/
noncomputable def lcMeanVec (K : Set (ι → ℝ)) (V : (ι → ℝ) → ℝ) : ι → ℝ :=
  fun i ↦ lcMean K V (fun x ↦ x i)

/-- The gradient `∇F(x) = (∂ᵢF(x))ᵢ`. -/
noncomputable def gradVec [DecidableEq ι] (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ fderiv ℝ F x (Pi.single i 1)

section Integrals

variable {K : Set (ι → ℝ)} {V : (ι → ℝ) → ℝ}

lemma integrableOn_mul_exp (hK : IsCompact K) (hV : Continuous V) {f : (ι → ℝ) → ℝ}
    (hf : Continuous f) : IntegrableOn (fun x ↦ f x * Real.exp (-V x)) K :=
  (hf.mul (hV.neg.rexp)).continuousOn.integrableOn_compact hK

lemma lcInt_one_pos (hK : IsCompact K) (hK0 : 0 < volume K) (hV : Continuous V) :
    0 < lcInt K V (fun _ ↦ 1) := by
  have : NeZero (volume.restrict K) := ⟨by
    intro h
    have := congrArg (fun μ : Measure (ι → ℝ) ↦ μ univ) h
    simp only [Measure.restrict_apply_univ] at this
    exact hK0.ne' (by simpa using this)⟩
  unfold lcInt
  simp only [one_mul]
  have := integrableOn_mul_exp hK hV (continuous_const (y := (1 : ℝ)))
  simp only [one_mul] at this
  exact integral_exp_pos this

lemma lcInt_lin (hK : IsCompact K) (hV : Continuous V) {f g : (ι → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (a b c : ℝ) :
    lcInt K V (fun x ↦ a + b * f x + c * g x)
      = a * lcInt K V (fun _ ↦ 1) + b * lcInt K V f + c * lcInt K V g := by
  unfold lcInt
  have h1 := integrableOn_mul_exp hK hV (continuous_const (y := (1 : ℝ)))
  have h2 := integrableOn_mul_exp hK hV hf
  have h3 := integrableOn_mul_exp hK hV hg
  have e : (fun x ↦ (a + b * f x + c * g x) * Real.exp (-V x)) = fun x ↦
      (a * (1 * Real.exp (-V x)) + b * (f x * Real.exp (-V x)))
        + c * (g x * Real.exp (-V x)) := by
    funext x; ring
  have i12 : Integrable (fun x ↦ a * (1 * Real.exp (-V x)) + b * (f x * Real.exp (-V x)))
      (volume.restrict K) := (h1.const_mul a).add (h2.const_mul b)
  rw [e, integral_add i12 (h3.const_mul c),
    integral_add (h1.const_mul a) (h2.const_mul b)]
  simp only [integral_const_mul]

lemma lcMean_lin (hK : IsCompact K) (hK0 : 0 < volume K) (hV : Continuous V)
    {f g : (ι → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) (a b c : ℝ) :
    lcMean K V (fun x ↦ a + b * f x + c * g x)
      = a + b * lcMean K V f + c * lcMean K V g := by
  have hZ := (lcInt_one_pos hK hK0 hV).ne'
  unfold lcMean
  rw [lcInt_lin hK hV hf hg]
  field_simp

lemma lcMean_const (hK : IsCompact K) (hK0 : 0 < volume K) (hV : Continuous V) (a : ℝ) :
    lcMean K V (fun _ ↦ a) = a := by
  have := lcMean_lin hK hK0 hV (continuous_const (y := (0 : ℝ)))
    (continuous_const (y := (0 : ℝ))) a 0 0 (K := K)
  simpa using this

lemma lcMean_mono (hK : IsCompact K) (hV : Continuous V) {f g : (ι → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x ∈ K, f x ≤ g x) :
    lcMean K V f ≤ lcMean K V g := by
  unfold lcMean
  refine div_le_div_of_nonneg_right ?_ ?_
  · exact setIntegral_mono_on (integrableOn_mul_exp hK hV hf) (integrableOn_mul_exp hK hV hg)
      hK.measurableSet fun x hx ↦ mul_le_mul_of_nonneg_right (hfg x hx) (Real.exp_pos _).le
  · exact setIntegral_nonneg hK.measurableSet fun x _ ↦ by positivity

lemma lcMean_sum (hK : IsCompact K) (hV : Continuous V) {f : ι → (ι → ℝ) → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    lcMean K V (fun x ↦ ∑ i, f i x) = ∑ i, lcMean K V (f i) := by
  unfold lcMean lcInt
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  exact integral_finsetSum _ fun i _ ↦ integrableOn_mul_exp hK hV (hf i)

end Integrals

/-! ### Taylor bounds along segments -/

section Line

variable {G : (ι → ℝ) → ℝ}

lemma hasDerivAt_line (z d : ι → ℝ) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ z + s • d) d t := by
  simpa using ((hasDerivAt_id t).smul_const d).const_add z

lemma hasDerivAt_comp_line (hG : ContDiff ℝ 2 G) (z d : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ G (z + s • d)) (fderiv ℝ G (z + t • d) d) t :=
  ((hG.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_line z d t)

lemma hasDerivAt_fderiv_line (hG : ContDiff ℝ 2 G) (z d : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (z + s • d) d)
      (iteratedFDeriv ℝ 2 G (z + t • d) ![d, d]) t := by
  have hd : Differentiable ℝ (fderiv ℝ G) :=
    (hG.fderiv_right (m := 1) (by rfl)).differentiable (by simp)
  have h0 := (hd (z + t • d)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line z d t)
  have h1 := h0.clm_apply (hasDerivAt_const t d)
  have e : iteratedFDeriv ℝ 2 G (z + t • d) ![d, d]
      = fderiv ℝ (fderiv ℝ G) (z + t • d) d d := by
    rw [iteratedFDeriv_two_apply]; rfl
  rw [e]
  simpa using h1

/-- Taylor's formula along `z + t d` with a lower bound on `D²G(z + t d)[d, d]` on `[0, 1]`. -/
lemma line_lower (hG : ContDiff ℝ 2 G) (z d : ι → ℝ) {lo : ℝ}
    (hlo : ∀ t ∈ Icc (0 : ℝ) 1, lo ≤ iteratedFDeriv ℝ 2 G (z + t • d) ![d, d]) :
    G z + fderiv ℝ G z d + lo / 2 ≤ G (z + d) := by
  have := taylor_lower (φ := fun s : ℝ ↦ G (z + s • d))
    (φ' := fun s : ℝ ↦ fderiv ℝ G (z + s • d) d)
    (φ'' := fun s : ℝ ↦ iteratedFDeriv ℝ 2 G (z + s • d) ![d, d])
    (hasDerivAt_comp_line hG z d) (hasDerivAt_fderiv_line hG z d) hlo
  simpa using this

/-- Taylor's formula along `z + t d` with an upper bound on `D²G(z + t d)[d, d]` on `[0, 1]`. -/
lemma line_upper (hG : ContDiff ℝ 2 G) (z d : ι → ℝ) {hi : ℝ}
    (hhi : ∀ t ∈ Icc (0 : ℝ) 1, iteratedFDeriv ℝ 2 G (z + t • d) ![d, d] ≤ hi) :
    G (z + d) ≤ G z + fderiv ℝ G z d + hi / 2 := by
  have := taylor_upper (φ := fun s : ℝ ↦ G (z + s • d))
    (φ' := fun s : ℝ ↦ fderiv ℝ G (z + s • d) d)
    (φ'' := fun s : ℝ ↦ iteratedFDeriv ℝ 2 G (z + s • d) ![d, d])
    (hasDerivAt_comp_line hG z d) (hasDerivAt_fderiv_line hG z d) hhi
  simpa using this

end Line

/-! ### Linear algebra -/

section Linalg

/-- A continuous linear functional is the dot product with its gradient. -/
lemma clm_apply_eq_dot [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] ℝ) (d : ι → ℝ) :
    L d = (fun i ↦ L (Pi.single i 1)) ⬝ᵥ d := by
  have hd : d = ∑ i, d i • (Pi.single i 1 : ι → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hd]
  simp [map_sum, dotProduct, mul_comm]

/-- Completing the square: `g·d - (c/2) dᵀAd ≤ gᵀA⁻¹g / (2c)` for positive definite `A`. -/
lemma dot_sub_quad_le [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c)
    (g d : ι → ℝ) : g ⬝ᵥ d - c / 2 * (d ⬝ᵥ A *ᵥ d) ≤ (g ⬝ᵥ A⁻¹ *ᵥ g) / (2 * c) := by
  set y := A⁻¹ *ᵥ g
  have hAy : A *ᵥ y = g := by
    simp only [y, mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit),
      one_mulVec]
  have hT : Aᵀ = A := by
    have := hA.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hyd : y ⬝ᵥ A *ᵥ d = g ⬝ᵥ d := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, hAy]
  have hdy : d ⬝ᵥ A *ᵥ y = g ⬝ᵥ d := by rw [hAy, dotProduct_comm]
  have hyy : y ⬝ᵥ A *ᵥ y = g ⬝ᵥ A⁻¹ *ᵥ g := by rw [hAy, dotProduct_comm]
  have h0 := hA.posSemidef.dotProduct_mulVec_nonneg (c • d - y)
  rw [star_trivial] at h0
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hyd, hdy, hyy] at h0
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- A positive definite matrix has a positive lower bound `μ ‖d‖² ≤ dᵀAd` in the sup norm. -/
lemma exists_quad_lower {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ μ > 0, ∀ d : ι → ℝ, μ * ‖d‖ ^ 2 ≤ d ⬝ᵥ A *ᵥ d := by
  have hq : ∀ (a : ℝ) (d : ι → ℝ), (a • d) ⬝ᵥ A *ᵥ (a • d) = a ^ 2 * (d ⬝ᵥ A *ᵥ d) := by
    intro a d
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hpos : ∀ d : ι → ℝ, d ≠ 0 → 0 < d ⬝ᵥ A *ᵥ d := fun d hd ↦ by
    simpa [star_trivial] using hA.dotProduct_mulVec_pos hd
  by_cases hS : (Metric.sphere (0 : ι → ℝ) 1).Nonempty
  · obtain ⟨d₀, hd₀, hmin⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn hS
      (f := fun d : ι → ℝ ↦ d ⬝ᵥ A *ᵥ d)
      ((continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn)
    have hd₀0 : d₀ ≠ 0 := by
      rintro rfl; simp at hd₀
    refine ⟨d₀ ⬝ᵥ A *ᵥ d₀, hpos d₀ hd₀0, fun d ↦ ?_⟩
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    have hn : 0 < ‖d‖ := norm_pos_iff.mpr hd
    have hu : ‖d‖⁻¹ • d ∈ Metric.sphere (0 : ι → ℝ) 1 := by
      simp [norm_smul, hn.ne']
    have h1 := hmin hu
    simp only [mem_ofPred_eq, hq] at h1
    have e : d = ‖d‖ • (‖d‖⁻¹ • d) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    calc d₀ ⬝ᵥ A *ᵥ d₀ * ‖d‖ ^ 2 ≤ ‖d‖⁻¹ ^ 2 * (d ⬝ᵥ A *ᵥ d) * ‖d‖ ^ 2 := by gcongr
      _ = d ⬝ᵥ A *ᵥ d := by field_simp
  · refine ⟨1, one_pos, fun d ↦ ?_⟩
    have hd : d = 0 := by
      by_contra hd
      have hn : 0 < ‖d‖ := norm_pos_iff.mpr hd
      exact hS ⟨‖d‖⁻¹ • d, by simp [norm_smul, hn.ne']⟩
    simp [hd]

end Linalg

/-! ### The pointwise hypothesis of Prékopa–Leindler -/

section Pointwise

variable [DecidableEq ι] {K : Set (ι → ℝ)} {V F : (ι → ℝ) → ℝ} {A : Matrix ι ι ℝ}

/-- The pointwise inequality behind the Prékopa–Leindler step: for `x, y ∈ K` and `z` their
midpoint, `ε (F x - F y)/2 - (V x + V y)/2 ≤ -V z + ε² Q(z) / (2c)`, `c = 1 - εM/μ`. -/
lemma pl_pointwise (hKc : Convex ℝ K) (hV : ContDiff ℝ 2 V) (hF : ContDiff ℝ 2 F)
    (hA : A.PosDef) (hVA : ∀ x ∈ K, ∀ h, h ⬝ᵥ A *ᵥ h ≤ iteratedFDeriv ℝ 2 V x ![h, h])
    {μ M ε : ℝ} (hμ : 0 < μ) (hμA : ∀ d : ι → ℝ, μ * ‖d‖ ^ 2 ≤ d ⬝ᵥ A *ᵥ d) (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ K, ∀ h, |iteratedFDeriv ℝ 2 F x ![h, h]| ≤ M * ‖h‖ ^ 2) (hε : 0 ≤ ε)
    (hc : 0 < 1 - ε * M / μ) {x y : ι → ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    ε * (F x - F y) / 2 - (V x + V y) / 2
      ≤ -V ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) + ε ^ 2 / (2 * (1 - ε * M / μ)) *
        (gradVec F ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ⬝ᵥ
          A⁻¹ *ᵥ gradVec F ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) := by
  set z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y with hz
  set d := (1 / 2 : ℝ) • x - (1 / 2 : ℝ) • y with hd
  set c := 1 - ε * M / μ with hc_def
  set g := gradVec F z
  have hxe : z + d = x := by
    ext i; simp only [hz, hd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hye : z + -d = y := by
    ext i
    simp only [hz, hd, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have seg : ∀ t ∈ Icc (0 : ℝ) 1, z + t • d ∈ K := by
    intro t ht
    have e : z + t • d = ((1 + t) / 2) • x + ((1 - t) / 2) • y := by
      ext i; simp only [hz, hd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact hKc hx hy (by linarith [ht.1]) (by linarith [ht.2]) (by ring)
  have seg' : ∀ t ∈ Icc (0 : ℝ) 1, z + t • -d ∈ K := by
    intro t ht
    have e : z + t • -d = ((1 - t) / 2) • x + ((1 + t) / 2) • y := by
      ext i
      simp only [hz, hd, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact hKc hx hy (by linarith [ht.2]) (by linarith [ht.1]) (by ring)
  have hqn : -d ⬝ᵥ A *ᵥ -d = d ⬝ᵥ A *ᵥ d := by
    rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have hV1 := line_lower hV z d fun t ht ↦ hVA _ (seg t ht) d
  have hV2 := line_lower hV z (-d) fun t ht ↦ hVA _ (seg' t ht) (-d)
  have hF1 := line_upper hF z d (hi := M * ‖d‖ ^ 2) fun t ht ↦
    (le_abs_self _).trans (hM _ (seg t ht) d)
  have hF2 := line_lower hF z (-d) (lo := -(M * ‖d‖ ^ 2)) fun t ht ↦ by
    have := hM _ (seg' t ht) (-d)
    rw [norm_neg] at this
    exact (abs_le.mp this).1
  rw [hxe] at hV1 hF1
  rw [hye, hqn, map_neg] at hV2
  rw [hye, map_neg] at hF2
  rw [hxe, hye] at *
  have hG : fderiv ℝ F z d = g ⬝ᵥ d := clm_apply_eq_dot _ d
  rw [hG] at hF1 hF2
  have hquad := dot_sub_quad_le hA hc (ε • g) d
  simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul] at hquad
  have hn : ε * M * ‖d‖ ^ 2 ≤ ε * M / μ * (d ⬝ᵥ A *ᵥ d) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    have := mul_le_mul_of_nonneg_left (hμA d) (mul_nonneg hε hM0)
    linarith
  have hFd : F x - F y ≤ 2 * (g ⬝ᵥ d) + M * ‖d‖ ^ 2 := by linarith
  have hεF := mul_le_mul_of_nonneg_left hFd hε
  have e2 : ε * (ε * (g ⬝ᵥ A⁻¹ *ᵥ g)) / (2 * c)
      = ε ^ 2 / (2 * c) * (g ⬝ᵥ A⁻¹ *ᵥ g) := by ring
  rw [e2] at hquad
  have e3 : c / 2 * (d ⬝ᵥ A *ᵥ d) = (d ⬝ᵥ A *ᵥ d) / 2 - ε * M / μ * (d ⬝ᵥ A *ᵥ d) / 2 := by
    rw [hc_def]; ring
  linarith

end Pointwise

/-! ### The Prékopa–Leindler step -/

section PLStep

variable [DecidableEq ι] {K : Set (ι → ℝ)} {V F : (ι → ℝ) → ℝ} {A : Matrix ι ι ℝ}

lemma continuous_gradVec (hF : ContDiff ℝ 2 F) : Continuous (gradVec F) :=
  continuous_pi fun _ ↦ (hF.continuous_fderiv (by simp)).clm_apply continuous_const

lemma continuous_gradQuad (hF : ContDiff ℝ 2 F) (B : Matrix ι ι ℝ) :
    Continuous fun x ↦ gradVec F x ⬝ᵥ B *ᵥ gradVec F x :=
  (continuous_gradVec hF).dotProduct (continuous_const.matrix_mulVec (continuous_gradVec hF))

/-- Prékopa–Leindler at `t = 1/2`: `∫_K e^{εF̃ - V} · ∫_K e^{-εF̃ - V} ≤ (∫_K e^{κQ - V})²` with
`F̃ = F - m` and `κ = ε² / (2(1 - εM/μ))`. -/
lemma pl_step (hK : IsCompact K) (hKc : Convex ℝ K) (hV : ContDiff ℝ 2 V)
    (hF : ContDiff ℝ 2 F) (hA : A.PosDef)
    (hVA : ∀ x ∈ K, ∀ h, h ⬝ᵥ A *ᵥ h ≤ iteratedFDeriv ℝ 2 V x ![h, h])
    {μ M ε : ℝ} (hμ : 0 < μ) (hμA : ∀ d : ι → ℝ, μ * ‖d‖ ^ 2 ≤ d ⬝ᵥ A *ᵥ d) (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ K, ∀ h, |iteratedFDeriv ℝ 2 F x ![h, h]| ≤ M * ‖h‖ ^ 2) (hε : 0 ≤ ε)
    (hc : 0 < 1 - ε * M / μ) (m : ℝ) :
    lcInt K V (fun x ↦ Real.exp (ε * (F x - m))) * lcInt K V (fun x ↦ Real.exp (-ε * (F x - m)))
      ≤ lcInt K V (fun x ↦ Real.exp (ε ^ 2 / (2 * (1 - ε * M / μ)) *
          (gradVec F x ⬝ᵥ A⁻¹ *ᵥ gradVec F x))) ^ 2 := by
  set κ := ε ^ 2 / (2 * (1 - ε * M / μ))
  have hVc : Continuous V := hV.continuous
  have hFc : Continuous F := hF.continuous
  have hQc := continuous_gradQuad hF A⁻¹
  set f : (ι → ℝ) → ℝ := K.indicator fun x ↦ Real.exp (ε * (F x - m)) * Real.exp (-V x)
  set g : (ι → ℝ) → ℝ := K.indicator fun x ↦ Real.exp (-ε * (F x - m)) * Real.exp (-V x)
  set h : (ι → ℝ) → ℝ := K.indicator fun x ↦
    Real.exp (κ * (gradVec F x ⬝ᵥ A⁻¹ *ᵥ gradVec F x)) * Real.exp (-V x)
  have hKm := hK.measurableSet
  have hf : Integrable f := (integrableOn_mul_exp hK hVc (by fun_prop)).integrable_indicator hKm
  have hg : Integrable g := (integrableOn_mul_exp hK hVc (by fun_prop)).integrable_indicator hKm
  have hh : Integrable h :=
    (integrableOn_mul_exp hK hVc (hQc.const_smul κ).rexp).integrable_indicator hKm
  have hnn : ∀ (u : (ι → ℝ) → ℝ) x, 0 ≤ K.indicator (fun x ↦ Real.exp (u x) * Real.exp (-V x)) x :=
    fun u x ↦ indicator_nonneg (fun _ _ ↦ by positivity) x
  have ht : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have key := prekopa_leindler_real (t := 1 / 2) (by norm_num) (by norm_num) (hnn _) (hnn _)
    (hnn _) hf hg hh (fun x y ↦ by
      rw [ht]
      by_cases hx : x ∈ K
      · by_cases hy : y ∈ K
        · have hzK : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ K :=
            hKc hx hy (by norm_num) (by norm_num) (by norm_num)
          simp only [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hzK]
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_mul, ← Real.exp_mul,
            ← Real.exp_add, Real.exp_le_exp]
          have := pl_pointwise hKc hV hF hA hVA hμ hμA hM0 hM hε hc hx hy
          linarith
        · simp only [indicator_of_notMem hy, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
            mul_zero]
          exact hnn _ _
      · simp only [indicator_of_notMem hx, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
          zero_mul]
        exact hnn _ _)
  rw [ht, integral_indicator hKm, integral_indicator hKm, integral_indicator hKm] at key
  change lcInt K V _ ^ (1 / 2 : ℝ) * lcInt K V _ ^ (1 / 2 : ℝ) ≤ lcInt K V _ at key
  have h1 : 0 ≤ lcInt K V (fun x ↦ Real.exp (ε * (F x - m))) :=
    setIntegral_nonneg hKm fun x _ ↦ by positivity
  have h2 : 0 ≤ lcInt K V (fun x ↦ Real.exp (-ε * (F x - m))) :=
    setIntegral_nonneg hKm fun x _ ↦ by positivity
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul h1] at key
  calc _ = √(lcInt K V (fun x ↦ Real.exp (ε * (F x - m))) *
        lcInt K V (fun x ↦ Real.exp (-ε * (F x - m)))) ^ 2 := (Real.sq_sqrt (mul_nonneg h1 h2)).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) key 2

end PLStep

/-! ### Second-order expansions -/

section Expansion

lemma exp_ge_cubic {a : ℝ} (ha : |a| ≤ 1) : 1 + a + a ^ 2 / 2 - 2 / 9 * |a| ^ 3 ≤ Real.exp a := by
  have h := Real.exp_bound ha (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have := (abs_le.mp h).1
  linarith

lemma exp_le_one_add_mul_exp {b : ℝ} : Real.exp b ≤ 1 + b * Real.exp b := by
  have h1 := Real.add_one_le_exp (-b)
  have h2 : Real.exp (-b) * Real.exp b = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos b]

end Expansion

/-! ### The Brascamp–Lieb inequality -/

/-- Brascamp–Lieb inequality (Brascamp and Lieb 1976; Bobkov and Ledoux 2000, Proposition 2.1),
an outside result cited in the proof of Theorem appA:thm:nested. For `K` compact and convex with
positive volume, `V` of class `C²` with `D²V(x)[h, h] ≥ hᵀAh` on `K` (`A` positive definite) and
`F` of class `C²`, `Var_{ν_K}(F) ≤ E_{ν_K}[∇Fᵀ A⁻¹ ∇F]` for `ν_K ∝ e^{-V} 1_K`.
Status: proved. -/
theorem brascamp_lieb [DecidableEq ι] {K : Set (ι → ℝ)} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hK0 : 0 < volume K) {V : (ι → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (hVA : ∀ x ∈ K, ∀ h, h ⬝ᵥ A *ᵥ h ≤ iteratedFDeriv ℝ 2 V x ![h, h])
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) :
    lcMean K V (fun x ↦ (F x - lcMean K V F) ^ 2)
      ≤ lcMean K V (fun x ↦ gradVec F x ⬝ᵥ A⁻¹ *ᵥ gradVec F x) := by
  have hVc : Continuous V := hV.continuous
  have hFc : Continuous F := hF.continuous
  have hQc := continuous_gradQuad hF A⁻¹
  set Q : (ι → ℝ) → ℝ := fun x ↦ gradVec F x ⬝ᵥ A⁻¹ *ᵥ gradVec F x with hQ_def
  set m := lcMean K V F
  set s := lcMean K V (fun x ↦ (F x - m) ^ 2)
  set EQ := lcMean K V Q
  have hZ := lcInt_one_pos hK hK0 hVc
  -- constants
  obtain ⟨μ, hμ, hμA⟩ := exists_quad_lower hA
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((hF.continuous_iteratedFDeriv (m := 2) le_rfl).continuousOn)
  set M := max C 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ x ∈ K, ∀ h, |iteratedFDeriv ℝ 2 F x ![h, h]| ≤ M * ‖h‖ ^ 2 := by
    intro x hx h
    have := (iteratedFDeriv ℝ 2 F x).le_opNorm ![h, h]
    rw [Real.norm_eq_abs, Fin.prod_univ_two] at this
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    calc _ ≤ _ := this
      _ ≤ M * ‖h‖ ^ 2 := by
        rw [← sq]
        exact mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left _ _)) (by positivity)
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn
    ((hFc.sub (continuous_const (y := m))).continuousOn)
  set B := max B₀ 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ x ∈ K, |F x - m| ≤ B := fun x hx ↦ (hB₀ x hx).trans (le_max_left _ _)
  obtain ⟨Q₀, hQ₀⟩ := hK.exists_bound_of_continuousOn hQc.continuousOn
  set Qm := max Q₀ 0
  have hQm0 : 0 ≤ Qm := le_max_right _ _
  have hQm : ∀ x ∈ K, Q x ≤ Qm := fun x hx ↦
    (le_abs_self _).trans ((hQ₀ x hx).trans (le_max_left _ _))
  have hQ0 : ∀ x, 0 ≤ Q x := fun x ↦ by
    simpa [star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg (gradVec F x)
  -- means
  have hFtc : Continuous fun x ↦ F x - m := hFc.sub continuous_const
  have hF2c : Continuous fun x ↦ (F x - m) ^ 2 := hFtc.pow 2
  have hmean0 : lcMean K V (fun x ↦ F x - m) = 0 := by
    have e : (fun x ↦ F x - m) = fun x ↦ -m + 1 * F x + 0 * F x := by funext x; ring
    rw [e, lcMean_lin hK hK0 hVc hFc hFc]
    ring
  have hs0 : 0 ≤ s := by
    have := lcMean_mono hK hVc continuous_const hF2c (fun x _ ↦ sq_nonneg (F x - m)) (V := V)
    rwa [lcMean_const hK hK0 hVc] at this
  -- lower expansion
  have hlow : ∀ e : ℝ, |e| * B ≤ 1 →
      1 + e ^ 2 / 2 * s - 2 / 9 * (|e| * B) ^ 3
        ≤ lcMean K V (fun x ↦ Real.exp (e * (F x - m))) := by
    intro e he
    have hcont : Continuous fun x ↦ Real.exp (e * (F x - m)) := by fun_prop
    have h1 := lcMean_mono hK hVc
      (f := fun x ↦ (1 - 2 / 9 * (|e| * B) ^ 3) + e * (F x - m) + e ^ 2 / 2 * (F x - m) ^ 2)
      (by fun_prop) hcont (fun x hx ↦ by
        have hax : |e * (F x - m)| ≤ |e| * B := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB x hx) (abs_nonneg e)
        have := exp_ge_cubic (hax.trans he)
        have h3 : |e * (F x - m)| ^ 3 ≤ (|e| * B) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) hax 3
        nlinarith)
    rw [lcMean_lin hK hK0 hVc hFtc hF2c, hmean0] at h1
    linarith
  -- upper expansion
  have hup : ∀ κ : ℝ, 0 ≤ κ →
      lcMean K V (fun x ↦ Real.exp (κ * Q x)) ≤ 1 + κ * Real.exp (κ * Qm) * EQ := by
    intro κ hκ
    have h1 := lcMean_mono hK hVc (f := fun x ↦ Real.exp (κ * Q x))
      (g := fun x ↦ 1 + κ * Real.exp (κ * Qm) * Q x + 0 * Q x)
      (by fun_prop) (by fun_prop) (fun x hx ↦ by
        have hb : 0 ≤ κ * Q x := mul_nonneg hκ (hQ0 x)
        have h2 : Real.exp (κ * Q x) ≤ Real.exp (κ * Qm) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hQm x hx) hκ)
        have h3 := exp_le_one_add_mul_exp (b := κ * Q x)
        have h4 := mul_le_mul_of_nonneg_left h2 hb
        nlinarith)
    rw [lcMean_lin hK hK0 hVc hQc hQc] at h1
    linarith
  -- the inequality for small ε
  set R : ℝ → ℝ := fun ε ↦ EQ * Real.exp (ε ^ 2 / (2 * (1 - ε * M / μ)) * Qm) /
    (1 - ε * M / μ) + 4 / 9 * ε * B ^ 3 with hR_def
  have hRc : ContinuousAt R 0 := by
    simp only [hR_def]
    fun_prop (disch := simp)
  have hR0 : R 0 = EQ := by simp [hR_def]
  have hδ : 0 < min (1 / (B + 1)) (μ / (M + 1)) := lt_min (by positivity) (by positivity)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), s ≤ R ε := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    obtain ⟨hε0, hε1⟩ := hε
    have hεB : ε * B ≤ 1 := by
      have := (lt_min_iff.mp hε1).1
      rw [lt_div_iff₀ (by positivity)] at this
      nlinarith
    have hεM : ε * M / μ < 1 := by
      have := (lt_min_iff.mp hε1).2
      rw [lt_div_iff₀ (by positivity)] at this
      rw [div_lt_one hμ]
      nlinarith
    have hc : 0 < 1 - ε * M / μ := by linarith
    set c := 1 - ε * M / μ
    set κ := ε ^ 2 / (2 * c)
    have hκ : 0 ≤ κ := by positivity
    have hpl := pl_step hK hKc hV hF hA hVA hμ hμA hM0 hM hε0.le hc m
    have hu := hlow ε (by rwa [abs_of_pos hε0])
    have hw := hlow (-ε) (by rwa [abs_neg, abs_of_pos hε0])
    rw [abs_neg, abs_of_pos hε0, neg_sq] at hw
    rw [abs_of_pos hε0] at hu
    have hh := hup κ hκ
    set L := 1 + ε ^ 2 / 2 * s - 2 / 9 * (ε * B) ^ 3
    have hL : 0 ≤ L := by
      have : (ε * B) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) hεB
      have : 0 ≤ ε ^ 2 / 2 * s := by positivity
      simp only [L]
      linarith
    set Eu := lcMean K V (fun x ↦ Real.exp (ε * (F x - m)))
    set Ew := lcMean K V (fun x ↦ Real.exp (-ε * (F x - m)))
    set Eh := lcMean K V (fun x ↦ Real.exp (κ * Q x))
    have hEh0 : 0 ≤ Eh := by
      have := lcMean_mono hK hVc (V := V) continuous_const (g := fun x ↦ Real.exp (κ * Q x))
        (by fun_prop) (fun x _ ↦ (Real.exp_pos _).le)
      rwa [lcMean_const hK hK0 hVc] at this
    have hprod : Eu * Ew ≤ Eh ^ 2 := by
      simp only [Eu, Ew, Eh, lcMean, div_pow]
      rw [div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right hpl (by positivity)
    have hLE : L ≤ Eh := by
      have : L * L ≤ Eu * Ew := mul_le_mul hu hw hL (hL.trans hu)
      nlinarith
    have hmain : ε ^ 2 / 2 * s ≤ ε ^ 2 / 2 * R ε := by
      have alg : ∀ c' E X : ℝ, c' ≠ 0 → ε ^ 2 / 2 * (E * X / c' + 4 / 9 * ε * B ^ 3)
          = ε ^ 2 / (2 * c') * X * E + 2 / 9 * (ε * B) ^ 3 := by
        intro c' E X hc'
        field_simp
        ring
      have e1 : ε ^ 2 / 2 * R ε
          = κ * Real.exp (κ * Qm) * EQ + 2 / 9 * (ε * B) ^ 3 := alg c _ _ hc.ne'
      have hLd : L = 1 + ε ^ 2 / 2 * s - 2 / 9 * (ε * B) ^ 3 := rfl
      rw [e1]
      linarith
    exact le_of_mul_le_mul_left hmain (by positivity)
  have hT : Tendsto R (𝓝[>] 0) (𝓝 EQ) := hR0 ▸ hRc.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hT hev

/-! ### Consequences for the covariance and the moments -/

section Moments

variable [DecidableEq ι] {K : Set (ι → ℝ)} {V : (ι → ℝ) → ℝ}

omit [DecidableEq ι] in
lemma lcMean_const_mul (b : ℝ) (f : (ι → ℝ) → ℝ) :
    lcMean K V (fun x ↦ b * f x) = b * lcMean K V f := by
  unfold lcMean lcInt
  simp_rw [mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

omit [DecidableEq ι] in
lemma lcMean_dot (hK : IsCompact K) (hV : Continuous V) (u : ι → ℝ) :
    lcMean K V (fun x ↦ u ⬝ᵥ x) = u ⬝ᵥ lcMeanVec K V := by
  have := lcMean_sum hK hV (f := fun i x ↦ u i * x i) (fun i ↦ by fun_prop)
  simp only [lcMean_const_mul] at this
  exact this

lemma gradVec_dot (u x : ι → ℝ) : gradVec (fun y ↦ u ⬝ᵥ y) x = u := by
  have h := HasFDerivAt.sum (u := Finset.univ) (x := x) (A := fun i (y : ι → ℝ) ↦ u i * y i)
    (A' := fun i ↦ u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
    (fun i _ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.const_mul
      (u i))
  have e : (∑ i, fun y : ι → ℝ ↦ u i * y i) = fun y ↦ u ⬝ᵥ y := by
    funext y; simp [dotProduct, Finset.sum_apply]
  rw [e] at h
  funext j
  simp [gradVec, h.fderiv, Pi.single_apply]

lemma gradVec_sqNorm_sub (c x : ι → ℝ) :
    gradVec (fun y ↦ sqNorm (y - c)) x = (2 : ℝ) • (x - c) := by
  have h := HasFDerivAt.sum (u := Finset.univ) (x := x)
    (A := fun i (y : ι → ℝ) ↦ (y i - c i) ^ 2)
    (A' := fun i ↦ ((2 : ℕ) • (x i - c i) ^ (2 - 1)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
    (fun i _ ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.sub_const
      (c i)).pow 2)
  have e : (∑ i, fun y : ι → ℝ ↦ (y i - c i) ^ 2) = fun y ↦ sqNorm (y - c) := by
    funext y; simp [sqNorm, Finset.sum_apply]
  rw [e] at h
  funext j
  simp [gradVec, h.fderiv, Pi.single_apply]

omit [DecidableEq ι] in
/-- Cauchy–Schwarz for a positive semidefinite symmetric form. -/
lemma psd_cauchy_schwarz {B : Matrix ι ι ℝ} (hT : Bᵀ = B) (hq : ∀ x, 0 ≤ x ⬝ᵥ B *ᵥ x)
    (u v : ι → ℝ) : (u ⬝ᵥ B *ᵥ v) ^ 2 ≤ (u ⬝ᵥ B *ᵥ u) * (v ⬝ᵥ B *ᵥ v) := by
  have hsym : v ⬝ᵥ B *ᵥ u = u ⬝ᵥ B *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  have hexp : ∀ t : ℝ, (u + t • v) ⬝ᵥ B *ᵥ (u + t • v)
      = u ⬝ᵥ B *ᵥ u + 2 * t * (u ⬝ᵥ B *ᵥ v) + t ^ 2 * (v ⬝ᵥ B *ᵥ v) := by
    intro t
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hsym]
    ring
  set a := u ⬝ᵥ B *ᵥ u
  set b := u ⬝ᵥ B *ᵥ v
  set c := v ⬝ᵥ B *ᵥ v
  have hc : 0 ≤ c := hq v
  rcases hc.lt_or_eq with hc | hc
  · have h := hq (u + (-b / c) • v)
    rw [hexp] at h
    have e : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
      field_simp; ring
    rw [e] at h
    have := (div_nonneg_iff.mp h)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  · rw [← hc, mul_zero]
    by_contra hb
    have hb0 : b ≠ 0 := by rintro h0; simp [h0] at hb
    have h := hq (u + (-(a + 1) / (2 * b)) • v)
    rw [hexp, ← hc] at h
    have e : a + 2 * (-(a + 1) / (2 * b)) * b + (-(a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
      field_simp; ring
    rw [e] at h
    linarith

/-- `vᵀBv ≤ tr B · ‖v‖²` for a positive semidefinite symmetric matrix `B`. -/
lemma quad_le_trace_mul_sqNorm {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (v : ι → ℝ) :
    v ⬝ᵥ B *ᵥ v ≤ B.trace * sqNorm v := by
  have hT : Bᵀ = B := by
    have := hB.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hq : ∀ x, 0 ≤ x ⬝ᵥ B *ᵥ x := fun x ↦ by
    simpa [star_trivial] using hB.dotProduct_mulVec_nonneg x
  have htr : 0 ≤ B.trace := hB.trace_nonneg
  have h1 : (v ⬝ᵥ B *ᵥ v) ^ 2 ≤ sqNorm v * sqNorm (B *ᵥ v) := by
    unfold dotProduct sqNorm; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  set q := v ⬝ᵥ B *ᵥ v
  have hcoord : ∀ i, (B *ᵥ v) i ^ 2 ≤ B i i * q := fun i ↦ by
    have := psd_cauchy_schwarz hT hq (Pi.single i 1) v
    simpa using this
  have h2 : sqNorm (B *ᵥ v) ≤ B.trace * q := by
    unfold sqNorm
    rw [Matrix.trace, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  have h3 : q ^ 2 ≤ sqNorm v * (B.trace * q) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (sqNorm_nonneg v))
  rcases (hq v).lt_or_eq with hq0 | hq0
  · nlinarith [sqNorm_nonneg v]
  · linarith [mul_nonneg htr (sqNorm_nonneg v)]

end Moments

section Corollaries

variable [DecidableEq ι] {K : Set (ι → ℝ)} {V : (ι → ℝ) → ℝ} {A : Matrix ι ι ℝ}

/-- Covariance bound from the Brascamp–Lieb inequality (Bobkov and Ledoux 2000, Proposition 2.1):
`Cov_{ν_K}(h) ⪯ A⁻¹`, i.e. `E[(uᵀ(h - E h))²] ≤ uᵀA⁻¹u`, an outside result cited in the proof of
Theorem appA:thm:nested (part (b) of the log-concave fact). Status: proved. -/
theorem brascamp_lieb_cov (hK : IsCompact K) (hKc : Convex ℝ K) (hK0 : 0 < volume K)
    (hV : ContDiff ℝ 2 V) (hA : A.PosDef)
    (hVA : ∀ x ∈ K, ∀ h, h ⬝ᵥ A *ᵥ h ≤ iteratedFDeriv ℝ 2 V x ![h, h]) (u : ι → ℝ) :
    lcMean K V (fun x ↦ (u ⬝ᵥ (x - lcMeanVec K V)) ^ 2) ≤ u ⬝ᵥ A⁻¹ *ᵥ u := by
  have hlin : ContDiff ℝ 2 (fun y : ι → ℝ ↦ u ⬝ᵥ y) := by
    unfold dotProduct; fun_prop
  have h := brascamp_lieb hK hKc hK0 hV hA hVA hlin
  simp only [gradVec_dot, lcMean_dot hK hV.continuous] at h
  rw [lcMean_const hK hK0 hV.continuous] at h
  simpa [dotProduct_sub] using h

/-- Second moment from the Brascamp–Lieb inequality: `E_{ν_K}‖h - E h‖² ≤ tr A⁻¹`, an outside
result cited in the proof of Theorem appA:thm:nested (part (c) of the log-concave fact).
Status: proved. -/
theorem brascamp_lieb_sqNorm (hK : IsCompact K) (hKc : Convex ℝ K) (hK0 : 0 < volume K)
    (hV : ContDiff ℝ 2 V) (hA : A.PosDef)
    (hVA : ∀ x ∈ K, ∀ h, h ⬝ᵥ A *ᵥ h ≤ iteratedFDeriv ℝ 2 V x ![h, h]) :
    lcMean K V (fun x ↦ sqNorm (x - lcMeanVec K V)) ≤ A⁻¹.trace := by
  set mv := lcMeanVec K V
  have e : (fun x ↦ sqNorm (x - mv)) = fun x ↦ ∑ i, (x i - mv i) ^ 2 := by
    funext x; simp [sqNorm]
  rw [e, lcMean_sum hK hV.continuous (fun i ↦ by fun_prop), Matrix.trace]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa using brascamp_lieb_cov hK hKc hK0 hV hA hVA (Pi.single i 1)

/-- Third moment from the Brascamp–Lieb inequality:
`E_{ν_K}‖h - E h‖³ ≤ 5^{3/4} (tr A⁻¹)^{3/2}`, an outside result cited in the proof of Theorem
appA:thm:nested (part (c) of the log-concave fact, with the constant `5^{3/4}` in place of the
paper's `8√e`). Status: proved. -/
theorem brascamp_lieb_moment_three (hK : IsCompact K) (hKc : Convex ℝ K) (hK0 : 0 < volume K)
    (hV : ContDiff ℝ 2 V) (hA : A.PosDef)
    (hVA : ∀ x ∈ K, ∀ h, h ⬝ᵥ A *ᵥ h ≤ iteratedFDeriv ℝ 2 V x ![h, h]) :
    lcMean K V (fun x ↦ √(sqNorm (x - lcMeanVec K V)) ^ 3)
      ≤ (5 : ℝ) ^ (3 / 4 : ℝ) * A⁻¹.trace ^ (3 / 2 : ℝ) := by
  have hVc := hV.continuous
  set mv := lcMeanVec K V
  set T := A⁻¹.trace
  have hT0 : 0 ≤ T := hA.inv.posSemidef.trace_nonneg
  rcases isEmpty_or_nonempty ι with hι | hι
  · have e : (fun x : ι → ℝ ↦ √(sqNorm (x - mv)) ^ 3) = fun _ ↦ 0 := by
      funext x; simp [sqNorm]
    rw [e, lcMean_const hK hK0 hVc]
    positivity
  have hTpos : 0 < T := hA.inv.trace_pos
  set y : (ι → ℝ) → ℝ := fun x ↦ sqNorm (x - mv)
  have hyc : Continuous y := by simp only [y]; unfold sqNorm; fun_prop
  have hy0 : ∀ x, 0 ≤ y x := fun x ↦ sqNorm_nonneg _
  have hy2c : Continuous fun x ↦ y x ^ 2 := hyc.pow 2
  have hEy : lcMean K V y ≤ T := brascamp_lieb_sqNorm hK hKc hK0 hV hA hVA
  have hEy0 : 0 ≤ lcMean K V y := by
    have := lcMean_mono hK hVc (V := V) continuous_const hyc (fun x _ ↦ hy0 x)
    rwa [lcMean_const hK hK0 hVc] at this
  -- variance of `y`
  have hyd : ContDiff ℝ 2 y := by simp only [y]; unfold sqNorm; fun_prop
  have hvar := brascamp_lieb hK hKc hK0 hV hA hVA hyd
  simp only [y, gradVec_sqNorm_sub] at hvar
  have hQ : lcMean K V (fun x ↦ ((2 : ℝ) • (x - mv)) ⬝ᵥ A⁻¹ *ᵥ ((2 : ℝ) • (x - mv)))
      ≤ 4 * T * T := by
    have hc1 : Continuous fun x : ι → ℝ ↦ (2 : ℝ) • (x - mv) := by fun_prop
    have h1 := lcMean_mono hK hVc (V := V) (hc1.dotProduct (continuous_const.matrix_mulVec hc1))
      (g := fun x ↦ 4 * T * y x) (continuous_const.mul hyc) (fun x _ ↦ by
        have := quad_le_trace_mul_sqNorm hA.inv.posSemidef (x - mv)
        simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        change _ ≤ 4 * T * y x
        simp only [y]
        nlinarith)
    have h2 : lcMean K V (fun x ↦ 4 * T * y x) = 4 * T * lcMean K V y :=
      lcMean_const_mul (4 * T) y
    rw [h2] at h1
    nlinarith
  have hvar' : lcMean K V (fun x ↦ (y x - lcMean K V y) ^ 2) ≤ 4 * T * T := hvar.trans hQ
  -- fourth moment
  have hy2 : lcMean K V (fun x ↦ y x ^ 2) ≤ 5 * T ^ 2 := by
    have e := lcMean_lin hK hK0 hVc hyc hy2c (lcMean K V y ^ 2) (-2 * lcMean K V y) 1
    beta_reduce at e
    have e' : (fun x ↦ lcMean K V y ^ 2 + -2 * lcMean K V y * y x + 1 * y x ^ 2)
        = fun x ↦ (y x - lcMean K V y) ^ 2 := by funext x; ring
    rw [e'] at e
    rw [e] at hvar'
    nlinarith
  -- third moment by Young's inequality
  set a : ℝ := (5 : ℝ) ^ (1 / 4 : ℝ) * T ^ (1 / 2 : ℝ)
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  have ha : 0 < a := by positivity
  have ha4 : a ^ 4 = 5 * T ^ 2 := by
    simp only [a, mul_pow, ← Real.rpow_mul_natCast h5, ← Real.rpow_mul_natCast hT0]
    norm_num
  have ha3 : a ^ 3 = (5 : ℝ) ^ (3 / 4 : ℝ) * T ^ (3 / 2 : ℝ) := by
    simp only [a, mul_pow, ← Real.rpow_mul_natCast h5, ← Real.rpow_mul_natCast hT0]
    norm_num
  have hpt := lcMean_mono hK hVc (V := V) (f := fun x ↦ √(y x) ^ 3)
    (g := fun x ↦ a ^ 3 / 4 + 3 / (4 * a) * y x ^ 2 + 0 * y x) (by fun_prop) (by fun_prop)
    (fun x _ ↦ by
      set r := √(y x)
      have hr : 0 ≤ r := Real.sqrt_nonneg _
      have hr2 : r ^ 2 = y x := Real.sq_sqrt (hy0 x)
      rw [← hr2]
      have key : 4 * a * r ^ 3 ≤ 3 * (r ^ 2) ^ 2 + a ^ 4 := by
        have hp : 0 ≤ 3 * r ^ 2 + 2 * a * r + a ^ 2 := by positivity
        nlinarith [mul_nonneg (sq_nonneg (r - a)) hp]
      have e : a ^ 3 / 4 + 3 / (4 * a) * (r ^ 2) ^ 2 + 0 * r ^ 2
          = (3 * (r ^ 2) ^ 2 + a ^ 4) / (4 * a) := by field_simp; ring
      rw [e, le_div_iff₀ (by positivity)]
      linarith)
  have e := lcMean_lin hK hK0 hVc hy2c hyc (K := K) (a ^ 3 / 4) (3 / (4 * a)) 0
  beta_reduce at e
  rw [e] at hpt
  change lcMean K V (fun x ↦ √(y x) ^ 3) ≤ _
  rw [← ha3]
  have hfin : a ^ 3 / 4 + 3 / (4 * a) * lcMean K V (fun x ↦ y x ^ 2) ≤ a ^ 3 := by
    have h1 : 3 / (4 * a) * lcMean K V (fun x ↦ y x ^ 2) ≤ 3 / (4 * a) * a ^ 4 :=
      mul_le_mul_of_nonneg_left (by rw [ha4]; exact hy2) (by positivity)
    have h2 : a ^ 3 / 4 + 3 / (4 * a) * a ^ 4 = a ^ 3 := by field_simp; ring
    linarith
  linarith

end Corollaries

end BayesEIVR
