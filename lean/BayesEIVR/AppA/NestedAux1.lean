import BayesEIVR.LogConcave.BrascampLieb
import BayesEIVR.AppA.Jensen
import BayesEIVR.AppA.Tensor

/-!
# Tools for the relative nested bound, I: log-concave measures on a ball

Paper: Appendix A, proof of Theorem `appA:thm:nested` (Relative nested bound): part (a) of the
log-concave fact (the exponential-moment bound), the boundary term of the mean identity
`appA:eq:mean`, and elementary bounds used with them.

* `lc_mgf`: for `ν_K ∝ e^{-V} 1_K` on a compact convex `K` with `∇²V ⪰ A` on `K`, and `F` with
  `(F(x) - F(y))² ≤ L (x - y)ᵀA(x - y)` on `K`, `E_{ν_K}[e^{F - E F}] ≤ e^{L/2}`. The paper derives
  this from the logarithmic Sobolev inequality of Bobkov and Ledoux and Herbst's argument; here
  it follows directly from the Prékopa–Leindler inequality with weights `(1 - τ, τ)`, applied to
  `e^{F - m - c - V} 1_K`, `e^{-ρ(F - m) - V} 1_K` and `e^{-V} 1_K` with `ρ = (1 - τ)/τ` and
  `c = L/(2τ)`, Jensen's inequality, and `τ → 1`.
* `abs_integral_fderiv_ball_le`: the boundary term. Mathlib has no divergence theorem on a ball;
  `∫_K ∂_u G` is the derivative at `t = 0` of `∫_{K + tu} G`, and the two integrals differ by at
  most the supremum of `G` near the sphere times the volume of the symmetric difference of the
  two balls.
* `taylor3_abs`: Taylor's formula of order three on `[0, 1]`.
* `lcMean_mul_sq_le`: the Cauchy–Schwarz inequality for normalized integrals.
* `integral_exp_le_tail`: a volume and Gaussian bound for the integral of `e^{-n g}` over a set
  on which `g` is bounded below inside a ball and by a Gaussian exponent outside it.
-/

open MeasureTheory Set Filter Topology Matrix

namespace BayesEIVR

variable {ι : Type*} [Fintype ι]

/-! ### The exponential-moment bound -/

section MGF

variable {K : Set (ι → ℝ)} {V : (ι → ℝ) → ℝ} {A : Matrix ι ι ℝ}

/-- Strong convexity along a segment of `K` with weights `(1 - τ, τ)`:
`V((1-τ)x + τy) + τ(1-τ)/2 · (x-y)ᵀA(x-y) ≤ (1-τ)V(x) + τV(y)`. -/
lemma strong_convex_segment (hKc : Convex ℝ K) (hV : ContDiff ℝ 2 V)
    (hVA : ∀ x ∈ K, ∀ h, h ⬝ᵥ A *ᵥ h ≤ iteratedFDeriv ℝ 2 V x ![h, h])
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {x y : ι → ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    V ((1 - τ) • x + τ • y) + τ * (1 - τ) / 2 * ((x - y) ⬝ᵥ A *ᵥ (x - y))
      ≤ (1 - τ) * V x + τ * V y := by
  set z := (1 - τ) • x + τ • y with hz
  set w := x - y with hw
  have e1 : z + τ • w = x := by
    ext i; simp only [hz, hw, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e2 : z + (τ - 1) • w = y := by
    ext i; simp only [hz, hw, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have seg1 : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (τ • w) ∈ K := by
    intro t ht
    have e : z + t • (τ • w) = (1 - τ + t * τ) • x + (τ - t * τ) • y := by
      ext i; simp only [hz, hw, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact hKc hx hy (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2]) (by ring)
  have seg2 : ∀ t ∈ Icc (0 : ℝ) 1, z + t • ((τ - 1) • w) ∈ K := by
    intro t ht
    have e : z + t • ((τ - 1) • w) = (1 - τ - t * (1 - τ)) • x + (τ + t * (1 - τ)) • y := by
      ext i; simp only [hz, hw, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact hKc hx hy (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2]) (by ring)
  have h1 := line_lower hV z (τ • w) fun t ht ↦ hVA _ (seg1 t ht) (τ • w)
  have h2 := line_lower hV z ((τ - 1) • w) fun t ht ↦ hVA _ (seg2 t ht) ((τ - 1) • w)
  rw [e1] at h1; rw [e2] at h2
  simp only [map_smul, smul_eq_mul, mulVec_smul, smul_dotProduct, dotProduct_smul] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - τ)
  have h4 := mul_le_mul_of_nonneg_left h2 hτ0.le
  nlinarith [h3, h4]

/-- Part (a) of the log-concave fact in the proof of Theorem `appA:thm:nested`: for
`ν_K ∝ e^{-V} 1_K` with `K` compact convex and `∇²V ⪰ A ⪰ 0` on `K`, and `F` continuous with
`(F(x) - F(y))² ≤ L (x - y)ᵀA(x - y)` on `K` (which holds when `∇Fᵀ A⁻¹ ∇F ≤ L` on `K`),
`E_{ν_K}[e^{F - E F}] ≤ e^{L/2}`. An outside result (Bobkov and Ledoux 2000, Proposition 3.1 with
Herbst's argument), proved here from the Prékopa–Leindler inequality. Status: proved. -/
theorem lc_mgf (hK : IsCompact K) (hKc : Convex ℝ K) (hK0 : 0 < volume K)
    (hV : ContDiff ℝ 2 V) (hA0 : ∀ h : ι → ℝ, 0 ≤ h ⬝ᵥ A *ᵥ h)
    (hVA : ∀ x ∈ K, ∀ h, h ⬝ᵥ A *ᵥ h ≤ iteratedFDeriv ℝ 2 V x ![h, h])
    {F : (ι → ℝ) → ℝ} (hF : Continuous F) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ K, ∀ y ∈ K, (F x - F y) ^ 2 ≤ L * ((x - y) ⬝ᵥ A *ᵥ (x - y))) :
    lcMean K V (fun x ↦ Real.exp (F x - lcMean K V F)) ≤ Real.exp (L / 2) := by
  have hVc := hV.continuous
  set m := lcMean K V F with hm
  set Z := lcInt K V (fun _ ↦ 1) with hZ
  have hZpos : 0 < Z := lcInt_one_pos hK hK0 hVc
  set E₁ := lcMean K V (fun x ↦ Real.exp (F x - m)) with hE₁
  have hE₁0 : 0 ≤ E₁ := by
    have := lcMean_mono hK hVc (f := fun _ ↦ (0 : ℝ)) (g := fun x ↦ Real.exp (F x - m))
      continuous_const (by fun_prop) (fun x _ ↦ (Real.exp_pos _).le)
    rwa [lcMean_const hK hK0 hVc] at this
  have hI : lcInt K V (fun x ↦ Real.exp (F x - m)) = E₁ * Z := by
    have e : lcMean K V (fun x ↦ Real.exp (F x - m))
        = lcInt K V (fun x ↦ Real.exp (F x - m)) / Z := rfl
    rw [hE₁, e, div_mul_cancel₀ _ hZpos.ne']
  have key : ∀ τ : ℝ, 0 < τ → τ < 1 → E₁ ≤ Real.exp (L / (2 * τ)) := by
    intro τ hτ0 hτ1
    set c := L / (2 * τ) with hc
    set ρ := (1 - τ) / τ with hρ
    have hρτ : ρ * τ = 1 - τ := by rw [hρ]; field_simp
    have hcτ : c * τ = L / 2 := by rw [hc]; field_simp
    have hc0 : 0 ≤ c := by rw [hc]; positivity
    set f : (ι → ℝ) → ℝ := K.indicator fun x ↦ Real.exp (F x - m - c) * Real.exp (-V x)
    set g : (ι → ℝ) → ℝ := K.indicator fun x ↦ Real.exp (-ρ * (F x - m)) * Real.exp (-V x)
    set h : (ι → ℝ) → ℝ := K.indicator fun x ↦ (1 : ℝ) * Real.exp (-V x)
    have hKm := hK.measurableSet
    have hf : Integrable f :=
      (integrableOn_mul_exp hK hVc (by fun_prop)).integrable_indicator hKm
    have hg : Integrable g :=
      (integrableOn_mul_exp hK hVc (by fun_prop)).integrable_indicator hKm
    have hh : Integrable h :=
      (integrableOn_mul_exp hK hVc continuous_const).integrable_indicator hKm
    have hf0 : ∀ x, 0 ≤ f x := fun x ↦ indicator_nonneg (fun _ _ ↦ by positivity) x
    have hg0 : ∀ x, 0 ≤ g x := fun x ↦ indicator_nonneg (fun _ _ ↦ by positivity) x
    have hh0 : ∀ x, 0 ≤ h x := fun x ↦ indicator_nonneg (fun _ _ ↦ by positivity) x
    have hτne : τ ≠ 0 := hτ0.ne'
    have h1τne : 1 - τ ≠ 0 := by linarith
    have pl := prekopa_leindler_real hτ0 hτ1 hf0 hg0 hh0 hf hg hh (fun x y ↦ by
      by_cases hx : x ∈ K
      · by_cases hy : y ∈ K
        · have hzK : (1 - τ) • x + τ • y ∈ K := hKc hx hy (by linarith) hτ0.le (by ring)
          simp only [f, g, h, indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hzK]
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
            one_mul, Real.exp_le_exp]
          have hsc := strong_convex_segment hKc hV hVA hτ0 hτ1 hx hy
          set q := (x - y) ⬝ᵥ A *ᵥ (x - y) with hq
          have hq0 : 0 ≤ q := hA0 _
          have hD : F x - F y ≤ c + τ / 2 * q := by
            have hB0 : 0 ≤ c + τ / 2 * q := by positivity
            have hB : (c + τ / 2 * q) ^ 2 = (c - τ / 2 * q) ^ 2 + L * q := by
              linear_combination (2 * q) * hcτ
            by_contra hcon
            rw [not_le] at hcon
            have h2 : (c + τ / 2 * q) ^ 2 < (F x - F y) ^ 2 := by nlinarith
            nlinarith [sq_nonneg (c - τ / 2 * q), hLip x hx y hy]
          have h3 := mul_le_mul_of_nonneg_left hD (by linarith : (0 : ℝ) ≤ 1 - τ)
          have e : -ρ * (F y - m) * τ = -(1 - τ) * (F y - m) := by rw [← hρτ]; ring
          nlinarith [h3, hsc, e]
        · simp only [g, indicator_of_notMem hy, Real.zero_rpow hτne, mul_zero]
          exact hh0 _
      · simp only [f, indicator_of_notMem hx, Real.zero_rpow h1τne, zero_mul]
        exact hh0 _)
    rw [integral_indicator hKm, integral_indicator hKm, integral_indicator hKm] at pl
    change lcInt K V (fun x ↦ Real.exp (F x - m - c)) ^ (1 - τ)
      * lcInt K V (fun x ↦ Real.exp (-ρ * (F x - m))) ^ τ ≤ Z at pl
    have hI₁ : lcInt K V (fun x ↦ Real.exp (F x - m - c)) = Real.exp (-c) * E₁ * Z := by
      rw [mul_assoc, ← hI]
      unfold lcInt
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only
      rw [show F x - m - c = -c + (F x - m) by ring, Real.exp_add]; ring
    have hI₂ : Z ≤ lcInt K V (fun x ↦ Real.exp (-ρ * (F x - m))) := by
      have hj := lcMean_mono hK hVc (f := fun x ↦ (1 + ρ * m) + (-ρ) * F x + 0 * F x)
        (g := fun x ↦ Real.exp (-ρ * (F x - m))) (by fun_prop) (by fun_prop)
        (fun x _ ↦ by have := Real.add_one_le_exp (-ρ * (F x - m)); linarith)
      rw [lcMean_lin hK hK0 hVc hF hF] at hj
      have h1 : (1 : ℝ) ≤ lcMean K V (fun x ↦ Real.exp (-ρ * (F x - m))) := by
        rw [← hm] at hj; linarith
      unfold lcMean at h1
      rwa [le_div_iff₀ hZpos, one_mul] at h1
    rw [hI₁] at pl
    have hx0 : 0 ≤ Real.exp (-c) * E₁ := by positivity
    have h5 : (Real.exp (-c) * E₁ * Z) ^ (1 - τ) * Z ^ τ ≤ Z :=
      le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hZpos.le hI₂ hτ0.le)
        (Real.rpow_nonneg (by positivity) _)) pl
    rw [Real.mul_rpow hx0 hZpos.le, mul_assoc, ← Real.rpow_add hZpos, sub_add_cancel,
      Real.rpow_one] at h5
    have h6 : (Real.exp (-c) * E₁) ^ (1 - τ) ≤ 1 := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith
    have h7 : Real.exp (-c) * E₁ ≤ 1 := by
      by_contra hcon
      rw [not_le] at hcon
      exact absurd h6 (not_le.mpr (Real.one_lt_rpow hcon (by linarith)))
    have h8 : Real.exp c * (Real.exp (-c) * E₁) = E₁ := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    calc E₁ = Real.exp c * (Real.exp (-c) * E₁) := h8.symm
      _ ≤ Real.exp c * 1 := mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le
      _ = Real.exp c := mul_one _
  have ht : Tendsto (fun τ : ℝ ↦ Real.exp (L / (2 * τ))) (𝓝[<] 1)
      (𝓝 (Real.exp (L / (2 * 1)))) := by
    refine Tendsto.mono_left (ContinuousAt.tendsto ?_) nhdsWithin_le_nhds
    exact Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (show (2 : ℝ) * 1 ≠ 0 by norm_num))
  have hev : ∀ᶠ τ in 𝓝[<] (1 : ℝ), E₁ ≤ Real.exp (L / (2 * τ)) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with τ hτ
    exact key τ hτ.1 hτ.2
  have := ge_of_tendsto ht hev
  simpa using this

end MGF

/-! ### Euclidean balls -/

section Ball

/-- The closed Euclidean ball `{x : ‖x - c‖ ≤ ρ}`, written with `sqNorm`. -/
def eball (c : ι → ℝ) (ρ : ℝ) : Set (ι → ℝ) := {x | sqNorm (x - c) ≤ ρ ^ 2}

lemma mem_eball {c x : ι → ℝ} {ρ : ℝ} : x ∈ eball c ρ ↔ sqNorm (x - c) ≤ ρ ^ 2 := Iff.rfl

lemma sqNorm_le_sq_iff {a : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    sqNorm a ≤ r ^ 2 ↔ √(sqNorm a) ≤ r := (Real.sqrt_le_left hr).symm

lemma sq_lt_sqNorm_iff {a : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    r ^ 2 < sqNorm a ↔ r < √(sqNorm a) := (Real.lt_sqrt hr).symm

lemma isClosed_eball (c : ι → ℝ) (ρ : ℝ) : IsClosed (eball c ρ) :=
  isClosed_le (continuous_sqNorm.comp (continuous_id.sub continuous_const)) continuous_const

lemma isCompact_eball (c : ι → ℝ) (ρ : ℝ) : IsCompact (eball c ρ) := by
  refine (isCompact_closedBall c |ρ|).of_isClosed_subset (isClosed_eball c ρ) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h2 : ‖x - c‖ ^ 2 ≤ |ρ| ^ 2 := by rw [sq_abs]; exact (norm_sq_le_sqNorm (x - c)).trans hx
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).mp h2

lemma sqNorm_convex_comb (u v : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    sqNorm (a • u + b • v) ≤ a * sqNorm u + b * sqNorm v := by
  unfold sqNorm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u i - v i))]

lemma convex_eball (c : ι → ℝ) (ρ : ℝ) : Convex ℝ (eball c ρ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_eball] at *
  have e : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; ring
  rw [e]
  calc _ ≤ a * sqNorm (x - c) + b * sqNorm (y - c) := sqNorm_convex_comb _ _ ha hb hab
    _ ≤ a * ρ ^ 2 + b * ρ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = ρ ^ 2 := by rw [← add_mul, hab, one_mul]

lemma volume_eball (c : ι → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (eball c ρ) = ENNReal.ofReal (ballVol (Fintype.card ι) * ρ ^ Fintype.card ι) := by
  have : eball c ρ = (fun x ↦ x + (-c)) ⁻¹' {b | sqNorm b ≤ ρ ^ 2} := by
    ext x; simp [eball, sub_eq_add_neg]
  rw [this, measure_preimage_add_right, volume_sqNorm_le hρ]

lemma volume_real_eball (c : ι → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (eball c ρ) = ballVol (Fintype.card ι) * ρ ^ Fintype.card ι := by
  rw [Measure.real, volume_eball c hρ,
    ENNReal.toReal_ofReal (mul_nonneg (ballVol_pos _).le (pow_nonneg hρ _))]

lemma volume_eball_pos (c : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < volume (eball c ρ) := by
  rw [volume_eball c hρ.le, ENNReal.ofReal_pos]
  exact mul_pos (ballVol_pos _) (pow_pos hρ _)

lemma eball_subset_of_shift (c d : ι → ℝ) {ρ τ : ℝ} (hρ : 0 ≤ ρ) (hd : √(sqNorm d) ≤ τ) :
    eball (c + d) ρ ⊆ eball c (ρ + τ) := by
  intro x hx
  have hτ : 0 ≤ τ := (Real.sqrt_nonneg _).trans hd
  rw [mem_eball, sqNorm_le_sq_iff hρ] at hx
  rw [mem_eball, sqNorm_le_sq_iff (by linarith)]
  have e : x - c = (x - (c + d)) + d := by abel
  rw [e]
  exact (sqrt_sqNorm_add_le _ _).trans (by linarith)

end Ball

/-! ### The boundary term -/

section Boundary

lemma abs_deriv_le_of_increment {φ ψ : ℝ → ℝ} {a b t₀ : ℝ} (hφ : HasDerivAt φ a 0)
    (hψ : HasDerivAt ψ b 0) (ht₀ : 0 < t₀)
    (h : ∀ t, 0 < t → t < t₀ → |φ t - φ 0| ≤ ψ t - ψ 0) : |a| ≤ b := by
  have h1 := hφ.tendsto_slope_zero_right
  have h2 := hψ.tendsto_slope_zero_right
  simp only [zero_add, smul_eq_mul] at h1 h2
  refine le_of_tendsto_of_tendsto (continuous_abs.continuousAt.tendsto.comp h1) h2 ?_
  filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
  simp only [Function.comp]
  rw [abs_mul, abs_inv, abs_of_pos ht.1]
  exact mul_le_mul_of_nonneg_left (h t ht.1 ht.2) (inv_nonneg.mpr ht.1.le)

/-- The boundary term of the mean identity `appA:eq:mean` (in place of the divergence theorem on
the ball): for `G ≥ 0` of class `C¹` with `G ≤ Ḡ` on the shell `ρ/2 ≤ ‖x - c‖ ≤ 3ρ/2`,
`|∫_{‖x - c‖ ≤ ρ} ∂_u G| ≤ 2 Ḡ |𝔹_k| k ρ^{k-1} ‖u‖`. Status: proved. -/
theorem abs_integral_fderiv_ball_le {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ 1 G)
    (hG0 : ∀ x, 0 ≤ G x) (c : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) {Gb : ℝ} (hGb0 : 0 ≤ Gb)
    (hGb : ∀ x, (ρ / 2) ^ 2 ≤ sqNorm (x - c) → sqNorm (x - c) ≤ (3 * ρ / 2) ^ 2 → G x ≤ Gb)
    (u : ι → ℝ) :
    |∫ x in eball c ρ, fderiv ℝ G x u| ≤ 2 * Gb * ballVol (Fintype.card ι) *
      (Fintype.card ι * ρ ^ (Fintype.card ι - 1) * √(sqNorm u)) := by
  set k := Fintype.card ι with hk
  set K := eball c ρ with hKdef
  set nu := √(sqNorm u) with hnu
  have hnu0 : 0 ≤ nu := Real.sqrt_nonneg _
  have hKc := isCompact_eball c ρ
  have hKm := hKc.measurableSet
  have hGc : Continuous G := hG.continuous
  have hdG : Continuous fun p : (ι → ℝ) × ℝ ↦ fderiv ℝ G (p.1 + p.2 • u) u :=
    ((hG.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := (hKc.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    hdG.continuousOn
  set φ : ℝ → ℝ := fun t ↦ ∫ x in K, G (x + t • u) with hφdef
  have hφ : HasDerivAt φ (∫ x in K, fderiv ℝ G x u) 0 := by
    have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict K)
      (F := fun (t : ℝ) (x : ι → ℝ) ↦ G (x + t • u))
      (F' := fun (t : ℝ) (x : ι → ℝ) ↦ fderiv ℝ G (x + t • u) u)
      (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) 1) (bound := fun _ ↦ C)
      (Metric.ball_mem_nhds _ one_pos)
      (Eventually.of_forall fun t ↦
        (by fun_prop : Continuous fun x : ι → ℝ ↦ G (x + t • u)).aestronglyMeasurable)
      ((by fun_prop : Continuous fun x : ι → ℝ ↦
        G (x + (0 : ℝ) • u)).continuousOn.integrableOn_compact hKc)
      ((hdG.comp (by fun_prop : Continuous fun x : ι → ℝ ↦ (x, (0 : ℝ)))).aestronglyMeasurable)
      ((ae_restrict_iff' hKm).mpr (ae_of_all _ fun x hx t ht ↦ hC (x, t) ⟨hx, by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
        exact ⟨ht.1.le, ht.2.le⟩⟩))
      (integrableOn_const (hs := hKc.measure_lt_top.ne))
      (ae_of_all _ fun x t _ ↦
        ((hG.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
          (hasDerivAt_line x u t))).2
    simpa using this
  have hφt : ∀ t : ℝ, φ t = ∫ y in eball (c + t • u) ρ, G y := by
    intro t
    have h1 : ∫ x in K, G (x + t • u)
        = ∫ x, (eball (c + t • u) ρ).indicator G (x + t • u) := by
      rw [← integral_indicator hKm]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hmem : (x + t • u ∈ eball (c + t • u) ρ) ↔ x ∈ K := by
        have : x + t • u - (c + t • u) = x - c := by abel
        simp only [hKdef, mem_eball, this]
      beta_reduce
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (fun h ↦ hx (hmem.mp h))]
    rw [hφdef]
    simp only
    rw [h1, integral_add_right_eq_self (fun y ↦ (eball (c + t • u) ρ).indicator G y),
      integral_indicator (isCompact_eball _ _).measurableSet]
  have hfin : ∀ (c' : ι → ℝ) (ρ' : ℝ), volume (eball c' ρ') ≠ ⊤ := fun c' ρ' ↦
    (isCompact_eball c' ρ').measure_lt_top.ne
  have hint : ∀ A : Set (ι → ℝ), IsCompact A → IntegrableOn G A := fun A hA ↦
    hGc.continuousOn.integrableOn_compact hA
  -- the increment bound
  have hinc : ∀ t : ℝ, |t| * nu ≤ ρ / 2 →
      |φ t - φ 0| ≤ 2 * Gb * ballVol k * ((ρ + |t| * nu) ^ k - ρ ^ k) := by
    intro t ht
    set τ := |t| * nu with hτ
    have hτ0 : 0 ≤ τ := by positivity
    set Kt := eball (c + t • u) ρ with hKt
    have hKtm : MeasurableSet Kt := (isCompact_eball _ _).measurableSet
    have htu : √(sqNorm (t • u)) ≤ τ := by rw [sqrt_sqNorm_smul]
    have htu' : √(sqNorm (-(t • u))) ≤ τ := by rw [sqNorm_neg]; exact htu
    have hsub1 : Kt ⊆ eball c (ρ + τ) := eball_subset_of_shift c (t • u) hρ.le htu
    have hsub2 : K ⊆ eball (c + t • u) (ρ + τ) := by
      have := eball_subset_of_shift (c + t • u) (-(t • u)) hρ.le htu'
      rwa [add_neg_cancel_right] at this
    have hW : ∀ c' : ι → ℝ, volume.real (eball c' (ρ + τ) \ eball c' ρ)
        = ballVol k * ((ρ + τ) ^ k - ρ ^ k) := by
      intro c'
      have hsub : eball c' ρ ⊆ eball c' (ρ + τ) := by
        have := eball_subset_of_shift c' 0 hρ.le (τ := τ) (by simpa [sqNorm] using hτ0)
        rwa [add_zero] at this
      rw [measureReal_sdiff hsub (isCompact_eball _ _).measurableSet (hfin _ _),
        volume_real_eball c' (by linarith), volume_real_eball c' hρ.le]
      ring
    have hv1 : volume.real (Kt \ K) ≤ ballVol k * ((ρ + τ) ^ k - ρ ^ k) := by
      rw [← hW c]
      exact measureReal_mono (sdiff_subset_sdiff_left hsub1)
        (measure_ne_top_of_subset sdiff_subset (hfin _ _))
    have hv2 : volume.real (K \ Kt) ≤ ballVol k * ((ρ + τ) ^ k - ρ ^ k) := by
      rw [← hW (c + t • u)]
      exact measureReal_mono (sdiff_subset_sdiff_left hsub2)
        (measure_ne_top_of_subset sdiff_subset (hfin _ _))
    have hb1 : ∀ x ∈ Kt \ K, G x ≤ Gb := by
      intro x hx
      have h1 := hsub1 hx.1
      have h2 : ¬ sqNorm (x - c) ≤ ρ ^ 2 := hx.2
      rw [mem_eball] at h1
      refine hGb x (by nlinarith) (h1.trans ?_)
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hb2 : ∀ x ∈ K \ Kt, G x ≤ Gb := by
      intro x hx
      have h1 : sqNorm (x - c) ≤ ρ ^ 2 := hx.1
      have h2 : ¬ sqNorm (x - (c + t • u)) ≤ ρ ^ 2 := hx.2
      rw [not_le, sq_lt_sqNorm_iff hρ.le] at h2
      have e : x - (c + t • u) = (x - c) + -(t • u) := by abel
      have h3 := sqrt_sqNorm_add_le (x - c) (-(t • u))
      rw [← e] at h3
      have h4 : ρ / 2 ≤ √(sqNorm (x - c)) := by linarith
      refine hGb x ?_ (h1.trans (by nlinarith))
      have := pow_le_pow_left₀ (by linarith) h4 2
      rwa [Real.sq_sqrt (sqNorm_nonneg _)] at this
    have ha1 : ∫ x in Kt \ K, G x ≤ Gb * (ballVol k * ((ρ + τ) ^ k - ρ ^ k)) := by
      calc ∫ x in Kt \ K, G x ≤ ∫ _ in Kt \ K, Gb :=
            setIntegral_mono_on ((hint Kt (isCompact_eball _ _)).mono_set sdiff_subset)
              (integrableOn_const (hs := measure_ne_top_of_subset sdiff_subset (hfin _ _)))
              (hKtm.diff hKm) hb1
        _ = volume.real (Kt \ K) * Gb := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hv1 hGb0
    have ha2 : ∫ x in K \ Kt, G x ≤ Gb * (ballVol k * ((ρ + τ) ^ k - ρ ^ k)) := by
      calc ∫ x in K \ Kt, G x ≤ ∫ _ in K \ Kt, Gb :=
            setIntegral_mono_on ((hint K hKc).mono_set sdiff_subset)
              (integrableOn_const (hs := measure_ne_top_of_subset sdiff_subset (hfin _ _)))
              (hKm.diff hKtm) hb2
        _ = volume.real (K \ Kt) * Gb := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hv2 hGb0
    have hn1 : 0 ≤ ∫ x in Kt \ K, G x := setIntegral_nonneg (hKtm.diff hKm) fun x _ ↦ hG0 x
    have hn2 : 0 ≤ ∫ x in K \ Kt, G x := setIntegral_nonneg (hKm.diff hKtm) fun x _ ↦ hG0 x
    have e1 := integral_inter_add_sdiff hKm (hint Kt (isCompact_eball _ _))
    have e2 := integral_inter_add_sdiff hKtm (hint K hKc)
    rw [inter_comm] at e2
    have e0 : φ 0 = ∫ y in K, G y := by
      rw [hφt 0]; simp [hKdef]
    rw [hφt t, e0, ← e1, ← e2]
    rw [abs_le]
    constructor <;> linarith
  -- the comparison function
  set ψ : ℝ → ℝ := fun t ↦ 2 * Gb * ballVol k * (ρ + t * nu) ^ k with hψdef
  have hψ : HasDerivAt ψ (2 * Gb * ballVol k * (k * ρ ^ (k - 1) * nu)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ρ + t * nu) nu 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const nu).const_add ρ
    have h2 := (h1.pow k).const_mul (2 * Gb * ballVol k)
    simpa using h2
  have ht₀ : 0 < ρ / (2 * (nu + 1)) := by positivity
  refine abs_deriv_le_of_increment hφ hψ ht₀ fun t ht0 ht1 ↦ ?_
  have htn : |t| * nu ≤ ρ / 2 := by
    rw [abs_of_pos ht0]
    rw [lt_div_iff₀ (by positivity)] at ht1
    nlinarith
  have := hinc t htn
  rw [abs_of_pos ht0] at this
  simp only [hψdef, zero_mul, add_zero]
  linarith

end Boundary

/-! ### Taylor's formula of order three -/

section Taylor

lemma taylor3_upper {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {K : ℝ} (h₀ : ∀ u, HasDerivAt φ (φ₁ u) u)
    (h₁ : ∀ u, HasDerivAt φ₁ (φ₂ u) u) (h₂ : ∀ u, HasDerivAt φ₂ (φ₃ u) u)
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, φ₃ u ≤ K) :
    φ 1 ≤ φ 0 + φ₁ 0 + φ₂ 0 / 2 + K / 6 := by
  set g : ℝ → ℝ := fun u ↦ φ u + φ₁ u * (1 - u) + φ₂ u * (1 - u) ^ 2 / 2
    + K * (1 - u) ^ 3 / 6 with hg_def
  have hg : ∀ u, HasDerivAt g ((φ₃ u - K) * (1 - u) ^ 2 / 2) u := by
    intro u
    have hl : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub 1
    have := (((h₀ u).add ((h₁ u).mul hl)).add (((h₂ u).mul (hl.pow 2)).div_const 2)).add
      (((hl.pow 3).const_mul K).div_const 6)
    convert this using 1
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl,
      pow_one, Pi.pow_apply]
    ring
  have hanti : AntitoneOn g (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun u _ ↦ (hg u).continuousAt.continuousWithinAt) (fun u _ ↦ (hg u).hasDerivWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    have h1 := hK u (Ioo_subset_Icc_self hu)
    have h2 : 0 ≤ (1 - u) ^ 2 := sq_nonneg _
    have : (φ₃ u - K) * (1 - u) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h2
    linarith
  have := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [g] at this
  norm_num at this
  linarith

/-- Taylor's formula of order three on `[0, 1]`: if the third derivative is at most `K` in
absolute value there, then `|φ(1) - φ(0) - φ'(0) - φ''(0)/2| ≤ K/6`. -/
lemma taylor3_abs {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {K : ℝ} (h₀ : ∀ u, HasDerivAt φ (φ₁ u) u)
    (h₁ : ∀ u, HasDerivAt φ₁ (φ₂ u) u) (h₂ : ∀ u, HasDerivAt φ₂ (φ₃ u) u)
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, |φ₃ u| ≤ K) :
    |φ 1 - φ 0 - φ₁ 0 - φ₂ 0 / 2| ≤ K / 6 := by
  have hu := taylor3_upper h₀ h₁ h₂ fun u hu ↦ (le_abs_self _).trans (hK u hu)
  have hl := taylor3_upper (φ := fun u ↦ -φ u) (φ₁ := fun u ↦ -φ₁ u) (φ₂ := fun u ↦ -φ₂ u)
    (φ₃ := fun u ↦ -φ₃ u) (fun u ↦ (h₀ u).neg) (fun u ↦ (h₁ u).neg) (fun u ↦ (h₂ u).neg)
    fun u hu ↦ (neg_le_abs _).trans (hK u hu)
  rw [abs_le]
  constructor <;> linarith

/-- Taylor's formula of order two on `[0, 1]`, two-sided. -/
lemma taylor2_abs {φ φ₁ φ₂ : ℝ → ℝ} {K : ℝ} (h₀ : ∀ u, HasDerivAt φ (φ₁ u) u)
    (h₁ : ∀ u, HasDerivAt φ₁ (φ₂ u) u) (hK : ∀ u ∈ Icc (0 : ℝ) 1, |φ₂ u| ≤ K) :
    |φ 1 - φ 0 - φ₁ 0| ≤ K / 2 := by
  have hu := taylor_upper h₀ h₁ fun u hu ↦ (le_abs_self _).trans (hK u hu)
  have hl := taylor_lower (K := -K) h₀ h₁ fun u hu ↦ by
    have := (neg_le_abs (φ₂ u)).trans (hK u hu); linarith
  rw [abs_le]
  constructor <;> linarith

/-- Increment bound of order one on `[0, 1]`, two-sided. -/
lemma increment_abs {φ₁ φ₂ : ℝ → ℝ} {K : ℝ} (h₁ : ∀ u, HasDerivAt φ₁ (φ₂ u) u)
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, |φ₂ u| ≤ K) : |φ₁ 1 - φ₁ 0| ≤ K := by
  have hu := deriv_increment_le h₁ fun u hu ↦ (le_abs_self _).trans (hK u hu)
  have hl := deriv_increment_ge (K := -K) h₁ fun u hu ↦ by
    have := (neg_le_abs (φ₂ u)).trans (hK u hu); linarith
  rw [abs_le]
  constructor <;> linarith

end Taylor

/-! ### Normalized integrals -/

section Mean

variable {K : Set (ι → ℝ)} {V : (ι → ℝ) → ℝ}

lemma lcMean_nonneg (hK : IsCompact K) (hK0 : 0 < volume K) (hV : Continuous V)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) (h : ∀ x ∈ K, 0 ≤ f x) : 0 ≤ lcMean K V f := by
  have := lcMean_mono hK hV (f := fun _ ↦ (0 : ℝ)) (g := f) continuous_const hf h
  rwa [lcMean_const hK hK0 hV] at this

lemma lcMean_add (hK : IsCompact K) (hK0 : 0 < volume K) (hV : Continuous V)
    {f g : (ι → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    lcMean K V (fun x ↦ f x + g x) = lcMean K V f + lcMean K V g := by
  have := lcMean_lin hK hK0 hV hf hg 0 1 1
  simpa using this

lemma lcMean_sub (hK : IsCompact K) (hK0 : 0 < volume K) (hV : Continuous V)
    {f g : (ι → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    lcMean K V (fun x ↦ f x - g x) = lcMean K V f - lcMean K V g := by
  have := lcMean_lin hK hK0 hV hf hg 0 1 (-1)
  simp only [zero_add, one_mul, neg_mul] at this
  simpa [sub_eq_add_neg] using this

lemma lcMean_abs_le (hK : IsCompact K) (hV : Continuous V)
    {f g : (ι → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ K, |f x| ≤ g x) : |lcMean K V f| ≤ lcMean K V g := by
  have h1 := lcMean_mono hK hV hf hg fun x hx ↦ (le_abs_self _).trans (h x hx)
  have h2 := lcMean_mono hK hV (f := fun x ↦ -1 * g x) (g := f) (by fun_prop) hf
    fun x hx ↦ by have := (neg_le_abs (f x)).trans (h x hx); linarith
  rw [lcMean_const_mul] at h2
  rw [abs_le]
  constructor <;> linarith

/-- The Cauchy–Schwarz inequality for normalized integrals. -/
lemma lcMean_mul_sq_le (hK : IsCompact K) (hK0 : 0 < volume K) (hV : Continuous V)
    {X Y : (ι → ℝ) → ℝ} (hX : Continuous X) (hY : Continuous Y) :
    lcMean K V (fun x ↦ X x * Y x) ^ 2
      ≤ lcMean K V (fun x ↦ X x ^ 2) * lcMean K V (fun x ↦ Y x ^ 2) := by
  set a := lcMean K V (fun x ↦ Y x ^ 2)
  set b := lcMean K V (fun x ↦ X x * Y x)
  set c := lcMean K V (fun x ↦ X x ^ 2)
  have key : ∀ t : ℝ, 0 ≤ a * (t * t) + 2 * b * t + c := by
    intro t
    have h0 := lcMean_nonneg hK hK0 hV (f := fun x ↦ (X x + t * Y x) ^ 2) (by fun_prop)
      fun x _ ↦ sq_nonneg _
    have e : (fun x ↦ (X x + t * Y x) ^ 2)
        = fun x ↦ X x ^ 2 + (0 + 2 * t * (X x * Y x) + t ^ 2 * Y x ^ 2) := by
      funext x; ring
    rw [e, lcMean_add hK hK0 hV (by fun_prop) (by fun_prop),
      lcMean_lin hK hK0 hV (by fun_prop) (by fun_prop)] at h0
    linarith
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith

end Mean

/-! ### A volume and Gaussian tail bound -/

section Tail

/-- If `Φ ≥ 0` is at most `a` on the part of `E` inside the ball of radius `R` and at most
`b e^{-‖x‖²/(2c)}` on the part outside it, then `∫_E Φ ≤ a |𝔹_k| R^k + b (2πc)^{k/2}`. -/
theorem setIntegral_le_ball_add_gauss {E : Set (ι → ℝ)} (hE : MeasurableSet E)
    {Φ : (ι → ℝ) → ℝ} (hΦ : ∀ x, 0 ≤ Φ x) {R a b c : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 < c)
    (h1 : ∀ x ∈ E, sqNorm x ≤ R ^ 2 → Φ x ≤ a)
    (h2 : ∀ x ∈ E, R ^ 2 < sqNorm x → Φ x ≤ b * Real.exp (-(sqNorm x) / (2 * c))) :
    ∫ x in E, Φ x ≤ a * (ballVol (Fintype.card ι) * R ^ Fintype.card ι)
      + b * Real.sqrt (2 * Real.pi * c) ^ Fintype.card ι := by
  set B : Set (ι → ℝ) := {x | sqNorm x ≤ R ^ 2} with hB
  have hBe : B = eball 0 R := by ext x; simp [hB, eball]
  have hBm : MeasurableSet B := by rw [hBe]; exact (isCompact_eball _ _).measurableSet
  have hBfin : volume B ≠ ⊤ := by rw [hBe]; exact (isCompact_eball _ _).measure_lt_top.ne
  have hi1 : Integrable (B.indicator fun _ : ι → ℝ ↦ a) :=
    (integrableOn_const (hs := hBfin)).integrable_indicator hBm
  have hi2 : Integrable fun x : ι → ℝ ↦ b * Real.exp (-(sqNorm x) / (2 * c)) :=
    (integrable_exp_neg_sqNorm_div hc).const_mul b
  rw [← integral_indicator hE]
  calc ∫ x, E.indicator Φ x
      ≤ ∫ x, (B.indicator (fun _ : ι → ℝ ↦ a) x + b * Real.exp (-(sqNorm x) / (2 * c))) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ indicator_nonneg (fun x _ ↦ hΦ x) x)
          (hi1.add hi2) (ae_of_all _ fun x ↦ ?_)
        have hg0 : 0 ≤ b * Real.exp (-(sqNorm x) / (2 * c)) := by positivity
        by_cases hx : x ∈ E
        · rw [indicator_of_mem hx]
          by_cases hxB : sqNorm x ≤ R ^ 2
          · have : x ∈ B := hxB
            simp only [indicator_of_mem this]
            linarith [h1 x hx hxB]
          · have : x ∉ B := hxB
            simp only [indicator_of_notMem this, zero_add]
            exact h2 x hx (not_le.mp hxB)
        · rw [indicator_of_notMem hx]
          exact add_nonneg (indicator_nonneg (fun _ _ ↦ ha) x) hg0
    _ = a * (ballVol (Fintype.card ι) * R ^ Fintype.card ι)
        + b * Real.sqrt (2 * Real.pi * c) ^ Fintype.card ι := by
        rw [integral_add hi1 hi2, integral_indicator hBm, setIntegral_const, integral_const_mul,
          integral_exp_neg_sqNorm_div hc, smul_eq_mul, hBe, volume_real_eball 0 hR]
        ring

end Tail

end BayesEIVR
