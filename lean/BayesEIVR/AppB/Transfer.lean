import BayesEIVR.AppB.Moments
import BayesEIVR.AppA.Tensor

/-!
# Transfer of the concentration to the criterion

Paper: Appendix B, Lemma `appB:lem:transfer` (Transfer to the criterion), display
`appB:eq:transfer`.

The centred criterion `J_T - E₀[J_T]` is `Jdev θ D T`. With the extended vectors
`(1, b)` (`ext1 b`) and `(0, h)` (`ext0 h`) on `Option T` (`none` the first coordinate, as in
`AppB/Quad.lean`), and the centred matrix `V_T = M̂_T - E₀[M̂_T]`, the logarithm and the slab cancel
and `J_T(b) - E₀[J_T](b) = a(b)/(2v(b))` with the quadratic `a(b) = (1, b)ᵀ V_T (1, b)`
(`Jdev_eq`); also `r_T(b) - E₀[r_T](b) = a(b)` (`r_sub_E0_r`).

The proof follows the paper. For a symmetric matrix `M` on `Option T`, the function
`b ↦ a(b)/(2v(b))`, `a(b) = (1, b)ᵀ M (1, b)`, is `qf s M`. Its derivative tensors are computed
explicitly by one-dimensional differentiation along lines (`iteratedFDeriv_one_qf`,
`iteratedFDeriv_two_qf`, `iteratedFDeriv_three_qf`), through the three bilinear quantities
`A₀ = (1, b)ᵀM(1, b)`, `A₁(h) = (1, b)ᵀM(0, h)`, `A₂(h, k) = (0, h)ᵀM(0, k)` (`qA0`, `qA1`, `qA2`),
the inner products `⟨b, h⟩`, `⟨h, k⟩` and `g = 1/v`. Each mixed derivative is then bounded term by
term from `|A₀| ≤ e v`, `|A₁(h)| ≤ e v^{1/2} ω^{1/2} ‖h‖`, `|A₂(h, k)| ≤ e ω ‖h‖ ‖k‖` and
`ω^{1/2}‖b‖ ≤ v^{1/2}`; the term-by-term sums are the paper's `2`, `10` and `72`. The three bounds
on `A₀, A₁, A₂` follow from `‖K_T‖_op ≤ e` (`K_T = P_T V_T P_T`) through `|xᵀKy| ≤ ‖K‖ ‖x‖ ‖y‖`,
since `(1, b) = P_T(1, ω^{1/2} b)` and `(0, h) = P_T(0, ω^{1/2} h)`. No polarization is used.

We also prove the exact operator-norm bound for symmetric bilinear forms (`opBound_two_of_diag`,
parallelogram law), which improves `opBound_of_diag` at `k = 2` from constant `2` to `1`.
-/

open Matrix

namespace BayesEIVR

/-! ### A sharp operator-norm bound for second derivatives -/

section OpBoundTwo

variable {ι : Type*} [Fintype ι]

/-- A symmetric bilinear form with `|D²f(x)[h, h]| ≤ M ‖h‖²` for all `h` has Euclidean operator
norm at most `M` (parallelogram law). This is Banach's theorem for `k = 2`, with constant `1`.

Status: proved. -/
theorem opBound_two_of_diag {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : WithTop ℕ∞) f)
    {x : ι → ℝ} {M : ℝ}
    (hM : ∀ h, |iteratedFDeriv ℝ 2 f x (fun _ ↦ h)| ≤ M * √(sqNorm h) ^ 2) :
    OpBound 2 f x M := by
  intro u
  set B := fderiv ℝ (fderiv ℝ f) x
  have hT : ∀ w : Fin 2 → ι → ℝ, iteratedFDeriv ℝ 2 f x w = B (w 0) (w 1) :=
    fun w ↦ iteratedFDeriv_two_apply f x w
  have hsym : ∀ h k, B h k = B k h := by
    intro h k
    have := iteratedFDeriv_symm hf x ![h, k] (Equiv.swap 0 1)
    rw [hT, hT] at this
    simpa using this.symm
  have hdiag : ∀ h, |B h h| ≤ M * sqNorm h := fun h ↦ by
    have := hM h
    rwa [hT, Real.sq_sqrt (sqNorm_nonneg _)] at this
  have half : ∀ h k, |B h k| ≤ M * (sqNorm h + sqNorm k) / 2 := by
    intro h k
    have e4 : 4 * B h k = B (h + k) (h + k) - B (h - k) (h - k) := by
      simp only [map_add, map_sub, FunLike.coe_add, FunLike.coe_sub,
        Pi.add_apply, Pi.sub_apply, hsym k h]
      ring
    have hpar : sqNorm (h + k) + sqNorm (h - k) = 2 * sqNorm h + 2 * sqNorm k := by
      have := sqNorm_add_smul h k 1
      rw [one_smul, mul_one, one_pow, one_mul] at this
      rw [this, sqNorm_sub]; ring
    have h4 : |4 * B h k| ≤ M * sqNorm (h + k) + M * sqNorm (h - k) := by
      rw [e4]; exact (abs_sub _ _).trans (add_le_add (hdiag _) (hdiag _))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4
    have : M * sqNorm (h + k) + M * sqNorm (h - k) = M * (2 * sqNorm h + 2 * sqNorm k) := by
      rw [← hpar]; ring
    rw [this] at h4
    linarith
  rw [hT, Fin.prod_univ_two]
  set h := u 0
  set k := u 1
  set a := √(sqNorm h)
  set c := √(sqNorm k)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  by_cases hac : a * c = 0
  · rcases mul_eq_zero.1 hac with h0 | h0
    · have : h = 0 := (sqNorm_eq_zero_iff h).1 ((Real.sqrt_eq_zero (sqNorm_nonneg _)).1 h0)
      rw [this, map_zero, FunLike.coe_zero, Pi.zero_apply, abs_zero, hac, mul_zero]
    · have : k = 0 := (sqNorm_eq_zero_iff k).1 ((Real.sqrt_eq_zero (sqNorm_nonneg _)).1 h0)
      rw [this, map_zero, abs_zero, hac, mul_zero]
  · have hpos : 0 < a * c := lt_of_le_of_ne (mul_nonneg ha hc) (Ne.symm hac)
    have hs := half (c • h) (a • k)
    rw [map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      sqNorm_smul, sqNorm_smul, ← Real.sq_sqrt (sqNorm_nonneg h),
      ← Real.sq_sqrt (sqNorm_nonneg k), abs_mul, abs_mul, abs_of_nonneg ha,
      abs_of_nonneg hc] at hs
    have : a * c * |B h k| ≤ a * c * (M * (a * c)) := by nlinarith
    exact le_of_mul_le_mul_left this hpos

end OpBoundTwo

/-! ### Real-variable bounds for the mixed derivatives -/

section RealBounds

/-- `|xy| ≤ XY` from `|x| ≤ X` and `|y| ≤ Y`. -/
lemma abs_mul_le_of {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- The first mixed derivative of `a g/2`, `g = 1/v`, in terms of `A₀ = a`, `A₁ = Da[h]/2`,
`β = ⟨b, h⟩`: `A₁ g - ω A₀ β g²`. -/
noncomputable def f1expr (ω g A0 A1h βh : ℝ) : ℝ := A1h * g - ω * A0 * βh * g ^ 2

/-- The second mixed derivative `D²(a g/2)[l, h]`, with `A₂ = D²a[l, h]/2`, `ι = ⟨l, h⟩`. -/
noncomputable def f2expr (ω g A0 A1l A1h A2lh βl βh ilh : ℝ) : ℝ :=
  A2lh * g - 2 * ω * (A1h * βl + A1l * βh) * g ^ 2 - ω * A0 * ilh * g ^ 2
    + 4 * ω ^ 2 * A0 * βh * βl * g ^ 3

/-- The third mixed derivative `D³(a g/2)[m, l, h]`. -/
noncomputable def f3expr (ω g A0 A1m A1l A1h A2ml A2mh A2lh βm βl βh iml imh ilh : ℝ) : ℝ :=
  -2 * ω * A2lh * βm * g ^ 2
  - 2 * ω * (A2mh * βl + A1h * iml + A2ml * βh + A1l * imh) * g ^ 2
  + 8 * ω ^ 2 * (A1h * βl + A1l * βh) * βm * g ^ 3
  - ω * ilh * (2 * A1m * g ^ 2 - 4 * ω * A0 * βm * g ^ 3)
  + 4 * ω ^ 2 * (2 * A1m * βh * βl + A0 * (imh * βl + βh * iml)) * g ^ 3
  - 24 * ω ^ 3 * A0 * βh * βl * βm * g ^ 4

/-- Square roots of `ω` and `v` with `ω^{1/2} ‖b‖ ≤ v^{1/2}`. -/
lemma norm_setup {ω v nb : ℝ} (hω : 0 < ω) (hv : 1 ≤ v) (hnb : 0 ≤ nb)
    (hnbv : ω * nb ^ 2 ≤ v) :
    ∃ sω sv, 0 < sω ∧ 1 ≤ sv ∧ ω = sω ^ 2 ∧ v = sv ^ 2 ∧ sω * nb ≤ sv ∧
      √ω = sω ∧ √v = sv := by
  refine ⟨√ω, √v, Real.sqrt_pos.2 hω, Real.one_le_sqrt.2 hv, (Real.sq_sqrt hω.le).symm,
    (Real.sq_sqrt (by linarith)).symm, ?_, rfl, rfl⟩
  rw [← Real.sqrt_sq hnb, ← Real.sqrt_mul hω.le]
  exact Real.sqrt_le_sqrt hnbv

lemma norm_c0 {sv e a : ℝ} (hsv : 0 < sv) (h : |sv ^ 2 * a| ≤ e * sv ^ 2) : |a| ≤ e := by
  rw [abs_mul, abs_of_pos (by positivity)] at h
  exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < sv ^ 2)

lemma norm_c1 {sv sω e a N : ℝ} (hsv : 0 < sv) (hsω : 0 < sω)
    (h : |sv * sω * a| ≤ e * sv * sω * N) : |a| ≤ e * N := by
  rw [abs_mul, abs_of_pos (by positivity)] at h
  exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < sv * sω)

lemma norm_c2 {sω e a N N' : ℝ} (hsω : 0 < sω) (h : |sω ^ 2 * a| ≤ e * sω ^ 2 * N * N') :
    |a| ≤ e * N * N' := by
  rw [abs_mul, abs_of_pos (by positivity)] at h
  exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < sω ^ 2)

lemma norm_cb {sv sω nb a N : ℝ} (hsv : 0 < sv) (hsω : 0 < sω) (hb : sω * nb ≤ sv)
    (hN : 0 ≤ N) (h : |sv / sω * a| ≤ nb * N) : |a| ≤ N := by
  rw [abs_mul, abs_of_pos (by positivity)] at h
  have h' : sv * |a| ≤ sω * nb * N := by
    have := mul_le_mul_of_nonneg_left h hsω.le
    have e : sω * (sv / sω * |a|) = sv * |a| := by field_simp
    rw [e] at this; linarith
  have : sω * nb * N ≤ sv * N := mul_le_mul_of_nonneg_right hb hN
  exact le_of_mul_le_mul_left (by linarith) hsv

/-- The first-order bound: `|A₁ g - ω A₀ β g²| ≤ 2 ω^{1/2} e ‖h‖`.

Status: proved. -/
lemma abs_f1expr_le {ω v e A0 A1h βh Nh nb : ℝ} (hω : 0 < ω) (hv : 1 ≤ v) (hnb : 0 ≤ nb)
    (hnbv : ω * nb ^ 2 ≤ v) (hNh : 0 ≤ Nh) (hA0 : |A0| ≤ e * v)
    (hA1h : |A1h| ≤ e * √v * √ω * Nh) (hβh : |βh| ≤ nb * Nh) :
    |f1expr ω v⁻¹ A0 A1h βh| ≤ 2 * √ω * e * Nh := by
  obtain ⟨sω, sv, hsω, hsv, rfl, rfl, hb, h1, h2⟩ := norm_setup hω hv hnb hnbv
  rw [h1, h2] at hA1h
  rw [h1]
  have hsv0 : 0 < sv := by linarith
  obtain ⟨a0, rfl⟩ : ∃ a, A0 = sv ^ 2 * a := ⟨A0 / sv ^ 2, by field_simp⟩
  obtain ⟨a1h, rfl⟩ : ∃ a, A1h = sv * sω * a := ⟨A1h / (sv * sω), by field_simp⟩
  obtain ⟨bh, rfl⟩ : ∃ a, βh = sv / sω * a := ⟨sω * βh / sv, by field_simp⟩
  have c0 := norm_c0 hsv0 hA0
  have e1h := norm_c1 hsv0 hsω hA1h
  have ebh := norm_cb hsv0 hsω hb hNh hβh
  have hid : f1expr (sω ^ 2) (sv ^ 2)⁻¹ (sv ^ 2 * a0) (sv * sω * a1h) (sv / sω * bh) =
      sω / sv * (a1h - a0 * bh) := by
    rw [f1expr]; field_simp
  have hPb : |a1h - a0 * bh| ≤ 2 * e * Nh := by
    have m1 := abs_le.1 e1h
    have m2 := abs_le.1 (abs_mul_le_of c0 ebh)
    rw [abs_le]; constructor <;> linarith
  rw [hid, abs_mul, abs_of_pos (by positivity)]
  have hfac : sω / sv ≤ sω := by
    rw [div_le_iff₀ hsv0]; nlinarith
  calc sω / sv * |a1h - a0 * bh| ≤ sω * (2 * e * Nh) :=
        mul_le_mul hfac hPb (abs_nonneg _) hsω.le
    _ = 2 * sω * e * Nh := by ring

/-- The second-order bound: `|D²(a g/2)[l, h]| ≤ 10 ω e ‖l‖ ‖h‖`.

Status: proved. -/
lemma abs_f2expr_le {ω v e A0 A1l A1h A2lh βl βh ilh Nl Nh nb : ℝ} (hω : 0 < ω) (hv : 1 ≤ v)
    (hnb : 0 ≤ nb) (hnbv : ω * nb ^ 2 ≤ v) (hNl : 0 ≤ Nl) (hNh : 0 ≤ Nh)
    (hA0 : |A0| ≤ e * v) (hA1l : |A1l| ≤ e * √v * √ω * Nl) (hA1h : |A1h| ≤ e * √v * √ω * Nh)
    (hA2lh : |A2lh| ≤ e * ω * Nl * Nh) (hβl : |βl| ≤ nb * Nl) (hβh : |βh| ≤ nb * Nh)
    (hilh : |ilh| ≤ Nl * Nh) :
    |f2expr ω v⁻¹ A0 A1l A1h A2lh βl βh ilh| ≤ 10 * ω * e * (Nl * Nh) := by
  obtain ⟨sω, sv, hsω, hsv, rfl, rfl, hb, h1, h2⟩ := norm_setup hω hv hnb hnbv
  rw [h1, h2] at hA1l hA1h
  have hsv0 : 0 < sv := by linarith
  obtain ⟨a0, rfl⟩ : ∃ a, A0 = sv ^ 2 * a := ⟨A0 / sv ^ 2, by field_simp⟩
  obtain ⟨a1l, rfl⟩ : ∃ a, A1l = sv * sω * a := ⟨A1l / (sv * sω), by field_simp⟩
  obtain ⟨a1h, rfl⟩ : ∃ a, A1h = sv * sω * a := ⟨A1h / (sv * sω), by field_simp⟩
  obtain ⟨a2lh, rfl⟩ : ∃ a, A2lh = sω ^ 2 * a := ⟨A2lh / sω ^ 2, by field_simp⟩
  obtain ⟨bl, rfl⟩ : ∃ a, βl = sv / sω * a := ⟨sω * βl / sv, by field_simp⟩
  obtain ⟨bh, rfl⟩ : ∃ a, βh = sv / sω * a := ⟨sω * βh / sv, by field_simp⟩
  have c0 := norm_c0 hsv0 hA0
  have e1l := norm_c1 hsv0 hsω hA1l
  have e1h := norm_c1 hsv0 hsω hA1h
  have e2lh := norm_c2 hsω hA2lh
  have ebl := norm_cb hsv0 hsω hb hNl hβl
  have ebh := norm_cb hsv0 hsω hb hNh hβh
  set P : ℝ := a2lh - 2 * (a1h * bl + a1l * bh) - a0 * ilh + 4 * a0 * bh * bl with hP
  have hid : f2expr (sω ^ 2) (sv ^ 2)⁻¹ (sv ^ 2 * a0) (sv * sω * a1l) (sv * sω * a1h)
      (sω ^ 2 * a2lh) (sv / sω * bl) (sv / sω * bh) ilh = sω ^ 2 / sv ^ 2 * P := by
    rw [hP, f2expr]; field_simp
  have hPb : |P| ≤ 10 * e * (Nl * Nh) := by
    have m1 := abs_le.1 e2lh
    have m2 := abs_le.1 (abs_mul_le_of e1h ebl)
    have m3 := abs_le.1 (abs_mul_le_of e1l ebh)
    have m4 := abs_le.1 (abs_mul_le_of c0 hilh)
    have m5 := abs_le.1 (abs_mul_le_of (abs_mul_le_of c0 ebh) ebl)
    rw [abs_le]; constructor <;> linarith
  rw [hid, abs_mul, abs_of_pos (by positivity)]
  have hfac : sω ^ 2 / sv ^ 2 ≤ sω ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ (n := 2) hsv, pow_pos hsω 2]
  calc sω ^ 2 / sv ^ 2 * |P| ≤ sω ^ 2 * (10 * e * (Nl * Nh)) :=
        mul_le_mul hfac hPb (abs_nonneg _) (by positivity)
    _ = 10 * sω ^ 2 * e * (Nl * Nh) := by ring

/-- The third-order bound: `|D³(a g/2)[m, l, h]| ≤ 72 ω^{3/2} e ‖m‖ ‖l‖ ‖h‖`.

Status: proved. -/
lemma abs_f3expr_le {ω v e A0 A1m A1l A1h A2ml A2mh A2lh βm βl βh iml imh ilh Nm Nl Nh nb : ℝ}
    (hω : 0 < ω) (hv : 1 ≤ v) (hnb : 0 ≤ nb) (hnbv : ω * nb ^ 2 ≤ v)
    (hNm : 0 ≤ Nm) (hNl : 0 ≤ Nl) (hNh : 0 ≤ Nh) (hA0 : |A0| ≤ e * v)
    (hA1m : |A1m| ≤ e * √v * √ω * Nm) (hA1l : |A1l| ≤ e * √v * √ω * Nl)
    (hA1h : |A1h| ≤ e * √v * √ω * Nh)
    (hA2ml : |A2ml| ≤ e * ω * Nm * Nl) (hA2mh : |A2mh| ≤ e * ω * Nm * Nh)
    (hA2lh : |A2lh| ≤ e * ω * Nl * Nh)
    (hβm : |βm| ≤ nb * Nm) (hβl : |βl| ≤ nb * Nl) (hβh : |βh| ≤ nb * Nh)
    (himl : |iml| ≤ Nm * Nl) (himh : |imh| ≤ Nm * Nh) (hilh : |ilh| ≤ Nl * Nh) :
    |f3expr ω v⁻¹ A0 A1m A1l A1h A2ml A2mh A2lh βm βl βh iml imh ilh| ≤
      72 * √ω ^ 3 * e * (Nm * Nl * Nh) := by
  obtain ⟨sω, sv, hsω, hsv, rfl, rfl, hb, h1, h2⟩ := norm_setup hω hv hnb hnbv
  rw [h1, h2] at hA1m hA1l hA1h
  rw [h1]
  have hsv0 : 0 < sv := by linarith
  obtain ⟨a0, rfl⟩ : ∃ a, A0 = sv ^ 2 * a := ⟨A0 / sv ^ 2, by field_simp⟩
  obtain ⟨a1m, rfl⟩ : ∃ a, A1m = sv * sω * a := ⟨A1m / (sv * sω), by field_simp⟩
  obtain ⟨a1l, rfl⟩ : ∃ a, A1l = sv * sω * a := ⟨A1l / (sv * sω), by field_simp⟩
  obtain ⟨a1h, rfl⟩ : ∃ a, A1h = sv * sω * a := ⟨A1h / (sv * sω), by field_simp⟩
  obtain ⟨a2ml, rfl⟩ : ∃ a, A2ml = sω ^ 2 * a := ⟨A2ml / sω ^ 2, by field_simp⟩
  obtain ⟨a2mh, rfl⟩ : ∃ a, A2mh = sω ^ 2 * a := ⟨A2mh / sω ^ 2, by field_simp⟩
  obtain ⟨a2lh, rfl⟩ : ∃ a, A2lh = sω ^ 2 * a := ⟨A2lh / sω ^ 2, by field_simp⟩
  obtain ⟨bm, rfl⟩ : ∃ a, βm = sv / sω * a := ⟨sω * βm / sv, by field_simp⟩
  obtain ⟨bl, rfl⟩ : ∃ a, βl = sv / sω * a := ⟨sω * βl / sv, by field_simp⟩
  obtain ⟨bh, rfl⟩ : ∃ a, βh = sv / sω * a := ⟨sω * βh / sv, by field_simp⟩
  have c0 := norm_c0 hsv0 hA0
  have e1m := norm_c1 hsv0 hsω hA1m
  have e1l := norm_c1 hsv0 hsω hA1l
  have e1h := norm_c1 hsv0 hsω hA1h
  have e2ml := norm_c2 hsω hA2ml
  have e2mh := norm_c2 hsω hA2mh
  have e2lh := norm_c2 hsω hA2lh
  have ebm := norm_cb hsv0 hsω hb hNm hβm
  have ebl := norm_cb hsv0 hsω hb hNl hβl
  have ebh := norm_cb hsv0 hsω hb hNh hβh
  set P : ℝ := -2 * a2lh * bm - 2 * (a2mh * bl + a1h * iml + a2ml * bh + a1l * imh)
    + 8 * (a1h * bl + a1l * bh) * bm - ilh * (2 * a1m - 4 * a0 * bm)
    + 4 * (2 * a1m * bh * bl + a0 * (imh * bl + bh * iml)) - 24 * a0 * bh * bl * bm with hP
  have hid : f3expr (sω ^ 2) (sv ^ 2)⁻¹ (sv ^ 2 * a0) (sv * sω * a1m) (sv * sω * a1l)
      (sv * sω * a1h) (sω ^ 2 * a2ml) (sω ^ 2 * a2mh) (sω ^ 2 * a2lh) (sv / sω * bm)
      (sv / sω * bl) (sv / sω * bh) iml imh ilh = sω ^ 3 / sv ^ 3 * P := by
    rw [hP, f3expr]; field_simp
  have hPb : |P| ≤ 72 * e * (Nm * Nl * Nh) := by
    have m1 := abs_le.1 (abs_mul_le_of e2lh ebm)
    have m2 := abs_le.1 (abs_mul_le_of e2mh ebl)
    have m3 := abs_le.1 (abs_mul_le_of e1h himl)
    have m4 := abs_le.1 (abs_mul_le_of e2ml ebh)
    have m5 := abs_le.1 (abs_mul_le_of e1l himh)
    have m6 := abs_le.1 (abs_mul_le_of (abs_mul_le_of e1h ebl) ebm)
    have m7 := abs_le.1 (abs_mul_le_of (abs_mul_le_of e1l ebh) ebm)
    have m8 := abs_le.1 (abs_mul_le_of hilh e1m)
    have m9 := abs_le.1 (abs_mul_le_of (abs_mul_le_of hilh c0) ebm)
    have m10 := abs_le.1 (abs_mul_le_of (abs_mul_le_of e1m ebh) ebl)
    have m11 := abs_le.1 (abs_mul_le_of (abs_mul_le_of c0 himh) ebl)
    have m12 := abs_le.1 (abs_mul_le_of (abs_mul_le_of c0 ebh) himl)
    have m13 := abs_le.1 (abs_mul_le_of (abs_mul_le_of (abs_mul_le_of c0 ebh) ebl) ebm)
    rw [abs_le]; constructor <;> linarith
  rw [hid, abs_mul, abs_of_pos (by positivity)]
  have hfac : sω ^ 3 / sv ^ 3 ≤ sω ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ (n := 3) hsv, pow_pos hsω 3]
  calc sω ^ 3 / sv ^ 3 * |P| ≤ sω ^ 3 * (72 * e * (Nm * Nl * Nh)) :=
        mul_le_mul hfac hPb (abs_nonneg _) (by positivity)
    _ = 72 * sω ^ 3 * e * (Nm * Nl * Nh) := by ring

end RealBounds

/-! ### Tensors from line derivatives -/

section Lines

variable {ι : Type*} [Fintype ι]

/-- If `D^k f(x)[u] = F_k(x, u)` for all `x, u`, and `t ↦ F_k(x + t l, u)` has derivative
`F_{k+1}(x, (l, u))` at `0`, then `D^{k+1} f(x)[u] = F_{k+1}(x, u)`.

Status: proved. -/
theorem iteratedFDeriv_succ_of_line {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : WithTop ℕ∞) f)
    {k : ℕ} {F : (ι → ℝ) → (Fin k → ι → ℝ) → ℝ} {F' : (ι → ℝ) → (Fin (k + 1) → ι → ℝ) → ℝ}
    (hk : ∀ x u, iteratedFDeriv ℝ k f x u = F x u)
    (hd : ∀ x l u, HasDerivAt (fun t : ℝ ↦ F (x + t • l) u) (F' x (Fin.cons l u)) 0)
    (x : ι → ℝ) (u : Fin (k + 1) → ι → ℝ) : iteratedFDeriv ℝ (k + 1) f x u = F' x u := by
  have h1 := hasDerivAt_iteratedFDeriv_line hf k x (u 0) (Fin.tail u) 0
  simp only [zero_smul, add_zero, Fin.cons_self_tail, hk] at h1
  have := h1.unique (hd x (u 0) (Fin.tail u))
  rwa [Fin.cons_self_tail] at this

end Lines

/-! ### The quadratic `a(b) = (1, b)ᵀ M (1, b)` and the ratio `a/(2v)` -/

section Quadratic

variable {T : Type*} [Fintype T]

/-- The extended vector `(1, b)`. -/
def ext1 (b : T → ℝ) : Option T → ℝ := fun i ↦ i.elim 1 b

/-- The extended vector `(0, h)`. -/
def ext0 (h : T → ℝ) : Option T → ℝ := fun i ↦ i.elim 0 h

omit [Fintype T] in
lemma ext1_line (b l : T → ℝ) (t : ℝ) : ext1 (b + t • l) = ext1 b + t • ext0 l := by
  funext i; cases i <;> simp [ext1, ext0]

variable (M : Matrix (Option T) (Option T) ℝ)

/-- `A₀ = a(b) = (1, b)ᵀ M (1, b)`. -/
def qA0 (b : T → ℝ) : ℝ := ext1 b ⬝ᵥ (M *ᵥ ext1 b)

/-- `A₁(h) = (1, b)ᵀ M (0, h)`, half the derivative of `a` in the direction `h`. -/
def qA1 (b h : T → ℝ) : ℝ := ext1 b ⬝ᵥ (M *ᵥ ext0 h)

/-- `A₂(h, k) = (0, h)ᵀ M (0, k)`, half the second derivative of `a`. -/
def qA2 (h k : T → ℝ) : ℝ := ext0 h ⬝ᵥ (M *ᵥ ext0 k)

/-- The function `b ↦ a(b)/(2v(b))`. -/
noncomputable def qf (s : Scales) (b : T → ℝ) : ℝ := qA0 M b * (s.v b)⁻¹ / 2

lemma dot_mulVec_comm_of_symm {M : Matrix (Option T) (Option T) ℝ} (hM : Mᵀ = M)
    (x y : Option T → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  have : x ᵥ* M = M *ᵥ x := by
    conv_lhs => rw [← hM]
    exact vecMul_transpose M x
  rw [dotProduct_mulVec, this, dotProduct_comm]

lemma qA0_line {M : Matrix (Option T) (Option T) ℝ} (hM : Mᵀ = M) (b l : T → ℝ) (t : ℝ) :
    qA0 M (b + t • l) = qA0 M b + 2 * qA1 M b l * t + qA2 M l l * t ^ 2 := by
  simp only [qA0, qA1, qA2, ext1_line, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, dot_mulVec_comm_of_symm hM (ext0 l) (ext1 b)]
  ring

lemma qA1_line (b l h : T → ℝ) (t : ℝ) :
    qA1 M (b + t • l) h = qA1 M b h + qA2 M l h * t := by
  simp only [qA1, qA2, ext1_line, add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

lemma hasDerivAt_qA0 {M : Matrix (Option T) (Option T) ℝ} (hM : Mᵀ = M) (b l : T → ℝ) :
    HasDerivAt (fun t : ℝ ↦ qA0 M (b + t • l)) (2 * qA1 M b l) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * qA1 M b l)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (qA2 M l l))).const_add (qA0 M b)
  have hfun : (fun t : ℝ ↦ qA0 M (b + t • l)) =
      fun t ↦ qA0 M b + (2 * qA1 M b l * id t + qA2 M l l * t ^ 2) := by
    funext t; rw [qA0_line hM]; simp only [id]; ring
  rw [hfun]
  exact h.congr_deriv (by simp)

lemma hasDerivAt_qA1 (b l h : T → ℝ) :
    HasDerivAt (fun t : ℝ ↦ qA1 M (b + t • l) h) (qA2 M l h) 0 := by
  have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (qA2 M l h)).const_add (qA1 M b h)
  have hfun : (fun t : ℝ ↦ qA1 M (b + t • l) h) = fun t ↦ qA1 M b h + qA2 M l h * id t := by
    funext t; rw [qA1_line]; rfl
  rw [hfun]
  exact h1.congr_deriv (by simp)

lemma hasDerivAt_dot_line (b l h : T → ℝ) :
    HasDerivAt (fun t : ℝ ↦ (b + t • l) ⬝ᵥ h) (l ⬝ᵥ h) 0 := by
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (l ⬝ᵥ h)).const_add (b ⬝ᵥ h)
  have hfun : (fun t : ℝ ↦ (b + t • l) ⬝ᵥ h) = fun t ↦ b ⬝ᵥ h + id t * (l ⬝ᵥ h) := by
    funext t; simp [add_dotProduct, smul_dotProduct]
  rw [hfun]
  exact h1.congr_deriv (by simp)

lemma hasDerivAt_vinv_line (s : Scales) (b l : T → ℝ) :
    HasDerivAt (fun t : ℝ ↦ (s.v (b + t • l))⁻¹) (-2 * s.ω * (b ⬝ᵥ l) * (s.v b)⁻¹ ^ 2) 0 := by
  have hv : HasDerivAt (fun t : ℝ ↦ s.v (b + t • l)) (2 * s.ω * (b ⬝ᵥ l)) 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * s.ω * (b ⬝ᵥ l))).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (s.ω * sqNorm l))).const_add (s.v b)
    have hfun : (fun t : ℝ ↦ s.v (b + t • l)) =
        fun t ↦ s.v b + (2 * s.ω * (b ⬝ᵥ l) * id t + s.ω * sqNorm l * t ^ 2) := by
      funext t; simp only [Scales.v, sqNorm_add_smul, id]; ring
    rw [hfun]
    exact h1.congr_deriv (by simp)
  have := hv.inv (by simpa using (s.v_pos b).ne')
  refine this.congr_deriv ?_
  simp only [zero_smul, add_zero]
  field_simp

lemma contDiff_ext1_apply (i : Option T) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun b : T → ℝ ↦ ext1 b i) := by
  cases i with
  | none => exact contDiff_const
  | some j => exact contDiff_apply ℝ (fun _ : T ↦ ℝ) j

lemma contDiff_qA0 : ContDiff ℝ (⊤ : WithTop ℕ∞) (qA0 M) := by
  have : qA0 M = fun b ↦ ∑ i, ext1 b i * ∑ j, M i j * ext1 b j := by
    funext b; simp [qA0, dotProduct, mulVec]
  rw [this]
  exact ContDiff.sum fun i _ ↦ (contDiff_ext1_apply i).mul
    (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_ext1_apply j))

lemma contDiff_v' (s : Scales) : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun b : T → ℝ ↦ s.v b) := by
  unfold Scales.v; exact contDiff_const.add (contDiff_const.mul contDiff_sqNorm)

lemma contDiff_qf (s : Scales) : ContDiff ℝ (⊤ : WithTop ℕ∞) (qf M s) :=
  (((contDiff_qA0 M).mul ((contDiff_v' s).inv fun b ↦ (s.v_pos b).ne')).div_const 2)

variable (s : Scales)

/-- The first tensor `D(a/(2v))(x)[u₀]`. -/
noncomputable def qD1 (x : T → ℝ) (u : Fin 1 → T → ℝ) : ℝ :=
  f1expr s.ω (s.v x)⁻¹ (qA0 M x) (qA1 M x (u 0)) (x ⬝ᵥ u 0)

/-- The second tensor `D²(a/(2v))(x)[u₀, u₁]`. -/
noncomputable def qD2 (x : T → ℝ) (u : Fin 2 → T → ℝ) : ℝ :=
  f2expr s.ω (s.v x)⁻¹ (qA0 M x) (qA1 M x (u 0)) (qA1 M x (u 1)) (qA2 M (u 0) (u 1))
    (x ⬝ᵥ u 0) (x ⬝ᵥ u 1) (u 0 ⬝ᵥ u 1)

/-- The third tensor `D³(a/(2v))(x)[u₀, u₁, u₂]`. -/
noncomputable def qD3 (x : T → ℝ) (u : Fin 3 → T → ℝ) : ℝ :=
  f3expr s.ω (s.v x)⁻¹ (qA0 M x) (qA1 M x (u 0)) (qA1 M x (u 1)) (qA1 M x (u 2))
    (qA2 M (u 0) (u 1)) (qA2 M (u 0) (u 2)) (qA2 M (u 1) (u 2))
    (x ⬝ᵥ u 0) (x ⬝ᵥ u 1) (x ⬝ᵥ u 2) (u 0 ⬝ᵥ u 1) (u 0 ⬝ᵥ u 2) (u 1 ⬝ᵥ u 2)

variable {M}

/-- `D(a/(2v))(x)[h] = A₁(h)/v - ω A₀ ⟨x, h⟩/v²`.

Status: proved. -/
theorem iteratedFDeriv_one_qf (hM : Mᵀ = M) (x : T → ℝ) (u : Fin 1 → T → ℝ) :
    iteratedFDeriv ℝ 1 (qf M s) x u = qD1 M s x u := by
  refine iteratedFDeriv_succ_of_line (contDiff_qf M s) (F := fun x _ ↦ qf M s x)
    (fun x u ↦ iteratedFDeriv_zero_apply u) (fun x l u ↦ ?_) x u
  have h := ((hasDerivAt_qA0 hM x l).mul (hasDerivAt_vinv_line s x l)).div_const 2
  refine h.congr_deriv ?_
  simp only [qD1, f1expr, Fin.cons_zero, zero_smul, add_zero]
  ring

/-- `D²(a/(2v))(x)[l, h]`, explicitly.

Status: proved. -/
theorem iteratedFDeriv_two_qf (hM : Mᵀ = M) (x : T → ℝ) (u : Fin 2 → T → ℝ) :
    iteratedFDeriv ℝ 2 (qf M s) x u = qD2 M s x u := by
  refine iteratedFDeriv_succ_of_line (contDiff_qf M s) (iteratedFDeriv_one_qf s hM)
    (fun x l u ↦ ?_) x u
  have hg := hasDerivAt_vinv_line s x l
  have h := ((hasDerivAt_qA1 M x l (u 0)).mul hg).sub
    ((((hasDerivAt_qA0 hM x l).const_mul s.ω).mul (hasDerivAt_dot_line x l (u 0))).mul
      (hg.pow 2))
  refine h.congr_deriv ?_
  simp only [qD2, f2expr, Fin.cons_zero, Fin.cons_one, zero_smul, add_zero, Pi.mul_apply,
    Pi.pow_apply]
  norm_num
  ring

/-- `D³(a/(2v))(x)[m, l, h]`, explicitly.

Status: proved. -/
theorem iteratedFDeriv_three_qf (hM : Mᵀ = M) (x : T → ℝ) (u : Fin 3 → T → ℝ) :
    iteratedFDeriv ℝ 3 (qf M s) x u = qD3 M s x u := by
  refine iteratedFDeriv_succ_of_line (contDiff_qf M s) (iteratedFDeriv_two_qf s hM)
    (fun x m u ↦ ?_) x u
  have hg := hasDerivAt_vinv_line s x m
  have hA0 := hasDerivAt_qA0 hM x m
  have hA1l := hasDerivAt_qA1 M x m (u 0)
  have hA1h := hasDerivAt_qA1 M x m (u 1)
  have hβl := hasDerivAt_dot_line x m (u 0)
  have hβh := hasDerivAt_dot_line x m (u 1)
  have hc := hasDerivAt_const (0 : ℝ) (qA2 M (u 0) (u 1))
  have hc2 := hasDerivAt_const (0 : ℝ) (u 0 ⬝ᵥ u 1)
  have h := ((((hc.mul hg).sub ((((hA1h.mul hβl).add (hA1l.mul hβh)).const_mul (2 * s.ω)).mul
      (hg.pow 2))).sub (((hA0.const_mul s.ω).mul hc2).mul (hg.pow 2))).add
      ((((hA0.const_mul (4 * s.ω ^ 2)).mul hβh).mul hβl).mul (hg.pow 3)))
  have hfun : (fun t : ℝ ↦ qD2 M s (x + t • m) u) = fun t ↦
      qA2 M (u 0) (u 1) * (s.v (x + t • m))⁻¹ -
        2 * s.ω * (qA1 M (x + t • m) (u 1) * ((x + t • m) ⬝ᵥ u 0) +
          qA1 M (x + t • m) (u 0) * ((x + t • m) ⬝ᵥ u 1)) * (s.v (x + t • m))⁻¹ ^ 2 -
        s.ω * qA0 M (x + t • m) * (u 0 ⬝ᵥ u 1) * (s.v (x + t • m))⁻¹ ^ 2 +
        4 * s.ω ^ 2 * qA0 M (x + t • m) * ((x + t • m) ⬝ᵥ u 1) * ((x + t • m) ⬝ᵥ u 0) *
          (s.v (x + t • m))⁻¹ ^ 3 := by
    funext t; simp only [qD2, f2expr]
  rw [hfun]
  refine h.congr_deriv ?_
  have e1 : (Fin.cons m u : Fin 3 → T → ℝ) 1 = u 0 := rfl
  have e2 : (Fin.cons m u : Fin 3 → T → ℝ) 2 = u 1 := rfl
  simp only [qD3, f3expr, Fin.cons_zero, e1, e2, zero_smul, add_zero, Pi.mul_apply,
    Pi.pow_apply, Pi.add_apply]
  norm_num
  ring

end Quadratic

/-! ### The bounds for `a/(2v)` -/

section QuadBounds

variable {T : Type*} [Fintype T] (s : Scales) {M : Matrix (Option T) (Option T) ℝ}

/-- The bounds `|D^j(a/(2v))| ≤ (1/2, 2ω^{1/2}, 10ω, 72ω^{3/2}) e`, `j = 0, …, 3`, from
`|A₀| ≤ e v`, `|A₁(h)| ≤ e v^{1/2} ω^{1/2} ‖h‖` and `|A₂(h, k)| ≤ e ω ‖h‖ ‖k‖`.

Status: proved. -/
theorem qf_bounds (hM : Mᵀ = M) {e : ℝ} (h0 : ∀ x, |qA0 M x| ≤ e * s.v x)
    (h1 : ∀ x h, |qA1 M x h| ≤ e * √(s.v x) * √s.ω * √(sqNorm h))
    (h2 : ∀ h k, |qA2 M h k| ≤ e * s.ω * √(sqNorm h) * √(sqNorm k)) (b : T → ℝ) :
    |qf M s b| ≤ e / 2 ∧ OpBound 1 (qf M s) b (2 * √s.ω * e) ∧
      OpBound 2 (qf M s) b (10 * s.ω * e) ∧ OpBound 3 (qf M s) b (72 * √s.ω ^ 3 * e) := by
  have hω := s.ω_pos
  have hv := s.one_le_v b
  have hv0 := s.v_pos b
  set nb := √(sqNorm b)
  have hnb : 0 ≤ nb := Real.sqrt_nonneg _
  have hnbv : s.ω * nb ^ 2 ≤ s.v b := by
    rw [Real.sq_sqrt (sqNorm_nonneg _), Scales.v]; linarith
  have hβ : ∀ h : T → ℝ, |b ⬝ᵥ h| ≤ nb * √(sqNorm h) := fun h ↦ abs_dot_le b h
  have hip : ∀ h k : T → ℝ, |h ⬝ᵥ k| ≤ √(sqNorm h) * √(sqNorm k) := fun h k ↦ abs_dot_le h k
  have hN : ∀ h : T → ℝ, 0 ≤ √(sqNorm h) := fun h ↦ Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h00 := h0 b
    rw [qf, abs_div, abs_mul, abs_inv, abs_of_pos hv0, abs_two]
    rw [div_le_div_iff_of_pos_right two_pos, mul_inv_le_iff₀ hv0]
    linarith
  · intro u
    rw [iteratedFDeriv_one_qf s hM, Fin.prod_univ_one]
    exact abs_f1expr_le hω hv hnb hnbv (hN _) (h0 b) (h1 b _) (hβ _)
  · intro u
    rw [iteratedFDeriv_two_qf s hM, Fin.prod_univ_two]
    exact abs_f2expr_le hω hv hnb hnbv (hN _) (hN _) (h0 b) (h1 b _) (h1 b _) (h2 _ _)
      (hβ _) (hβ _) (hip _ _)
  · intro u
    rw [iteratedFDeriv_three_qf s hM, Fin.prod_univ_three]
    exact abs_f3expr_le hω hv hnb hnbv (hN _) (hN _) (hN _) (h0 b) (h1 b _) (h1 b _) (h1 b _)
      (h2 _ _) (h2 _ _) (h2 _ _) (hβ _) (hβ _) (hβ _) (hip _ _) (hip _ _) (hip _ _)

end QuadBounds

/-! ### The centred criterion -/

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- The centred criterion `J_T - E₀[J_T]` (Lemma `appB:lem:transfer`). -/
noncomputable def Jdev (D : Data n p) (T : Finset (Fin p)) (b : T → ℝ) : ℝ :=
  s.J D T b - s.E0 θ (fun D ↦ s.J D T b)

/-- `(1, b)ᵀ E₀[M̂_T] (1, b) = E₀[r_T](b)`, with the means of `appB:eq:means`. -/
lemma qA0_EMhat (hn : 0 < n) (T : Finset (Fin p)) (b : T → ℝ) :
    qA0 (s.EMhat θ T) b = s.popr θ T b := by
  have hb : ytail (ext1 b) = b := rfl
  rw [qA0, EMhat_eq s θ hn, quad_blockM, hb, popr]
  simp only [ext1, Option.elim, neg_dotProduct]
  ring

/-- `r_T(b) - E₀[r_T](b) = (1, b)ᵀ V_T (1, b)`.

Status: proved. -/
theorem r_sub_E0_r (hn : 0 < n) (D : Data n p) (T : Finset (Fin p)) (b : T → ℝ) :
    s.r D T b - s.E0 θ (fun D ↦ s.r D T b) = qA0 (s.V θ D T) b := by
  have hr : s.r D T b = qA0 (s.Mhat D T) b := s.r_eq_quad_Mhat D T b
  rw [s.E0_r_U θ hn, ← s.qA0_EMhat θ hn, hr, qA0, qA0, qA0, V, sub_mulVec, dotProduct_sub]

/-- `J_T(b) - E₀[J_T](b) = a(b)/(2v(b))` with `a(b) = (1, b)ᵀ V_T (1, b)`: the logarithm and the
slab cancel.

Status: proved. -/
theorem Jdev_eq (hn : 0 < n) (D : Data n p) (T : Finset (Fin p)) :
    s.Jdev θ D T = qf (s.V θ D T) s := by
  funext b
  have h := s.r_sub_E0_r θ hn D T b
  rw [Jdev, s.E0_J θ, J_eq, qf, ← h]
  have := (s.v_pos b).ne'
  field_simp
  ring

/-- `xᵀ K_T y = (P_T x)ᵀ V_T (P_T y)`. -/
lemma bilin_K (D : Data n p) (T : Finset (Fin p)) (x y : Option T → ℝ) :
    x ⬝ᵥ (s.K θ D T *ᵥ y) = (fun i ↦ s.Pdiag i * x i) ⬝ᵥ
      (s.V θ D T *ᵥ fun i ↦ s.Pdiag i * y i) := by
  simp only [dotProduct, mulVec, K, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The vector `(1, ω^{1/2} b)`, with `P_T(1, ω^{1/2} b) = (1, b)`. -/
noncomputable def w1 {T : Finset (Fin p)} (b : T → ℝ) : Option T → ℝ :=
  fun i ↦ i.elim 1 (√s.ω • b)

/-- The vector `(0, ω^{1/2} h)`, with `P_T(0, ω^{1/2} h) = (0, h)`. -/
noncomputable def w0 {T : Finset (Fin p)} (h : T → ℝ) : Option T → ℝ :=
  fun i ↦ i.elim 0 (√s.ω • h)

lemma Pdiag_w1 {T : Finset (Fin p)} (b : T → ℝ) : (fun i ↦ s.Pdiag i * s.w1 b i) = ext1 b := by
  have hsω : √s.ω ≠ 0 := (Real.sqrt_pos.2 s.ω_pos).ne'
  funext i; cases i <;> simp [Pdiag, w1, ext1, hsω]

lemma Pdiag_w0 {T : Finset (Fin p)} (h : T → ℝ) : (fun i ↦ s.Pdiag i * s.w0 h i) = ext0 h := by
  have hsω : √s.ω ≠ 0 := (Real.sqrt_pos.2 s.ω_pos).ne'
  funext i; cases i <;> simp [Pdiag, w0, ext0, hsω]

lemma sqrt_sqNorm_w1 {T : Finset (Fin p)} (b : T → ℝ) : √(sqNorm (s.w1 b)) = √(s.v b) := by
  congr 1
  simp only [sqNorm, Fintype.sum_option, w1, Option.elim, Pi.smul_apply, smul_eq_mul, mul_pow,
    Real.sq_sqrt s.ω_pos.le, Scales.v, ← Finset.mul_sum]
  ring

lemma sqrt_sqNorm_w0 {T : Finset (Fin p)} (h : T → ℝ) :
    √(sqNorm (s.w0 h)) = √s.ω * √(sqNorm h) := by
  rw [← Real.sqrt_mul s.ω_pos.le]
  congr 1
  simp only [sqNorm, Fintype.sum_option, w0, Option.elim, Pi.smul_apply, smul_eq_mul, mul_pow,
    Real.sq_sqrt s.ω_pos.le, ← Finset.mul_sum]
  ring

/-- Lemma `appB:lem:transfer`, deterministic part. If `‖K_T‖_op ≤ e`, then for every `b ∈ ℝ^T`:
`|J_T(b) - E₀[J_T](b)| ≤ e/2`, `‖∇(J_T - E₀[J_T])(b)‖ ≤ 2ω^{1/2} e`,
`‖∇²(J_T - E₀[J_T])(b)‖_op ≤ 10ω e`, `‖D³(J_T - E₀[J_T])(b)‖_op ≤ 72ω^{3/2} e`, and
`|r_T(b) - E₀[r_T](b)| ≤ e v(b)`. Operator norms are Euclidean (`OpBound`); the constants are the
paper's. Only `n ≥ 1` is used (for the symmetry of `V_T` and the means).

Status: proved. -/
theorem transfer_of_opNorm (hn : 0 < n) (D : Data n p) (T : Finset (Fin p)) {e : ℝ}
    (he : opNormSym (s.K θ D T) ≤ e) (b : T → ℝ) :
    |s.Jdev θ D T b| ≤ e / 2 ∧
      OpBound 1 (s.Jdev θ D T) b (2 * √s.ω * e) ∧
      OpBound 2 (s.Jdev θ D T) b (10 * s.ω * e) ∧
      OpBound 3 (s.Jdev θ D T) b (72 * √s.ω ^ 3 * e) ∧
      |s.r D T b - s.E0 θ (fun D ↦ s.r D T b)| ≤ e * s.v b := by
  have hK := s.K_transpose θ hn D T
  have hV := s.V_transpose θ hn D T
  have hK0 := opNormSym_nonneg (s.K θ D T)
  have hω := s.ω_pos
  have hbil : ∀ x y, |x ⬝ᵥ (s.K θ D T *ᵥ y)| ≤ e * √(sqNorm x) * √(sqNorm y) := by
    intro x y
    refine (abs_bilin_le_opNormSym hK x y).trans ?_
    gcongr
  have h0 : ∀ x : T → ℝ, |qA0 (s.V θ D T) x| ≤ e * s.v x := by
    intro x
    have := hbil (s.w1 x) (s.w1 x)
    rwa [bilin_K, Pdiag_w1, sqrt_sqNorm_w1, mul_assoc,
      Real.mul_self_sqrt (s.v_pos x).le] at this
  have h1 : ∀ x h : T → ℝ, |qA1 (s.V θ D T) x h| ≤ e * √(s.v x) * √s.ω * √(sqNorm h) := by
    intro x h
    have := hbil (s.w1 x) (s.w0 h)
    rwa [bilin_K, Pdiag_w1, Pdiag_w0, sqrt_sqNorm_w1, sqrt_sqNorm_w0, ← mul_assoc] at this
  have h2 : ∀ h k : T → ℝ,
      |qA2 (s.V θ D T) h k| ≤ e * s.ω * √(sqNorm h) * √(sqNorm k) := by
    intro h k
    have := hbil (s.w0 h) (s.w0 k)
    rw [bilin_K, Pdiag_w0, Pdiag_w0, sqrt_sqNorm_w0, sqrt_sqNorm_w0] at this
    refine this.trans (le_of_eq ?_)
    rw [show e * (√s.ω * √(sqNorm h)) * (√s.ω * √(sqNorm k)) =
      e * (√s.ω * √s.ω) * √(sqNorm h) * √(sqNorm k) by ring, Real.mul_self_sqrt hω.le]
  rw [s.Jdev_eq θ hn D T, s.r_sub_E0_r θ hn D T b]
  obtain ⟨b0, b1, b2, b3⟩ := qf_bounds s hV h0 h1 h2 b
  exact ⟨b0, b1, b2, b3, h0 b⟩

/-- Lemma `appB:lem:transfer` (Transfer to the criterion). Under the hypotheses of
Theorem `appB:thm:moments` (`moments`: `n ≥ 1`, `|S₀| < p`, `‖β₀‖ ≤ B`, the upper bound of `D1`
on `𝒰`) and for `x ≥ 1`, there is a measurable set `A` of noise values with
`P(A) ≤ 72 e^{-x}` (the event of `moments`) outside which, for every `U ∈ 𝒰` with
`k = |U \ S₀|`, every `T ⊆ U` and every `b ∈ ℝ^T`, with `e = e_k(x)`,
`|J_T(b) - E₀[J_T](b)| ≤ e/2`, `‖∇(J_T - E₀[J_T])(b)‖ ≤ 2ω^{1/2} e`,
`‖∇²(J_T - E₀[J_T])(b)‖_op ≤ 10ω e`, `‖D³(J_T - E₀[J_T])(b)‖_op ≤ 72ω^{3/2} e` and
`|r_T(b) - E₀[r_T](b)| ≤ e v(b)`.

Departures: the paper takes `T` nonempty; the bounds hold for every `T ⊆ U`. Derivatives are
Mathlib's `iteratedFDeriv` with Euclidean operator norms (`OpBound`), and `E₀[J_T]` is the
expectation `Scales.E0` under the true law.

Status: proved. -/
theorem transfer (hn : 0 < n) (hp : θ.supp.card < p) {sbar : ℕ} {κ B x : ℝ} (hx : 1 ≤ x)
    (hB : √(sqNorm θ.β0) ≤ B)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v) :
    ∃ A : Set (Noise n p), MeasurableSet A ∧
      noiseLaw n p A ≤ ENNReal.ofReal (72 * Real.exp (-x)) ∧
      ∀ ω ∉ A, ∀ U ∈ θ.calU sbar, ∀ T ⊆ U, ∀ b : T → ℝ,
        |s.Jdev θ (s.data θ ω) T b| ≤ s.tol θ κ B x (U \ θ.supp).card / 2 ∧
        OpBound 1 (s.Jdev θ (s.data θ ω) T) b
          (2 * √s.ω * s.tol θ κ B x (U \ θ.supp).card) ∧
        OpBound 2 (s.Jdev θ (s.data θ ω) T) b
          (10 * s.ω * s.tol θ κ B x (U \ θ.supp).card) ∧
        OpBound 3 (s.Jdev θ (s.data θ ω) T) b
          (72 * √s.ω ^ 3 * s.tol θ κ B x (U \ θ.supp).card) ∧
        |s.r (s.data θ ω) T b - s.E0 θ (fun D ↦ s.r D T b)| ≤
          s.tol θ κ B x (U \ θ.supp).card * s.v b := by
  obtain ⟨A, hA, hPA, hgood⟩ := s.moments θ hn hp hx hB hD1
  exact ⟨A, hA, hPA, fun ω hω U hU T hTU b ↦
    s.transfer_of_opNorm θ hn _ T (hgood ω hω U hU T hTU).1 b⟩

end Scales

end BayesEIVR
