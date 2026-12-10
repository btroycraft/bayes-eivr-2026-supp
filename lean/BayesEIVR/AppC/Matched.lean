import BayesEIVR.AppB.Transfer

/-!
# The matched criterion

Paper: Appendix C, display `appC:eq:split` (the matched criterion `F^m_β` and `Δᵐ`) and
Lemma `appC:lem:matched` (Matched criterion).

The matched criterion is `F^m_β(b) = ½{log v(b) + v(β)/v(b)} + ατ_x²‖b - β‖²/(2v(b))` (`Fm`) on
a general finite index type `ι` (the paper's `ℝ^U`). Part (a) is `Fm_sub_ge`, `Fm_unique_min` and
`Fm_sub_ge_DeltaM`; part (b) is `iteratedFDeriv_two_Fm_self` and
`iteratedFDeriv_two_Fm_self_bounds`; part (c) is `opBound_three_Fm` and `hess_Fm_lipschitz`.

Method. `F^m_β = log v / 2 + a/(2v)` with the quadratic `a(b) = v(β) + ατ_x²‖b - β‖²`
(`Fm_eq`). Quadratics `a(b) = c₀ + (c - γb)ᵀA(c - γb)` are written `(1, b)ᵀ M (1, b)` with the
matrix `quadM c₀ γ A c` on `Option ι`, so the explicit tensors and bounds of the rational part
`a/(2v)` are those of `AppB/Transfer.lean` (`qf`, `iteratedFDeriv_two_qf`, `qf_bounds`); the
matrix `quadM` is reused for the mismatch remainder (`AppC/Mismatch.lean`). The tensors of
`log v / 2` are computed explicitly (`lD1`, `lD2`, `lD3`), with `‖D³(log v / 2)‖_op ≤ 14 ω^{3/2}`.
The Hessian Lipschitz bound is the mean-value theorem along the segment from `β` to `b`.

Departures: the constant `c₁` of part (c) is explicit,
`matchedC1 s B = ω^{3/2} {14 + 72 (1 + ωB²)(1 + 2ατ_x²/ω)}`, and both bounds of (c) hold for
every `b` (the paper restricts to `‖b - β‖ ≤ 1`). Operator norms are Euclidean (`OpBound`);
Loewner bounds are stated on `D²F(β)[h, h]`. The norm bound `‖β‖ ≤ B` is `√(sqNorm β) ≤ B`.
-/

open Matrix

namespace BayesEIVR

section QuadM

variable {ι : Type*} [Fintype ι]

/-- The matrix on `Option ι` of the quadratic `a(b) = c₀ + (c - γb)ᵀA(c - γb)`, written as
`a(b) = (1, b)ᵀ M (1, b)`. -/
def quadM (c0 γ : ℝ) (A : Matrix ι ι ℝ) (c : ι → ℝ) : Matrix (Option ι) (Option ι) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | none, none => c0 + c ⬝ᵥ (A *ᵥ c)
    | none, some j => -γ * (c ᵥ* A) j
    | some i, none => -γ * (A *ᵥ c) i
    | some i, some j => γ ^ 2 * A i j

variable (c0 γ : ℝ) (A : Matrix ι ι ℝ) (c : ι → ℝ)

lemma quadM_transpose (hA : Aᵀ = A) : (quadM c0 γ A c)ᵀ = quadM c0 γ A c := by
  have hv : c ᵥ* A = A *ᵥ c := by
    conv_lhs => rw [← hA]
    exact vecMul_transpose A c
  have hAij : ∀ i j, A j i = A i j := fun i j ↦ by
    have := congrFun (congrFun hA i) j; rwa [transpose_apply] at this
  ext i j
  cases i <;> cases j <;> simp [quadM, hv, hAij]

lemma quadM_mulVec_ext1_none (b : ι → ℝ) :
    (quadM c0 γ A c *ᵥ ext1 b) none = c0 + c ⬝ᵥ (A *ᵥ c) - γ * (c ⬝ᵥ (A *ᵥ b)) := by
  change ∑ j, quadM c0 γ A c none j * ext1 b j = _
  have e : ∑ j, -γ * (c ᵥ* A) j * b j = -γ * (c ⬝ᵥ (A *ᵥ b)) := by
    rw [dotProduct_mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Fintype.sum_option]
  simp only [quadM, of_apply, ext1, Option.elim, mul_one]
  rw [e]; ring

lemma quadM_mulVec_ext1_some (b : ι → ℝ) (i : ι) :
    (quadM c0 γ A c *ᵥ ext1 b) (some i) = -γ * (A *ᵥ (c - γ • b)) i := by
  change ∑ j, quadM c0 γ A c (some i) j * ext1 b j = _
  have e : ∑ j, γ ^ 2 * A i j * b j = γ ^ 2 * (A *ᵥ b) i := by
    rw [show (A *ᵥ b) i = ∑ j, A i j * b j from rfl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Fintype.sum_option]
  simp only [quadM, of_apply, ext1, Option.elim, mul_one, mulVec_sub, mulVec_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]; ring

lemma quadM_mulVec_ext0_none (h : ι → ℝ) :
    (quadM c0 γ A c *ᵥ ext0 h) none = -γ * (c ⬝ᵥ (A *ᵥ h)) := by
  change ∑ j, quadM c0 γ A c none j * ext0 h j = _
  have e : ∑ j, -γ * (c ᵥ* A) j * h j = -γ * (c ⬝ᵥ (A *ᵥ h)) := by
    rw [dotProduct_mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Fintype.sum_option]
  simp only [quadM, of_apply, ext0, Option.elim, mul_zero, zero_add]
  exact e

lemma quadM_mulVec_ext0_some (h : ι → ℝ) (i : ι) :
    (quadM c0 γ A c *ᵥ ext0 h) (some i) = γ ^ 2 * (A *ᵥ h) i := by
  change ∑ j, quadM c0 γ A c (some i) j * ext0 h j = _
  have e : ∑ j, γ ^ 2 * A i j * h j = γ ^ 2 * (A *ᵥ h) i := by
    rw [show (A *ᵥ h) i = ∑ j, A i j * h j from rfl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Fintype.sum_option]
  simp only [quadM, of_apply, ext0, Option.elim, mul_zero, zero_add]
  exact e

lemma ext1_dot (b : ι → ℝ) (y : Option ι → ℝ) :
    ext1 b ⬝ᵥ y = y none + b ⬝ᵥ (fun i ↦ y (some i)) := by
  simp [dotProduct, Fintype.sum_option, ext1]

lemma ext0_dot (h : ι → ℝ) (y : Option ι → ℝ) : ext0 h ⬝ᵥ y = h ⬝ᵥ (fun i ↦ y (some i)) := by
  simp [dotProduct, Fintype.sum_option, ext0]

/-- `(1, b)ᵀ M (1, b) = c₀ + (c - γb)ᵀA(c - γb)`. -/
lemma qA0_quadM (b : ι → ℝ) :
    qA0 (quadM c0 γ A c) b = c0 + (c - γ • b) ⬝ᵥ (A *ᵥ (c - γ • b)) := by
  rw [qA0, ext1_dot, quadM_mulVec_ext1_none]
  simp only [quadM_mulVec_ext1_some]
  have : (fun i ↦ -γ * (A *ᵥ (c - γ • b)) i) = (-γ) • (A *ᵥ (c - γ • b)) := rfl
  rw [this]
  simp only [sub_dotProduct, smul_dotProduct, dotProduct_smul, mulVec_sub, mulVec_smul,
    dotProduct_sub, smul_eq_mul]
  ring

/-- `(1, b)ᵀ M (0, h) = -γ (c - γb)ᵀ A h`. -/
lemma qA1_quadM (b h : ι → ℝ) :
    qA1 (quadM c0 γ A c) b h = -γ * ((c - γ • b) ⬝ᵥ (A *ᵥ h)) := by
  rw [qA1, ext1_dot, quadM_mulVec_ext0_none]
  simp only [quadM_mulVec_ext0_some]
  have : (fun i ↦ γ ^ 2 * (A *ᵥ h) i) = (γ ^ 2) • (A *ᵥ h) := rfl
  rw [this]
  simp only [sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- `(0, h)ᵀ M (0, k) = γ² hᵀ A k`. -/
lemma qA2_quadM (h k : ι → ℝ) :
    qA2 (quadM c0 γ A c) h k = γ ^ 2 * (h ⬝ᵥ (A *ᵥ k)) := by
  rw [qA2, ext0_dot]
  simp only [quadM_mulVec_ext0_some]
  have : (fun i ↦ γ ^ 2 * (A *ᵥ k) i) = (γ ^ 2) • (A *ᵥ k) := rfl
  rw [this, dotProduct_smul, smul_eq_mul]

lemma dot_smul_one_mulVec [DecidableEq ι] (a : ℝ) (x y : ι → ℝ) :
    x ⬝ᵥ ((a • (1 : Matrix ι ι ℝ)) *ᵥ y) = a * (x ⬝ᵥ y) := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

end QuadM

/-! ### Real-variable bound for the third derivative of `log v / 2` -/

section LogBound

/-- The third mixed derivative of `log v / 2`, in terms of `aᵢ = ⟨b, uᵢ⟩`, `iⱼₖ = ⟨uⱼ, u_k⟩` and
`g = 1/v`. -/
noncomputable def l3expr (ω g a0 a1 a2 i01 i02 i12 : ℝ) : ℝ :=
  -2 * ω ^ 2 * (i12 * a0 + i01 * a2 + i02 * a1) * g ^ 2 + 8 * ω ^ 3 * a0 * a1 * a2 * g ^ 3

/-- `|D³(log v/2)[u₀, u₁, u₂]| ≤ 14 ω^{3/2} ‖u₀‖ ‖u₁‖ ‖u₂‖`. -/
lemma abs_l3expr_le {ω v a0 a1 a2 i01 i02 i12 N0 N1 N2 nb : ℝ} (hω : 0 < ω) (hv : 1 ≤ v)
    (hnb : 0 ≤ nb) (hnbv : ω * nb ^ 2 ≤ v) (hN0 : 0 ≤ N0) (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2)
    (ha0 : |a0| ≤ nb * N0) (ha1 : |a1| ≤ nb * N1) (ha2 : |a2| ≤ nb * N2)
    (hi01 : |i01| ≤ N0 * N1) (hi02 : |i02| ≤ N0 * N2) (hi12 : |i12| ≤ N1 * N2) :
    |l3expr ω v⁻¹ a0 a1 a2 i01 i02 i12| ≤ 14 * √ω ^ 3 * (N0 * N1 * N2) := by
  obtain ⟨sω, sv, hsω, hsv, rfl, rfl, hb, h1, _⟩ := norm_setup hω hv hnb hnbv
  rw [h1]
  have hsv0 : 0 < sv := by linarith
  obtain ⟨b0, rfl⟩ : ∃ a, a0 = sv / sω * a := ⟨sω * a0 / sv, by field_simp⟩
  obtain ⟨b1, rfl⟩ : ∃ a, a1 = sv / sω * a := ⟨sω * a1 / sv, by field_simp⟩
  obtain ⟨b2, rfl⟩ : ∃ a, a2 = sv / sω * a := ⟨sω * a2 / sv, by field_simp⟩
  have e0 := norm_cb hsv0 hsω hb hN0 ha0
  have e1 := norm_cb hsv0 hsω hb hN1 ha1
  have e2 := norm_cb hsv0 hsω hb hN2 ha2
  set P : ℝ := -2 * (i12 * b0 + i01 * b2 + i02 * b1) + 8 * b0 * b1 * b2 with hP
  have hid : l3expr (sω ^ 2) (sv ^ 2)⁻¹ (sv / sω * b0) (sv / sω * b1) (sv / sω * b2) i01 i02
      i12 = sω ^ 3 / sv ^ 3 * P := by
    rw [hP, l3expr]; field_simp
  have hPb : |P| ≤ 14 * (N0 * N1 * N2) := by
    have m1 := abs_le.1 (abs_mul_le_of hi12 e0)
    have m2 := abs_le.1 (abs_mul_le_of hi01 e2)
    have m3 := abs_le.1 (abs_mul_le_of hi02 e1)
    have m4 := abs_le.1 (abs_mul_le_of (abs_mul_le_of e0 e1) e2)
    rw [abs_le]; constructor <;> nlinarith
  rw [hid, abs_mul, abs_of_pos (by positivity)]
  have hfac : sω ^ 3 / sv ^ 3 ≤ sω ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ (n := 3) hsv, pow_pos hsω 3]
  calc sω ^ 3 / sv ^ 3 * |P| ≤ sω ^ 3 * (14 * (N0 * N1 * N2)) :=
        mul_le_mul hfac hPb (abs_nonneg _) (by positivity)
    _ = 14 * sω ^ 3 * (N0 * N1 * N2) := by ring

end LogBound

/-! ### The tensors of `log v / 2` -/

namespace Scales

variable (s : Scales) {ι : Type*} [Fintype ι]

/-- The logarithmic part `log v(b) / 2` of the matched criterion. -/
noncomputable def logHalf (b : ι → ℝ) : ℝ := Real.log (s.v b) / 2

lemma contDiff_logHalf : ContDiff ℝ (⊤ : WithTop ℕ∞) (s.logHalf : (ι → ℝ) → ℝ) :=
  ((contDiff_v' s).log fun b ↦ (s.v_pos b).ne').div_const 2

lemma hasDerivAt_v_line (b l : ι → ℝ) :
    HasDerivAt (fun t : ℝ ↦ s.v (b + t • l)) (2 * s.ω * (b ⬝ᵥ l)) 0 := by
  have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * s.ω * (b ⬝ᵥ l))).add
    ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (s.ω * sqNorm l))).const_add (s.v b)
  have hfun : (fun t : ℝ ↦ s.v (b + t • l)) =
      fun t ↦ s.v b + (2 * s.ω * (b ⬝ᵥ l) * id t + s.ω * sqNorm l * t ^ 2) := by
    funext t; simp only [Scales.v, sqNorm_add_smul, id]; ring
  rw [hfun]
  exact h1.congr_deriv (by simp)

/-- The first tensor of `log v / 2`: `ω ⟨x, u₀⟩ / v`. -/
noncomputable def lD1 (x : ι → ℝ) (u : Fin 1 → ι → ℝ) : ℝ := s.ω * (x ⬝ᵥ u 0) * (s.v x)⁻¹

/-- The second tensor of `log v / 2`. -/
noncomputable def lD2 (x : ι → ℝ) (u : Fin 2 → ι → ℝ) : ℝ :=
  s.ω * (u 0 ⬝ᵥ u 1) * (s.v x)⁻¹ - 2 * s.ω ^ 2 * (x ⬝ᵥ u 0) * (x ⬝ᵥ u 1) * (s.v x)⁻¹ ^ 2

/-- The third tensor of `log v / 2`. -/
noncomputable def lD3 (x : ι → ℝ) (u : Fin 3 → ι → ℝ) : ℝ :=
  l3expr s.ω (s.v x)⁻¹ (x ⬝ᵥ u 0) (x ⬝ᵥ u 1) (x ⬝ᵥ u 2) (u 0 ⬝ᵥ u 1) (u 0 ⬝ᵥ u 2)
    (u 1 ⬝ᵥ u 2)

/-- `D(log v/2)(x)[h] = ω⟨x, h⟩/v(x)`.

Status: proved. -/
theorem iteratedFDeriv_one_logHalf (x : ι → ℝ) (u : Fin 1 → ι → ℝ) :
    iteratedFDeriv ℝ 1 s.logHalf x u = s.lD1 x u := by
  refine iteratedFDeriv_succ_of_line s.contDiff_logHalf (F := fun x _ ↦ s.logHalf x)
    (fun x u ↦ iteratedFDeriv_zero_apply u) (fun x l u ↦ ?_) x u
  have h := ((s.hasDerivAt_v_line x l).log (by simpa using (s.v_pos x).ne')).div_const 2
  refine h.congr_deriv ?_
  simp only [lD1, Fin.cons_zero, zero_smul, add_zero]
  field_simp

/-- `D²(log v/2)(x)[h, k] = ω⟨h, k⟩/v - 2ω²⟨x, h⟩⟨x, k⟩/v²`.

Status: proved. -/
theorem iteratedFDeriv_two_logHalf (x : ι → ℝ) (u : Fin 2 → ι → ℝ) :
    iteratedFDeriv ℝ 2 s.logHalf x u = s.lD2 x u := by
  refine iteratedFDeriv_succ_of_line s.contDiff_logHalf (s.iteratedFDeriv_one_logHalf)
    (fun x l u ↦ ?_) x u
  have hg := hasDerivAt_vinv_line s x l
  have h := ((hasDerivAt_dot_line x l (u 0)).const_mul s.ω).mul hg
  refine h.congr_deriv ?_
  simp only [lD2, Fin.cons_zero, Fin.cons_one, zero_smul, add_zero]
  ring

/-- `D³(log v/2)(x)[u₀, u₁, u₂]`, explicitly (`l3expr`).

Status: proved. -/
theorem iteratedFDeriv_three_logHalf (x : ι → ℝ) (u : Fin 3 → ι → ℝ) :
    iteratedFDeriv ℝ 3 s.logHalf x u = s.lD3 x u := by
  refine iteratedFDeriv_succ_of_line s.contDiff_logHalf (s.iteratedFDeriv_two_logHalf)
    (fun x m u ↦ ?_) x u
  have hg := hasDerivAt_vinv_line s x m
  have hb0 := hasDerivAt_dot_line x m (u 0)
  have hb1 := hasDerivAt_dot_line x m (u 1)
  have hc := hasDerivAt_const (0 : ℝ) (u 0 ⬝ᵥ u 1)
  have h := ((hc.const_mul s.ω).mul hg).sub
    ((((hb0.const_mul (2 * s.ω ^ 2)).mul hb1).mul (hg.pow 2)))
  have hfun : (fun t : ℝ ↦ s.lD2 (x + t • m) u) = fun t ↦
      s.ω * (u 0 ⬝ᵥ u 1) * (s.v (x + t • m))⁻¹ -
        2 * s.ω ^ 2 * ((x + t • m) ⬝ᵥ u 0) * ((x + t • m) ⬝ᵥ u 1) *
          (s.v (x + t • m))⁻¹ ^ 2 := by
    funext t; simp only [lD2]
  rw [hfun]
  refine h.congr_deriv ?_
  have e1 : (Fin.cons m u : Fin 3 → ι → ℝ) 1 = u 0 := rfl
  have e2 : (Fin.cons m u : Fin 3 → ι → ℝ) 2 = u 1 := rfl
  simp only [lD3, l3expr, Fin.cons_zero, e1, e2, zero_smul, add_zero, Pi.mul_apply,
    Pi.pow_apply]
  norm_num
  ring

/-- `‖D³(log v / 2)(x)‖_op ≤ 14 ω^{3/2}` for every `x`.

Status: proved. -/
theorem opBound_three_logHalf (x : ι → ℝ) :
    OpBound 3 s.logHalf x (14 * √s.ω ^ 3) := by
  intro u
  have hnbv : s.ω * √(sqNorm x) ^ 2 ≤ s.v x := by
    rw [Real.sq_sqrt (sqNorm_nonneg _), Scales.v]; linarith
  rw [s.iteratedFDeriv_three_logHalf, Fin.prod_univ_three, lD3]
  exact abs_l3expr_le s.ω_pos (s.one_le_v x) (Real.sqrt_nonneg _) hnbv (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (abs_dot_le _ _) (abs_dot_le _ _)
    (abs_dot_le _ _) (abs_dot_le _ _) (abs_dot_le _ _) (abs_dot_le _ _)

/-! ### The matched criterion -/

/-- The matched criterion of `appC:eq:split`:
`F^m_β(b) = ½{log v(b) + v(β)/v(b)} + ατ_x²‖b - β‖²/(2v(b))`. -/
noncomputable def Fm (β b : ι → ℝ) : ℝ :=
  (Real.log (s.v b) + s.v β / s.v b) / 2 + s.α * s.τx ^ 2 * sqNorm (b - β) / (2 * s.v b)

/-- The separation `Δᵐ = ατ_x² r² / {2(1 + 2ωB² + 2ωr²)}`. -/
noncomputable def DeltaM (B r : ℝ) : ℝ :=
  s.α * s.τx ^ 2 * r ^ 2 / (2 * (1 + 2 * s.ω * B ^ 2 + 2 * s.ω * r ^ 2))

/-- The matrix of the rational part `{v(β) + ατ_x²‖b - β‖²}/(2v(b))` of `F^m_β`. -/
noncomputable def matchedM [DecidableEq ι] (β : ι → ℝ) : Matrix (Option ι) (Option ι) ℝ :=
  quadM (s.v β) 1 ((s.α * s.τx ^ 2) • (1 : Matrix ι ι ℝ)) β

lemma matchedM_transpose [DecidableEq ι] (β : ι → ℝ) : (s.matchedM β)ᵀ = s.matchedM β :=
  quadM_transpose _ _ _ _ (by rw [transpose_smul, transpose_one])

lemma sqNorm_sub_comm' (a b : ι → ℝ) : sqNorm (a - b) = sqNorm (b - a) := by
  rw [sqNorm_sub, sqNorm_sub, dotProduct_comm]; ring

/-- `F^m_β = log v / 2 + a/(2v)` with `a(b) = v(β) + ατ_x²‖b - β‖²`. -/
lemma Fm_eq [DecidableEq ι] (β : ι → ℝ) : s.Fm β = s.logHalf + qf (s.matchedM β) s := by
  funext b
  simp only [Pi.add_apply, Fm, logHalf, qf, matchedM, qA0_quadM, one_smul, dot_smul_one_mulVec,
    ← sqNorm_eq_dot, sqNorm_sub_comm' β b]
  have := (s.v_pos b).ne'
  field_simp
  ring

lemma contDiff_Fm (β : ι → ℝ) : ContDiff ℝ (⊤ : WithTop ℕ∞) (s.Fm β) := by
  classical
  rw [s.Fm_eq]
  exact s.contDiff_logHalf.add (contDiff_qf _ s)

lemma sqNorm_le_of_sqrt_le' {x : ι → ℝ} {B : ℝ} (h : √(sqNorm x) ≤ B) : sqNorm x ≤ B ^ 2 := by
  rw [← Real.sq_sqrt (sqNorm_nonneg x)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

lemma sqNorm_add_le_two (a b : ι → ℝ) : sqNorm (a + b) ≤ 2 * sqNorm a + 2 * sqNorm b := by
  have h1 := sqNorm_add_smul a b 1
  have h2 := sqNorm_nonneg (a - b)
  rw [sqNorm_sub] at h2
  rw [one_smul] at h1
  nlinarith

/-- Lemma `appC:lem:matched`(a), first claim: for every `b`,
`F^m_β(b) - F^m_β(β) ≥ ατ_x²‖b - β‖²/(2v(b))`.

Status: proved. -/
theorem Fm_sub_ge (β b : ι → ℝ) :
    s.α * s.τx ^ 2 * sqNorm (b - β) / (2 * s.v b) ≤ s.Fm β b - s.Fm β β := by
  have hvb := s.v_pos b
  have hvβ := s.v_pos β
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hvb hvβ)
  rw [Real.log_div hvb.ne' hvβ.ne', inv_div] at hlog
  simp only [Fm, sub_self]
  rw [show sqNorm (0 : ι → ℝ) = 0 by simp [sqNorm], div_self hvβ.ne']
  simp only [mul_zero, zero_div, add_zero]
  linarith

/-- Lemma `appC:lem:matched`(a), second claim: `β` is the unique minimizer of `F^m_β`; any `b`
with `F^m_β(b) ≤ F^m_β(β)` equals `β`.

Status: proved. -/
theorem Fm_unique_min (β : ι → ℝ) :
    (∀ b, s.Fm β β ≤ s.Fm β b) ∧ ∀ b, s.Fm β b ≤ s.Fm β β → b = β := by
  have ha : 0 < s.α * s.τx ^ 2 := mul_pos s.α_pos (pow_pos s.τx_pos 2)
  refine ⟨fun b ↦ ?_, fun b hb ↦ ?_⟩
  · have h := s.Fm_sub_ge β b
    have : 0 ≤ s.α * s.τx ^ 2 * sqNorm (b - β) / (2 * s.v b) :=
      div_nonneg (mul_nonneg ha.le (sqNorm_nonneg _)) (by linarith [s.v_pos b])
    linarith
  · have h := s.Fm_sub_ge β b
    have h0 : s.α * s.τx ^ 2 * sqNorm (b - β) / (2 * s.v b) ≤ 0 := by linarith
    have hv : 0 < 2 * s.v b := by linarith [s.v_pos b]
    rw [div_le_iff₀ hv, zero_mul] at h0
    have : sqNorm (b - β) = 0 :=
      le_antisymm (by nlinarith [sqNorm_nonneg (b - β)]) (sqNorm_nonneg _)
    exact sub_eq_zero.1 ((sqNorm_eq_zero_iff _).1 this)

/-- Lemma `appC:lem:matched`(a), third claim: if `‖β‖ ≤ B`, `r > 0` and `‖b - β‖ ≥ r`, then
`F^m_β(b) - F^m_β(β) ≥ Δᵐ`.

Status: proved. -/
theorem Fm_sub_ge_DeltaM {β b : ι → ℝ} {B r : ℝ} (hβ : √(sqNorm β) ≤ B) (hr : 0 < r)
    (hbr : r ≤ √(sqNorm (b - β))) : s.DeltaM B r ≤ s.Fm β b - s.Fm β β := by
  refine le_trans ?_ (s.Fm_sub_ge β b)
  have hω := s.ω_pos
  have ha : 0 < s.α * s.τx ^ 2 := mul_pos s.α_pos (pow_pos s.τx_pos 2)
  have hB2 := sqNorm_le_of_sqrt_le' hβ
  set d := sqNorm (b - β)
  have hd : r ^ 2 ≤ d := by
    have := pow_le_pow_left₀ hr.le hbr 2
    rwa [Real.sq_sqrt (sqNorm_nonneg _)] at this
  have hvb : s.v b ≤ 1 + 2 * s.ω * B ^ 2 + 2 * s.ω * d := by
    have := sqNorm_add_le_two β (b - β)
    rw [add_sub_cancel] at this
    simp only [Scales.v]; nlinarith
  set c := 1 + 2 * s.ω * B ^ 2
  have hc : 0 < c := by positivity
  have hd0 : 0 ≤ d := sqNorm_nonneg _
  have h1 : s.DeltaM B r ≤ s.α * s.τx ^ 2 * d / (2 * (c + 2 * s.ω * d)) := by
    rw [DeltaM, div_le_div_iff₀ (by positivity) (by positivity)]
    have : r ^ 2 * c ≤ d * c := mul_le_mul_of_nonneg_right hd hc.le
    nlinarith [mul_le_mul_of_nonneg_left this ha.le]
  refine h1.trans (div_le_div_of_nonneg_left (by positivity) (by linarith [s.v_pos b]) ?_)
  linarith

lemma iteratedFDeriv_Fm [DecidableEq ι] (β : ι → ℝ) (k : ℕ) (x : ι → ℝ)
    (u : Fin k → ι → ℝ) :
    iteratedFDeriv ℝ k (s.Fm β) x u =
      iteratedFDeriv ℝ k s.logHalf x u + iteratedFDeriv ℝ k (qf (s.matchedM β) s) x u := by
  rw [s.Fm_eq, iteratedFDeriv_add_apply
    ((s.contDiff_logHalf.of_le le_top).contDiffAt) (((contDiff_qf _ s).of_le le_top).contDiffAt)]
  rfl

/-- Lemma `appC:lem:matched`(b), the Hessian at the minimizer:
`D²F^m_β(β)[h, k] = ατ_x² v(β)⁻¹ ⟨h, k⟩ + 2ω² v(β)⁻² ⟨β, h⟩⟨β, k⟩`.

Status: proved. -/
theorem iteratedFDeriv_two_Fm_self (β h k : ι → ℝ) :
    iteratedFDeriv ℝ 2 (s.Fm β) β ![h, k] =
      s.α * s.τx ^ 2 / s.v β * (h ⬝ᵥ k) + 2 * s.ω ^ 2 / s.v β ^ 2 * (β ⬝ᵥ h) * (β ⬝ᵥ k) := by
  classical
  rw [s.iteratedFDeriv_Fm, s.iteratedFDeriv_two_logHalf,
    iteratedFDeriv_two_qf s (s.matchedM_transpose β)]
  simp only [lD2, qD2, f2expr, matchedM, qA0_quadM, qA1_quadM, qA2_quadM, one_smul, sub_self,
    dot_smul_one_mulVec, zero_dotProduct, mul_zero, one_mul, zero_mul, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
  have := (s.v_pos β).ne'
  field_simp
  ring

/-- Lemma `appC:lem:matched`(b), the Loewner bounds: for `‖β‖ ≤ B`,
`ατ_x²(1 + ωB²)⁻¹ ‖h‖² ≤ D²F^m_β(β)[h, h] ≤ (ατ_x² + 2ω²B²) ‖h‖²`.

Status: proved. -/
theorem iteratedFDeriv_two_Fm_self_bounds {β : ι → ℝ} {B : ℝ} (hβ : √(sqNorm β) ≤ B)
    (h : ι → ℝ) :
    s.α * s.τx ^ 2 / (1 + s.ω * B ^ 2) * sqNorm h ≤ iteratedFDeriv ℝ 2 (s.Fm β) β ![h, h] ∧
      iteratedFDeriv ℝ 2 (s.Fm β) β ![h, h] ≤
        (s.α * s.τx ^ 2 + 2 * s.ω ^ 2 * B ^ 2) * sqNorm h := by
  rw [s.iteratedFDeriv_two_Fm_self, ← sqNorm_eq_dot]
  have ha : 0 < s.α * s.τx ^ 2 := mul_pos s.α_pos (pow_pos s.τx_pos 2)
  have hω := s.ω_pos
  have hB2 := sqNorm_le_of_sqrt_le' hβ
  have hv1 := s.one_le_v β
  have hvB : s.v β ≤ 1 + s.ω * B ^ 2 := by
    simp only [Scales.v]; nlinarith
  have hh := sqNorm_nonneg h
  have hcs := dot_sq_le β h
  have hq : 0 ≤ 2 * s.ω ^ 2 / s.v β ^ 2 * (β ⬝ᵥ h) * (β ⬝ᵥ h) := by
    rw [mul_assoc]; exact mul_nonneg (by positivity) (mul_self_nonneg _)
  constructor
  · have : s.α * s.τx ^ 2 / (1 + s.ω * B ^ 2) ≤ s.α * s.τx ^ 2 / s.v β :=
      div_le_div_of_nonneg_left ha.le (by linarith) hvB
    nlinarith
  · have e1 : s.α * s.τx ^ 2 / s.v β * sqNorm h ≤ s.α * s.τx ^ 2 * sqNorm h := by
      have : s.α * s.τx ^ 2 / s.v β ≤ s.α * s.τx ^ 2 := div_le_self ha.le hv1
      nlinarith
    have e2 : 2 * s.ω ^ 2 / s.v β ^ 2 * (β ⬝ᵥ h) * (β ⬝ᵥ h) ≤ 2 * s.ω ^ 2 * B ^ 2 * sqNorm h := by
      have hv2 : 1 ≤ s.v β ^ 2 := one_le_pow₀ hv1
      have : 2 * s.ω ^ 2 / s.v β ^ 2 ≤ 2 * s.ω ^ 2 := div_le_self (by positivity) hv2
      have hbh : (β ⬝ᵥ h) * (β ⬝ᵥ h) ≤ B ^ 2 * sqNorm h := by
        rw [← sq]; exact hcs.trans (mul_le_mul_of_nonneg_right hB2 hh)
      rw [mul_assoc]
      calc 2 * s.ω ^ 2 / s.v β ^ 2 * ((β ⬝ᵥ h) * (β ⬝ᵥ h))
          ≤ 2 * s.ω ^ 2 * (B ^ 2 * sqNorm h) :=
            mul_le_mul this hbh (mul_self_nonneg _) (by positivity)
        _ = _ := by ring
    nlinarith

/-- The explicit constant `c₁` of Lemma `appC:lem:matched`(c):
`c₁ = ω^{3/2} {14 + 72 (1 + ωB²)(1 + 2ατ_x²/ω)}`. -/
noncomputable def matchedC1 (B : ℝ) : ℝ :=
  √s.ω ^ 3 * (14 + 72 * ((1 + s.ω * B ^ 2) * (1 + 2 * (s.α * s.τx ^ 2) / s.ω)))

/-- The bounds on `A₀, A₁, A₂` of the matched quadratic `a(b) = v(β) + ατ_x²‖b - β‖²` with
`e = (1 + ωB²)(1 + 2ατ_x²/ω)`, for every `x`. -/
lemma matched_qA_bounds [DecidableEq ι] {β : ι → ℝ} {B : ℝ} (hβ : √(sqNorm β) ≤ B) :
    (∀ x, |qA0 (s.matchedM β) x| ≤ (1 + s.ω * B ^ 2) * (1 + 2 * (s.α * s.τx ^ 2) / s.ω) * s.v x) ∧
    (∀ x h, |qA1 (s.matchedM β) x h| ≤
      (1 + s.ω * B ^ 2) * (1 + 2 * (s.α * s.τx ^ 2) / s.ω) * √(s.v x) * √s.ω * √(sqNorm h)) ∧
    (∀ h k, |qA2 (s.matchedM β) h k| ≤
      (1 + s.ω * B ^ 2) * (1 + 2 * (s.α * s.τx ^ 2) / s.ω) * s.ω * √(sqNorm h) * √(sqNorm k)) := by
  have ha : 0 < s.α * s.τx ^ 2 := mul_pos s.α_pos (pow_pos s.τx_pos 2)
  have hω := s.ω_pos
  have hB2 := sqNorm_le_of_sqrt_le' hβ
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hβ
  obtain ⟨k, hk0, hak⟩ : ∃ k, 0 < k ∧ s.α * s.τx ^ 2 = k * s.ω :=
    ⟨s.α * s.τx ^ 2 / s.ω, div_pos ha hω, by field_simp⟩
  have he : (1 + s.ω * B ^ 2) * (1 + 2 * (s.α * s.τx ^ 2) / s.ω) =
      (1 + s.ω * B ^ 2) * (1 + 2 * k) := by
    rw [hak]; field_simp
  rw [he]
  have hke : k ≤ (1 + s.ω * B ^ 2) * (1 + 2 * k) := by
    nlinarith [mul_nonneg hω.le (sq_nonneg B)]
  refine ⟨fun x ↦ ?_, fun x h ↦ ?_, fun h l ↦ ?_⟩
  · rw [matchedM, qA0_quadM, one_smul, dot_smul_one_mulVec, ← sqNorm_eq_dot, hak]
    have hx := sqNorm_nonneg x
    have hsub := sqNorm_add_le_two β (-x)
    rw [← sub_eq_add_neg] at hsub
    have hneg : sqNorm (-x) = sqNorm x := by
      rw [show -x = (-1 : ℝ) • x by simp, sqNorm_smul]; ring
    rw [hneg] at hsub
    have hvβ : s.v β ≤ 1 + s.ω * B ^ 2 := by simp only [Scales.v]; nlinarith
    have hv0 : 0 ≤ s.v β := (s.v_pos β).le
    have hq0 : 0 ≤ k * s.ω * sqNorm (β - x) :=
      mul_nonneg (mul_nonneg hk0.le hω.le) (sqNorm_nonneg _)
    rw [abs_of_nonneg (by linarith)]
    have e1 : k * s.ω * sqNorm (β - x) ≤ k * s.ω * (2 * B ^ 2 + 2 * sqNorm x) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hk0.le hω.le)
    have hc : 0 ≤ s.ω * B ^ 2 := mul_nonneg hω.le (sq_nonneg B)
    have e3 : 2 * k * (s.ω * sqNorm x) ≤
        (1 + s.ω * B ^ 2) * (1 + 2 * k) * (s.ω * sqNorm x) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg hω.le hx)
    have e4 : 2 * k * (s.ω * B ^ 2) ≤ (1 + s.ω * B ^ 2) * (2 * k) := by nlinarith
    calc s.v β + k * s.ω * sqNorm (β - x)
        ≤ (1 + s.ω * B ^ 2) + k * s.ω * (2 * B ^ 2 + 2 * sqNorm x) := by linarith
      _ = (1 + s.ω * B ^ 2) + 2 * k * (s.ω * B ^ 2) + 2 * k * (s.ω * sqNorm x) := by ring
      _ ≤ (1 + s.ω * B ^ 2) * (1 + 2 * k) + (1 + s.ω * B ^ 2) * (1 + 2 * k) *
          (s.ω * sqNorm x) := by nlinarith
      _ = (1 + s.ω * B ^ 2) * (1 + 2 * k) * s.v x := by rw [Scales.v]; ring
  · rw [matchedM, qA1_quadM, one_smul, dot_smul_one_mulVec]
    set sω := √s.ω
    set sv := √(s.v x)
    set nx := √(sqNorm x)
    have hsω : 0 < sω := Real.sqrt_pos.2 hω
    have hsv : 1 ≤ sv := Real.one_le_sqrt.2 (s.one_le_v x)
    have hnx : 0 ≤ nx := Real.sqrt_nonneg _
    have hω2 : s.ω = sω ^ 2 := (Real.sq_sqrt hω.le).symm
    have hxv : sω * nx ≤ sv := by
      rw [← Real.sqrt_mul hω.le]
      exact Real.sqrt_le_sqrt (by simp only [Scales.v]; linarith)
    have hd : √(sqNorm (β - x)) ≤ B + nx := (sqrt_sqNorm_sub_le β x).trans (by linarith)
    have hcs := abs_dot_le (β - x) h
    have hN := Real.sqrt_nonneg (sqNorm h)
    rw [neg_one_mul, abs_neg, abs_mul, abs_of_pos ha]
    have step1 : s.α * s.τx ^ 2 * |(β - x) ⬝ᵥ h| ≤
        s.α * s.τx ^ 2 * (B + nx) * √(sqNorm h) := by
      calc s.α * s.τx ^ 2 * |(β - x) ⬝ᵥ h|
          ≤ s.α * s.τx ^ 2 * (√(sqNorm (β - x)) * √(sqNorm h)) :=
            mul_le_mul_of_nonneg_left hcs ha.le
        _ ≤ s.α * s.τx ^ 2 * ((B + nx) * √(sqNorm h)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hN) ha.le
        _ = _ := by ring
    refine step1.trans (mul_le_mul_of_nonneg_right ?_ hN)
    -- `ατ_x² (B + nx) = k sω (sω B + sω nx) ≤ k sω sv (1 + sω B) ≤ e sv sω`
    have h1 : s.α * s.τx ^ 2 * (B + nx) ≤ k * sω * sv * (1 + sω * B) := by
      rw [hak, hω2]
      have : sω * B + sω * nx ≤ sv * (1 + sω * B) := by
        nlinarith [mul_le_mul_of_nonneg_right hsv (mul_nonneg hsω.le hB0)]
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hk0.le hsω.le)]
    have h2 : k * (1 + sω * B) ≤ (1 + s.ω * B ^ 2) * (1 + 2 * k) := by
      have hq : 0 ≤ 2 * (sω * B) ^ 2 - sω * B + 1 := by nlinarith [sq_nonneg (sω * B - 1 / 4)]
      rw [hω2]; nlinarith [mul_nonneg hk0.le hq]
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hsω.le (by linarith : (0 : ℝ) ≤ sv))]
  · rw [matchedM, qA2_quadM, one_pow, one_mul, dot_smul_one_mulVec, abs_mul, abs_of_pos ha]
    have hcs := abs_dot_le h l
    have := mul_le_mul_of_nonneg_left hcs ha.le
    have hNN : 0 ≤ √(sqNorm h) * √(sqNorm l) := by positivity
    calc s.α * s.τx ^ 2 * |h ⬝ᵥ l| ≤ s.α * s.τx ^ 2 * (√(sqNorm h) * √(sqNorm l)) := this
      _ = k * s.ω * (√(sqNorm h) * √(sqNorm l)) := by rw [hak]
      _ ≤ (1 + s.ω * B ^ 2) * (1 + 2 * k) * s.ω * (√(sqNorm h) * √(sqNorm l)) := by
          gcongr
      _ = _ := by ring

/-- Lemma `appC:lem:matched`(c), the third derivative: for `‖β‖ ≤ B`,
`‖D³F^m_β(b)‖_op ≤ c₁` with the explicit `c₁ = matchedC1 s B`
`= ω^{3/2} {14 + 72 (1 + ωB²)(1 + 2ατ_x²/ω)}`, for every `b`.

Departures: the constant is explicit (`14 ω^{3/2}` for `log v / 2`, `72 ω^{3/2} e` with
`e = (1 + ωB²)(1 + 2ατ_x²/ω)` for the rational part, by `qf_bounds`); the bound holds for every
`b`, not only on `‖b - β‖ ≤ 1`. Operator norms are Euclidean (`OpBound`).

Status: proved. -/
theorem opBound_three_Fm {β : ι → ℝ} {B : ℝ} (hβ : √(sqNorm β) ≤ B) (b : ι → ℝ) :
    OpBound 3 (s.Fm β) b (s.matchedC1 B) := by
  classical
  obtain ⟨h0, h1, h2⟩ := s.matched_qA_bounds hβ
  have hq := (qf_bounds s (s.matchedM_transpose β) h0 h1 h2 b).2.2.2
  have hl := s.opBound_three_logHalf b
  intro u
  rw [s.iteratedFDeriv_Fm]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (hl u) (hq u)).trans (le_of_eq ?_)
  rw [matchedC1]; ring

/-- Lemma `appC:lem:matched`(c), the Hessian Lipschitz bound: for `‖β‖ ≤ B`,
`|D²F^m_β(b)[h, k] - D²F^m_β(β)[h, k]| ≤ c₁ ‖b - β‖ ‖h‖ ‖k‖` with `c₁ = matchedC1 s B`.

Departure: holds for every `b` (the paper states it on `‖b - β‖ ≤ 1`); explicit constant as in
`opBound_three_Fm`.

Status: proved. -/
theorem hess_Fm_lipschitz {β : ι → ℝ} {B : ℝ} (hβ : √(sqNorm β) ≤ B) (b h k : ι → ℝ) :
    |iteratedFDeriv ℝ 2 (s.Fm β) b ![h, k] - iteratedFDeriv ℝ 2 (s.Fm β) β ![h, k]| ≤
      s.matchedC1 B * √(sqNorm (b - β)) * √(sqNorm h) * √(sqNorm k) := by
  have hf := s.contDiff_Fm β
  set f : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 2 (s.Fm β) (β + t • (b - β)) ![h, k]
  have hd : ∀ t, HasDerivAt f (iteratedFDeriv ℝ 3 (s.Fm β) (β + t • (b - β))
      (Fin.cons (b - β) ![h, k])) t :=
    fun t ↦ hasDerivAt_iteratedFDeriv_line hf 2 β (b - β) ![h, k] t
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := f)
    (fun t _ ↦ (hd t).hasDerivWithinAt) (C := s.matchedC1 B * √(sqNorm (b - β)) *
      √(sqNorm h) * √(sqNorm k)) (fun t _ ↦ by
        rw [Real.norm_eq_abs]
        refine (s.opBound_three_Fm hβ _ _).trans (le_of_eq ?_)
        simp [Fin.prod_univ_succ]
        ring)
  simp only [f, one_smul, zero_smul, add_zero, add_sub_cancel, Real.norm_eq_abs] at key
  exact key

end Scales

end BayesEIVR
