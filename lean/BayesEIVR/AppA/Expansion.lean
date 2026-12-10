import BayesEIVR.AppA.Stats

/-!
# Minimizers, stationarity and the exact expansion

Paper: Appendix A, Lemma `appA:lem:expansion` (Stationarity and exact expansion), display `appA:eq:expansion`,
and the existence of a global minimizer stated before it.

`J_S` is continuous and `J_S(b) ≥ ½ log v(b) → ∞`, so a global minimizer exists. At a global minimizer
`{H_S + κ_S(b̂) I} b̂ = g_S` (i); about any such stationary point the criterion has the exact expansion
`appA:eq:expansion` (ii); `H_S + κ_S(b̂) I ⪰ 0` (iii); `v(b̂)`, `r_S(b̂)` and `κ_S(b̂)` do not depend on the
minimizer, which is unique when `H_S + κ_S(b̂) I ≻ 0` (iv).
-/

open Matrix Filter Topology

namespace BayesEIVR

/-- An elementary fact used twice: `log u + 1/u - 1 ≥ 0` for `u > 0`, with equality only at `u = 1`. -/
lemma log_add_inv_sub_one_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ Real.log u + u⁻¹ - 1 := by
  have := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at this
  linarith

lemma log_add_inv_sub_one_pos {u : ℝ} (hu : 0 < u) (h1 : u ≠ 1) : 0 < Real.log u + u⁻¹ - 1 := by
  have := Real.log_lt_sub_one_of_pos (inv_pos.mpr hu) (inv_ne_one.mpr h1)
  rw [Real.log_inv] at this
  linarith

/-- If `-K t ≤ a` for every `t ∈ (0, 1]`, then `0 ≤ a`. -/
lemma nonneg_of_forall_le_mul {a K : ℝ} (h : ∀ t : ℝ, 0 < t → t ≤ 1 → -(K * t) ≤ a) : 0 ≤ a := by
  by_contra ha
  push_neg at ha
  rcases le_or_gt K 0 with hK | hK
  · have := h 1 one_pos le_rfl; nlinarith
  · set t := min 1 (-a / (2 * K))
    have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t ≤ -a / (2 * K) := min_le_right _ _
    have := h t ht0 ht1
    have : K * t ≤ -a / 2 := by
      calc K * t ≤ K * (-a / (2 * K)) := by gcongr
        _ = -a / 2 := by field_simp
    linarith

/-- On `ι → ℝ` with the sup norm, `‖b‖² ≤ ‖b‖₂²`. -/
lemma norm_sq_le_sqNorm {ι : Type*} [Fintype ι] (b : ι → ℝ) : ‖b‖ ^ 2 ≤ sqNorm b := by
  have hle : ‖b‖ ≤ Real.sqrt (sqNorm b) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ b j ^ 2)
      (fun j _ ↦ sq_nonneg (b j)) (Finset.mem_univ i))
  calc ‖b‖ ^ 2 ≤ Real.sqrt (sqNorm b) ^ 2 := by gcongr
    _ = sqNorm b := Real.sq_sqrt (sqNorm_nonneg b)

namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p) (S : Finset (Fin p))

/-- `b̂` is a global minimizer of `J_S`. -/
def IsMinimizer (b : S → ℝ) : Prop := ∀ b' : S → ℝ, s.J D S b ≤ s.J D S b'

/-- `min J_S`, the infimum of the criterion. -/
noncomputable def minJ : ℝ := ⨅ b : S → ℝ, s.J D S b

lemma J_nonneg (b : S → ℝ) : 0 ≤ s.J D S b := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos
  rw [J_eq]
  have h1 : 0 ≤ Real.log (s.v b) := Real.log_nonneg (s.one_le_v b)
  have h2 : 0 ≤ s.r D S b / (2 * s.v b) := div_nonneg (s.r_nonneg D S b) (by linarith [s.v_pos b])
  have h3 : 0 ≤ sqNorm b / (2 * n * s.σ ^ 2 * s.τβ ^ 2) := div_nonneg (sqNorm_nonneg b) (by positivity)
  linarith

lemma log_v_le_two_J (b : S → ℝ) : Real.log (s.v b) ≤ 2 * s.J D S b := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos
  rw [J_eq]
  have h2 : 0 ≤ s.r D S b / (2 * s.v b) := div_nonneg (s.r_nonneg D S b) (by linarith [s.v_pos b])
  have h3 : 0 ≤ sqNorm b / (2 * n * s.σ ^ 2 * s.τβ ^ 2) := div_nonneg (sqNorm_nonneg b) (by positivity)
  linarith

lemma continuous_J (hn : 0 < n) : Continuous (s.J D S) := by
  have : s.J D S = fun b ↦ Real.log (s.v b) / 2 + sqNorm (s.resid D S b) / (2 * n * s.σ ^ 2 * s.v b)
      + sqNorm b / (2 * n * s.σ ^ 2 * s.τβ ^ 2) := rfl
  rw [this]
  have hv : Continuous fun b : S → ℝ ↦ s.v b := by unfold v; fun_prop
  have hres : Continuous fun b : S → ℝ ↦ sqNorm (s.resid D S b) := by
    unfold resid; fun_prop
  refine ((Continuous.div_const (hv.log fun b ↦ (s.v_pos b).ne') _).add
    (hres.div (by fun_prop) fun b ↦ ?_)).add (by fun_prop)
  have := s.σ_pos; have := s.v_pos b
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

lemma isMinimizer_iff (b : S → ℝ) : s.IsMinimizer D S b ↔ s.J D S b = s.minJ D S := by
  have hbdd : BddBelow (Set.range (s.J D S)) := ⟨0, by rintro _ ⟨b, rfl⟩; exact s.J_nonneg D S b⟩
  constructor
  · intro h
    exact le_antisymm (le_ciInf h) (ciInf_le hbdd b)
  · intro h b'
    rw [h]; exact ciInf_le hbdd b'

end Scales

/-- For a real symmetric matrix, positive semidefiniteness is nonnegativity of the quadratic form. -/
lemma posSemidef_iff_quad {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : Mᵀ = M) :
    M.PosSemidef ↔ ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  rw [posSemidef_iff_dotProduct_mulVec]
  simp only [star_trivial]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM, h⟩⟩

lemma posDef_iff_quad {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : Mᵀ = M) :
    M.PosDef ↔ ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x) := by
  rw [posDef_iff_dotProduct_mulVec]
  simp only [star_trivial]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM, h⟩⟩

namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p) (S : Finset (Fin p))

/-- The matrix `H_S + κ I`. -/
noncomputable def Hk (k : ℝ) : Matrix S S ℝ := s.H D S + k • (1 : Matrix S S ℝ)

lemma Hk_transpose (k : ℝ) : (s.Hk D S k)ᵀ = s.Hk D S k := by
  simp [Hk, H_transpose]

lemma Hk_mulVec (k : ℝ) (x : S → ℝ) : s.Hk D S k *ᵥ x = s.H D S *ᵥ x + k • x := by
  simp [Hk, add_mulVec, smul_mulVec]

lemma quad_Hk (k : ℝ) (x : S → ℝ) :
    x ⬝ᵥ (s.Hk D S k *ᵥ x) = x ⬝ᵥ (s.H D S *ᵥ x) + k * sqNorm x := by
  rw [Hk_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, sqNorm_eq_dot]

/-- Existence of a global minimizer (stated before `appA:lem:expansion`): `J_S` is continuous and
`J_S(b) ≥ ½ log v(b) → ∞`.

Status: proved. -/
theorem exists_minimizer (hn : 0 < n) : ∃ b : S → ℝ, s.IsMinimizer D S b := by
  have hω := s.ω_pos
  set J0 := s.J D S 0
  set R := Real.sqrt ((Real.exp (2 * J0) - 1) / s.ω)
  refine (s.continuous_J D S hn).exists_forall_le' 0 ?_
  refine Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, fun x hx ↦ ?_⟩
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have h1 : R ^ 2 < sqNorm x := by
    calc R ^ 2 < ‖x‖ ^ 2 := by gcongr
      _ ≤ sqNorm x := norm_sq_le_sqNorm x
  have hexp : 0 ≤ (Real.exp (2 * J0) - 1) / s.ω := by
    have : 0 ≤ J0 := s.J_nonneg D S 0
    have : 1 ≤ Real.exp (2 * J0) := Real.one_le_exp (by linarith)
    exact div_nonneg (by linarith) hω.le
  rw [Real.sq_sqrt hexp, div_lt_iff₀ hω] at h1
  have h2 : Real.exp (2 * J0) < s.v x := by unfold v; linarith
  have h3 : 2 * J0 < Real.log (s.v x) := by
    rw [Real.lt_log_iff_exp_lt (s.v_pos x)]; exact h2
  have := s.log_v_le_two_J D S x
  show J0 ≤ s.J D S x
  linarith

/-- `appA:lem:expansion`(i): at a global minimizer the gradient vanishes.

Status: proved. -/
theorem grad_eq_zero_of_isMinimizer (hn : 0 < n) {b : S → ℝ} (hb : s.IsMinimizer D S b) :
    s.grad D S b = 0 := by
  set h := s.grad D S b
  have hmin : IsLocalMin (fun u : ℝ ↦ s.J D S (b + u • h)) 0 :=
    Filter.Eventually.of_forall fun u ↦ by simpa using hb (b + u • h)
  have h0 := hmin.hasDerivAt_eq_zero (s.hasDerivAt_J_line D S hn b h 0)
  simp only [zero_smul, add_zero] at h0
  rw [← sqNorm_eq_dot] at h0
  exact (sqNorm_eq_zero_iff h).mp h0

/-- `appA:lem:expansion`(i): every global minimizer satisfies `{H_S + κ_S(b̂) I} b̂ = g_S`.

Status: proved. -/
theorem stationary_of_isMinimizer (hn : 0 < n) {b : S → ℝ} (hb : s.IsMinimizer D S b) :
    s.Hk D S (s.κ D S b) *ᵥ b = s.g D S := by
  have h := s.grad_eq_zero_of_isMinimizer D S hn hb
  rw [grad, smul_eq_zero] at h
  rcases h with h | h
  · exact absurd h (inv_ne_zero (s.v_pos b).ne')
  · rw [Hk_mulVec]
    rw [sub_add_eq_add_sub, sub_eq_zero] at h
    exact h

/-- `appA:lem:expansion`(ii), display `appA:eq:expansion`, for any stationary point `b̂` (in particular, by (i),
for every global minimizer): with `h = b - b̂` and `v = v(b)`,
`J_S(b) - J_S(b̂) = hᵀ{H_S + κ_S(b̂) I}h/(2v) + ½{log(v/v(b̂)) + v(b̂)/v - 1} + (v - v(b̂))²/(2nωσ²τ_β² v)`.

Status: proved. -/
theorem expansion (hn : 0 < n) {bh : S → ℝ} (hst : s.Hk D S (s.κ D S bh) *ᵥ bh = s.g D S)
    (b : S → ℝ) :
    s.J D S b - s.J D S bh =
      (b - bh) ⬝ᵥ (s.Hk D S (s.κ D S bh) *ᵥ (b - bh)) / (2 * s.v b)
      + (Real.log (s.v b / s.v bh) + s.v bh / s.v b - 1) / 2
      + (s.v b - s.v bh) ^ 2 / (2 * n * s.ω * s.σ ^ 2 * s.τβ ^ 2 * s.v b) := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hvb := s.v_pos b; have hvh := s.v_pos bh
  set h := b - bh with hh
  have hb' : bh + (1 : ℝ) • h = b := by simp [hh]
  have hv : s.v b = s.v bh + 2 * s.ω * (bh ⬝ᵥ h) + s.ω * sqNorm h := by
    have := s.v_line S bh h 1; rw [hb'] at this; rw [this]; ring
  have hr : s.r D S b = s.r D S bh + 2 * ((s.H D S *ᵥ bh - s.g D S) ⬝ᵥ h)
      + h ⬝ᵥ (s.H D S *ᵥ h) := by
    have := s.r_line D S bh h 1; rw [hb'] at this; rw [this]; ring
  have hg : s.H D S *ᵥ bh - s.g D S = -(s.κ D S bh • bh) := by
    rw [← hst, Hk_mulVec]; abel
  rw [hg, neg_dotProduct, smul_dotProduct, smul_eq_mul] at hr
  rw [quad_Hk, J_eq, J_eq, sqNorm_eq_v s S b, sqNorm_eq_v s S bh, hr, Real.log_div hvb.ne' hvh.ne']
  rw [hv]
  have hv' : 0 < s.v bh + 2 * s.ω * (bh ⬝ᵥ h) + s.ω * sqNorm h := hv ▸ hvb
  unfold κ
  field_simp
  ring

/-- `appA:lem:expansion`(ii) in the paper's form: about a global minimizer `b̂`, `J_S(b) - min J_S` equals the
right side of `appA:eq:expansion`.

Status: proved. -/
theorem expansion_min (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh) (b : S → ℝ) :
    s.J D S b - s.minJ D S =
      (b - bh) ⬝ᵥ (s.Hk D S (s.κ D S bh) *ᵥ (b - bh)) / (2 * s.v b)
      + (Real.log (s.v b / s.v bh) + s.v bh / s.v b - 1) / 2
      + (s.v b - s.v bh) ^ 2 / (2 * n * s.ω * s.σ ^ 2 * s.τβ ^ 2 * s.v b) := by
  rw [← (s.isMinimizer_iff D S bh).mp hbh]
  exact s.expansion D S hn (s.stationary_of_isMinimizer D S hn hbh) b

/-- The last two terms of `appA:eq:expansion` are nonnegative. -/
lemma expansion_tail_nonneg {bh : S → ℝ} (b : S → ℝ) :
    0 ≤ (Real.log (s.v b / s.v bh) + s.v bh / s.v b - 1) / 2
      + (s.v b - s.v bh) ^ 2 / (2 * n * s.ω * s.σ ^ 2 * s.τβ ^ 2 * s.v b) := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hvb := s.v_pos b; have hvh := s.v_pos bh
  have h1 := log_add_inv_sub_one_nonneg (div_pos hvb hvh)
  rw [inv_div] at h1
  have h2 : 0 ≤ (s.v b - s.v bh) ^ 2 / (2 * n * s.ω * s.σ ^ 2 * s.τβ ^ 2 * s.v b) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

set_option maxHeartbeats 1000000 in
/-- `appA:lem:expansion`(iii): at a global minimizer `H_S + κ_S(b̂) I ⪰ 0`.

Status: proved. -/
theorem quad_nonneg_of_isMinimizer (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh)
    (z : S → ℝ) : 0 ≤ z ⬝ᵥ (s.Hk D S (s.κ D S bh) *ᵥ z) := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hvh := s.v_pos bh
  set A := s.Hk D S (s.κ D S bh)
  have hexp := s.expansion D S hn (s.stationary_of_isMinimizer D S hn hbh)
  -- Step 1: directions with `b̂ᵀz ≠ 0`.
  have step1 : ∀ z : S → ℝ, bh ⬝ᵥ z ≠ 0 → 0 ≤ z ⬝ᵥ (A *ᵥ z) := by
    intro z hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have hm : 0 < sqNorm z := lt_of_le_of_ne (sqNorm_nonneg z)
      (Ne.symm ((sqNorm_eq_zero_iff z).not.mpr hz0))
    set ε := -2 * (bh ⬝ᵥ z) / sqNorm z
    have hε : ε ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hz) hm.ne'
    have hvv : s.v (bh + ε • z) = s.v bh := by
      rw [v_line]
      have : 2 * s.ω * ε * (bh ⬝ᵥ z) + s.ω * ε ^ 2 * sqNorm z = 0 := by
        simp only [ε]; field_simp; ring
      linarith
    have := hexp (bh + ε • z)
    rw [hvv, add_sub_cancel_left, div_self hvh.ne', Real.log_one, sub_self] at this
    simp only [zero_add, add_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, div_one] at this
    have hmin := hbh (bh + ε • z)
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at this
    have hq : 0 ≤ ε * (ε * (z ⬝ᵥ (A *ᵥ z))) / (2 * s.v bh) := by linarith
    have : 0 ≤ ε * (ε * (z ⬝ᵥ (A *ᵥ z))) := by
      have := mul_nonneg hq (by positivity : (0 : ℝ) ≤ 2 * s.v bh)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    nlinarith [sq_pos_of_ne_zero hε]
  by_cases hz : bh ⬝ᵥ z ≠ 0
  · exact step1 z hz
  push_neg at hz
  have hq_line : ∀ t : ℝ, (z + t • bh) ⬝ᵥ (A *ᵥ (z + t • bh)) =
      z ⬝ᵥ (A *ᵥ z) + 2 * t * (bh ⬝ᵥ (A *ᵥ z)) + t ^ 2 * (bh ⬝ᵥ (A *ᵥ bh)) := by
    intro t
    have hsym : z ⬝ᵥ (A *ᵥ bh) = bh ⬝ᵥ (A *ᵥ z) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, Hk_transpose, dotProduct_comm]
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hsym]
    ring
  by_cases hb0 : bh = 0
  · -- Step 3: `b̂ = 0`.
    subst hb0
    have hv0 : s.v (0 : S → ℝ) = 1 := by simp [v, sqNorm]
    apply nonneg_of_forall_le_mul (K := 2 * (1 + s.ω * sqNorm z) *
      (s.ω ^ 2 * sqNorm z ^ 2 * (1 / 2 + 1 / (2 * n * s.ω * s.σ ^ 2 * s.τβ ^ 2))))
    intro t ht0 ht1
    have := hexp (t • z)
    have hvt : s.v (t • z) = 1 + s.ω * t ^ 2 * sqNorm z := by
      simp only [v, sqNorm_smul]; ring
    rw [hv0, sub_zero, hvt] at this
    have hmin := hbh (t • z)
    set u := 1 + s.ω * t ^ 2 * sqNorm z with hu
    have hm := sqNorm_nonneg z
    have hu1 : 1 ≤ u := by have := mul_nonneg (mul_nonneg hω.le (sq_nonneg t)) hm; linarith
    have hu0 : 0 < u := by linarith
    have hlog : Real.log (u / 1) + 1 / u - 1 ≤ (u - 1) ^ 2 := by
      rw [div_one]
      have h1 := Real.log_le_sub_one_of_pos hu0
      have h2 : 1 / u - 1 + (u - 1) = (u - 1) ^ 2 / u := by field_simp; ring
      have h3 : (u - 1) ^ 2 / u ≤ (u - 1) ^ 2 := div_le_self (sq_nonneg _) hu1
      linarith
    have hNpos : (0 : ℝ) < 2 * n * s.ω * s.σ ^ 2 * s.τβ ^ 2 := by positivity
    have hslab : (u - 1) ^ 2 / (2 * n * s.ω * s.σ ^ 2 * s.τβ ^ 2 * u)
        ≤ (u - 1) ^ 2 / (2 * n * s.ω * s.σ ^ 2 * s.τβ ^ 2) := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) hNpos
      nlinarith
    have hu1' : u - 1 = s.ω * t ^ 2 * sqNorm z := by rw [hu]; ring
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at this
    set q := z ⬝ᵥ (A *ᵥ z)
    set C' := 1 / 2 + 1 / (2 * n * s.ω * s.σ ^ 2 * s.τβ ^ 2)
    have key : 0 ≤ t * (t * q) / (2 * u) + (u - 1) ^ 2 / 2
        + (u - 1) ^ 2 / (2 * n * s.ω * s.σ ^ 2 * s.τβ ^ 2) := by
      linarith
    rw [hu1'] at key
    have e : t * (t * q) / (2 * u) + (s.ω * t ^ 2 * sqNorm z) ^ 2 / 2
        + (s.ω * t ^ 2 * sqNorm z) ^ 2 / (2 * n * s.ω * s.σ ^ 2 * s.τβ ^ 2)
        = t ^ 2 / (2 * u) * (q + 2 * u * (s.ω ^ 2 * sqNorm z ^ 2 * C') * t ^ 2) := by
      simp only [C']; field_simp; ring
    rw [e] at key
    have key2 := (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < t ^ 2 / (2 * u))).mp key
    have hu2 : u ≤ 1 + s.ω * sqNorm z := by
      have : t ^ 2 ≤ 1 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg hω.le hm)
      linarith
    have hC : 0 ≤ s.ω ^ 2 * sqNorm z ^ 2 * C' := by positivity
    have htt : t ^ 2 ≤ t := by nlinarith
    have h1 : u * t ^ 2 ≤ (1 + s.ω * sqNorm z) * t :=
      mul_le_mul hu2 htt (sq_nonneg t) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC)
    have : 2 * u * (s.ω ^ 2 * sqNorm z ^ 2 * C') * t ^ 2
        ≤ 2 * (1 + s.ω * sqNorm z) * (s.ω ^ 2 * sqNorm z ^ 2 * C') * t := by
      have e1 : 2 * u * (s.ω ^ 2 * sqNorm z ^ 2 * C') * t ^ 2
          = 2 * (s.ω ^ 2 * sqNorm z ^ 2 * C') * (u * t ^ 2) := by ring
      have e2 : 2 * (1 + s.ω * sqNorm z) * (s.ω ^ 2 * sqNorm z ^ 2 * C') * t
          = 2 * (s.ω ^ 2 * sqNorm z ^ 2 * C') * ((1 + s.ω * sqNorm z) * t) := by ring
      rw [e1, e2]; exact h2
    linarith
  · -- Step 2: `b̂ ≠ 0` and `b̂ᵀz = 0`: perturb `z` towards `b̂`.
    have hbb : 0 < bh ⬝ᵥ bh := by
      rw [← sqNorm_eq_dot]
      exact lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm ((sqNorm_eq_zero_iff bh).not.mpr hb0))
    apply nonneg_of_forall_le_mul (K := 2 * |bh ⬝ᵥ (A *ᵥ z)| + |bh ⬝ᵥ (A *ᵥ bh)|)
    intro t ht0 ht1
    have hne : bh ⬝ᵥ (z + t • bh) ≠ 0 := by
      rw [dotProduct_add, hz, dotProduct_smul, smul_eq_mul, zero_add]
      exact mul_ne_zero ht0.ne' hbb.ne'
    have h1 := step1 _ hne
    rw [hq_line] at h1
    have htt : t ^ 2 ≤ t := by nlinarith
    have h2 : 2 * t * (bh ⬝ᵥ (A *ᵥ z)) ≤ 2 * t * |bh ⬝ᵥ (A *ᵥ z)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have h3 : t ^ 2 * (bh ⬝ᵥ (A *ᵥ bh)) ≤ t * |bh ⬝ᵥ (A *ᵥ bh)| :=
      calc t ^ 2 * (bh ⬝ᵥ (A *ᵥ bh)) ≤ t ^ 2 * |bh ⬝ᵥ (A *ᵥ bh)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg t)
        _ ≤ t * |bh ⬝ᵥ (A *ᵥ bh)| := mul_le_mul_of_nonneg_right htt (abs_nonneg _)
    linarith

/-- `appA:lem:expansion`(iii): at a global minimizer `H_S + κ_S(b̂) I ⪰ 0`.

Status: proved. -/
theorem posSemidef_of_isMinimizer (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh) :
    (s.Hk D S (s.κ D S bh)).PosSemidef :=
  (posSemidef_iff_quad (s.Hk_transpose D S _)).mpr (s.quad_nonneg_of_isMinimizer D S hn hbh)

/-- `appA:lem:expansion`(iii): `g_Sᵀ b̂ = b̂ᵀ{H_S + κ_S(b̂) I} b̂ ≥ 0` at a global minimizer.

Status: proved. -/
theorem g_dot_eq_of_isMinimizer (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh) :
    s.g D S ⬝ᵥ bh = bh ⬝ᵥ (s.Hk D S (s.κ D S bh) *ᵥ bh) ∧
      0 ≤ s.g D S ⬝ᵥ bh := by
  have h := s.stationary_of_isMinimizer D S hn hbh
  refine ⟨by rw [← h, dotProduct_comm], ?_⟩
  rw [← h, dotProduct_comm]
  exact s.quad_nonneg_of_isMinimizer D S hn hbh bh

/-- `appA:lem:expansion`(iv): `v(b̂)`, `r_S(b̂)` and `κ_S(b̂)` are the same at every global minimizer.

Status: proved. -/
theorem minimizer_values_eq (hn : 0 < n) {b₁ b₂ : S → ℝ} (h₁ : s.IsMinimizer D S b₁)
    (h₂ : s.IsMinimizer D S b₂) :
    s.v b₁ = s.v b₂ ∧ s.r D S b₁ = s.r D S b₂ ∧ s.κ D S b₁ = s.κ D S b₂ := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hJ : s.J D S b₂ = s.J D S b₁ :=
    ((s.isMinimizer_iff D S b₂).mp h₂).trans ((s.isMinimizer_iff D S b₁).mp h₁).symm
  have hv : s.v b₁ = s.v b₂ := by
    by_contra hne
    have hexp := s.expansion D S hn (s.stationary_of_isMinimizer D S hn h₁) b₂
    rw [hJ, sub_self] at hexp
    have hq := s.quad_nonneg_of_isMinimizer D S hn h₁ (b₂ - b₁)
    have hv1 := s.v_pos b₁; have hv2 := s.v_pos b₂
    have hpos := log_add_inv_sub_one_pos (div_pos hv2 hv1) (by
      intro h; apply hne; field_simp at h; linarith)
    rw [inv_div] at hpos
    have : 0 ≤ (b₂ - b₁) ⬝ᵥ (s.Hk D S (s.κ D S b₁) *ᵥ (b₂ - b₁)) / (2 * s.v b₂) :=
      div_nonneg hq (by positivity)
    have : 0 ≤ (s.v b₂ - s.v b₁) ^ 2 / (2 * n * s.ω * s.σ ^ 2 * s.τβ ^ 2 * s.v b₂) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hr : s.r D S b₁ = s.r D S b₂ := by
    have e1 := s.J_eq D S b₁; have e2 := s.J_eq D S b₂
    rw [sqNorm_eq_v s S b₁] at e1; rw [sqNorm_eq_v s S b₂] at e2
    have hv1 := s.v_pos b₁
    rw [← hv] at e2
    have : s.r D S b₁ / (2 * s.v b₁) = s.r D S b₂ / (2 * s.v b₁) := by linarith
    field_simp at this
    linarith
  exact ⟨hv, hr, by simp only [κ, hv, hr]⟩

/-- `appA:lem:expansion`(iv): if `H_S + κ_S(b̂) I ≻ 0`, the global minimizer is unique and equals
`{H_S + κ_S(b̂) I}⁻¹ g_S`.

Status: proved. -/
theorem minimizer_unique (hn : 0 < n) {b₁ : S → ℝ} (h₁ : s.IsMinimizer D S b₁)
    (hpd : (s.Hk D S (s.κ D S b₁)).PosDef) :
    (∀ b₂, s.IsMinimizer D S b₂ → b₂ = b₁) ∧ b₁ = (s.Hk D S (s.κ D S b₁))⁻¹ *ᵥ s.g D S := by
  have hst := s.stationary_of_isMinimizer D S hn h₁
  have hdet : IsUnit (s.Hk D S (s.κ D S b₁)).det :=
    (isUnit_iff_isUnit_det _).mp (Matrix.PosDef.isUnit hpd)
  have hsol : b₁ = (s.Hk D S (s.κ D S b₁))⁻¹ *ᵥ s.g D S := by
    rw [← hst, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  refine ⟨fun b₂ h₂ ↦ ?_, hsol⟩
  have hst2 := s.stationary_of_isMinimizer D S hn h₂
  rw [(s.minimizer_values_eq D S hn h₁ h₂).2.2.symm] at hst2
  rw [hsol, ← hst2, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

end Scales

end BayesEIVR
