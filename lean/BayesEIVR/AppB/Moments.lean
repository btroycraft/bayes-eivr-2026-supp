import BayesEIVR.AppB.Quad
import BayesEIVR.AppB.Nets

/-!
# Simultaneous concentration of the sufficient statistics

Paper: Appendix B, Theorem `appB:thm:moments` (Simultaneous concentration of the sufficient
statistics), displays `appB:eq:d` and `appB:eq:moments`; the class `𝒰` of Section 4.

`𝒰 = {U ⊇ S₀ : |U \ S₀| ≤ s̄}` is `Truth.calU θ sbar`. For a support `T`, the diagonal of
`P_T = diag(1, ω^{-1/2} I)` is `Pdiag` on the extended coordinates `Option T` (`none` the first
coordinate, as in `AppB/Quad.lean`), and `K_T = P_T V_T P_T` is `K θ D T`. The tolerance
`e_k(x)` of `appB:eq:d` is `tol θ κ B x k`, with `u = 4{|S₀| + x + k log(e(p - |S₀|))}`
(`Truth.uval`). The operator norm is `opNormSym`.

The event of the theorem is the complement of a set `A` with `noiseLaw A ≤ 72 e^{-x}`; `A` is the
measurable hull (`toMeasurable`) of the finite union, over `U ∈ 𝒰` and over the points `w` of a
`¼`-net of the unit sphere of `ℝ^{1+|U|}`, of the events `|wᵀK_U w| > 2√2 M(θ + θ²)`. The absolute
constant is `C = 72` (the paper's `36 e^{-4x} ∑_k 2^{-k}`).
-/

open MeasureTheory Matrix

namespace BayesEIVR

/-! ### Principal submatrices -/

section Submatrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The operator norm of a principal submatrix is at most that of the matrix.

Status: proved. -/
theorem opNormSym_submatrix_le (M : Matrix κ κ ℝ) {e : ι → κ} (he : Function.Injective e) :
    opNormSym (M.submatrix e e) ≤ opNormSym M := by
  classical
  refine Real.iSup_le (fun x ↦ ?_) (opNormSym_nonneg M)
  set x' : κ → ℝ := Function.extend e x.1 0
  have hx' : ∀ a, x' (e a) = x.1 a := fun a ↦ he.extend_apply _ _ a
  have hx0 : ∀ b ∉ Set.range e, x' b = 0 := fun b hb ↦ by
    simp only [x', Function.extend_apply' _ _ _ (by simpa using hb), Pi.zero_apply]
  have hsq : sqNorm x' = 1 := by
    rw [← x.2]
    unfold sqNorm
    exact (Fintype.sum_of_injective e he _ _ (fun b hb ↦ by simp [hx0 b hb])
      (fun a ↦ by simp [hx'])).symm
  have hq : x' ⬝ᵥ (M *ᵥ x') = x.1 ⬝ᵥ (M.submatrix e e *ᵥ x.1) := by
    have hin : ∀ b, (M *ᵥ x') b = ∑ a, M b (e a) * x.1 a := fun b ↦
      (Fintype.sum_of_injective e he _ _ (fun c hc ↦ by simp [hx0 c hc])
        (fun a ↦ by simp [hx'])).symm
    simp only [dotProduct, hin]
    refine (Fintype.sum_of_injective e he _ _ (fun b hb ↦ by simp [hx0 b hb])
      (fun a ↦ by simp [hx', mulVec, dotProduct])).symm
  rw [← hq]
  exact abs_quad_unit_le_opNormSym M hsq

/-- `‖c M‖_op = c ‖M‖_op` for `c ≥ 0`.

Status: proved. -/
theorem opNormSym_smul {c : ℝ} (hc : 0 ≤ c) (M : Matrix ι ι ℝ) :
    opNormSym (c • M) = c * opNormSym M := by
  unfold opNormSym
  rw [Real.mul_iSup_of_nonneg hc]
  congr 1; ext x
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg hc]

end Submatrix

/-! ### The class `𝒰`, the matrices `K_T` and the tolerance -/

namespace Truth

variable {n p : ℕ}

/-- The class `𝒰 = {U ⊇ S₀ : |U \ S₀| ≤ s̄}` of supersets of the true support. -/
noncomputable def calU (θ : Truth n p) (sbar : ℕ) : Finset (Finset (Fin p)) :=
  Finset.univ.filter fun U ↦ θ.supp ⊆ U ∧ (U \ θ.supp).card ≤ sbar

/-- Membership in `𝒰`. -/
lemma mem_calU {θ : Truth n p} {sbar : ℕ} {U : Finset (Fin p)} :
    U ∈ θ.calU sbar ↔ θ.supp ⊆ U ∧ (U \ θ.supp).card ≤ sbar := by
  simp [calU]

/-- The level `u = 4{|S₀| + x + k log(e(p - |S₀|))}` of `appB:eq:d`. -/
noncomputable def uval (θ : Truth n p) (x : ℝ) (k : ℕ) : ℝ :=
  4 * (θ.supp.card + x + k * Real.log (Real.exp 1 * (p - θ.supp.card)))

end Truth

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- The diagonal of `P_T = diag(1, ω^{-1/2} I_{|T|})`. -/
noncomputable def Pdiag {T : Finset (Fin p)} : Option T → ℝ
  | none => 1
  | some _ => (√s.ω)⁻¹

/-- `K_T = P_T V_T P_T` (Theorem `appB:thm:moments`). -/
noncomputable def K (D : Data n p) (T : Finset (Fin p)) : Matrix (Option T) (Option T) ℝ :=
  fun i j ↦ s.Pdiag i * s.V θ D T i j * s.Pdiag j

/-- The tolerance `e_k(x) = 12{1 + (τ_x² + κ)^{1/2}(B + τ_z^{-1})}{(u/n)^{1/2} + u/n}` of
`appB:eq:d`. -/
noncomputable def tol (κ B x : ℝ) (k : ℕ) : ℝ :=
  12 * (1 + √(s.τx ^ 2 + κ) * (B + s.τz⁻¹)) * (√(θ.uval x k / n) + θ.uval x k / n)

/-- `K_T` is symmetric. -/
lemma K_transpose (hn : 0 < n) (D : Data n p) (T : Finset (Fin p)) :
    (s.K θ D T)ᵀ = s.K θ D T := by
  ext i j
  have h := congrFun (congrFun (s.V_transpose θ hn D T) i) j
  simp only [transpose_apply] at h
  simp only [transpose_apply, K, h]
  ring

/-- `wᵀ K_T w = (P_T w)ᵀ V_T (P_T w)`. -/
lemma quad_K (D : Data n p) (T : Finset (Fin p)) (w : Option T → ℝ) :
    w ⬝ᵥ (s.K θ D T *ᵥ w) = (fun i ↦ s.Pdiag i * w i) ⬝ᵥ
      (s.V θ D T *ᵥ fun i ↦ s.Pdiag i * w i) := by
  simp only [dotProduct, mulVec, K, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- For `T ⊆ U`, `K_T` is the principal submatrix of `K_U` on the coordinates of `T`. -/
lemma K_eq_submatrix (D : Data n p) {T U : Finset (Fin p)} (hTU : T ⊆ U) :
    s.K θ D T = (s.K θ D U).submatrix (Option.map (Set.inclusion hTU))
      (Option.map (Set.inclusion hTU)) := by
  ext i j
  rcases i with _ | i <;> rcases j with _ | j <;> rfl

/-- `‖K_T‖_op ≤ ‖K_U‖_op` for `T ⊆ U`.

Status: proved. -/
theorem opNormSym_K_le (D : Data n p) {T U : Finset (Fin p)} (hTU : T ⊆ U) :
    opNormSym (s.K θ D T) ≤ opNormSym (s.K θ D U) := by
  rw [s.K_eq_submatrix θ D hTU]
  exact opNormSym_submatrix_le _ (Option.map_injective (Set.inclusion_injective hTU))

/-- The three blocks of `K_T`, namely `‖Y‖²/(nσ²) - E₀[‖Y‖²/(nσ²)]`, `-ω^{-1/2}(g_T - E₀[g_T])` and
`ω^{-1}(H_T - E₀[H_T])`, are bounded in absolute value, Euclidean norm and operator norm by
`‖K_T‖_op` (the means are `appB:eq:means`: `E0_sqNorm_Y`, `E0_g`, `E0_H`).

Status: proved. -/
theorem blocks_le_opNormSym_K (hn : 0 < n) (D : Data n p) (T : Finset (Fin p)) :
    |sqNorm D.Y / (n * s.σ ^ 2) - (1 + θ.β0 ⬝ᵥ (θ.G s *ᵥ θ.β0))| ≤ opNormSym (s.K θ D T) ∧
    (√s.ω)⁻¹ * √(sqNorm (s.g D T - s.popg θ T)) ≤ opNormSym (s.K θ D T) ∧
    s.ω⁻¹ * opNormSym (s.H D T - s.popH θ T) ≤ opNormSym (s.K θ D T) := by
  classical
  have hω := s.ω_pos
  have hsω : 0 < √s.ω := Real.sqrt_pos.2 hω
  have hV := s.V_eq θ hn D T
  have hK0 := opNormSym_nonneg (s.K θ D T)
  set e : Option T → ℝ := Pi.single none 1
  have he : sqNorm e = 1 := by simp [e, sqNorm, Pi.single_apply]
  refine ⟨?_, ?_, ?_⟩
  · have h := abs_quad_unit_le_opNormSym (s.K θ D T) he
    have hq : e ⬝ᵥ (s.K θ D T *ᵥ e) = s.K θ D T none none := by
      simp [e, dotProduct, mulVec, Pi.single_apply]
    rwa [hq, K, hV, blockM_none_none, Pdiag, one_mul, mul_one] at h
  · set d := s.g D T - s.popg θ T
    set v : T → ℝ := (-(√s.ω)⁻¹) • d
    set y : Option T → ℝ := fun i ↦ i.elim 0 v
    have hKv : ∀ j, s.K θ D T none (some j) = v j := by
      intro j; simp [K, hV, Pdiag, v, mul_comm]
    have hq : e ⬝ᵥ (s.K θ D T *ᵥ y) = sqNorm v := by
      simp [e, dotProduct, mulVec, Pi.single_apply, Fintype.sum_option, y, hKv, sqNorm, sq]
    have hy : sqNorm y = sqNorm v := by simp [sqNorm, Fintype.sum_option, y]
    have h := abs_bilin_le_opNormSym (s.K_transpose θ hn D T) e y
    rw [hq, he, hy, Real.sqrt_one, mul_one, abs_of_nonneg (sqNorm_nonneg v)] at h
    have hv : √(sqNorm v) = (√s.ω)⁻¹ * √(sqNorm d) := by
      rw [sqNorm_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_neg,
        abs_of_pos (inv_pos.2 hsω)]
    rw [← hv]
    set r := √(sqNorm v)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : sqNorm v = r ^ 2 := (Real.sq_sqrt (sqNorm_nonneg v)).symm
    rw [hr2] at h
    nlinarith
  · have hsub : (s.K θ D T).submatrix some some = s.ω⁻¹ • (s.H D T - s.popH θ T) := by
      ext j k
      simp only [submatrix_apply, K, hV, blockM_some_some, Pdiag, Matrix.smul_apply,
        smul_eq_mul]
      rw [show (√s.ω)⁻¹ * (s.H D T - s.popH θ T) j k * (√s.ω)⁻¹ =
        ((√s.ω) * (√s.ω))⁻¹ * (s.H D T - s.popH θ T) j k by rw [mul_inv]; ring,
        Real.mul_self_sqrt hω.le]
    have h := opNormSym_submatrix_le (s.K θ D T) (Option.some_injective T)
    rwa [hsub, opNormSym_smul (inv_nonneg.2 hω.le)] at h

/-- `α ω^{-1/2} = α^{1/2}/τ_z ≤ τ_z^{-1}`. -/
lemma α_mul_inv_sqrt_ω_le : s.α * (√s.ω)⁻¹ ≤ s.τz⁻¹ := by
  have hω := s.ω_pos
  have hsω : 0 < √s.ω := Real.sqrt_pos.2 hω
  have hz := s.τz_pos
  have hα := s.α_pos
  have key : s.α * s.τz ≤ √s.ω := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ s.α * s.τz)]
    refine Real.sqrt_le_sqrt ?_
    have h := s.identities.2.1
    have h1 := s.α_lt_one
    nlinarith
  rw [← div_eq_mul_inv, div_le_iff₀ hsω, inv_mul_eq_div, le_div_iff₀ hz]
  exact key

/-- One point of the net (proof of Theorem `appB:thm:moments`): for `U ⊇ S₀` satisfying the upper
bound of `D1`, `‖β₀‖ ≤ B`, a unit `w ∈ ℝ^{1+|U|}` and `u > 0`, outside probability `4e^{-u}`,
`|wᵀK_U w| ≤ 2√2 M(θ + θ²)` with `θ = (u/n)^{1/2}` and `M = 1 + (τ_x² + κ)^{1/2}(B + τ_z^{-1})`.
This is Lemma `appB:lem:quad` at level `u` for `y = P_U w`, with `ℓ_y ≤ 1` and
`m_y ≤ B + τ_z^{-1}`.

Status: proved. -/
theorem net_point_bound (hn : 0 < n) {U : Finset (Fin p)} (hU : θ.supp ⊆ U) {κ B : ℝ}
    (hD1 : ∀ x : Fin p → ℝ, (∀ j ∉ U, x j = 0) →
      x ⬝ᵥ (θ.G s *ᵥ x) ≤ (s.τx ^ 2 + κ) * sqNorm x)
    (hB : √(sqNorm θ.β0) ≤ B) {w : Option U → ℝ} (hw : sqNorm w = 1) {u : ℝ} (hu : 0 < u) :
    noiseLaw n p {ω | 2 * √2 * (1 + √(s.τx ^ 2 + κ) * (B + s.τz⁻¹)) * (√(u / n) + u / n) <
        |w ⬝ᵥ (s.K θ (s.data θ ω) U *ᵥ w)|} ≤ ENNReal.ofReal (4 * Real.exp (-u)) := by
  have hω := s.ω_pos
  have hsω : 0 < √s.ω := Real.sqrt_pos.2 hω
  have hα := s.α_pos
  have hα1 := s.α_lt_one
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set y : Option U → ℝ := fun i ↦ s.Pdiag i * w i
  have hy0 : y none = w none := by simp [y, Pdiag]
  have hyt : ytail y = (√s.ω)⁻¹ • ytail w := by
    funext j; simp [y, ytail, Pdiag]
  have hwsplit : w none ^ 2 + sqNorm (ytail w) = 1 := by
    rw [← hw]; simp [sqNorm, Fintype.sum_option, ytail]
  have hwt := sqNorm_nonneg (ytail w)
  have hw0 : |w none| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  -- `ℓ_y ≤ 1`
  have hell : s.ell y ≤ 1 := by
    rw [ell, hy0, hyt, sqNorm_smul, inv_pow, Real.sq_sqrt hω.le]
    refine Real.sqrt_le_one.mpr ?_
    rw [show s.α * s.ω * (s.ω⁻¹ * sqNorm (ytail w)) = s.α * sqNorm (ytail w) by
      field_simp]
    nlinarith
  have hell0 : 0 ≤ s.ell y := Real.sqrt_nonneg _
  -- `m_y ≤ B + τ_z^{-1}`
  have hmis : s.mis θ U y ≤ B + s.τz⁻¹ := by
    rw [mis, hy0, hyt, smul_smul]
    refine (sqrt_sqNorm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [sqNorm_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
        sqNorm_restr fun j hj ↦ θ.β0_eq_zero_of_not_mem fun h ↦ hj (hU h)]
      calc |w none| * √(sqNorm θ.β0) ≤ 1 * B :=
            mul_le_mul hw0 hB (Real.sqrt_nonneg _) zero_le_one
        _ = B := one_mul B
    · rw [sqNorm_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
        abs_of_pos (by positivity)]
      have h1 : √(sqNorm (ytail w)) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg (w none)])
      calc s.α * (√s.ω)⁻¹ * √(sqNorm (ytail w)) ≤ s.α * (√s.ω)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ s.τz⁻¹ := by rw [mul_one]; exact s.α_mul_inv_sqrt_ω_le
  have hmis0 : 0 ≤ s.mis θ U y := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  -- the bound of Lemma `appB:lem:quad` is at most `2√2 M (θ + θ²)`
  set θu := √(u / n)
  have hθ : 0 ≤ θu := Real.sqrt_nonneg _
  have hθ2 : u / n = θu ^ 2 := (Real.sq_sqrt (by positivity)).symm
  set a := √(s.τx ^ 2 + κ) * (B + s.τz⁻¹)
  have ha : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) (by have := s.τz_pos; positivity)
  have hs2 : √(2 * (s.τx ^ 2 + κ)) = √2 * √(s.τx ^ 2 + κ) := Real.sqrt_mul (by norm_num) _
  have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have hbnd : 2 * s.ell y * s.mis θ U y * √(2 * (s.τx ^ 2 + κ)) * √(u / n)
      + s.ell y ^ 2 * (2 * √(u / n) + 2 * u / n) ≤
      2 * √2 * (1 + a) * (√(u / n) + u / n) := by
    rw [hs2, mul_div_assoc, hθ2, Real.sqrt_sq hθ]
    have e1 : 2 * s.ell y * s.mis θ U y * (√2 * √(s.τx ^ 2 + κ)) * θu ≤
        2 * 1 * (B + s.τz⁻¹) * (√2 * √(s.τx ^ 2 + κ)) * θu := by
      gcongr
    have e2 : s.ell y ^ 2 * (2 * θu + 2 * θu ^ 2) ≤ 1 * (2 * θu + 2 * θu ^ 2) := by
      gcongr
      calc s.ell y ^ 2 ≤ 1 ^ 2 := by gcongr
        _ = 1 := one_pow 2
    have e3 : 2 * 1 * (B + s.τz⁻¹) * (√2 * √(s.τx ^ 2 + κ)) * θu = 2 * √2 * a * θu := by
      simp only [a]; ring
    have key : 2 * √2 * a * θu + 1 * (2 * θu + 2 * θu ^ 2) ≤
        2 * √2 * (1 + a) * (θu + θu ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 h2) hθ, mul_nonneg (sub_nonneg.2 h2) (sq_nonneg θu),
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) ha) (sq_nonneg θu)]
    linarith
  refine (measure_mono fun ω hω ↦ ?_).trans (s.quad_concentration θ hn hU hD1 y hu)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [s.quad_K θ] at hω
  exact lt_of_le_of_lt hbnd hω

end Scales

/-! ### The union bound -/

namespace Truth

variable {n p : ℕ}

/-- `18 ≤ e⁴`. -/
private lemma eighteen_le_exp_four : (18 : ℝ) ≤ Real.exp 4 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
    (by linarith : (2.7 : ℝ) ≤ Real.exp 1) 4
  nlinarith

/-- One term of the union bound, in the size `k = |U \ S₀|` of the added set:
`C(N, k) 9^{|S₀|+k+1} 4 e^{-u} ≤ 36 e^{-4x} 2^{-k}`, `N = p - |S₀| ≥ 1`. -/
private lemma term_le (θ : Truth n p) (hp : θ.supp.card < p) (x : ℝ) (k : ℕ) :
    ((p - θ.supp.card).choose k : ℝ) * ((9 : ℝ) ^ (θ.supp.card + k + 1) *
      (4 * Real.exp (-θ.uval x k))) ≤ 36 * Real.exp (-(4 * x)) * (1 / 2) ^ k := by
  set s0 := θ.supp.card
  set N := p - s0
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNr : ((p : ℝ) - s0) = N := by
    rw [Nat.cast_sub hp.le]
  set L := Real.log (Real.exp 1 * N)
  have heN : 0 < Real.exp 1 * N := by positivity
  have hL : Real.exp L = Real.exp 1 * N := Real.exp_log heN
  have hL1 : 1 ≤ L := by
    rw [Real.le_log_iff_exp_le heN]
    nlinarith [Real.exp_pos 1]
  have hu : Real.exp (-θ.uval x k) =
      Real.exp (-(4 * x)) * Real.exp (-4) ^ s0 * Real.exp (-(4 * L)) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, uval, hNr]
    congr 1; ring
  -- `9 e^{-4} ≤ 1` and `9 N e^{-4L} ≤ 1/2`
  have h9 : 9 * Real.exp (-4) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [eighteen_le_exp_four]
  have h9L : N * (9 * Real.exp (-(4 * L))) ≤ 1 / 2 := by
    have h4L : Real.exp (4 * L) = (Real.exp 1 * N) ^ 4 := by
      rw [show 4 * L = ((4 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul, hL]
    have hN4 : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
      calc (N : ℝ) = N ^ 1 := (pow_one _).symm
        _ ≤ N ^ 4 := pow_le_pow_right₀ hN (by norm_num)
    have he4 : Real.exp 1 ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, h4L, mul_pow, he4]
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [eighteen_le_exp_four]
  have hc : ((N.choose k : ℕ) : ℝ) ≤ (N : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow N k
  have e0 : 0 ≤ Real.exp (-4) := (Real.exp_pos _).le
  have eL : 0 ≤ Real.exp (-(4 * L)) := (Real.exp_pos _).le
  rw [hu]
  calc ((N.choose k : ℕ) : ℝ) * ((9 : ℝ) ^ (s0 + k + 1) * (4 * (Real.exp (-(4 * x)) *
        Real.exp (-4) ^ s0 * Real.exp (-(4 * L)) ^ k)))
      = 36 * Real.exp (-(4 * x)) * (9 * Real.exp (-4)) ^ s0 *
          (((N.choose k : ℕ) : ℝ) * (9 * Real.exp (-(4 * L))) ^ k) := by ring
    _ ≤ 36 * Real.exp (-(4 * x)) * 1 * ((N : ℝ) ^ k * (9 * Real.exp (-(4 * L))) ^ k) := by
        gcongr
        exact pow_le_one₀ (by positivity) h9
    _ = 36 * Real.exp (-(4 * x)) * (N * (9 * Real.exp (-(4 * L)))) ^ k := by ring
    _ ≤ 36 * Real.exp (-(4 * x)) * (1 / 2) ^ k := by gcongr

/-- The union bound of Theorem `appB:thm:moments`: summing `9^{|U|+1} 4 e^{-u}` over `U ∈ 𝒰`, with
`u` at `k = |U \ S₀|`, gives at most `72 e^{-x}`. There are `C(p - |S₀|, k) ≤ (p - |S₀|)^k` sets
`U ∈ 𝒰` with `k` added variables.

Status: proved. -/
theorem union_sum_le (θ : Truth n p) (hp : θ.supp.card < p) {x : ℝ} (hx : 0 ≤ x) (sbar : ℕ) :
    ∑ U ∈ θ.calU sbar, (9 : ℝ) ^ (U.card + 1) * (4 * Real.exp (-θ.uval x (U \ θ.supp).card)) ≤
      72 * Real.exp (-x) := by
  classical
  set s0 := θ.supp.card
  set f : ℕ → ℝ := fun k ↦ (9 : ℝ) ^ (s0 + k + 1) * (4 * Real.exp (-θ.uval x k))
  have hf0 : ∀ k, 0 ≤ f k := fun k ↦ by positivity
  have hcard : ∀ U ∈ θ.calU sbar, U.card = s0 + (U \ θ.supp).card := by
    intro U hU
    have := Finset.card_sdiff_add_card_eq_card (mem_calU.1 hU).1
    omega
  have h1 : ∑ U ∈ θ.calU sbar, (9 : ℝ) ^ (U.card + 1) *
      (4 * Real.exp (-θ.uval x (U \ θ.supp).card)) =
      ∑ U ∈ θ.calU sbar, f (U \ θ.supp).card :=
    Finset.sum_congr rfl fun U hU ↦ by simp only [f, hcard U hU]
  have hinj : Set.InjOn (fun U : Finset (Fin p) ↦ U \ θ.supp) (θ.calU sbar) := by
    intro U hU V hV h
    have hU' := (mem_calU.1 hU).1
    have hV' := (mem_calU.1 hV).1
    simp only at h
    rw [← Finset.sdiff_union_of_subset hU', ← Finset.sdiff_union_of_subset hV', h]
  have h2 : ∑ U ∈ θ.calU sbar, f (U \ θ.supp).card =
      ∑ A ∈ (θ.calU sbar).image (fun U ↦ U \ θ.supp), f A.card :=
    (Finset.sum_image (f := fun A : Finset (Fin p) ↦ f A.card) hinj).symm
  have hsub : (θ.calU sbar).image (fun U ↦ U \ θ.supp) ⊆ (Finset.univ \ θ.supp).powerset := by
    intro A hA
    obtain ⟨U, -, rfl⟩ := Finset.mem_image.1 hA
    exact Finset.mem_powerset.2 (Finset.sdiff_subset_sdiff (Finset.subset_univ U) le_rfl)
  have h3 : ∑ A ∈ (θ.calU sbar).image (fun U ↦ U \ θ.supp), f A.card ≤
      ∑ A ∈ (Finset.univ \ θ.supp).powerset, f A.card :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun A _ _ ↦ hf0 _
  have hN : (Finset.univ \ θ.supp).card = p - s0 := by
    rw [Finset.card_univ_sdiff, Fintype.card_fin]
  rw [h1, h2]
  refine h3.trans ?_
  rw [Finset.sum_powerset_apply_card, hN]
  calc ∑ m ∈ Finset.range (p - s0 + 1), (p - s0).choose m • f m
      ≤ ∑ m ∈ Finset.range (p - s0 + 1), 36 * Real.exp (-(4 * x)) * (1 / 2) ^ m := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [nsmul_eq_mul]
        exact term_le θ hp x m
    _ = 36 * Real.exp (-(4 * x)) * ∑ m ∈ Finset.range (p - s0 + 1), (1 / 2 : ℝ) ^ m := by
        rw [Finset.mul_sum]
    _ ≤ 36 * Real.exp (-(4 * x)) * 2 := by
        gcongr; exact sum_geometric_two_le _
    _ ≤ 72 * Real.exp (-x) := by
        have : Real.exp (-(4 * x)) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
        linarith

end Truth

/-! ### Theorem `appB:thm:moments` -/

/-- A `¼`-net of the unit sphere of `ℝ^{1+|U|}` (Lemma `appB:lem:nets`), chosen once for each
`U`. -/
noncomputable def sphereNet {p : ℕ} (U : Finset (Fin p)) : Finset (Option U → ℝ) :=
  Classical.choose (exists_net (ι := Option U) (by norm_num : (0 : ℝ) < 1 / 4))

/-- `sphereNet U` is a `¼`-net with at most `(1 + 2/(1/4))^{1+|U|} = 9^{1+|U|}` points. -/
lemma sphereNet_spec {p : ℕ} (U : Finset (Fin p)) :
    IsNet (1 / 4) (sphereNet U) ∧ ((sphereNet U).card : ℝ) ≤ 9 ^ (U.card + 1) := by
  obtain ⟨h1, h2⟩ :=
    Classical.choose_spec (exists_net (ι := Option U) (by norm_num : (0 : ℝ) < 1 / 4))
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [Fintype.card_option, Fintype.card_coe]; norm_num

/-- `u > 0` for `x > 0`, since `p - |S₀| ≥ 1`. -/
lemma Truth.uval_pos {n p : ℕ} (θ : Truth n p) (hp : θ.supp.card < p) {x : ℝ} (hx : 0 < x)
    (k : ℕ) : 0 < θ.uval x k := by
  have hN : (1 : ℝ) ≤ (p : ℝ) - θ.supp.card := by
    have : (θ.supp.card : ℝ) + 1 ≤ p := by exact_mod_cast hp
    linarith
  have hL : 0 ≤ Real.log (Real.exp 1 * (p - θ.supp.card)) :=
    Real.log_nonneg (by nlinarith [Real.add_one_le_exp (1 : ℝ)])
  unfold Truth.uval
  positivity

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- Theorem `appB:thm:moments` (Simultaneous concentration of the sufficient statistics). Assume
`n ≥ 1` and `|S₀| < p` (from `A1`), `‖β₀‖ ≤ B` (`C1`) and the upper bound of `D1` for every
`U ∈ 𝒰`. For `x ≥ 1` there is a measurable set `A` of noise values with
`P(A) ≤ C e^{-x}`, `C = 72`, such that outside `A`, simultaneously for every `U ∈ 𝒰`, with
`k = |U \ S₀|`, and every `T ⊆ U`: `‖K_T‖_op ≤ e_k(x)`, and the three blocks
`|‖Y‖²/(nσ²) - E₀[‖Y‖²/(nσ²)]|`, `ω^{-1/2}‖g_T - E₀[g_T]‖` and `ω^{-1}‖H_T - E₀[H_T]‖_op` are at
most `e_k(x)` (`T = U` is `appB:eq:moments`; the means are those of `appB:eq:means`).

Proof as in the paper: `net_point_bound` at each point of a `¼`-net (`sphereNet`), the union bound
`union_sum_le`, and `‖K_U‖_op ≤ 2 max_𝒩 |wᵀK_U w| ≤ 4√2 M(θ + θ²) ≤ e_k(x)`
(`opNormSym_le_two_mul_sup'`); `K_T` is a principal submatrix of `K_U` (`opNormSym_K_le`).

Status: proved. -/
theorem moments (hn : 0 < n) (hp : θ.supp.card < p) {sbar : ℕ} {κ B x : ℝ} (hx : 1 ≤ x)
    (hB : √(sqNorm θ.β0) ≤ B)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v) :
    ∃ A : Set (Noise n p), MeasurableSet A ∧
      noiseLaw n p A ≤ ENNReal.ofReal (72 * Real.exp (-x)) ∧
      ∀ ω ∉ A, ∀ U ∈ θ.calU sbar, ∀ T ⊆ U,
        opNormSym (s.K θ (s.data θ ω) T) ≤ s.tol θ κ B x (U \ θ.supp).card ∧
        |sqNorm (s.data θ ω).Y / (n * s.σ ^ 2) - (1 + θ.β0 ⬝ᵥ (θ.G s *ᵥ θ.β0))| ≤
          s.tol θ κ B x (U \ θ.supp).card ∧
        (√s.ω)⁻¹ * √(sqNorm (s.g (s.data θ ω) T - s.popg θ T)) ≤
          s.tol θ κ B x (U \ θ.supp).card ∧
        s.ω⁻¹ * opNormSym (s.H (s.data θ ω) T - s.popH θ T) ≤
          s.tol θ κ B x (U \ θ.supp).card := by
  set M := 1 + √(s.τx ^ 2 + κ) * (B + s.τz⁻¹)
  set thr : ℕ → ℝ := fun k ↦ 2 * √2 * M * (√(θ.uval x k / n) + θ.uval x k / n) with hthr
  set bad : Set (Noise n p) := ⋃ U ∈ θ.calU sbar, ⋃ w ∈ sphereNet U,
    {ω | thr (U \ θ.supp).card < |w ⬝ᵥ (s.K θ (s.data θ ω) U *ᵥ w)|}
  have hu : ∀ k, 0 < θ.uval x k := θ.uval_pos hp (by linarith)
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  have hM : 0 ≤ M := by have := s.τz_pos; positivity
  refine ⟨toMeasurable (noiseLaw n p) bad, measurableSet_toMeasurable _ _, ?_, ?_⟩
  · rw [measure_toMeasurable]
    have hpt : ∀ U ∈ θ.calU sbar, ∀ w ∈ sphereNet U,
        noiseLaw n p {ω | thr (U \ θ.supp).card < |w ⬝ᵥ (s.K θ (s.data θ ω) U *ᵥ w)|} ≤
          ENNReal.ofReal (4 * Real.exp (-θ.uval x (U \ θ.supp).card)) := by
      intro U hU w hw
      exact s.net_point_bound θ hn (Truth.mem_calU.1 hU).1 (hD1 U hU) hB
        ((sphereNet_spec U).1.1 w hw) (hu _)
    calc noiseLaw n p bad
        ≤ ∑ U ∈ θ.calU sbar, noiseLaw n p (⋃ w ∈ sphereNet U,
            {ω | thr (U \ θ.supp).card < |w ⬝ᵥ (s.K θ (s.data θ ω) U *ᵥ w)|}) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ U ∈ θ.calU sbar, ∑ w ∈ sphereNet U,
            ENNReal.ofReal (4 * Real.exp (-θ.uval x (U \ θ.supp).card)) :=
          Finset.sum_le_sum fun U hU ↦ (measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun w hw ↦ hpt U hU w hw)
      _ = ENNReal.ofReal (∑ U ∈ θ.calU sbar, ((sphereNet U).card : ℝ) *
            (4 * Real.exp (-θ.uval x (U \ θ.supp).card))) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun U _ ↦ by positivity]
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          conv_rhs => rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (∑ U ∈ θ.calU sbar, (9 : ℝ) ^ (U.card + 1) *
            (4 * Real.exp (-θ.uval x (U \ θ.supp).card))) :=
          ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun U _ ↦
            mul_le_mul_of_nonneg_right (sphereNet_spec U).2 (by positivity))
      _ ≤ ENNReal.ofReal (72 * Real.exp (-x)) :=
          ENNReal.ofReal_le_ofReal (θ.union_sum_le hp (by linarith) sbar)
  · intro ω hω U hU T hTU
    have hnot : ω ∉ bad := fun h ↦ hω (subset_toMeasurable _ _ h)
    set k := (U \ θ.supp).card
    have hnet := (sphereNet_spec U).1
    have hne := hnet.nonempty
    have hpt : ∀ w ∈ sphereNet U, |w ⬝ᵥ (s.K θ (s.data θ ω) U *ᵥ w)| ≤ thr k := by
      intro w hw
      by_contra h
      exact hnot (Set.mem_biUnion hU (Set.mem_biUnion hw (lt_of_not_ge h)))
    have hKU : opNormSym (s.K θ (s.data θ ω) U) ≤ 2 * thr k :=
      (opNormSym_le_two_mul_sup' (s.K_transpose θ hn _ U) hnet hne).trans
        (by gcongr; exact Finset.sup'_le hne _ hpt)
    have htol : 2 * thr k ≤ s.tol θ κ B x k := by
      have h2 : √2 ≤ 2 := by
        rw [show (2 : ℝ) = √4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      have h0 : 0 ≤ M * (√(θ.uval x k / n) + θ.uval x k / n) := by
        have := hu k; positivity
      simp only [hthr, tol]
      nlinarith
    have hKT := (s.opNormSym_K_le θ (s.data θ ω) hTU).trans (hKU.trans htol)
    obtain ⟨b1, b2, b3⟩ := s.blocks_le_opNormSym_K θ hn (s.data θ ω) T
    exact ⟨hKT, b1.trans hKT, b2.trans hKT, b3.trans hKT⟩

end Scales

end BayesEIVR
