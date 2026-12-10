import BayesEIVR.AppB.Transfer
import BayesEIVR.AppB.Orders
import BayesEIVR.AppC.Identities

/-!
# Population and empirical geometry over `𝒰`

Paper: Appendix B, the base event `𝓔₀` (defined after `appB:eq:tolerances`), subsection
`appB:sec:geometry`: the constants `λ_+` and `M₃ = c₂ + 1`, Lemma `appB:lem:population`
(Population geometry) and Theorem `appB:thm:geometry` (Empirical geometry).

- The base event is `baseEvent θ s̄ κ B x`, the explicit set of noise values at which every bound in
  the conclusion of Theorem `appB:thm:moments` holds, for every `U ∈ 𝒰` and `T ⊆ U`. Its complement
  lies in the bad set of `moments`, so `P(𝓔₀ᶜ) ≤ 72e^{-x}` without any measurability
  (`baseEvent_compl_le`), and `P(𝓔₀ᶜ) ≤ 72/n` at `x = log n`, `n ≥ 3` (`baseEvent_log_compl_le`).
  The transfer bounds `appB:eq:transfer` hold on it (`baseEvent_transfer`).
- `bhat D T` is a chosen global minimizer of `J_T` (one exists for `n ≥ 1`), for use by later
  files; `M₃ = idC2 + 1` is `M3`.
- The block `H_{A,C} = α² Z_Aᵀ Z_C/(nσ²)` of the statistic `H` is `Hblk` (`H_S = Hblk S S`).
- The theorem is proved in two layers. At a fixed `n`, the hypotheses of the paper and the
  requirements that "for all large `n`" absorbs (`e₀(x) ≤ 1`, `10ωε ≤ min{1, λ₋}`,
  `72ω^{3/2}ε ≤ 1`, `ε ≤ ½ε₀Δᵐ`, for any `ε` bounding the tolerances `e_k(x)` over `𝒰`) are the
  structure `GeoHyp`; parts (a)-(e) are `geometry_a` … `geometry_e`. Lemma `appB:lem:orders`
  (`ε_mom → 0`) shows that `GeoHyp` holds for all large `n` at `x = log n`, `ε = ε_mom`
  (`eventually_geoHyp`), which gives `geometry` and, under E1, `geometry_E1`.

Conventions and departures.
- Loewner bounds are written on `D²J_T(b)[h, h]`, operator norms are Euclidean (`OpBound`,
  `opNormRect`). The bound `‖∇²J_T(b) - ∇²E₀[J_T](b')‖_op ≤ 10ωε_mom + M₃‖b - b'‖` is stated as
  a bound on the bilinear forms and holds for all `b, b'` (the third-derivative bound of
  `E₀[J_T]` is global).
- In (a) the minimizer bound holds for every support, including `S = ∅`.
- In (c) the separation bound is stated for `‖b - β_{0,T}‖ ≥ r`, which contains the paper's
  `‖b - β_{0,T}‖ > r`.
- In (d) "`max_{j ∉ S₀} |L_j|`" is any bound `L` with `|L_j| ≤ L` for all `j ∉ S₀`; the least such
  `L` is the maximum (when `S₀ᶜ = ∅`, `A = ∅` and the term vanishes).
- `ε₀ < 1` is not used.
-/

open MeasureTheory Matrix Filter Topology

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-! ### The base event -/

/-- The base event `𝓔₀` at level `x`: the noise values at which, for every `U ∈ 𝒰` with
`k = |U \ S₀|` and every `T ⊆ U`, `‖K_T‖_op ≤ e_k(x)` and the three blocks of `K_T` are at most
`e_k(x)` (the conclusion of Theorem `appB:thm:moments`). The paper's `𝓔₀` is `x = log n`. -/
def baseEvent (sbar : ℕ) (κ B x : ℝ) : Set (Noise n p) :=
  {ω | ∀ U ∈ θ.calU sbar, ∀ T ⊆ U,
    opNormSym (s.K θ (s.data θ ω) T) ≤ s.tol θ κ B x (U \ θ.supp).card ∧
    |sqNorm (s.data θ ω).Y / (n * s.σ ^ 2) - (1 + θ.β0 ⬝ᵥ (θ.G s *ᵥ θ.β0))| ≤
      s.tol θ κ B x (U \ θ.supp).card ∧
    (√s.ω)⁻¹ * √(sqNorm (s.g (s.data θ ω) T - s.popg θ T)) ≤
      s.tol θ κ B x (U \ θ.supp).card ∧
    s.ω⁻¹ * opNormSym (s.H (s.data θ ω) T - s.popH θ T) ≤ s.tol θ κ B x (U \ θ.supp).card}

/-- `P(𝓔₀ᶜ) ≤ 72e^{-x}` under the hypotheses of `appB:thm:moments`: the complement of the base event
lies in the bad set of `moments`. No measurability of the base event is needed.

Status: proved. -/
theorem baseEvent_compl_le (hn : 0 < n) (hp : θ.supp.card < p) {sbar : ℕ} {κ B x : ℝ}
    (hx : 1 ≤ x) (hB : √(sqNorm θ.β0) ≤ B)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v) :
    noiseLaw n p (s.baseEvent θ sbar κ B x)ᶜ ≤ ENNReal.ofReal (72 * Real.exp (-x)) := by
  obtain ⟨A, -, hPA, hgood⟩ := s.moments θ hn hp hx hB hD1
  refine (measure_mono fun ω hω ↦ ?_).trans hPA
  by_contra hA
  exact hω fun U hU T hTU ↦ hgood ω hA U hU T hTU

/-- The base event of the paper, `x = log n`: for `n ≥ 3`, `P(𝓔₀ᶜ) ≤ 72/n`.

Status: proved. -/
theorem baseEvent_log_compl_le (hn : 3 ≤ n) (hp : θ.supp.card < p) {sbar : ℕ} {κ B : ℝ}
    (hB : √(sqNorm θ.β0) ≤ B)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v) :
    noiseLaw n p (s.baseEvent θ sbar κ B (Real.log n))ᶜ ≤ ENNReal.ofReal (72 / n) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h := s.baseEvent_compl_le θ (by omega) hp hx hB hD1
  rwa [Real.exp_neg, Real.exp_log (by linarith), ← div_eq_mul_inv] at h

/-- On the base event the transfer bounds `appB:eq:transfer` hold (Lemma `appB:lem:transfer`): for
every `U ∈ 𝒰` with `k = |U \ S₀|`, `T ⊆ U` and `b ∈ ℝ^T`, the value, gradient, Hessian and third
derivative of `J_T - E₀[J_T]` are at most `e_k(x)/2`, `2ω^{1/2}e_k(x)`, `10ωe_k(x)` and
`72ω^{3/2}e_k(x)`, and `|r_T(b) - E₀[r_T](b)| ≤ e_k(x) v(b)`.

Status: proved. -/
theorem baseEvent_transfer (hn : 0 < n) {sbar : ℕ} {κ B x : ℝ} {ω : Noise n p}
    (hω : ω ∈ s.baseEvent θ sbar κ B x) {U : Finset (Fin p)} (hU : U ∈ θ.calU sbar)
    {T : Finset (Fin p)} (hTU : T ⊆ U) (b : T → ℝ) :
    |s.Jdev θ (s.data θ ω) T b| ≤ s.tol θ κ B x (U \ θ.supp).card / 2 ∧
      OpBound 1 (s.Jdev θ (s.data θ ω) T) b (2 * √s.ω * s.tol θ κ B x (U \ θ.supp).card) ∧
      OpBound 2 (s.Jdev θ (s.data θ ω) T) b (10 * s.ω * s.tol θ κ B x (U \ θ.supp).card) ∧
      OpBound 3 (s.Jdev θ (s.data θ ω) T) b
        (72 * √s.ω ^ 3 * s.tol θ κ B x (U \ θ.supp).card) ∧
      |s.r (s.data θ ω) T b - s.E0 θ (fun D ↦ s.r D T b)| ≤
        s.tol θ κ B x (U \ θ.supp).card * s.v b :=
  s.transfer_of_opNorm θ hn _ T (hω U hU T hTU).1 b

/-! ### A chosen minimizer and the constant `M₃` -/

/-- A chosen global minimizer `b̂_T` of `J_T` (one exists for `n ≥ 1`, `exists_minimizer`; it is
`0` if none exists). Under the hypotheses of Theorem `appB:thm:geometry` and `T ∈ 𝒰` it is the
unique global minimizer (`geometry_c`). -/
noncomputable def bhat (D : Data n p) (T : Finset (Fin p)) : T → ℝ := by
  classical
  exact if h : ∃ b, s.IsMinimizer D T b then h.choose else 0

/-- `b̂_T` is a global minimizer of `J_T` for `n ≥ 1`.

Status: proved. -/
theorem bhat_isMinimizer (hn : 0 < n) (D : Data n p) (T : Finset (Fin p)) :
    s.IsMinimizer D T (s.bhat D T) := by
  have h := s.exists_minimizer D T hn
  unfold bhat
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The third-derivative constant `M₃ = c₂ + 1` of `appB:sec:geometry`, with `c₂ = idC2` the
constant of Theorem `appC:thm:identification`(b). -/
noncomputable def M3 (B κ : ℝ) : ℝ := s.idC2 B κ + 1


/-! ### Lemma `appB:lem:population` -/

lemma iteratedFDeriv_two_diag {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (x h : ι → ℝ) :
    iteratedFDeriv ℝ 2 f x (fun _ ↦ h) = iteratedFDeriv ℝ 2 f x ![h, h] := by
  congr 1; funext i; fin_cases i <;> rfl

lemma prod_fin_two_sqrt {ι : Type*} [Fintype ι] (h k : ι → ℝ) :
    ∏ a : Fin 2, √(sqNorm (![h, k] a)) = √(sqNorm h) * √(sqNorm k) := by
  rw [Fin.prod_univ_two]; rfl

/-- Lemma `appB:lem:population` (Population geometry), at a fixed `n ≥ 1`, under C1, D1 on `𝒰`,
the radius condition, `ε₀ > 0` and D2. (a) For `T ∈ 𝒰` and `‖b - β_{0,T}‖ ≤ r`:
`‖∇²E₀[J_T](b)‖_op ≤ λ_+ - 1` and `‖D³E₀[J_T](b)‖_op ≤ M₃ - 1`. (b) For `‖b‖ ≤ B + r`,
`E₀[r_{S₀}](b) ≤ 1 + (τ_x² + κ){B + α(B + r)}² + αω(B + r)²`. The paper states it "for all large
`n`"; its hypotheses hold at each such `n`.

Status: proved. -/
theorem population (hn : 0 < n) {sbar : ℕ} {B κ δ ε₀ r : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hr : s.RadiusCond B r) (hε : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r) :
    (∀ T ∈ θ.calU sbar, ∀ b : T → ℝ, √(sqNorm (b - restr T θ.β0)) ≤ r →
      OpBound 2 (s.popJ θ T) b (s.lamPlus B κ - 1) ∧
        OpBound 3 (s.popJ θ T) b (s.M3 B κ - 1)) ∧
    ∀ b : θ.supp → ℝ, √(sqNorm b) ≤ B + r →
      s.E0 θ (fun D ↦ s.r D θ.supp b) ≤
        1 + (s.τx ^ 2 + κ) * (B + s.α * (B + r)) ^ 2 + s.α * s.ω * (B + r) ^ 2 := by
  obtain ⟨-, ⟨hlam, hpb⟩, -⟩ := s.identification θ hn hB hκ hδ0 hδ hD1 hr hε hD2
  have hlam0 : 0 ≤ s.lamD θ B κ δ r := by
    refine le_trans ?_ hlam
    have := s.α_pos; have := s.τx_pos; have := s.ω_pos
    positivity
  refine ⟨fun T hT b hb ↦ ⟨?_, ?_⟩, fun b hb ↦ ?_⟩
  · refine opBound_two_of_diag (s.contDiff_popJ θ hn T) fun h ↦ ?_
    obtain ⟨h1, h2⟩ := (hpb T hT b hb).1 h
    rw [iteratedFDeriv_two_diag, Real.sq_sqrt (sqNorm_nonneg h), abs_le]
    have := mul_nonneg hlam0 (sqNorm_nonneg h)
    constructor <;> linarith
  · rw [M3, add_sub_cancel_right]
    exact (hpb T hT b hb).2
  · have hS : θ.supp ∈ θ.calU sbar := θ.supp_mem_calU sbar
    set x := θ.β0 - s.α • extZero b
    have hx : ∀ j ∉ θ.supp, x j = 0 := fun j hj ↦ by
      simp [x, extZero_of_not_mem b hj, θ.β0_eq_zero_of_not_mem hj]
    have hq := (hD1 _ hS x hx).2
    have hα := s.α_pos
    have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
    have hnx : √(sqNorm x) ≤ B + s.α * (B + r) := by
      refine (sqrt_sqNorm_sub_le _ _).trans (add_le_add hB ?_)
      rw [sqrt_sqNorm_smul, sqNorm_extZero, abs_of_pos hα]
      exact mul_le_mul_of_nonneg_left hb hα.le
    have hx2 := Scales.sqNorm_le_of_sqrt_le' hnx
    have hb2 := Scales.sqNorm_le_of_sqrt_le' hb
    have hτ : 0 ≤ s.τx ^ 2 + κ := by positivity
    rw [s.E0_r θ hn]
    have h1 := mul_le_mul_of_nonneg_left hx2 hτ
    have h2 := mul_le_mul_of_nonneg_left hb2 (mul_nonneg hα.le s.ω_pos.le)
    linarith

/-! ### Splitting the criterion into its mean and its deviation -/

/-- `J_T = E₀[J_T] + (J_T - E₀[J_T])`, for the derivative tensors. -/
lemma iteratedFDeriv_J_split (hn : 0 < n) (D : Data n p) (T : Finset (Fin p)) (k : ℕ)
    (b : T → ℝ) (u : Fin k → T → ℝ) :
    iteratedFDeriv ℝ k (s.J D T) b u =
      iteratedFDeriv ℝ k (s.popJ θ T) b u + iteratedFDeriv ℝ k (s.Jdev θ D T) b u := by
  have e : s.J D T = s.popJ θ T + s.Jdev θ D T := by
    funext b; simp only [Pi.add_apply, popJ, Jdev]; ring
  have h1 := s.contDiff_popJ θ hn T
  have h2 : ContDiff ℝ (⊤ : WithTop ℕ∞) (s.Jdev θ D T) := by
    rw [s.Jdev_eq θ hn D T]; exact contDiff_qf _ s
  rw [e, iteratedFDeriv_add_apply ((h1.of_le le_top).contDiffAt)
    ((h2.of_le le_top).contDiffAt)]
  rfl

/-- `J_T(b) = E₀[J_T](b) + (J_T - E₀[J_T])(b)`. -/
lemma J_eq_popJ_add_Jdev (D : Data n p) (T : Finset (Fin p)) (b : T → ℝ) :
    s.J D T b = s.popJ θ T b + s.Jdev θ D T b := by
  simp only [popJ, Jdev]; ring

/-- The mean-value bound for a second derivative tensor with a global third-derivative bound:
`|D²f(b)[h, k] - D²f(b')[h, k]| ≤ C ‖b - b'‖ ‖h‖ ‖k‖`. -/
lemma abs_iteratedFDeriv_two_sub_le {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : WithTop ℕ∞) f) {C : ℝ} (hC : ∀ x, OpBound 3 f x C)
    (b b' h k : ι → ℝ) :
    |iteratedFDeriv ℝ 2 f b ![h, k] - iteratedFDeriv ℝ 2 f b' ![h, k]| ≤
      C * √(sqNorm (b - b')) * √(sqNorm h) * √(sqNorm k) := by
  set l := b - b'
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun t : ℝ ↦ iteratedFDeriv ℝ 2 f (b' + t • l) ![h, k])
      (iteratedFDeriv ℝ 3 f (b' + t • l) (Fin.cons l ![h, k])) (Set.Icc 0 1) t :=
    fun t _ ↦ (hasDerivAt_iteratedFDeriv_line hf 2 b' l ![h, k] t).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 f (b' + t • l) (Fin.cons l ![h, k])‖ ≤
        C * √(sqNorm l) * √(sqNorm h) * √(sqNorm k) := by
    intro t _
    rw [Real.norm_eq_abs]
    refine (hC _ _).trans (le_of_eq ?_)
    have e0 : (Fin.cons l ![h, k] : Fin 3 → ι → ℝ) 0 = l := rfl
    have e1 : (Fin.cons l ![h, k] : Fin 3 → ι → ℝ) 1 = h := rfl
    have e2 : (Fin.cons l ![h, k] : Fin 3 → ι → ℝ) 2 = k := rfl
    rw [Fin.prod_univ_three, e0, e1, e2]
    ring
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hbd 1 ⟨zero_le_one, le_rfl⟩
  simp only [one_smul, zero_smul, add_zero, sub_zero, mul_one, Real.norm_eq_abs, l,
    add_sub_cancel] at this
  exact this

/-! ### Blocks of the statistic `H` -/

/-- The block `H_{A,C} = α² Z_Aᵀ Z_C/(nσ²)` of the statistic `H`; `H_S = Hblk S S`. -/
noncomputable def Hblk (D : Data n p) (A C : Finset (Fin p)) : Matrix A C ℝ :=
  (s.α ^ 2 / (n * s.σ ^ 2)) • ((D.ZS A)ᵀ * D.ZS C)

/-- `α² ZᵀZ/(nσ²)` on all of `Fin p`. -/
noncomputable def Hfull (D : Data n p) : Matrix (Fin p) (Fin p) ℝ :=
  (s.α ^ 2 / (n * s.σ ^ 2)) • (D.Zᵀ * D.Z)

lemma Hblk_eq_submatrix (D : Data n p) (A C : Finset (Fin p)) :
    s.Hblk D A C = (s.Hfull D).submatrix Subtype.val Subtype.val := by
  ext i j; simp [Hblk, Hfull, Matrix.mul_apply, Data.ZS]

lemma H_eq_Hblk (D : Data n p) (S : Finset (Fin p)) : s.H D S = s.Hblk D S S := rfl

lemma popH_eq_submatrix (U : Finset (Fin p)) :
    s.popH θ U = (s.α ^ 2 • (θ.G s + s.τz ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ))).submatrix
      Subtype.val Subtype.val := by
  ext i j
  simp only [popH, Truth.Gblk, Matrix.smul_apply, Matrix.add_apply, submatrix_apply,
    Matrix.one_apply, smul_eq_mul, Subtype.ext_iff]

/-- `xᵀ M_{A,C} y = (x, 0)ᵀ M (y, 0)`. -/
lemma dot_submatrix_mulVec (M : Matrix (Fin p) (Fin p) ℝ) {A C : Finset (Fin p)} (x : A → ℝ)
    (y : C → ℝ) :
    x ⬝ᵥ (M.submatrix Subtype.val Subtype.val *ᵥ y) = extZero x ⬝ᵥ (M *ᵥ extZero y) := by
  have e : M.submatrix Subtype.val Subtype.val *ᵥ y = restr A (M *ᵥ extZero y) :=
    funext fun i ↦ submatrix_mulVec M y i
  rw [e, extZero_dotProduct]

lemma extZero_pad' {A U : Finset (Fin p)} (hA : A ⊆ U) (x : A → ℝ) :
    extZero (pad U x) = extZero x := by
  funext j
  by_cases hj : j ∈ U
  · rw [show extZero (pad U x) j = pad U x ⟨j, hj⟩ by simp [extZero, hj], pad_apply]
  · have : j ∉ A := fun h ↦ hj (hA h)
    rw [extZero_of_not_mem _ hj, extZero_of_not_mem _ this]

/-! ### Theorem `appB:thm:geometry` at a fixed `n` -/

/-- The hypotheses of Theorem `appB:thm:geometry` at a fixed `n`, for the base event at level `x`
and a bound `ε` on the tolerances `e_k(x)` over `𝒰` (the paper's `ε_mom` at `x = log n`):
`n ≥ 1`, C1 (`‖β₀‖ ≤ B`), D1 on `𝒰` with `κ ≥ 0` and `0 ≤ δ ≤ τ_x²`, the radius condition,
`ε₀ > 0` and D2, together with the requirements that "for all large `n`" absorbs:
`e₀(x) ≤ 1`, `10ωε ≤ 1`, `10ωε ≤ λ₋`, `72ω^{3/2}ε ≤ 1` and `ε ≤ ½ε₀Δᵐ`. -/
structure GeoHyp (sbar : ℕ) (B κ δ ε₀ r x ε : ℝ) : Prop where
  hn : 0 < n
  hB : √(sqNorm θ.β0) ≤ B
  hκ : 0 ≤ κ
  hδ0 : 0 ≤ δ
  hδ : δ ≤ s.τx ^ 2
  hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
    (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
      v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v
  hr : s.RadiusCond B r
  hε : 0 < ε₀
  hD2 : s.D2 θ B κ ε₀ δ r
  htol : ∀ U ∈ θ.calU sbar, s.tol θ κ B x (U \ θ.supp).card ≤ ε
  htol0 : s.tol θ κ B x 0 ≤ 1
  h10 : 10 * s.ω * ε ≤ 1
  h10l : 10 * s.ω * ε ≤ s.lamMinus ε₀ B
  h72 : 72 * √s.ω ^ 3 * ε ≤ 1
  hsep : ε ≤ ε₀ * s.DeltaM B r / 2

variable {s θ}

/-- On the base event, `ε ≥ 0`. -/
lemma GeoHyp.eps_nonneg {sbar : ℕ} {B κ δ ε₀ r x ε : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {ω : Noise n p} (hω : ω ∈ s.baseEvent θ sbar κ B x) : 0 ≤ ε := by
  have hS := θ.supp_mem_calU sbar
  exact (opNormSym_nonneg _).trans ((hω _ hS _ (subset_refl _)).1.trans (h.htol _ hS))

/-- Theorem `appB:thm:geometry`(a) at a fixed `n`: on the base event, `‖Y‖² ≤ C_y nσ²` with
`C_y = 2 + (τ_x² + κ)B²`, and every global minimizer of `J_S`, for every support `S`, satisfies
`‖b̂_S‖² ≤ (e^{C_y} - 1)/ω`.

Status: proved. -/
theorem geometry_a {sbar : ℕ} {B κ δ ε₀ r x ε : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {ω : Noise n p} (hω : ω ∈ s.baseEvent θ sbar κ B x) :
    sqNorm (s.data θ ω).Y ≤ (2 + (s.τx ^ 2 + κ) * B ^ 2) * (n * s.σ ^ 2) ∧
      ∀ (S : Finset (Fin p)) (b : S → ℝ), s.IsMinimizer (s.data θ ω) S b →
        sqNorm b ≤ (Real.exp (2 + (s.τx ^ 2 + κ) * B ^ 2) - 1) / s.ω := by
  set D := s.data θ ω
  have hS := θ.supp_mem_calU sbar
  have hY := (hω _ hS _ (subset_refl _)).2.1
  rw [Finset.sdiff_self, Finset.card_empty] at hY
  have hq := (h.hD1 _ hS θ.β0 fun j hj ↦ θ.β0_eq_zero_of_not_mem hj).2
  have hB2 := Scales.sqNorm_le_of_sqrt_le' h.hB
  have hτ : 0 ≤ s.τx ^ 2 + κ := by have := h.hκ; positivity
  have hq' := mul_le_mul_of_nonneg_left hB2 hτ
  have hn' : (0 : ℝ) < n := by exact_mod_cast h.hn
  have hσ := s.σ_pos
  have hN : 0 < (n : ℝ) * s.σ ^ 2 := by positivity
  have hYle : sqNorm D.Y / (n * s.σ ^ 2) ≤ 2 + (s.τx ^ 2 + κ) * B ^ 2 := by
    have := (abs_le.1 hY).2; have := h.htol0; linarith
  have hYle' : sqNorm D.Y ≤ (2 + (s.τx ^ 2 + κ) * B ^ 2) * (n * s.σ ^ 2) :=
    (div_le_iff₀ hN).1 hYle
  refine ⟨hYle', fun S b hb ↦ ?_⟩
  have hJ0 : s.J D S 0 = sqNorm D.Y / (n * s.σ ^ 2) / 2 := by
    rw [J_eq, r_eq]
    simp [Scales.v, sqNorm, mulVec_zero]
  have h1 := s.log_v_le_two_J D S b
  have h2 := hb 0
  have hlog : Real.log (s.v b) ≤ 2 + (s.τx ^ 2 + κ) * B ^ 2 := by linarith
  have hv : s.v b ≤ Real.exp (2 + (s.τx ^ 2 + κ) * B ^ 2) :=
    (Real.log_le_iff_le_exp (s.v_pos b)).1 hlog
  have hω' := s.ω_pos
  rw [le_div_iff₀ hω']
  unfold Scales.v at hv
  linarith

/-- Theorem `appB:thm:geometry`(b) at a fixed `n`: on the base event, for every `T ∈ 𝒰`, every
`b` with `‖b - β_{0,T}‖ ≤ r` has `λ₋I ⪯ ∇²J_T(b) ⪯ λ_+I` and `‖D³J_T(b)‖_op ≤ M₃`; and for all
`b, b'`, `‖∇²J_T(b) - ∇²E₀[J_T](b')‖_op ≤ 10ωε + M₃‖b - b'‖` (as a bound on the bilinear forms).

Status: proved. -/
theorem geometry_b {sbar : ℕ} {B κ δ ε₀ r x ε : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {ω : Noise n p} (hω : ω ∈ s.baseEvent θ sbar κ B x) :
    ∀ T ∈ θ.calU sbar,
      (∀ b : T → ℝ, √(sqNorm (b - restr T θ.β0)) ≤ r →
        (∀ k : T → ℝ,
          s.lamMinus ε₀ B * sqNorm k ≤ iteratedFDeriv ℝ 2 (s.J (s.data θ ω) T) b ![k, k] ∧
          iteratedFDeriv ℝ 2 (s.J (s.data θ ω) T) b ![k, k] ≤ s.lamPlus B κ * sqNorm k) ∧
        OpBound 3 (s.J (s.data θ ω) T) b (s.M3 B κ)) ∧
      ∀ b b' u w : T → ℝ,
        |iteratedFDeriv ℝ 2 (s.J (s.data θ ω) T) b ![u, w] -
            iteratedFDeriv ℝ 2 (s.popJ θ T) b' ![u, w]| ≤
          (10 * s.ω * ε + s.M3 B κ * √(sqNorm (b - b'))) * √(sqNorm u) * √(sqNorm w) := by
  set D := s.data θ ω
  obtain ⟨-, ⟨hlam, hpb⟩, -⟩ :=
    s.identification θ h.hn h.hB h.hκ h.hδ0 h.hδ h.hD1 h.hr h.hε h.hD2
  have hlam2 : 2 * s.lamMinus ε₀ B ≤ s.lamD θ B κ δ r := by
    refine le_trans (le_of_eq ?_) hlam
    unfold lamMinus; field_simp; ring
  have hω0 := s.ω_pos
  have he0 := h.eps_nonneg hω
  intro T hT
  have hTsub : θ.supp ⊆ T := (Truth.mem_calU.1 hT).1
  have hT1 := h.htol T hT
  have tr := fun b ↦ s.baseEvent_transfer θ h.hn hω hT (subset_refl T) b
  have h2 : ∀ b, OpBound 2 (s.Jdev θ D T) b (10 * s.ω * ε) := fun b ↦
    (tr b).2.2.1.mono (by gcongr)
  have h3 : ∀ b, OpBound 3 (s.Jdev θ D T) b (72 * √s.ω ^ 3 * ε) := fun b ↦
    (tr b).2.2.2.1.mono (by gcongr)
  have hpop3 : ∀ b, OpBound 3 (s.popJ θ T) b (s.idC2 B κ) := fun b ↦
    s.opBound_three_popJ θ h.hn h.hB hTsub (h.hD1 T hT) h.hδ h.hκ b
  refine ⟨fun b hb ↦ ⟨fun k ↦ ?_, fun u ↦ ?_⟩, fun b b' u w ↦ ?_⟩
  · obtain ⟨p1, p2⟩ := (hpb T hT b hb).1 k
    have hd := h2 b ![k, k]
    rw [prod_fin_two_sqrt, Real.mul_self_sqrt (sqNorm_nonneg k), abs_le] at hd
    rw [s.iteratedFDeriv_J_split θ h.hn]
    have hk := sqNorm_nonneg k
    have a1 := mul_le_mul_of_nonneg_right hlam2 hk
    have a2 := mul_le_mul_of_nonneg_right h.h10l hk
    have a3 := mul_le_mul_of_nonneg_right h.h10 hk
    constructor <;> nlinarith [hd.1, hd.2]
  · rw [s.iteratedFDeriv_J_split θ h.hn, M3, add_mul]
    refine (abs_add_le _ _).trans (add_le_add (hpop3 b u) ((h3 b u).trans ?_))
    exact mul_le_mul_of_nonneg_right h.h72 (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  · have hm := abs_iteratedFDeriv_two_sub_le (s.contDiff_popJ θ h.hn T) hpop3 b b' u w
    have hd := h2 b ![u, w]
    rw [prod_fin_two_sqrt] at hd
    rw [s.iteratedFDeriv_J_split θ h.hn]
    have e : iteratedFDeriv ℝ 2 (s.popJ θ T) b ![u, w] + iteratedFDeriv ℝ 2 (s.Jdev θ D T) b ![u, w]
        - iteratedFDeriv ℝ 2 (s.popJ θ T) b' ![u, w] =
        iteratedFDeriv ℝ 2 (s.Jdev θ D T) b ![u, w] + (iteratedFDeriv ℝ 2 (s.popJ θ T) b ![u, w]
          - iteratedFDeriv ℝ 2 (s.popJ θ T) b' ![u, w]) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have hc : s.idC2 B κ ≤ s.M3 B κ := by rw [M3]; linarith
    have hpr : 0 ≤ √(sqNorm (b - b')) * √(sqNorm u) * √(sqNorm w) := by positivity
    have := mul_le_mul_of_nonneg_right hc hpr
    nlinarith

/-- Theorem `appB:thm:geometry`(c) at a fixed `n`: on the base event, for every `T ∈ 𝒰`, `J_T` has
a unique global minimizer `b̂_T = bhat`, in the open ball of radius `r` about `β_{0,T}`, so that
`‖b̂_T‖ ≤ B + r` and `v(b̂_T) ≤ 1 + ω(B + r)²`; and
`J_T(b) - J_T(b̂_T) ≥ J_T(b) - J_T(β_{0,T}) ≥ ½ε₀Δᵐ` for every `b` with `‖b - β_{0,T}‖ ≥ r`.

Status: proved. -/
theorem geometry_c {sbar : ℕ} {B κ δ ε₀ r x ε : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {ω : Noise n p} (hω : ω ∈ s.baseEvent θ sbar κ B x) :
    ∀ T ∈ θ.calU sbar,
      s.IsMinimizer (s.data θ ω) T (s.bhat (s.data θ ω) T) ∧
      (∀ b', s.IsMinimizer (s.data θ ω) T b' → b' = s.bhat (s.data θ ω) T) ∧
      √(sqNorm (s.bhat (s.data θ ω) T - restr T θ.β0)) < r ∧
      √(sqNorm (s.bhat (s.data θ ω) T)) ≤ B + r ∧
      s.v (s.bhat (s.data θ ω) T) ≤ 1 + s.ω * (B + r) ^ 2 ∧
      ∀ b : T → ℝ, r ≤ √(sqNorm (b - restr T θ.β0)) →
        s.J (s.data θ ω) T b - s.J (s.data θ ω) T (restr T θ.β0) ≤
          s.J (s.data θ ω) T b - s.J (s.data θ ω) T (s.bhat (s.data θ ω) T) ∧
        ε₀ * s.DeltaM B r / 2 ≤ s.J (s.data θ ω) T b - s.J (s.data θ ω) T (restr T θ.β0) := by
  set D := s.data θ ω
  intro T hT
  have hTsub : θ.supp ⊆ T := (Truth.mem_calU.1 hT).1
  have hT1 := h.htol T hT
  have tr := fun b ↦ (s.baseEvent_transfer θ h.hn hω hT (subset_refl T) b).1
  have hΔ : 0 < ε₀ * s.DeltaM B r := mul_pos h.hε (s.DeltaM_pos h.hr.1)
  -- separation
  have hsep : ∀ b : T → ℝ, r ≤ √(sqNorm (b - restr T θ.β0)) →
      ε₀ * s.DeltaM B r / 2 ≤ s.J D T b - s.J D T (restr T θ.β0) := by
    intro b hb
    have h1 := s.popJ_sep θ h.hn h.hB hTsub (h.hD1 T hT) h.hδ0 h.hr.1 h.hD2.1 hb
    have a1 := (abs_le.1 (tr b)).1
    have a2 := (abs_le.1 (tr (restr T θ.β0))).2
    rw [s.J_eq_popJ_add_Jdev θ D T b, s.J_eq_popJ_add_Jdev θ D T (restr T θ.β0)]
    have := h.hsep
    linarith
  -- every global minimizer lies in the open ball
  have hin : ∀ m : T → ℝ, s.IsMinimizer D T m → √(sqNorm (m - restr T θ.β0)) < r := by
    intro m hm
    by_contra hc
    push Not at hc
    have h1 := hsep m hc
    have h2 := hm (restr T θ.β0)
    linarith
  have hbm := s.bhat_isMinimizer h.hn D T
  have hbr := hin _ hbm
  -- uniqueness: strict convexity on the ball
  have huniq : ∀ m', s.IsMinimizer D T m' → m' = s.bhat D T := by
    intro m' hm'
    set m := s.bhat D T
    have hJ := s.contDiff_J D T h.hn
    have hφ := hasDerivAt_line_one hJ m (m' - m)
    have hφ' := hasDerivAt_line_two hJ m (m' - m)
    have h0 : iteratedFDeriv ℝ 1 (s.J D T) (m + (0 : ℝ) • (m' - m)) (fun _ ↦ m' - m) = 0 := by
      have hmin : IsLocalMin (fun t : ℝ ↦ s.J D T (m + t • (m' - m))) 0 :=
        Filter.Eventually.of_forall fun t ↦ by simpa using hbm (m + t • (m' - m))
      exact hmin.hasDerivAt_eq_zero (hφ 0)
    have hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, s.lamMinus ε₀ B * sqNorm (m' - m) ≤
        iteratedFDeriv ℝ 2 (s.J D T) (m + t • (m' - m)) ![m' - m, m' - m] := fun t ht ↦
      (((geometry_b h hω T hT).1 _ (seg_mem_ball hbr.le (hin m' hm').le ht)).1 (m' - m)).1
    have ht := taylor_lower (φ := fun t ↦ s.J D T (m + t • (m' - m))) hφ hφ' hK
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at ht h0
    rw [h0] at ht
    have h1 := hm' m
    have hlam := s.lamMinus_pos h.hε B
    have hd : sqNorm (m' - m) = 0 := by
      by_contra hne
      have := mul_pos hlam (lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm hne))
      linarith
    exact sub_eq_zero.mp ((sqNorm_eq_zero_iff _).mp hd)
  have hβ : √(sqNorm (restr T θ.β0)) ≤ B := by
    rw [sqNorm_restr (θ.β0_zero_off hTsub)]; exact h.hB
  have hnorm : √(sqNorm (s.bhat D T)) ≤ B + r := by
    have e : s.bhat D T = (s.bhat D T - restr T θ.β0) + restr T θ.β0 := by abel
    rw [e]
    refine (sqrt_sqNorm_add_le _ _).trans ?_
    linarith
  refine ⟨hbm, huniq, hbr, hnorm, ?_, fun b hb ↦ ⟨?_, hsep b hb⟩⟩
  · have := Scales.sqNorm_le_of_sqrt_le' hnorm
    have := s.ω_pos
    unfold Scales.v; nlinarith
  · have := hbm (restr T θ.β0)
    linarith

/-- Theorem `appB:thm:geometry`(d) at a fixed `n`: on the base event, for every `T ∈ 𝒰`, with
`A = T \ S₀` and any `L` with `|L_j| ≤ L` for all `j ∉ S₀` (in the paper `L = max_{j ∉ S₀}|L_j|`),
`‖b̂_T - (β⋆, 0_A)‖ ≤ λ₋⁻¹{α(|A|/n)^{1/2} L + 2ω^{1/2}ε}`.

Status: proved. -/
theorem geometry_d {sbar : ℕ} {B κ δ ε₀ r x ε : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {ω : Noise n p} (hω : ω ∈ s.baseEvent θ sbar κ B x) :
    ∀ T ∈ θ.calU sbar, ∀ L : ℝ, (∀ j ∉ θ.supp, |s.scoreBias θ j| ≤ L) →
      √(sqNorm (s.bhat (s.data θ ω) T - pad T (s.betaStar θ))) ≤
        (s.lamMinus ε₀ B)⁻¹ *
          (s.α * √(((T \ θ.supp).card : ℝ) / n) * L + 2 * √s.ω * ε) := by
  set D := s.data θ ω
  intro T hT L hL
  have hTsub : θ.supp ⊆ T := (Truth.mem_calU.1 hT).1
  obtain ⟨⟨-, -, hhD, hhD4⟩, -, -⟩ :=
    s.identification θ h.hn h.hB h.hκ h.hδ0 h.hδ h.hD1 h.hr h.hε h.hD2
  have hr0 := h.hr.1
  set β' := pad T (s.betaStar θ)
  have hβ'r : √(sqNorm (β' - restr T θ.β0)) ≤ r := by
    rw [s.pad_sub_restr θ, sqNorm_pad hTsub]; linarith
  obtain ⟨hbm, -, hbr, -⟩ := geometry_c h hω T hT
  set m := s.bhat D T
  set d := m - β'
  have hJ := s.contDiff_J D T h.hn
  have hφ' := hasDerivAt_line_two hJ β' d
  have hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, s.lamMinus ε₀ B * sqNorm d ≤
      iteratedFDeriv ℝ 2 (s.J D T) (β' + t • d) ![d, d] := fun t ht ↦
    (((geometry_b h hω T hT).1 _ (seg_mem_ball hβ'r hbr.le ht)).1 d).1
  have hinc := deriv_increment_ge hφ' hK
  have hm : β' + (1 : ℝ) • d = m := by simp [d]
  have h1 : iteratedFDeriv ℝ 1 (s.J D T) (β' + (1 : ℝ) • d) (fun _ ↦ d) = 0 := by
    rw [hm, s.iteratedFDeriv_one_J D T h.hn, s.grad_eq_zero_of_isMinimizer D T h.hn hbm,
      zero_dotProduct]
  have h0 : iteratedFDeriv ℝ 1 (s.J D T) (β' + (0 : ℝ) • d) (fun _ ↦ d) =
      s.popGrad θ T β' ⬝ᵥ d + iteratedFDeriv ℝ 1 (s.Jdev θ D T) β' (fun _ ↦ d) := by
    rw [zero_smul, add_zero, s.iteratedFDeriv_J_split θ h.hn]
    congr 1
    have hp := hasDerivAt_line_one (s.contDiff_popJ θ h.hn T) β' d 0
    rw [zero_smul, add_zero] at hp
    exact hp.unique (s.hasDerivAt_E0_J_line_zero θ h.hn T β' d)
  rw [h0, h1] at hinc
  -- the deviation term
  have hT1 := h.htol T hT
  have hω0 := s.ω_pos
  have he0 := h.eps_nonneg hω
  have hdev : |iteratedFDeriv ℝ 1 (s.Jdev θ D T) β' (fun _ ↦ d)| ≤ 2 * √s.ω * ε * √(sqNorm d) := by
    have := ((s.baseEvent_transfer θ h.hn hω hT (subset_refl T) β').2.1.mono
      (by gcongr : 2 * √s.ω * s.tol θ κ B x (T \ θ.supp).card ≤ 2 * √s.ω * ε)) (fun _ ↦ d)
    rwa [Fin.prod_univ_one] at this
  -- the population gradient
  set g := s.popGrad θ T β'
  set a : ℝ := ((T \ θ.supp).card : ℝ) / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast h.hn
  have ha : 0 ≤ a := by positivity
  have hα := s.α_pos
  have hg : √(sqNorm g) ≤ s.α * √a * L := by
    have hgi : ∀ i : T, g i ^ 2 ≤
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
      calc sqNorm g = ∑ i : T, g i ^ 2 := rfl
        _ ≤ ∑ i : T, (if (i : Fin p) ∉ θ.supp then s.α ^ 2 * L ^ 2 / n else 0) :=
          Finset.sum_le_sum fun i _ ↦ hgi i
        _ = ∑ i ∈ T, (if i ∉ θ.supp then s.α ^ 2 * L ^ 2 / n else 0) :=
          Finset.sum_coe_sort T (fun i ↦ if i ∉ θ.supp then s.α ^ 2 * L ^ 2 / n else 0)
        _ = (T \ θ.supp).card * (s.α ^ 2 * L ^ 2 / n) := by
          rw [← Finset.sum_filter, Finset.sum_const, ← Finset.sdiff_eq_filter, nsmul_eq_mul]
        _ = (s.α * √a * L) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt ha]; simp only [a]; field_simp
    have hnn : 0 ≤ s.α * √a * L := by
      by_cases hA : (T \ θ.supp).card = 0
      · simp [a, hA]
      · obtain ⟨j, hj⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hA)
        have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL j (Finset.mem_sdiff.1 hj).2)
        positivity
    calc √(sqNorm g) ≤ √((s.α * √a * L) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = s.α * √a * L := Real.sqrt_sq hnn
  -- conclusion
  have hgd := (abs_dot_le g d)
  set t := √(sqNorm d)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htt : sqNorm d = t * t := (Real.mul_self_sqrt (sqNorm_nonneg _)).symm
  set M := s.α * √a * L + 2 * √s.ω * ε
  have hlam := s.lamMinus_pos h.hε B
  have hM0 : 0 ≤ M := add_nonneg ((Real.sqrt_nonneg _).trans hg) (by positivity)
  have key : s.lamMinus ε₀ B * (t * t) ≤ M * t := by
    rw [← htt]
    have a1 := (abs_le.1 hgd).1
    have a2 := (abs_le.1 hdev).1
    have a3 := mul_le_mul_of_nonneg_right hg ht0
    nlinarith
  rw [inv_mul_eq_div, le_div_iff₀ hlam]
  by_contra hc
  push Not at hc
  have htpos : 0 < t := by
    by_contra h0; push Not at h0
    have : t = 0 := le_antisymm h0 ht0
    rw [this, zero_mul] at hc; linarith
  nlinarith

/-- Theorem `appB:thm:geometry`(e) at a fixed `n`: on the base event, for every `U ∈ 𝒰`,
`‖H_{S₀,U\S₀}‖_op ≤ α²‖G_{S₀,U\S₀}‖_op + ωε ≤ α²ϑ + ωε`.

Status: proved. -/
theorem geometry_e {sbar : ℕ} {B κ δ ε₀ r x ε : ℝ} (h : s.GeoHyp θ sbar B κ δ ε₀ r x ε)
    {ω : Noise n p} (hω : ω ∈ s.baseEvent θ sbar κ B x) :
    ∀ U ∈ θ.calU sbar,
      opNormRect (s.Hblk (s.data θ ω) θ.supp (U \ θ.supp)) ≤
          s.α ^ 2 * opNormRect (θ.Gblk s θ.supp (U \ θ.supp)) + s.ω * ε ∧
        s.α ^ 2 * opNormRect (θ.Gblk s θ.supp (U \ θ.supp)) + s.ω * ε ≤
          s.α ^ 2 * θ.crossCorr s sbar + s.ω * ε := by
  set D := s.data θ ω
  intro U hU
  have hTsub : θ.supp ⊆ U := (Truth.mem_calU.1 hU).1
  have hAsub : U \ θ.supp ⊆ U := Finset.sdiff_subset
  have hω0 := s.ω_pos
  have he0 := h.eps_nonneg hω
  -- the deviation block
  set Δ := s.H D U - s.popH θ U
  have hΔ : opNormSym Δ ≤ s.ω * ε := by
    have := ((hω U hU U (subset_refl U)).2.2.2).trans (h.htol U hU)
    rw [inv_mul_le_iff₀ hω0] at this; exact this
  have hΔsym : Δᵀ = Δ := by
    simp only [Δ, transpose_sub, s.H_transpose, s.popH_transpose]
  set P : Matrix (Fin p) (Fin p) ℝ := s.α ^ 2 • (θ.G s + s.τz ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ))
  have hΔeq : Δ = (s.Hfull D - P).submatrix Subtype.val Subtype.val := by
    ext i j
    simp only [Δ, P, Matrix.sub_apply, submatrix_apply, H_eq_Hblk, Hblk_eq_submatrix,
      popH_eq_submatrix]
  refine ⟨?_, ?_⟩
  · have hc0 : 0 ≤ s.α ^ 2 * opNormRect (θ.Gblk s θ.supp (U \ θ.supp)) + s.ω * ε := by
      have := opNormRect_nonneg (θ.Gblk s θ.supp (U \ θ.supp)); positivity
    refine opNormRect_le _ hc0 fun x y hx hy ↦ ?_
    set X := extZero x
    set Y := extZero y
    have hXY : X ⬝ᵥ Y = 0 := by
      rw [extZero_dotProduct]
      have : restr θ.supp Y = 0 := funext fun i ↦ by
        simp only [restr, Pi.zero_apply, Y]
        exact extZero_of_not_mem y fun hi ↦ (Finset.mem_sdiff.1 hi).2 i.2
      rw [this, dotProduct_zero]
    have e1 : x ⬝ᵥ (s.Hblk D θ.supp (U \ θ.supp) *ᵥ y) =
        s.α ^ 2 * (x ⬝ᵥ (θ.Gblk s θ.supp (U \ θ.supp) *ᵥ y)) +
          pad U x ⬝ᵥ (Δ *ᵥ pad U y) := by
      rw [Hblk_eq_submatrix, dot_submatrix_mulVec, Truth.Gblk, dot_submatrix_mulVec, hΔeq,
        dot_submatrix_mulVec, extZero_pad' hTsub, extZero_pad' hAsub]
      have : s.Hfull D = P + (s.Hfull D - P) := by abel
      conv_lhs => rw [this]
      simp only [P, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      rw [show X ⬝ᵥ Y = 0 from hXY]
      ring
    have hpx : sqNorm (pad U x) = 1 := by rw [sqNorm_pad hTsub, hx]
    have hpy : sqNorm (pad U y) = 1 := by rw [sqNorm_pad hAsub, hy]
    have b1 := abs_dot_le_opNormRect_of_unit (θ.Gblk s θ.supp (U \ θ.supp)) hx hy
    have b2 := abs_bilin_le_opNormSym hΔsym (pad U x) (pad U y)
    rw [hpx, hpy, Real.sqrt_one, mul_one, mul_one] at b2
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have := mul_le_mul_of_nonneg_left b1 (sq_nonneg s.α)
    linarith
  · have hle : opNormRect (θ.Gblk s θ.supp (U \ θ.supp)) ≤ θ.crossCorr s sbar :=
      le_ciSup (f := fun U : θ.calU sbar ↦ opNormRect (θ.Gblk s θ.supp (U.1 \ θ.supp)))
        (Set.finite_range _).bddAbove ⟨U, hU⟩
    have := mul_le_mul_of_nonneg_left hle (sq_nonneg s.α)
    linarith

end Scales

/-! ### Theorem `appB:thm:geometry` for all large `n` -/

namespace Problem

variable {P : Problem} {s : Scales}

/-- The hypotheses of Theorem `appB:thm:geometry` give `GeoHyp` at `x = log n` and `ε = ε_mom` for
all large `n`: A1 gives `n ≥ 1`, C1, D1 and D2 hold eventually, and Lemma `appB:lem:orders`(b)
(`ε_mom → 0`) gives `e₀(log n) ≤ ε_mom ≤ 1`, `10ωε_mom ≤ min{1, λ₋}`, `72ω^{3/2}ε_mom ≤ 1` and
`ε_mom ≤ ½ε₀Δᵐ`.

Status: proved. -/
theorem eventually_geoHyp (hA1 : P.A1) (hA2 : P.A2) {B κ r ε₀ : ℝ} {δD : ℕ → ℝ}
    (hC1 : P.C1 B) (hD1 : P.D1 s κ δD) (hr : s.RadiusCond B r) (hε : 0 < ε₀)
    (hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r) :
    ∀ᶠ n in atTop, s.GeoHyp (P.θ n) (P.sbar n) B κ (δD n) ε₀ r (Real.log n)
      (P.epsMom s κ B n) := by
  obtain ⟨n0, hn0⟩ := hC1.exists
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hn0
  obtain ⟨-, -, hmom, -⟩ := orders_b s hA1 hA2 (κ := κ) hε hB0
  have hω := s.ω_pos
  have hlam := s.lamMinus_pos hε B
  have hΔ : 0 < ε₀ * s.DeltaM B r := mul_pos hε (s.DeltaM_pos hr.1)
  set c := min (min (min (1 / (10 * s.ω)) (s.lamMinus ε₀ B / (10 * s.ω)))
    (1 / (72 * √s.ω ^ 3))) (min (ε₀ * s.DeltaM B r / 2) 1)
  have hc : 0 < c := by
    have : 0 < √s.ω := Real.sqrt_pos.2 hω
    simp only [c, lt_min_iff]; refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩ <;> positivity
  have hsmall := hmom.eventually (Iic_mem_nhds hc)
  filter_upwards [hA1.1, hC1, hD1.2, hD2, hsmall] with n hA hB hD hD2n hcn
  obtain ⟨h1, -, -, h4⟩ := hA
  obtain ⟨hδ0, hδ, hD1n⟩ := hD
  have hc1 : c ≤ 1 / (10 * s.ω) := (min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _))
  have hc2 : c ≤ s.lamMinus ε₀ B / (10 * s.ω) := (min_le_left _ _).trans
    ((min_le_left _ _).trans (min_le_right _ _))
  have hc3 : c ≤ 1 / (72 * √s.ω ^ 3) := (min_le_left _ _).trans (min_le_right _ _)
  have hc4 : c ≤ ε₀ * s.DeltaM B r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc5 : c ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hs3 : 0 < 72 * √s.ω ^ 3 := by have : 0 < √s.ω := Real.sqrt_pos.2 hω; positivity
  have htol : ∀ U ∈ (P.θ n).calU (P.sbar n),
      s.tol (P.θ n) κ B (Real.log n) (U \ (P.θ n).supp).card ≤ P.epsMom s κ B n := by
    intro U hU
    unfold epsMom
    exact Finset.le_sup' (fun U ↦ s.tol (P.θ n) κ B (Real.log n) (U \ (P.θ n).supp).card) hU
  have htol0 := htol _ ((P.θ n).supp_mem_calU (P.sbar n))
  rw [Finset.sdiff_self, Finset.card_empty] at htol0
  refine ⟨by unfold s0 at h1 h4; omega, hB, hD1.1, hδ0, hδ.le, hD1n, hr, hε, hD2n, htol,
    by linarith, ?_, ?_, ?_, by linarith⟩
  · have := hcn.trans hc1; rw [le_div_iff₀ (by positivity)] at this; linarith
  · have := hcn.trans hc2; rw [le_div_iff₀ (by positivity)] at this; linarith
  · have := hcn.trans hc3; rw [le_div_iff₀ hs3] at this; linarith

/-- Theorem `appB:thm:geometry` (Empirical geometry). Assume A1, A2, C1, D1, the radius condition,
`ε₀ > 0` and D2 for all large `n`. For all large `n`, at every point `ω` of the base event `𝓔₀`
(`x = log n`), with data `D = (Y, Z)` and `ε_mom = P.epsMom s κ B n`:

(a) `‖Y‖² ≤ C_y nσ²` with `C_y = 2 + (τ_x² + κ)B²`, and every global minimizer of `J_S`, for every
support `S`, has `‖b̂_S‖² ≤ (e^{C_y} - 1)/ω`;

(b) for every `T ∈ 𝒰` and `‖b - β_{0,T}‖ ≤ r`: `λ₋I ⪯ ∇²J_T(b) ⪯ λ_+I` and
`‖D³J_T(b)‖_op ≤ M₃`; and `|D²J_T(b)[h, k] - D²E₀[J_T](b')[h, k]| ≤
(10ωε_mom + M₃‖b - b'‖)‖h‖‖k‖` for all `b, b', h, k`;

(c) for every `T ∈ 𝒰`, `J_T` has a unique global minimizer `b̂_T = bhat D T`, with
`‖b̂_T - β_{0,T}‖ < r`, `‖b̂_T‖ ≤ B + r`, `v(b̂_T) ≤ 1 + ω(B + r)²`, and
`J_T(b) - J_T(b̂_T) ≥ J_T(b) - J_T(β_{0,T}) ≥ ½ε₀Δᵐ` whenever `‖b - β_{0,T}‖ ≥ r`;

(d) for every `T ∈ 𝒰`, `A = T \ S₀` and every `L ≥ |L_j|` (`j ∉ S₀`),
`‖b̂_T - (β⋆, 0_A)‖ ≤ λ₋⁻¹{α(|A|/n)^{1/2} L + 2ω^{1/2}ε_mom}`;

(e) for every `U ∈ 𝒰`, `‖H_{S₀,U\S₀}‖_op ≤ α²‖G_{S₀,U\S₀}‖_op + ωε_mom ≤ α²ϑ + ωε_mom`.

The requirements of "for all large `n`" are those of `GeoHyp` (`eventually_geoHyp`).

Status: proved. -/
theorem geometry (hA1 : P.A1) (hA2 : P.A2) {B κ r ε₀ : ℝ} {δD : ℕ → ℝ}
    (hC1 : P.C1 B) (hD1 : P.D1 s κ δD) (hr : s.RadiusCond B r) (hε : 0 < ε₀)
    (hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r) :
    ∀ᶠ n in atTop, ∀ ω ∈ s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n),
      let θ := P.θ n
      let D := s.data θ ω
      let ε := P.epsMom s κ B n
      -- (a)
      (sqNorm D.Y ≤ (2 + (s.τx ^ 2 + κ) * B ^ 2) * (n * s.σ ^ 2) ∧
        ∀ (S : Finset (Fin (P.p n))) (b : S → ℝ), s.IsMinimizer D S b →
          sqNorm b ≤ (Real.exp (2 + (s.τx ^ 2 + κ) * B ^ 2) - 1) / s.ω) ∧
      -- (b)
      (∀ T ∈ θ.calU (P.sbar n),
        (∀ b : T → ℝ, √(sqNorm (b - restr T θ.β0)) ≤ r →
          (∀ k : T → ℝ,
            s.lamMinus ε₀ B * sqNorm k ≤ iteratedFDeriv ℝ 2 (s.J D T) b ![k, k] ∧
            iteratedFDeriv ℝ 2 (s.J D T) b ![k, k] ≤ s.lamPlus B κ * sqNorm k) ∧
          OpBound 3 (s.J D T) b (s.M3 B κ)) ∧
        ∀ b b' u w : T → ℝ,
          |iteratedFDeriv ℝ 2 (s.J D T) b ![u, w] - iteratedFDeriv ℝ 2 (s.popJ θ T) b' ![u, w]| ≤
            (10 * s.ω * ε + s.M3 B κ * √(sqNorm (b - b'))) * √(sqNorm u) * √(sqNorm w)) ∧
      -- (c)
      (∀ T ∈ θ.calU (P.sbar n),
        s.IsMinimizer D T (s.bhat D T) ∧ (∀ b', s.IsMinimizer D T b' → b' = s.bhat D T) ∧
        √(sqNorm (s.bhat D T - restr T θ.β0)) < r ∧ √(sqNorm (s.bhat D T)) ≤ B + r ∧
        s.v (s.bhat D T) ≤ 1 + s.ω * (B + r) ^ 2 ∧
        ∀ b : T → ℝ, r ≤ √(sqNorm (b - restr T θ.β0)) →
          s.J D T b - s.J D T (restr T θ.β0) ≤ s.J D T b - s.J D T (s.bhat D T) ∧
          ε₀ * s.DeltaM B r / 2 ≤ s.J D T b - s.J D T (restr T θ.β0)) ∧
      -- (d)
      (∀ T ∈ θ.calU (P.sbar n), ∀ L : ℝ, (∀ j ∉ θ.supp, |s.scoreBias θ j| ≤ L) →
        √(sqNorm (s.bhat D T - pad T (s.betaStar θ))) ≤
          (s.lamMinus ε₀ B)⁻¹ * (s.α * √(((T \ θ.supp).card : ℝ) / n) * L + 2 * √s.ω * ε)) ∧
      -- (e)
      (∀ U ∈ θ.calU (P.sbar n),
        opNormRect (s.Hblk D θ.supp (U \ θ.supp)) ≤
            s.α ^ 2 * opNormRect (θ.Gblk s θ.supp (U \ θ.supp)) + s.ω * ε ∧
          s.α ^ 2 * opNormRect (θ.Gblk s θ.supp (U \ θ.supp)) + s.ω * ε ≤
            s.α ^ 2 * θ.crossCorr s (P.sbar n) + s.ω * ε) :=
  (eventually_geoHyp hA1 hA2 hC1 hD1 hr hε hD2).mono fun _ h _ hω ↦
    ⟨Scales.geometry_a h hω, Scales.geometry_b h hω, Scales.geometry_c h hω,
      Scales.geometry_d h hω, Scales.geometry_e h hω⟩

/-- Theorem `appB:thm:geometry`, final claim: if in addition E1 holds (with constant `C_F`), then
for all large `n`, at every point of the base event, `‖b̂_T - β_{0,T}‖ ≤ r/2` for every `T ∈ 𝒰`.

Proof as in the paper: by (d) with `L = (C_F log(e(p - |S₀|)))^{1/2}`,
`‖b̂_T - (β⋆, 0_A)‖ ≤ λ₋⁻¹{α(max{C_F, 0}ρ)^{1/2} + 2ω^{1/2}ε_mom} ≤ r/4` for all large `n`
(Lemma `appB:lem:orders`: `s̄ log(e(p - |S₀|)) ≤ nρ`, `ρ → 0`, `ε_mom → 0`), and
`‖(β⋆, 0_A) - β_{0,T}‖ ≤ h_D ≤ r/4`.

Status: proved. -/
theorem geometry_E1 (hA1 : P.A1) (hA2 : P.A2) {B κ r ε₀ CF : ℝ} {δD : ℕ → ℝ}
    (hC1 : P.C1 B) (hD1 : P.D1 s κ δD) (hr : s.RadiusCond B r) (hε : 0 < ε₀)
    (hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r) (hE1 : P.E1 s CF) :
    ∀ᶠ n in atTop, ∀ ω ∈ s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n),
      ∀ T ∈ (P.θ n).calU (P.sbar n),
        √(sqNorm (s.bhat (s.data (P.θ n) ω) T - restr T (P.θ n).β0)) ≤ r / 2 := by
  obtain ⟨n0, hn0⟩ := hC1.exists
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hn0
  obtain ⟨-, -, hmom, -⟩ := orders_b s hA1 hA2 (κ := κ) hε hB0
  obtain ⟨hρ, -, hle⟩ := orders_a hA1 hA2
  have hlam := s.lamMinus_pos hε B
  set c := max CF 0
  have hc0 : 0 ≤ c := le_max_right _ _
  have hlim : Tendsto (fun n ↦ (s.lamMinus ε₀ B)⁻¹ *
      (s.α * √(c * P.ρ n) + 2 * √s.ω * P.epsMom s κ B n)) atTop (𝓝 0) := by
    have t1 : Tendsto (fun n ↦ √(c * P.ρ n)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto _).comp (hρ.const_mul c)
      rwa [mul_zero, Real.sqrt_zero] at this
    have := ((t1.const_mul s.α).add (hmom.const_mul (2 * √s.ω))).const_mul
      (s.lamMinus ε₀ B)⁻¹
    rwa [mul_zero, mul_zero, add_zero, mul_zero] at this
  have hsmall := hlim.eventually (Iic_mem_nhds (by linarith [hr.1] : (0 : ℝ) < r / 4))
  filter_upwards [eventually_geoHyp hA1 hA2 hC1 hD1 hr hε hD2, hE1, hle, eventually_orders hA1,
    hsmall] with n h hE hρn hord hsm
  intro ω hω T hT
  set θ := P.θ n
  set ℓ := Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
  have hℓ : 1 ≤ ℓ := hord.1
  have hTsub : θ.supp ⊆ T := (Truth.mem_calU.1 hT).1
  have hA : ((T \ θ.supp).card : ℝ) ≤ P.sbar n := by exact_mod_cast (Truth.mem_calU.1 hT).2
  have hL : ∀ j ∉ θ.supp, |s.scoreBias θ j| ≤ √(CF * ℓ) := by
    intro j hj
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hE j hj)
  have hd := Scales.geometry_d h hω T hT _ hL
  have hn' : (0 : ℝ) < n := by exact_mod_cast h.hn
  set a : ℝ := ((T \ θ.supp).card : ℝ) / n
  have ha : 0 ≤ a := by positivity
  have haℓ : a * ℓ ≤ P.ρ n := by
    simp only [a]
    rw [div_mul_eq_mul_div, div_le_iff₀ hn']
    have := mul_le_mul_of_nonneg_right hA (by linarith : (0 : ℝ) ≤ ℓ)
    linarith [hρn.2.1]
  have hsq : √a * √(CF * ℓ) ≤ √(c * P.ρ n) := by
    rw [← Real.sqrt_mul ha]
    refine Real.sqrt_le_sqrt ?_
    have h1 : a * (CF * ℓ) ≤ a * (c * ℓ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) ha
    have h2 : a * (c * ℓ) = c * (a * ℓ) := by ring
    have h3 := mul_le_mul_of_nonneg_left haℓ hc0
    linarith
  have hα := s.α_pos
  have hd' : √(sqNorm (s.bhat (s.data θ ω) T - pad T (s.betaStar θ))) ≤ r / 4 := by
    refine hd.trans (le_trans ?_ hsm)
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hlam.le)
    have := mul_le_mul_of_nonneg_left hsq hα.le
    rw [mul_assoc]
    linarith
  obtain ⟨⟨-, -, hhD, hhD4⟩, -, -⟩ :=
    s.identification θ h.hn h.hB h.hκ h.hδ0 h.hδ h.hD1 h.hr h.hε h.hD2
  have hpad : √(sqNorm (pad T (s.betaStar θ) - restr T θ.β0)) ≤ r / 4 := by
    rw [s.pad_sub_restr θ, sqNorm_pad hTsub]; linarith
  have e : s.bhat (s.data θ ω) T - restr T θ.β0 =
      (s.bhat (s.data θ ω) T - pad T (s.betaStar θ)) + (pad T (s.betaStar θ) - restr T θ.β0) := by
    abel
  rw [e]
  refine (sqrt_sqNorm_add_le _ _).trans ?_
  linarith

end Problem

end BayesEIVR
