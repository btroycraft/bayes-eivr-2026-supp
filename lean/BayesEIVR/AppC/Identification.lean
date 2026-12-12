import BayesEIVR.AppC.Mismatch
import BayesEIVR.Conditions
import BayesEIVR.OneDim

/-!
# Identification of the pseudo-true coefficient

Paper: Appendix C, display `appC:eq:split`, the constants `appC:eq:constants` (`λ_D`, `h_D`), the
radius condition `appC:eq:radius`, the explicit forms `appC:eq:D2a`, `appC:eq:D2b`, `appC:eq:D2c`
and `appC:eq:D3` of Conditions D2 and D3, the constant `λ_+` (`appC:eq:LF`), Theorem
`appC:thm:identification` (Identification) and Lemma `appC:lem:Dprime` (A sufficient condition for
calibration, with `appC:eq:hD-uD`); Section 3, Condition `cond:calibration` (Calibration).

The population criterion `E₀[J_T]` is `popJ` (a function on `ℝ^T`, analytic for `n ≥ 1`:
`contDiff_popJ`); for `T ⊇ S₀` it splits as `F^m_{β₀} + Q_T/(2v) + ‖b‖²/(2nσ²τ_β²)` (`popJ_split`),
so its derivative tensors are the sums of those of `AppC/Matched.lean`, `AppC/Mismatch.lean` and of
the slab (`iteratedFDeriv_popJ`). The pseudo-true coefficient `β⋆` is `betaStar`, a chosen global
minimizer of `E₀[J_{S₀}]` (existence: `exists_popJ_min`, from `E₀[J_T] ≥ ½ log v`). Theorem
`appC:thm:identification` is `identification`, assembled from `popJ_sep` (separation),
`hess_popJ_bounds` and `opBound_three_popJ` (part (b)), `popJ_exists_unique_min` (strict
convexity on the ball) and, for part (a), strong monotonicity of the gradient along the segment
from `β⋆` to `β_{0,S₀}` with the gradient at `β_{0,S₀}` from `appC:eq:gradient` (`popGrad_supp_dot`,
`abs_popGrad_supp_dot_le`). Lemma `appC:lem:Dprime` is `dprime_fixed` (at a fixed `n`) and
`calibration_of_small`; Condition `cond:calibration` is `Problem.Calibration`.

Conventions and departures.
- The constant `c₁` of `appC:eq:constants` is `matchedC1 s B` (explicit, `AppC/Matched.lean`), and
  the third-derivative constant `c₂` of the theorem is `idC2 = matchedC1 + mismatchC1`. The
  vectors `β_{0,T}` are `restr T θ.β0`, and `v(β₀)`, `‖β_{0,S₀}‖²` are written on `ℝ^p`
  (`s.v θ.β0`, `sqNorm θ.β0`), which is the same number. The calibration error
  `‖(G_{S₀} - τ_x²I)β_{0,S₀}‖` is `calErr`; `e_D` is `Truth.eD`.
- D2 at a fixed `n` (`D2`) is the conjunction of `appC:eq:D2a`, the curvature bound
  `λ_D ≥ ε₀ατ_x²/{2(1 + ωB²)}` and `appC:eq:D2c`, as in the paper's Condition D2;
  `appC:eq:D2b` is `D2b`, and `lamD_ge_of_D2b` proves that it implies the curvature bound under
  `appC:eq:radius`. D1 at a fixed `n` is the vector form of `Problem.D1`.
- Loewner bounds are stated on `D²f(b)[h, h]` and operator norms are Euclidean (`OpBound`).
  The theorem assumes `n ≥ 1` (the paper's `n` is positive) and `ε₀ > 0`; part (b) also records
  `λ_D ≥ ε₀ατ_x²/{2(1 + ωB²)}` from D2.
- In Lemma `appC:lem:Dprime` the constants are explicit (`rCal`, `r3Cal`, `calC1`, `calC2`,
  `calC3`, and `c₂ = calThr`), "`h_D ≲ ‖(G_{S₀} - τ_x²I)β_{0,S₀}‖ + 1/n`" is
  `h_D ≤ C(‖(G_{S₀} - τ_x²I)β_{0,S₀}‖ + 1/n)` with `C = max calC2 calC3`, and `0 ≤ B` is a
  hypothesis (C1 implies it; the constants are chosen before the problem).
-/

open Matrix Filter Topology

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- The population criterion `E₀[J_T]` as a function of `b ∈ ℝ^T` (`appC:eq:population`). -/
noncomputable def popJ (T : Finset (Fin p)) (b : T → ℝ) : ℝ := s.E0 θ (fun D ↦ s.J D T b)

/-- `v(β_{0,T}) = v(β₀)` for `T ⊇ S₀`. -/
lemma v_restr {T : Finset (Fin p)} (hT : θ.supp ⊆ T) : s.v (restr T θ.β0) = s.v θ.β0 := by
  rw [Scales.v, Scales.v, sqNorm_restr (θ.β0_zero_off hT)]

/-- The split `appC:eq:split`: for `U ⊇ S₀`,
`E₀[J_U](b) = F^m_{β₀}(b) + Q_U(b)/(2v(b)) + ‖b‖²/(2nσ²τ_β²)`.

Status: proved. -/
theorem popJ_split (hn : 0 < n) {U : Finset (Fin p)} (hU : θ.supp ⊆ U) (b : U → ℝ) :
    s.popJ θ U b = s.Fm (restr U θ.β0) b + θ.QU s U b / (2 * s.v b)
      + sqNorm b / (2 * n * s.σ ^ 2 * s.τβ ^ 2) := by
  have hb : ∀ j ∉ U, extZero b j = 0 := fun j hj ↦ extZero_of_not_mem b hj
  have h0 := θ.β0_zero_off hU
  have hd : ∀ j ∉ U, (extZero b - θ.β0) j = 0 := fun j hj ↦ by simp [hb j hj, h0 j hj]
  have hsq : sqNorm (extZero b - θ.β0) = sqNorm (b - restr U θ.β0) := by
    rw [← sqNorm_restr hd]
    congr 1; funext j; simp [restr, extZero_coe]
  have hQ : θ.Q s (extZero b) = θ.QU s U b := by
    rw [← θ.QU_restr s hU hb, restr_extZero]
  rw [popJ, E0_J, E0_r_eq s θ hn, hsq, hQ, Fm, s.v_restr θ hU]
  have := (s.v_pos b).ne'
  field_simp
  ring

/-- The expected residual `E₀[r_U]` is a polynomial, hence analytic. -/
lemma contDiff_popr (U : Finset (Fin p)) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun b ↦ s.popr θ U b) := by
  have : (fun b ↦ s.popr θ U b) = fun b ↦ 1 + θ.β0 ⬝ᵥ (θ.G s *ᵥ θ.β0)
      - 2 * ∑ i, s.popg θ U i * b i + ∑ i, b i * ∑ j, s.popH θ U i j * b j := by
    funext b; simp [popr, dotProduct, mulVec]
  rw [this]
  fun_prop

/-- `E₀[J_T]` is analytic, for every support `T` and `n ≥ 1`.

Status: proved. -/
theorem contDiff_popJ (hn : 0 < n) (T : Finset (Fin p)) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (s.popJ θ T) := by
  have : s.popJ θ T = fun b ↦ Real.log (s.v b) / 2 + s.popr θ T b / (2 * s.v b)
        + sqNorm b / (2 * n * s.σ ^ 2 * s.τβ ^ 2) := by
    funext b; exact s.E0_J_U θ hn T b
  rw [this]
  refine ContDiff.add (ContDiff.add ?_ ?_) (contDiff_sqNorm.div_const _)
  · exact ((contDiff_v' s).log fun b ↦ (s.v_pos b).ne').div_const 2
  · exact (s.contDiff_popr θ T).div (contDiff_const.mul (contDiff_v' s))
      fun b ↦ by have := s.v_pos b; positivity

/-- `E₀[J_T](b) ≥ ½ log v(b)`, as `E₀[r_T] ≥ 1`. -/
lemma log_v_le_popJ (hn : 0 < n) (T : Finset (Fin p)) (b : T → ℝ) :
    Real.log (s.v b) / 2 ≤ s.popJ θ T b := by
  rw [popJ, E0_J]
  have h1 := s.one_le_E0_r θ hn T b
  have hv := s.v_pos b
  have h2 : 0 ≤ s.E0 θ (fun D ↦ s.r D T b) / (2 * s.v b) := by positivity
  have h3 : 0 ≤ sqNorm b / (2 * n * s.σ ^ 2 * s.τβ ^ 2) := by
    have := sqNorm_nonneg b; positivity
  linarith

/-- `E₀[J_T]` attains its minimum: it is continuous and at least `½ log v(b) → ∞`.

Status: proved. -/
theorem exists_popJ_min (hn : 0 < n) (T : Finset (Fin p)) :
    ∃ b : T → ℝ, ∀ b', s.popJ θ T b ≤ s.popJ θ T b' := by
  have hω := s.ω_pos
  set J0 := s.popJ θ T 0
  have hJ0 : 0 ≤ J0 := by
    have := s.log_v_le_popJ θ hn T 0
    have hv : s.v (0 : T → ℝ) = 1 := by simp [Scales.v, sqNorm]
    rw [hv, Real.log_one] at this; linarith
  set R := Real.sqrt ((Real.exp (2 * J0) - 1) / s.ω)
  refine (s.contDiff_popJ θ hn T).continuous.exists_forall_le' 0 ?_
  refine Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, fun x hx ↦ ?_⟩
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have h1 : R ^ 2 < sqNorm x := by
    calc R ^ 2 < ‖x‖ ^ 2 := by gcongr
      _ ≤ sqNorm x := norm_sq_le_sqNorm x
  have hexp : 0 ≤ (Real.exp (2 * J0) - 1) / s.ω := by
    have : 1 ≤ Real.exp (2 * J0) := Real.one_le_exp (by linarith)
    exact div_nonneg (by linarith) hω.le
  rw [Real.sq_sqrt hexp, div_lt_iff₀ hω] at h1
  have h2 : Real.exp (2 * J0) < s.v x := by unfold v; linarith
  have h3 : 2 * J0 < Real.log (s.v x) := by
    rw [Real.lt_log_iff_exp_lt (s.v_pos x)]; exact h2
  have := s.log_v_le_popJ θ hn T x
  show J0 ≤ s.popJ θ T x
  linarith


/-- `Q_U/(2v)` is analytic. -/
lemma QU_contDiff (U : Finset (Fin p)) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun b ↦ θ.QU s U b / (2 * s.v b)) := by
  rw [θ.QU_div_eq_qf s U]; exact contDiff_qf _ s

/-- `c₁ > 0`. -/
lemma matchedC1_pos (B : ℝ) : 0 < s.matchedC1 B := by
  have hω := s.ω_pos
  have ha : 0 < s.α * s.τx ^ 2 := mul_pos s.α_pos (pow_pos s.τx_pos 2)
  unfold matchedC1; positivity

/-- The constant of `appC:lem:mismatch`(d) is nonnegative. -/
lemma mismatchC1_nonneg {B κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ s.mismatchC1 B κ := by
  have hω := s.ω_pos
  unfold mismatchC1; positivity

end Scales

section Slab

variable {ι : Type*} [Fintype ι]

/-- `D(‖·‖²/N)(x)[u] = 2⟨x, u⟩/N`. -/
lemma iteratedFDeriv_one_sqNorm_div (N : ℝ) (x : ι → ℝ) (u : Fin 1 → ι → ℝ) :
    iteratedFDeriv ℝ 1 (fun b : ι → ℝ ↦ sqNorm b / N) x u = 2 * (x ⬝ᵥ u 0) / N := by
  refine iteratedFDeriv_succ_of_line (contDiff_sqNorm.div_const N)
    (F := fun x _ ↦ sqNorm x / N) (F' := fun x u ↦ 2 * (x ⬝ᵥ u 0) / N)
    (fun x u ↦ iteratedFDeriv_zero_apply u) (fun x l u ↦ ?_) x u
  have h1 := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * (x ⬝ᵥ l))).add
    ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (sqNorm l))).const_add (sqNorm x)).div_const N
  have hfun : (fun t : ℝ ↦ sqNorm (x + t • l) / N) =
      fun t ↦ (sqNorm x + (2 * (x ⬝ᵥ l) * id t + sqNorm l * t ^ 2)) / N := by
    funext t; rw [sqNorm_add_smul]; simp only [id]; ring
  rw [hfun]
  exact h1.congr_deriv (by simp)

/-- `D²(‖·‖²/N)(x)[u₀, u₁] = 2⟨u₀, u₁⟩/N`. -/
lemma iteratedFDeriv_two_sqNorm_div (N : ℝ) (x : ι → ℝ) (u : Fin 2 → ι → ℝ) :
    iteratedFDeriv ℝ 2 (fun b : ι → ℝ ↦ sqNorm b / N) x u = 2 * (u 0 ⬝ᵥ u 1) / N := by
  refine iteratedFDeriv_succ_of_line (contDiff_sqNorm.div_const N)
    (iteratedFDeriv_one_sqNorm_div N) (F' := fun _ u ↦ 2 * (u 0 ⬝ᵥ u 1) / N)
    (fun x l u ↦ ?_) x u
  have h := ((hasDerivAt_dot_line x l (u 0)).const_mul 2).div_const N
  exact h.congr_deriv (by simp)

/-- `D³(‖·‖²/N) = 0`. -/
lemma iteratedFDeriv_three_sqNorm_div (N : ℝ) (x : ι → ℝ) (u : Fin 3 → ι → ℝ) :
    iteratedFDeriv ℝ 3 (fun b : ι → ℝ ↦ sqNorm b / N) x u = 0 :=
  iteratedFDeriv_succ_of_line (contDiff_sqNorm.div_const N) (iteratedFDeriv_two_sqNorm_div N)
    (F' := fun _ _ ↦ 0) (fun _ _ _ ↦ hasDerivAt_const _ _) x u

/-- The first derivative of . -/
lemma hasDerivAt_line_one {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : WithTop ℕ∞) f)
    (x l : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • l)) (iteratedFDeriv ℝ 1 f (x + t • l) (fun _ ↦ l)) t := by
  have := hasDerivAt_iteratedFDeriv_diag hf 0 x l t
  simpa [iteratedFDeriv_zero_apply] using this

/-- The second derivative of . -/
lemma hasDerivAt_line_two {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : WithTop ℕ∞) f)
    (x l : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ 1 f (x + t • l) (fun _ ↦ l))
      (iteratedFDeriv ℝ 2 f (x + t • l) ![l, l]) t := by
  have := hasDerivAt_iteratedFDeriv_diag hf 1 x l t
  convert this using 2
  funext i; fin_cases i <;> rfl

/-- Points of a segment between two points of a closed ball lie in the ball. -/
lemma seg_mem_ball {x y c : ι → ℝ} {r t : ℝ} (hx : √(sqNorm (x - c)) ≤ r)
    (hy : √(sqNorm (y - c)) ≤ r) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    √(sqNorm (x + t • (y - x) - c)) ≤ r := by
  have e : x + t • (y - x) - c = (1 - t) • (x - c) + t • (y - c) := by
    funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e]
  refine (sqrt_sqNorm_add_le _ _).trans ?_
  rw [sqrt_sqNorm_smul, sqrt_sqNorm_smul, abs_of_nonneg (by linarith [ht.2]),
    abs_of_nonneg ht.1]
  nlinarith [ht.1, ht.2]

end Slab

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- The derivative tensors of  for , by the split . -/
lemma iteratedFDeriv_popJ (hn : 0 < n) {U : Finset (Fin p)} (hU : θ.supp ⊆ U) (k : ℕ)
    (b : U → ℝ) (u : Fin k → U → ℝ) :
    iteratedFDeriv ℝ k (s.popJ θ U) b u = iteratedFDeriv ℝ k (s.Fm (restr U θ.β0)) b u
      + iteratedFDeriv ℝ k (fun b ↦ θ.QU s U b / (2 * s.v b)) b u
      + iteratedFDeriv ℝ k (fun b : U → ℝ ↦ sqNorm b / (2 * n * s.σ ^ 2 * s.τβ ^ 2)) b u := by
  have e : s.popJ θ U = (s.Fm (restr U θ.β0) + fun b ↦ θ.QU s U b / (2 * s.v b))
      + fun b : U → ℝ ↦ sqNorm b / (2 * n * s.σ ^ 2 * s.τβ ^ 2) := by
    funext b; rw [s.popJ_split θ hn hU b]; rfl
  have h1 := s.contDiff_Fm (restr U θ.β0)
  have h2 := s.QU_contDiff θ U
  have h3 : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun b : U → ℝ ↦ sqNorm b / (2 * n * s.σ ^ 2 * s.τβ ^ 2)) := contDiff_sqNorm.div_const _
  rw [e, iteratedFDeriv_add_apply
    (f := s.Fm (restr U θ.β0) + fun b ↦ θ.QU s U b / (2 * s.v b))
    (((h1.add h2).of_le le_top).contDiffAt)
    ((h3.of_le le_top).contDiffAt), iteratedFDeriv_add_apply ((h1.of_le le_top).contDiffAt)
    ((h2.of_le le_top).contDiffAt)]
  rfl

/-! ### The constants -/

/-- The calibration error `‖(G_{S₀} - τ_x² I)β_{0,S₀}‖` of the active block. -/
noncomputable def calErr : ℝ := √(sqNorm (θ.AU s θ.supp *ᵥ restr θ.supp θ.β0))

/-- The curvature bound `λ_D` of `appC:eq:constants`, with `c₁ = matchedC1 s B`. -/
noncomputable def lamD (B κ δ r : ℝ) : ℝ :=
  s.α * s.τx ^ 2 / s.v θ.β0 - s.matchedC1 B * r
    - s.ω * (√(θ.eD s δ) + s.α * r * √(κ + δ)) ^ 2
    - δ * (s.α + 2 * s.ω * (B + 1) * (B + s.α * (B + 1))) ^ 2

/-- The localization radius `h_D` of `appC:eq:constants`. -/
noncomputable def hD (B κ δ r : ℝ) : ℝ :=
  ((s.α * (1 - s.α) / s.v θ.β0 + s.ω * (1 - s.α) ^ 2 * sqNorm θ.β0 / s.v θ.β0 ^ 2)
      * s.calErr θ + B / (n * s.σ ^ 2 * s.τβ ^ 2)) / s.lamD θ B κ δ r

/-- The constant `λ_+` of `appC:eq:LF`. -/
noncomputable def lamPlus (B κ : ℝ) : ℝ :=
  s.α * s.τx ^ 2 + 2 * s.ω ^ 2 * B ^ 2 + s.matchedC1 B
    + κ * (s.α + 2 * s.ω * (B + 1) * (B + s.α * (B + 1))) ^ 2
    + s.ω * s.τx ^ 2 * (B + s.α * (B + 1)) ^ 2 + 1 / (s.σ ^ 2 * s.τβ ^ 2) + 1

/-- The third-derivative constant `c₂` of Theorem `appC:thm:identification`(b): the sum of the
constants of `appC:lem:matched`(c) and `appC:lem:mismatch`(d). -/
noncomputable def idC2 (B κ : ℝ) : ℝ := s.matchedC1 B + s.mismatchC1 B κ

/-- The radius condition `appC:eq:radius`: `0 < r ≤ min{1, ατ_x²/(2(1 + ωB²)c₁)}`. -/
def RadiusCond (B r : ℝ) : Prop :=
  0 < r ∧ r ≤ min 1 (s.α * s.τx ^ 2 / (2 * (1 + s.ω * B ^ 2) * s.matchedC1 B))

/-- Inequality `appC:eq:D2a`. -/
def D2a (B ε₀ δ r : ℝ) : Prop :=
  θ.eD s δ / (2 * s.v θ.β0) + δ * (B ^ 2 + s.α ^ 2 / s.ω) + B ^ 2 / (2 * n * s.σ ^ 2 * s.τβ ^ 2)
    ≤ (1 - ε₀) * s.DeltaM B r

/-- Inequality `appC:eq:D2b`. -/
def D2b (B κ ε₀ δ r : ℝ) : Prop :=
  s.ω * (√(θ.eD s δ) + s.α * r * √(κ + δ)) ^ 2
      + δ * (s.α + 2 * s.ω * (B + 1) * (B + s.α * (B + 1))) ^ 2
    ≤ (1 - ε₀) * (s.α * s.τx ^ 2 / s.v θ.β0 - s.matchedC1 B * r)

/-- Inequality `appC:eq:D2c`: `h_D ≤ r/4`. -/
def D2c (B κ δ r : ℝ) : Prop := s.hD θ B κ δ r ≤ r / 4

/-- Condition D2 at a fixed `n`: `appC:eq:D2a`, the curvature bound
`λ_D ≥ ε₀ατ_x²/{2(1 + ωB²)}` (the consequence of `appC:eq:D2b` that is used, `lamD_ge_of_D2b`)
and `appC:eq:D2c`. -/
def D2 (B κ ε₀ δ r : ℝ) : Prop :=
  s.D2a θ B ε₀ δ r ∧ ε₀ * (s.α * s.τx ^ 2) / (2 * (1 + s.ω * B ^ 2)) ≤ s.lamD θ B κ δ r ∧
    s.D2c θ B κ δ r

/-- Condition D3 at a fixed `n`, `appC:eq:D3`; `h_D` is that of the radius `r`. -/
def D3 (B κ ε₀ δ r r₃ : ℝ) : Prop :=
  s.ω * ((√(θ.eD s δ) + s.α * √(κ + δ) * r₃) ^ 2 + s.α * s.τx ^ 2 * r₃ ^ 2 + 2 * s.ω * B * r₃)
      + s.α ^ 2 * δ ≤ (1 - ε₀) * (s.α * s.τx ^ 2) ∧ s.hD θ B κ δ r ≤ r₃ / 2

/-- `v(β₀) ≤ 1 + ωB²` under C1. -/
lemma v_le_of_C1 {B : ℝ} (hB : √(sqNorm θ.β0) ≤ B) : s.v θ.β0 ≤ 1 + s.ω * B ^ 2 := by
  have := Scales.sqNorm_le_of_sqrt_le' hB
  have hω := s.ω_pos
  unfold Scales.v; nlinarith

/-- The consequence `ατ_x²/v(β₀) - c₁r ≥ ατ_x²/{2(1 + ωB²)}` of `appC:eq:radius`.

Status: proved. -/
theorem radius_bound {B r : ℝ} (hB : √(sqNorm θ.β0) ≤ B) (hr : s.RadiusCond B r) :
    s.α * s.τx ^ 2 / (2 * (1 + s.ω * B ^ 2)) ≤ s.α * s.τx ^ 2 / s.v θ.β0 - s.matchedC1 B * r := by
  have hω := s.ω_pos
  have ha : 0 < s.α * s.τx ^ 2 := mul_pos s.α_pos (pow_pos s.τx_pos 2)
  have hc1 := s.matchedC1_pos B
  have hL : 0 < 1 + s.ω * B ^ 2 := by positivity
  have hv := s.v_le_of_C1 θ hB
  have hr2 := (le_min_iff.mp hr.2).2
  rw [le_div_iff₀ (by positivity)] at hr2
  have h1 : s.α * s.τx ^ 2 / (1 + s.ω * B ^ 2) ≤ s.α * s.τx ^ 2 / s.v θ.β0 :=
    div_le_div_of_nonneg_left ha.le (s.v_pos _) hv
  have h2 : s.matchedC1 B * r ≤ s.α * s.τx ^ 2 / (2 * (1 + s.ω * B ^ 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h3 : s.α * s.τx ^ 2 / (1 + s.ω * B ^ 2) =
      2 * (s.α * s.τx ^ 2 / (2 * (1 + s.ω * B ^ 2))) := by field_simp
  linarith

/-- `appC:eq:D2b` and the radius condition `appC:eq:radius` give the curvature bound
`λ_D ≥ ε₀ατ_x²/{2(1 + ωB²)}` of Condition D2.

Status: proved. -/
theorem lamD_ge_of_D2b {B κ ε₀ δ r : ℝ} (hB : √(sqNorm θ.β0) ≤ B) (hr : s.RadiusCond B r)
    (hε : 0 ≤ ε₀) (h : s.D2b θ B κ ε₀ δ r) :
    ε₀ * (s.α * s.τx ^ 2) / (2 * (1 + s.ω * B ^ 2)) ≤ s.lamD θ B κ δ r := by
  have hrad := s.radius_bound θ hB hr
  have e : ε₀ * (s.α * s.τx ^ 2) / (2 * (1 + s.ω * B ^ 2)) =
      ε₀ * (s.α * s.τx ^ 2 / (2 * (1 + s.ω * B ^ 2))) := by ring
  rw [e]
  unfold D2b at h
  unfold lamD
  nlinarith [mul_le_mul_of_nonneg_left hrad hε]

/-- `Δᵐ > 0` for `r > 0`. -/
lemma DeltaM_pos {B r : ℝ} (hr : 0 < r) : 0 < s.DeltaM B r := by
  have hω := s.ω_pos
  have ha : 0 < s.α * s.τx ^ 2 := mul_pos s.α_pos (pow_pos s.τx_pos 2)
  unfold DeltaM; positivity

/-! ### Curvature, third derivatives and separation -/

/-- Theorem `appC:thm:identification`(b) for one `T ⊇ S₀` on which D1 holds.

Status: proved. -/
theorem hess_popJ_bounds (hn : 0 < n) {B δ κ r : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    {T : Finset (Fin p)} (hT : θ.supp ⊆ T)
    (hD1 : ∀ v : Fin p → ℝ, (∀ j ∉ T, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2) (hκ : 0 ≤ κ) (hr1 : r ≤ 1) {b : T → ℝ}
    (hb : √(sqNorm (b - restr T θ.β0)) ≤ r) (h : T → ℝ) :
    s.lamD θ B κ δ r * sqNorm h ≤ iteratedFDeriv ℝ 2 (s.popJ θ T) b ![h, h] ∧
      iteratedFDeriv ℝ 2 (s.popJ θ T) b ![h, h] ≤ (s.lamPlus B κ - 1) * sqNorm h := by
  have h0 := θ.β0_zero_off hT
  set β := restr T θ.β0 with hβdef
  have hβ : √(sqNorm β) ≤ B := by rw [sqNorm_restr h0]; exact hB
  have hvβ : s.v β = s.v θ.β0 := s.v_restr θ hT
  have hbB : √(sqNorm b) ≤ B + 1 := by
    have := sqrt_sqNorm_add_le β (b - β)
    rw [add_sub_cancel] at this
    linarith
  have hω := s.ω_pos
  have hα := s.α_pos
  have ha : 0 < s.α * s.τx ^ 2 := mul_pos hα (pow_pos s.τx_pos 2)
  have hc1 := s.matchedC1_pos B
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  have hmh := sqNorm_nonneg h
  have hsh : √(sqNorm h) * √(sqNorm h) = sqNorm h := Real.mul_self_sqrt hmh
  have hd0 : 0 ≤ √(sqNorm (b - β)) := Real.sqrt_nonneg _
  rw [s.iteratedFDeriv_popJ θ hn hT, iteratedFDeriv_two_sqNorm_div]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← sqNorm_eq_dot]
  set F2 := iteratedFDeriv ℝ 2 (s.Fm β) b ![h, h]
  set Q2 := iteratedFDeriv ℝ 2 (fun b ↦ θ.QU s T b / (2 * s.v b)) b ![h, h]
  have hF := abs_le.mp (s.hess_Fm_lipschitz hβ b h h)
  have hcd : s.matchedC1 B * √(sqNorm (b - β)) * √(sqNorm h) * √(sqNorm h) ≤
      s.matchedC1 B * r * sqNorm h := by
    rw [mul_assoc _ (√(sqNorm h)), hsh]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hc1.le) hmh
  have hF0 := s.iteratedFDeriv_two_Fm_self β h h
  rw [← sqNorm_eq_dot, hvβ] at hF0
  have hFb := (s.iteratedFDeriv_two_Fm_self_bounds hβ h).2
  obtain ⟨hQl, hQu⟩ := θ.hess_QU_bounds s hT hB hD1 hδ0 hκ hbB h
  have hQd := θ.QU_le_of_dist s hT hD1 hδ0 hb
  have hQge := θ.QU_ge s hD1 b
  set K := s.α + 2 * s.ω * (B + 1) * (B + s.α * (B + 1))
  set X := θ.QU s T b + δ * sqNorm (restr T θ.β0 - s.α • b)
  set W := (√(θ.eD s δ) + s.α * r * √(κ + δ)) ^ 2
  have hX0 : 0 ≤ X := by simp only [X]; linarith
  have hv1 := s.one_le_v b
  have hXv : s.ω * X / s.v b ^ 2 ≤ s.ω * W :=
    (div_le_self (by positivity) (one_le_pow₀ hv1)).trans (mul_le_mul_of_nonneg_left hQd hω.le)
  have hN : 0 < 2 * (n : ℝ) * s.σ ^ 2 * s.τβ ^ 2 := by positivity
  have hS0 : 0 ≤ 2 * sqNorm h / (2 * n * s.σ ^ 2 * s.τβ ^ 2) := by positivity
  have hS1 : 2 * sqNorm h / (2 * n * s.σ ^ 2 * s.τβ ^ 2) ≤ 1 / (s.σ ^ 2 * s.τβ ^ 2) * sqNorm h := by
    have hst : 0 < s.σ ^ 2 * s.τβ ^ 2 := by positivity
    calc 2 * sqNorm h / (2 * n * s.σ ^ 2 * s.τβ ^ 2) = sqNorm h / (n * (s.σ ^ 2 * s.τβ ^ 2)) := by
          field_simp
      _ ≤ sqNorm h / (s.σ ^ 2 * s.τβ ^ 2) :=
          div_le_div_of_nonneg_left hmh hst (le_mul_of_one_le_left hst.le hn')
      _ = 1 / (s.σ ^ 2 * s.τβ ^ 2) * sqNorm h := by ring
  have hsq : 0 ≤ 2 * s.ω ^ 2 / s.v θ.β0 ^ 2 * (β ⬝ᵥ h) * (β ⬝ᵥ h) := by
    have := s.v_pos θ.β0
    rw [mul_assoc]; exact mul_nonneg (by positivity) (mul_self_nonneg _)
  constructor
  · have hA : s.α * s.τx ^ 2 / s.v θ.β0 * sqNorm h - s.matchedC1 B * r * sqNorm h ≤ F2 := by
      linarith
    have hB' : -((s.ω * W + δ * K ^ 2) * sqNorm h) ≤ Q2 := by
      refine le_trans ?_ hQl
      rw [neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (by linarith) hmh
    have e : s.lamD θ B κ δ r * sqNorm h = s.α * s.τx ^ 2 / s.v θ.β0 * sqNorm h
        - s.matchedC1 B * r * sqNorm h - (s.ω * W + δ * K ^ 2) * sqNorm h := by
      simp only [lamD, W, K]; ring
    linarith
  · have hc1r : s.matchedC1 B * r * sqNorm h ≤ s.matchedC1 B * sqNorm h :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc1.le hr1) hmh
    have hQ2 : Q2 ≤ (κ * K ^ 2 + s.ω * s.τx ^ 2 * (B + s.α * (B + 1)) ^ 2) * sqNorm h := by
      refine hQu.trans (mul_le_mul_of_nonneg_right ?_ hmh)
      have : s.ω * δ * (B + s.α * (B + 1)) ^ 2 ≤ s.ω * s.τx ^ 2 * (B + s.α * (B + 1)) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hω.le) (sq_nonneg _)
      linarith
    have e : (s.lamPlus B κ - 1) * sqNorm h = (s.α * s.τx ^ 2 + 2 * s.ω ^ 2 * B ^ 2) * sqNorm h
        + s.matchedC1 B * sqNorm h
        + (κ * K ^ 2 + s.ω * s.τx ^ 2 * (B + s.α * (B + 1)) ^ 2) * sqNorm h
        + 1 / (s.σ ^ 2 * s.τβ ^ 2) * sqNorm h := by
      simp only [lamPlus, K]; ring
    linarith

/-- Theorem `appC:thm:identification`(b), the third derivative, for one `T ⊇ S₀`.

Status: proved. -/
theorem opBound_three_popJ (hn : 0 < n) {B δ κ : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    {T : Finset (Fin p)} (hT : θ.supp ⊆ T)
    (hD1 : ∀ v : Fin p → ℝ, (∀ j ∉ T, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hδ : δ ≤ s.τx ^ 2) (hκ : 0 ≤ κ) (b : T → ℝ) :
    OpBound 3 (s.popJ θ T) b (s.idC2 B κ) := by
  have hβ : √(sqNorm (restr T θ.β0)) ≤ B := by rw [sqNorm_restr (θ.β0_zero_off hT)]; exact hB
  intro u
  rw [s.iteratedFDeriv_popJ θ hn hT, iteratedFDeriv_three_sqNorm_div, add_zero, idC2, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (s.opBound_three_Fm hβ b u)
    (θ.opBound_three_QU s hT hB hD1 hδ hκ b u))

/-- Theorem `appC:thm:identification`(c), the separation bound, for one `T ⊇ S₀`.

Status: proved. -/
theorem popJ_sep (hn : 0 < n) {B δ κ ε₀ r : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    {T : Finset (Fin p)} (hT : θ.supp ⊆ T)
    (hD1 : ∀ v : Fin p → ℝ, (∀ j ∉ T, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hδ0 : 0 ≤ δ) (hr : 0 < r) (hD2a : s.D2a θ B ε₀ δ r) {b : T → ℝ}
    (hb : r ≤ √(sqNorm (b - restr T θ.β0))) :
    ε₀ * s.DeltaM B r ≤ s.popJ θ T b - s.popJ θ T (restr T θ.β0) := by
  have h0 := θ.β0_zero_off hT
  have hβ : √(sqNorm (restr T θ.β0)) ≤ B := by rw [sqNorm_restr h0]; exact hB
  rw [s.popJ_split θ hn hT, s.popJ_split θ hn hT]
  have h1 := s.Fm_sub_ge_DeltaM hβ hr hb
  have h2 := θ.QU_div_ge s hT hB hD1 hδ0 b
  have h3 := (θ.QU_self s hT hD1 hδ0).2.1
  have hv := s.v_restr θ hT
  have hvp := s.v_pos θ.β0
  have h3' : θ.QU s T (restr T θ.β0) / (2 * s.v (restr T θ.β0)) ≤ θ.eD s δ / (2 * s.v θ.β0) := by
    rw [hv]; exact div_le_div_of_nonneg_right h3 (by positivity)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  have hN : 0 < 2 * (n : ℝ) * s.σ ^ 2 * s.τβ ^ 2 := by positivity
  have h4 : 0 ≤ sqNorm b / (2 * n * s.σ ^ 2 * s.τβ ^ 2) := div_nonneg (sqNorm_nonneg _) hN.le
  have h5 : sqNorm (restr T θ.β0) / (2 * n * s.σ ^ 2 * s.τβ ^ 2) ≤
      B ^ 2 / (2 * n * s.σ ^ 2 * s.τβ ^ 2) :=
    div_le_div_of_nonneg_right (θ.sqNorm_restr_le hT hB) hN.le
  unfold D2a at hD2a
  nlinarith

/-- Theorem `appC:thm:identification`(c), the minimizer, for one `T ⊇ S₀`: `E₀[J_T]` has a unique
global minimizer, at distance less than `r` from `β_{0,T}`.

Status: proved. -/
theorem popJ_exists_unique_min (hn : 0 < n) {B δ κ ε₀ r : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    {T : Finset (Fin p)} (hT : θ.supp ⊆ T)
    (hD1 : ∀ v : Fin p → ℝ, (∀ j ∉ T, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2) (hκ : 0 ≤ κ) (hr : s.RadiusCond B r) (hε : 0 < ε₀)
    (hD2a : s.D2a θ B ε₀ δ r) (hlam : 0 < s.lamD θ B κ δ r) :
    ∃ bT : T → ℝ, (∀ b, s.popJ θ T bT ≤ s.popJ θ T b) ∧ √(sqNorm (bT - restr T θ.β0)) < r ∧
      ∀ b', (∀ b, s.popJ θ T b' ≤ s.popJ θ T b) → b' = bT := by
  have hJ := s.contDiff_popJ θ hn T
  have hr1 : r ≤ 1 := (le_min_iff.mp hr.2).1
  have hΔ : 0 < ε₀ * s.DeltaM B r := mul_pos hε (s.DeltaM_pos hr.1)
  have hin : ∀ m : T → ℝ, (∀ b, s.popJ θ T m ≤ s.popJ θ T b) →
      √(sqNorm (m - restr T θ.β0)) < r := by
    intro m hm
    by_contra hc
    push Not at hc
    have h1 := s.popJ_sep θ hn hB hT hD1 hδ0 hr.1 hD2a hc
    have h2 := hm (restr T θ.β0)
    linarith
  obtain ⟨m, hm⟩ := s.exists_popJ_min θ hn T
  refine ⟨m, hm, hin m hm, fun m' hm' ↦ ?_⟩
  have hφ := hasDerivAt_line_one hJ m (m' - m)
  have hφ' := hasDerivAt_line_two hJ m (m' - m)
  have h0 : iteratedFDeriv ℝ 1 (s.popJ θ T) (m + (0 : ℝ) • (m' - m)) (fun _ ↦ m' - m) = 0 := by
    have hmin : IsLocalMin (fun t : ℝ ↦ s.popJ θ T (m + t • (m' - m))) 0 :=
      Filter.Eventually.of_forall fun t ↦ by simpa using hm (m + t • (m' - m))
    exact hmin.hasDerivAt_eq_zero (hφ 0)
  have hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, s.lamD θ B κ δ r * sqNorm (m' - m) ≤
      iteratedFDeriv ℝ 2 (s.popJ θ T) (m + t • (m' - m)) ![m' - m, m' - m] := fun t ht ↦
    (s.hess_popJ_bounds θ hn hB hT hD1 hδ0 hδ hκ hr1
      (seg_mem_ball (hin m hm).le (hin m' hm').le ht) (m' - m)).1
  have ht := taylor_lower (φ := fun t ↦ s.popJ θ T (m + t • (m' - m))) hφ hφ' hK
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at ht h0
  rw [h0] at ht
  have h1 := hm' m
  have hd : sqNorm (m' - m) = 0 := by
    by_contra hne
    have := mul_pos hlam (lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm hne))
    linarith
  exact sub_eq_zero.mp ((sqNorm_eq_zero_iff _).mp hd)

/-! ### The pseudo-true coefficient -/

/-- The pseudo-true coefficient `β⋆`: a chosen global minimizer of `E₀[J_{S₀}]` (one exists for
`0 < n`, `exists_popJ_min`; its uniqueness is Theorem `appC:thm:identification`(a)). For `n = 0`,
where the paper's criterion is undefined, it is `0` if no minimizer exists. -/
noncomputable def betaStar : θ.supp → ℝ := by
  classical
  exact if h : ∃ b : θ.supp → ℝ, ∀ b', s.popJ θ θ.supp b ≤ s.popJ θ θ.supp b' then h.choose else 0

/-- `β⋆` is a global minimizer of `E₀[J_{S₀}]`.

Status: proved. -/
theorem betaStar_min (hn : 0 < n) (b : θ.supp → ℝ) :
    s.popJ θ θ.supp (s.betaStar θ) ≤ s.popJ θ θ.supp b := by
  have h := s.exists_popJ_min θ hn θ.supp
  unfold betaStar
  rw [dite_eq_left h]
  exact h.choose_spec b

/-- The gradient of `E₀[J_{S₀}]` at `β_{0,S₀}` in a direction `d`, from `appC:eq:gradient`:
`-α(1 - α)⟨(G_{S₀} - τ_x²I)β₀, d⟩/v - ωQ_{S₀}(β₀)⟨β₀, d⟩/v² + ⟨β₀, d⟩/(nσ²τ_β²)` with
`v = v(β₀)` and `Q_{S₀}(β₀) = (1 - α)² β₀ᵀ(G_{S₀} - τ_x²I)β₀`.

Status: proved. -/
theorem popGrad_supp_dot (d : θ.supp → ℝ) :
    s.popGrad θ θ.supp (restr θ.supp θ.β0) ⬝ᵥ d =
      -(s.α * (1 - s.α) * ((θ.AU s θ.supp *ᵥ restr θ.supp θ.β0) ⬝ᵥ d) /
          s.v (restr θ.supp θ.β0))
      - s.ω * (1 - s.α) ^ 2 * (restr θ.supp θ.β0 ⬝ᵥ (θ.AU s θ.supp *ᵥ restr θ.supp θ.β0))
          * (restr θ.supp θ.β0 ⬝ᵥ d) / s.v (restr θ.supp θ.β0) ^ 2
      + (restr θ.supp θ.β0 ⬝ᵥ d) / (n * s.σ ^ 2 * s.τβ ^ 2) := by
  set U := θ.supp
  set β := restr U θ.β0
  set A := θ.Gblk s U U
  have h0 := θ.β0_zero_off (subset_refl U)
  have hq0 : θ.β0 ⬝ᵥ (θ.G s *ᵥ θ.β0) = β ⬝ᵥ (A *ᵥ β) := (quad_restr _ h0).symm
  have hHb : s.popH θ U *ᵥ β = s.α ^ 2 • (A *ᵥ β + s.τz ^ 2 • β) := by
    simp [popH, A, smul_mulVec, add_mulVec, one_mulVec]
  have hg : s.popg θ U = s.α • (A *ᵥ β) := rfl
  have hAU : θ.AU s U *ᵥ β = A *ᵥ β - s.τx ^ 2 • β := by
    simp [Truth.AU, A, sub_mulVec, smul_mulVec, one_mulVec]
  have hsym : (A *ᵥ β) ⬝ᵥ β = β ⬝ᵥ (A *ᵥ β) := dotProduct_comm _ _
  rw [popGrad_dot, popr, hHb, hg, hAU, hq0]
  simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
    dotProduct_sub, smul_eq_mul, hsym]
  rw [← sqNorm_eq_dot, Scales.v]
  generalize (A *ᵥ β) ⬝ᵥ d = a
  generalize β ⬝ᵥ (A *ᵥ β) = q
  generalize β ⬝ᵥ d = c
  generalize sqNorm β = m
  obtain ⟨_, hid2, hid3⟩ := s.identities
  have hα := s.α_pos
  have hω := s.ω_pos
  have hz : s.τz ^ 2 = s.ω / s.α := by
    rw [eq_div_iff hα.ne']
    exact mul_left_cancel₀ hα.ne' (by linear_combination hid2)
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  rw [hz]
  rw [hid3]
  field_simp
  ring

/-- `|kw| ≤ kW` for `k ≥ 0` and `|w| ≤ W`. -/
lemma abs_mul_le_of_nonneg' {k w W : ℝ} (hk : 0 ≤ k) (hw : |w| ≤ W) : |k * w| ≤ k * W := by
  rw [abs_mul, abs_of_nonneg hk]; exact mul_le_mul_of_nonneg_left hw hk

/-- The bound `|∇E₀[J_{S₀}](β₀)ᵀd| ≤ λ_D h_D ‖d‖` of the proof of `appC:thm:identification`(a),
with `λ_D h_D` written out.

Status: proved. -/
theorem abs_popGrad_supp_dot_le {B : ℝ} (hB : √(sqNorm θ.β0) ≤ B) (d : θ.supp → ℝ) :
    |s.popGrad θ θ.supp (restr θ.supp θ.β0) ⬝ᵥ d| ≤
      ((s.α * (1 - s.α) / s.v θ.β0 + s.ω * (1 - s.α) ^ 2 * sqNorm θ.β0 / s.v θ.β0 ^ 2)
        * s.calErr θ + B / (n * s.σ ^ 2 * s.τβ ^ 2)) * √(sqNorm d) := by
  have h0 := θ.β0_zero_off (subset_refl θ.supp)
  rw [s.popGrad_supp_dot θ d, s.v_restr θ (subset_refl _)]
  set β := restr θ.supp θ.β0
  set E := s.calErr θ
  set y := θ.AU s θ.supp *ᵥ β
  have hE : √(sqNorm y) = E := rfl
  have hm : sqNorm β = sqNorm θ.β0 := sqNorm_restr h0
  have hβ : √(sqNorm β) ≤ B := by rw [hm]; exact hB
  have hα := s.α_pos
  have h1α : 0 ≤ 1 - s.α := by linarith [s.α_lt_one]
  have hω := s.ω_pos
  have hv := s.v_pos θ.β0
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd0 := Real.sqrt_nonneg (sqNorm d)
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have hm0 := Real.sqrt_nonneg (sqNorm β)
  have hmm : √(sqNorm β) * √(sqNorm β) = sqNorm θ.β0 := by
    rw [Real.mul_self_sqrt (sqNorm_nonneg _), hm]
  set k1 := s.α * (1 - s.α) / s.v θ.β0
  set k2 := s.ω * (1 - s.α) ^ 2 / s.v θ.β0 ^ 2
  set k3 := 1 / (n * s.σ ^ 2 * s.τβ ^ 2)
  have hk1 : 0 ≤ k1 := div_nonneg (mul_nonneg hα.le h1α) hv.le
  have hk2 : 0 ≤ k2 := div_nonneg (mul_nonneg hω.le (pow_nonneg h1α 2)) (by positivity)
  have hk3 : 0 ≤ k3 := div_nonneg zero_le_one (by positivity)
  have e : -(s.α * (1 - s.α) * (y ⬝ᵥ d) / s.v θ.β0) - s.ω * (1 - s.α) ^ 2 * (β ⬝ᵥ y) * (β ⬝ᵥ d)
      / s.v θ.β0 ^ 2 + (β ⬝ᵥ d) / (n * s.σ ^ 2 * s.τβ ^ 2) =
      -(k1 * (y ⬝ᵥ d)) - k2 * ((β ⬝ᵥ y) * (β ⬝ᵥ d)) + k3 * (β ⬝ᵥ d) := by
    simp only [k1, k2, k3]; ring
  have eR : ((k1 + s.ω * (1 - s.α) ^ 2 * sqNorm θ.β0 / s.v θ.β0 ^ 2) * E
      + B / (n * s.σ ^ 2 * s.τβ ^ 2)) * √(sqNorm d) =
      k1 * (E * √(sqNorm d)) + k2 * (sqNorm θ.β0 * E * √(sqNorm d)) + k3 * (B * √(sqNorm d)) := by
    simp only [k2, k3]; ring
  rw [e, eR]
  have h1 : |y ⬝ᵥ d| ≤ E * √(sqNorm d) := by rw [← hE]; exact abs_dot_le _ _
  have h2 : |β ⬝ᵥ y| ≤ √(sqNorm β) * E := by rw [← hE]; exact abs_dot_le _ _
  have h3 : |β ⬝ᵥ d| ≤ √(sqNorm β) * √(sqNorm d) := abs_dot_le _ _
  have h23 : |(β ⬝ᵥ y) * (β ⬝ᵥ d)| ≤ sqNorm θ.β0 * E * √(sqNorm d) := by
    rw [abs_mul]
    calc |β ⬝ᵥ y| * |β ⬝ᵥ d| ≤ (√(sqNorm β) * E) * (√(sqNorm β) * √(sqNorm d)) :=
          mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
      _ = sqNorm θ.β0 * E * √(sqNorm d) := by rw [← hmm]; ring
  have h3' : |β ⬝ᵥ d| ≤ B * √(sqNorm d) := h3.trans (mul_le_mul_of_nonneg_right hβ hd0)
  have a1 := abs_le.mp (abs_mul_le_of_nonneg' hk1 h1)
  have a2 := abs_le.mp (abs_mul_le_of_nonneg' hk2 h23)
  have a3 := abs_le.mp (abs_mul_le_of_nonneg' hk3 h3')
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- `h_D ≥ 0` when `λ_D > 0`. -/
lemma hD_nonneg {B κ δ r : ℝ} (hB : √(sqNorm θ.β0) ≤ B) (hlam : 0 < s.lamD θ B κ δ r) :
    0 ≤ s.hD θ B κ δ r := by
  have hα := s.α_pos
  have h1α : 0 ≤ 1 - s.α := by linarith [s.α_lt_one]
  have hω := s.ω_pos
  have hv := s.v_pos θ.β0
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  have hE : 0 ≤ s.calErr θ := Real.sqrt_nonneg _
  refine div_nonneg (add_nonneg (mul_nonneg (add_nonneg (div_nonneg (mul_nonneg hα.le h1α) hv.le)
    (div_nonneg (mul_nonneg (mul_nonneg hω.le (pow_nonneg h1α 2)) (sqNorm_nonneg _))
      (by positivity))) hE) (div_nonneg hB0 (by positivity))) hlam.le

/-! ### Theorem `appC:thm:identification` -/

/-- Theorem `appC:thm:identification` (Identification), at a fixed `n ≥ 1`. Assume C1
(`‖β₀‖ ≤ B`), D1 with `0 ≤ δ ≤ τ_x²` and `κ ≥ 0` on every `U ∈ 𝒰`, the radius condition
`appC:eq:radius`, `ε₀ > 0` and D2.

(a) `β⋆ = betaStar` is the unique global minimizer of `E₀[J_{S₀}]`, and
`‖β⋆ - β_{0,S₀}‖ ≤ h_D ≤ r/4`.

(b) For every `T ∈ 𝒰` and `‖b - β_{0,T}‖ ≤ r`: `λ_D I ⪯ ∇²E₀[J_T](b) ⪯ (λ_+ - 1)I` (on the
diagonal of `D²E₀[J_T](b)`), `‖D³E₀[J_T](b)‖_op ≤ c₂` with `c₂ = idC2`, and
`λ_D ≥ ε₀ατ_x²/{2(1 + ωB²)}`.

(c) For every `T ∈ 𝒰` and `‖b - β_{0,T}‖ ≥ r`: `E₀[J_T](b) - E₀[J_T](β_{0,T}) ≥ ε₀Δᵐ`; and
`E₀[J_T]` has a unique global minimizer, at distance less than `r` from `β_{0,T}`.

Status: proved. -/
theorem identification (hn : 0 < n) {sbar : ℕ} {B κ δ ε₀ r : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hr : s.RadiusCond B r) (hε : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r) :
    ((∀ b, s.popJ θ θ.supp (s.betaStar θ) ≤ s.popJ θ θ.supp b) ∧
      (∀ b', (∀ b, s.popJ θ θ.supp b' ≤ s.popJ θ θ.supp b) → b' = s.betaStar θ) ∧
      √(sqNorm (s.betaStar θ - restr θ.supp θ.β0)) ≤ s.hD θ B κ δ r ∧
      s.hD θ B κ δ r ≤ r / 4) ∧
    (ε₀ * (s.α * s.τx ^ 2) / (2 * (1 + s.ω * B ^ 2)) ≤ s.lamD θ B κ δ r ∧
      ∀ T ∈ θ.calU sbar, ∀ b : T → ℝ, √(sqNorm (b - restr T θ.β0)) ≤ r →
        (∀ h, s.lamD θ B κ δ r * sqNorm h ≤ iteratedFDeriv ℝ 2 (s.popJ θ T) b ![h, h] ∧
          iteratedFDeriv ℝ 2 (s.popJ θ T) b ![h, h] ≤ (s.lamPlus B κ - 1) * sqNorm h) ∧
        OpBound 3 (s.popJ θ T) b (s.idC2 B κ)) ∧
    (∀ T ∈ θ.calU sbar,
      (∀ b : T → ℝ, r ≤ √(sqNorm (b - restr T θ.β0)) →
        ε₀ * s.DeltaM B r ≤ s.popJ θ T b - s.popJ θ T (restr T θ.β0)) ∧
      ∃ bT : T → ℝ, (∀ b, s.popJ θ T bT ≤ s.popJ θ T b) ∧ √(sqNorm (bT - restr T θ.β0)) < r ∧
        ∀ b', (∀ b, s.popJ θ T b' ≤ s.popJ θ T b) → b' = bT) := by
  obtain ⟨hD2a, hlamge, hD2c⟩ := hD2
  have hr1 : r ≤ 1 := (le_min_iff.mp hr.2).1
  have hω := s.ω_pos
  have ha : 0 < s.α * s.τx ^ 2 := mul_pos s.α_pos (pow_pos s.τx_pos 2)
  have hlam : 0 < s.lamD θ B κ δ r := lt_of_lt_of_le (by positivity) hlamge
  have hsub : ∀ T ∈ θ.calU sbar, θ.supp ⊆ T := fun T hT ↦ (Truth.mem_calU.mp hT).1
  have hpartc : ∀ T ∈ θ.calU sbar,
      (∀ b : T → ℝ, r ≤ √(sqNorm (b - restr T θ.β0)) →
        ε₀ * s.DeltaM B r ≤ s.popJ θ T b - s.popJ θ T (restr T θ.β0)) ∧
      ∃ bT : T → ℝ, (∀ b, s.popJ θ T bT ≤ s.popJ θ T b) ∧ √(sqNorm (bT - restr T θ.β0)) < r ∧
        ∀ b', (∀ b, s.popJ θ T b' ≤ s.popJ θ T b) → b' = bT := fun T hT ↦
    ⟨fun b hb ↦ s.popJ_sep θ hn hB (hsub T hT) (hD1 T hT) hδ0 hr.1 hD2a hb,
      s.popJ_exists_unique_min θ hn hB (hsub T hT) (hD1 T hT) hδ0 hδ hκ hr hε hD2a hlam⟩
  refine ⟨?_, ⟨hlamge, fun T hT b hb ↦ ⟨fun h ↦
    s.hess_popJ_bounds θ hn hB (hsub T hT) (hD1 T hT) hδ0 hδ hκ hr1 hb h,
    s.opBound_three_popJ θ hn hB (hsub T hT) (hD1 T hT) hδ hκ b⟩⟩, hpartc⟩
  -- part (a)
  have hS : θ.supp ∈ θ.calU sbar := Truth.mem_calU.mpr ⟨subset_refl _, by simp⟩
  obtain ⟨m, hm, hmr, huniq⟩ := (hpartc θ.supp hS).2
  have hbs := s.betaStar_min θ hn
  have heq : s.betaStar θ = m := huniq _ hbs
  refine ⟨hbs, fun b' hb' ↦ (huniq b' hb').trans heq.symm, ?_, hD2c⟩
  set bs := s.betaStar θ
  set β := restr θ.supp θ.β0
  set d := β - bs
  have hJ := s.contDiff_popJ θ hn θ.supp
  have hφ := hasDerivAt_line_one hJ bs d
  have hφ' := hasDerivAt_line_two hJ bs d
  have hbsr : √(sqNorm (bs - β)) ≤ r := by rw [heq]; exact hmr.le
  have hβr : √(sqNorm (β - β)) ≤ r := by
    rw [sub_self, show sqNorm (0 : θ.supp → ℝ) = 0 by simp [sqNorm], Real.sqrt_zero]
    exact hr.1.le
  have hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, s.lamD θ B κ δ r * sqNorm d ≤
      iteratedFDeriv ℝ 2 (s.popJ θ θ.supp) (bs + t • d) ![d, d] := fun t ht ↦
    (s.hess_popJ_bounds θ hn hB (subset_refl _) (hD1 _ hS) hδ0 hδ hκ hr1
      (seg_mem_ball hbsr hβr ht) d).1
  have hinc := deriv_increment_ge hφ' hK
  have h0 : iteratedFDeriv ℝ 1 (s.popJ θ θ.supp) (bs + (0 : ℝ) • d) (fun _ ↦ d) = 0 := by
    have hmin : IsLocalMin (fun t : ℝ ↦ s.popJ θ θ.supp (bs + t • d)) 0 :=
      Filter.Eventually.of_forall fun t ↦ by simpa using hbs (bs + t • d)
    exact hmin.hasDerivAt_eq_zero (hφ 0)
  have h1 : iteratedFDeriv ℝ 1 (s.popJ θ θ.supp) (bs + (1 : ℝ) • d) (fun _ ↦ d) =
      s.popGrad θ θ.supp β ⬝ᵥ d := by
    have := (hφ 1).unique (s.hasDerivAt_E0_J_line θ hn θ.supp bs d 1)
    rw [this, one_smul, add_sub_cancel]
  rw [h0, h1, zero_add] at hinc
  have hg := s.abs_popGrad_supp_dot_le θ hB d
  have hlh : s.lamD θ B κ δ r * s.hD θ B κ δ r =
      (s.α * (1 - s.α) / s.v θ.β0 + s.ω * (1 - s.α) ^ 2 * sqNorm θ.β0 / s.v θ.β0 ^ 2)
        * s.calErr θ + B / (n * s.σ ^ 2 * s.τβ ^ 2) := by
    rw [hD]; field_simp
  rw [← hlh] at hg
  have hle : s.lamD θ B κ δ r * sqNorm d ≤
      s.lamD θ B κ δ r * s.hD θ B κ δ r * √(sqNorm d) := hinc.trans ((le_abs_self _).trans hg)
  have hx := Real.sqrt_nonneg (sqNorm d)
  have hxx : sqNorm d = √(sqNorm d) * √(sqNorm d) := (Real.mul_self_sqrt (sqNorm_nonneg _)).symm
  have hh0 := s.hD_nonneg θ hB hlam
  rw [Scales.sqNorm_sub_comm']
  by_contra hc
  push Not at hc
  have : s.lamD θ B κ δ r * s.hD θ B κ δ r * √(sqNorm d) <
      s.lamD θ B κ δ r * sqNorm d := by
    calc s.lamD θ B κ δ r * s.hD θ B κ δ r * √(sqNorm d)
        < s.lamD θ B κ δ r * √(sqNorm d) * √(sqNorm d) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hc hlam) (hh0.trans_lt hc)
      _ = s.lamD θ B κ δ r * sqNorm d := by rw [mul_assoc, ← hxx]
  linarith

/-! ### Lemma `appC:lem:Dprime` -/

/-- The radius `r` of Lemma `appC:lem:Dprime`:
`min{1, ατ_x²/(2(1 + ωB²)c₁), (τ_x²/(16αωκ(1 + ωB²)))^{1/2}}`, the third term omitted when
`κ = 0`. -/
noncomputable def rCal (B κ : ℝ) : ℝ :=
  if κ = 0 then min 1 (s.α * s.τx ^ 2 / (2 * (1 + s.ω * B ^ 2) * s.matchedC1 B))
  else min (min 1 (s.α * s.τx ^ 2 / (2 * (1 + s.ω * B ^ 2) * s.matchedC1 B)))
    (√(s.τx ^ 2 / (16 * s.α * s.ω * κ * (1 + s.ω * B ^ 2))))

/-- The radius `r₃ = min{1, ατ_x²/(4ω(2α²κ + ατ_x² + 2ωB))}` of Lemma `appC:lem:Dprime`. -/
noncomputable def r3Cal (B κ : ℝ) : ℝ :=
  min 1 (s.α * s.τx ^ 2 / (4 * s.ω * (2 * s.α ^ 2 * κ + s.α * s.τx ^ 2 + 2 * s.ω * B)))

/-- The constant `C₁` of the proof of `appC:lem:Dprime` (explicit). -/
noncomputable def calC1 (B : ℝ) : ℝ :=
  (1 - s.α) ^ 2 * (B + B ^ 2) + B ^ 2 + s.α ^ 2 / s.ω + 2 * s.ω * ((1 - s.α) ^ 2 * (B + B ^ 2))
    + 2 * s.ω * s.α ^ 2 + (s.α + 2 * s.ω * (B + 1) * (B + s.α * (B + 1))) ^ 2 + s.α ^ 2

/-- The constant `C₂` of `appC:eq:hD-uD` (explicit). -/
noncomputable def calC2 (B : ℝ) : ℝ :=
  (s.α * (1 - s.α) + s.ω * (1 - s.α) ^ 2 * B ^ 2) * (4 * (1 + s.ω * B ^ 2) / (s.α * s.τx ^ 2))

/-- The numerator of the `1/n` term of `appC:eq:hD-uD`, `4(1 + ωB²)B/(ατ_x²σ²τ_β²)`. -/
noncomputable def calC3 (B : ℝ) : ℝ :=
  4 * (1 + s.ω * B ^ 2) * B / (s.α * s.τx ^ 2 * s.σ ^ 2 * s.τβ ^ 2)

/-- The threshold `c₂` of Lemma `appC:lem:Dprime` (explicit): the largest number below `τ_x²/2`
with `2C₁c₂ ≤ min{Δᵐ/4, ατ_x²/(8(1 + ωB²))}` and `C₂c₂ ≤ min{r/8, r₃/4}`, up to the `+1` in the
denominators. -/
noncomputable def calThr (B κ : ℝ) : ℝ :=
  min (s.τx ^ 2 / 2) (min
    (min (s.DeltaM B (s.rCal B κ) / 4) (s.α * s.τx ^ 2 / (8 * (1 + s.ω * B ^ 2)))
      / (2 * s.calC1 B + 1))
    (min (s.rCal B κ / 8) (s.r3Cal B κ / 4) / (s.calC2 B + 1)))

/-- The radius `rCal` satisfies `appC:eq:radius`, and its third term gives
`2ωα²r²κ ≤ ατ_x²/{8(1 + ωB²)}`. -/
lemma rCal_props {B κ : ℝ} (hκ : 0 ≤ κ) :
    s.RadiusCond B (s.rCal B κ) ∧
      2 * s.ω * s.α ^ 2 * s.rCal B κ ^ 2 * κ ≤ s.α * s.τx ^ 2 / (8 * (1 + s.ω * B ^ 2)) := by
  have hω := s.ω_pos
  have hα := s.α_pos
  have hτ := pow_pos s.τx_pos 2
  have hc1 := s.matchedC1_pos B
  have hL : 0 < 1 + s.ω * B ^ 2 := by positivity
  have hq : 0 < s.α * s.τx ^ 2 / (2 * (1 + s.ω * B ^ 2) * s.matchedC1 B) := by positivity
  have h8 : 0 < s.α * s.τx ^ 2 / (8 * (1 + s.ω * B ^ 2)) := by positivity
  rcases eq_or_lt_of_le hκ with h0 | hpos
  · subst h0
    simp only [rCal, ite_true, mul_zero]
    exact ⟨⟨lt_min one_pos hq, le_rfl⟩, h8.le⟩
  · have hne : κ ≠ 0 := hpos.ne'
    simp only [rCal, hne, ite_false]
    have hs : 0 < s.τx ^ 2 / (16 * s.α * s.ω * κ * (1 + s.ω * B ^ 2)) := by positivity
    refine ⟨⟨lt_min (lt_min one_pos hq) (Real.sqrt_pos.mpr hs), min_le_left _ _⟩, ?_⟩
    set r := min (min 1 (s.α * s.τx ^ 2 / (2 * (1 + s.ω * B ^ 2) * s.matchedC1 B)))
      (√(s.τx ^ 2 / (16 * s.α * s.ω * κ * (1 + s.ω * B ^ 2))))
    have hr0 : 0 ≤ r := le_min (le_min zero_le_one hq.le) (Real.sqrt_nonneg _)
    have hr2 : r ^ 2 ≤ s.τx ^ 2 / (16 * s.α * s.ω * κ * (1 + s.ω * B ^ 2)) := by
      have := pow_le_pow_left₀ hr0 (min_le_right _ _ : r ≤ _) 2
      rwa [Real.sq_sqrt hs.le] at this
    have hk : 0 ≤ 2 * s.ω * s.α ^ 2 * κ := by positivity
    calc 2 * s.ω * s.α ^ 2 * r ^ 2 * κ = (2 * s.ω * s.α ^ 2 * κ) * r ^ 2 := by ring
      _ ≤ (2 * s.ω * s.α ^ 2 * κ) * (s.τx ^ 2 / (16 * s.α * s.ω * κ * (1 + s.ω * B ^ 2))) :=
          mul_le_mul_of_nonneg_left hr2 hk
      _ = s.α * s.τx ^ 2 / (8 * (1 + s.ω * B ^ 2)) := by field_simp; ring

/-- `0 < r₃ ≤ 1` and `ωr₃(2α²κ + ατ_x² + 2ωB) ≤ ατ_x²/4`. -/
lemma r3Cal_props {B κ : ℝ} (hB0 : 0 ≤ B) (hκ : 0 ≤ κ) :
    0 < s.r3Cal B κ ∧ s.r3Cal B κ ≤ 1 ∧
      s.ω * s.r3Cal B κ * (2 * s.α ^ 2 * κ + s.α * s.τx ^ 2 + 2 * s.ω * B) ≤
        s.α * s.τx ^ 2 / 4 := by
  have hω := s.ω_pos
  have hα := s.α_pos
  have hτ := pow_pos s.τx_pos 2
  have hD : 0 < 2 * s.α ^ 2 * κ + s.α * s.τx ^ 2 + 2 * s.ω * B := by positivity
  refine ⟨lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  have h := min_le_right 1 (s.α * s.τx ^ 2 / (4 * s.ω * (2 * s.α ^ 2 * κ + s.α * s.τx ^ 2
    + 2 * s.ω * B)))
  rw [le_div_iff₀ (by positivity)] at h
  unfold r3Cal
  linarith

/-- `(x + y)² ≤ 2x² + 2y²`. -/
lemma sq_add_le_two' (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

/-- The deterministic part of Lemma `appC:lem:Dprime` at a fixed `n`: with `r = rCal`,
`r₃ = r3Cal`, `c₂ = calThr`, if the calibration error and `δ` are at most `c₂` and the two
`1/n` terms are small, then `δ < τ_x²`, `appC:eq:D2a`–`appC:eq:D3` hold with `ε₀ = ½`,
`λ_D ≥ ατ_x²/{4(1 + ωB²)}` and `h_D ≤ C₂‖(G_{S₀} - τ_x²I)β_{0,S₀}‖ + C₃/n` (`appC:eq:hD-uD`).

Status: proved. -/
theorem dprime_fixed (hn : 0 < n) {B κ δ : ℝ} (hB : √(sqNorm θ.β0) ≤ B) (hκ : 0 ≤ κ)
    (hD1 : ∀ v : Fin p → ℝ, (∀ j ∉ θ.supp, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hδ0 : 0 ≤ δ) (hE : s.calErr θ ≤ s.calThr B κ) (hδc : δ ≤ s.calThr B κ)
    (hs1 : B ^ 2 / (2 * n * s.σ ^ 2 * s.τβ ^ 2) ≤ s.DeltaM B (s.rCal B κ) / 4)
    (hs2 : s.calC3 B / n ≤ min (s.rCal B κ / 8) (s.r3Cal B κ / 4)) :
    δ < s.τx ^ 2 ∧ s.D2a θ B (1 / 2) δ (s.rCal B κ) ∧ s.D2b θ B κ (1 / 2) δ (s.rCal B κ) ∧
      s.D2c θ B κ δ (s.rCal B κ) ∧ s.D3 θ B κ (1 / 2) δ (s.rCal B κ) (s.r3Cal B κ) ∧
      s.α * s.τx ^ 2 / (4 * (1 + s.ω * B ^ 2)) ≤ s.lamD θ B κ δ (s.rCal B κ) ∧
      s.hD θ B κ δ (s.rCal B κ) ≤ s.calC2 B * s.calErr θ + s.calC3 B / n := by
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  have hω := s.ω_pos
  have hα := s.α_pos
  have h1α : 0 ≤ 1 - s.α := by linarith [s.α_lt_one]
  have hτ := pow_pos s.τx_pos 2
  have ha : 0 < s.α * s.τx ^ 2 := mul_pos hα hτ
  have hσ := s.σ_pos
  have hτβ := s.τβ_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc1 := s.matchedC1_pos B
  have hL : 1 ≤ 1 + s.ω * B ^ 2 := by have := mul_nonneg hω.le (sq_nonneg B); linarith
  have hL0 : 0 < 1 + s.ω * B ^ 2 := by linarith
  obtain ⟨hrad, hrk⟩ := s.rCal_props (B := B) hκ
  obtain ⟨h3pos, h31, h3k⟩ := s.r3Cal_props hB0 hκ
  set r := s.rCal B κ
  set r₃ := s.r3Cal B κ
  have hr0 := hrad.1
  have hr1 : r ≤ 1 := (le_min_iff.mp hrad.2).1
  have hΔ : 0 < s.DeltaM B r := s.DeltaM_pos hr0
  set C₁ := s.calC1 B
  set C₂ := s.calC2 B
  set c := s.calThr B κ
  set E := s.calErr θ
  set e := θ.eD s δ
  set v := s.v θ.β0
  set K := s.α + 2 * s.ω * (B + 1) * (B + s.α * (B + 1))
  set e₁ := (1 - s.α) ^ 2 * (B + B ^ 2)
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have he₁ : 0 ≤ e₁ := by positivity
  have hC₁ : C₁ = e₁ + B ^ 2 + s.α ^ 2 / s.ω + 2 * s.ω * e₁ + 2 * s.ω * s.α ^ 2 + K ^ 2
      + s.α ^ 2 := rfl
  have hq0 : 0 ≤ s.α ^ 2 / s.ω := by positivity
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by
    have : 0 ≤ s.α * (1 - s.α) + s.ω * (1 - s.α) ^ 2 * B ^ 2 := by positivity
    exact mul_nonneg this (by positivity)
  -- the threshold
  have hm₁ : 0 < min (s.DeltaM B r / 4) (s.α * s.τx ^ 2 / (8 * (1 + s.ω * B ^ 2))) :=
    lt_min (by positivity) (by positivity)
  have hm₂ : 0 < min (r / 8) (r₃ / 4) := lt_min (by positivity) (by positivity)
  have hcτ : c ≤ s.τx ^ 2 / 2 := min_le_left _ _
  have hc1' : c ≤ min (s.DeltaM B r / 4) (s.α * s.τx ^ 2 / (8 * (1 + s.ω * B ^ 2)))
      / (2 * C₁ + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hc2' : c ≤ min (r / 8) (r₃ / 4) / (C₂ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hc0 : 0 ≤ c := hE0.trans hE
  have hX : 2 * C₁ * c ≤ min (s.DeltaM B r / 4) (s.α * s.τx ^ 2 / (8 * (1 + s.ω * B ^ 2))) := by
    rw [le_div_iff₀ (by positivity)] at hc1'
    linarith
  have hY : C₂ * c ≤ min (r / 8) (r₃ / 4) := by
    rw [le_div_iff₀ (by positivity)] at hc2'
    linarith
  have hX' : C₁ * (E + δ) ≤ 2 * C₁ * c := by
    have := mul_le_mul_of_nonneg_left (by linarith : E + δ ≤ 2 * c) hC₁0
    linarith
  have hXa : C₁ * (E + δ) ≤ s.DeltaM B r / 4 := hX'.trans (hX.trans (min_le_left _ _))
  have hXb : C₁ * (E + δ) ≤ s.α * s.τx ^ 2 / (8 * (1 + s.ω * B ^ 2)) :=
    hX'.trans (hX.trans (min_le_right _ _))
  -- the mismatch energy
  have hS : θ.supp ⊆ θ.supp := subset_refl _
  have he0 : 0 ≤ e := (θ.QU_self s hS hD1 hδ0).2.2
  have hm : sqNorm θ.β0 ≤ B ^ 2 := Scales.sqNorm_le_of_sqrt_le' hB
  have hm0 := sqNorm_nonneg θ.β0
  have he : e ≤ e₁ * (E + δ) := by
    have hq := θ.AU_quad_β0 s hS
    have h0 := θ.β0_zero_off hS
    have hd := abs_dot_le (restr θ.supp θ.β0) (θ.AU s θ.supp *ᵥ restr θ.supp θ.β0)
    rw [sqNorm_restr h0] at hd
    have hd' : restr θ.supp θ.β0 ⬝ᵥ (θ.AU s θ.supp *ᵥ restr θ.supp θ.β0) ≤ B * E :=
      (le_abs_self _).trans (hd.trans (mul_le_mul_of_nonneg_right hB hE0))
    have hee : e = (1 - s.α) ^ 2 * (restr θ.supp θ.β0 ⬝ᵥ (θ.AU s θ.supp *ᵥ restr θ.supp θ.β0)
        + δ * sqNorm θ.β0) := by
      simp only [e, Truth.eD]; rw [hq]; ring
    have h1 : restr θ.supp θ.β0 ⬝ᵥ (θ.AU s θ.supp *ᵥ restr θ.supp θ.β0) + δ * sqNorm θ.β0
        ≤ (B + B ^ 2) * (E + δ) := by
      linarith [mul_le_mul_of_nonneg_left hm hδ0, mul_nonneg hB0 hδ0,
        mul_nonneg (sq_nonneg B) hE0]
    rw [hee]
    calc (1 - s.α) ^ 2 * _ ≤ (1 - s.α) ^ 2 * ((B + B ^ 2) * (E + δ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = e₁ * (E + δ) := by ring
  have hv1 : 1 ≤ v := s.one_le_v _
  have hvL : v ≤ 1 + s.ω * B ^ 2 := s.v_le_of_C1 θ hB
  have hrb := s.radius_bound θ hB hrad
  have hδE : 0 ≤ E + δ := by linarith
  -- D2b
  have hsqe : √e ^ 2 = e := Real.sq_sqrt he0
  have hsqk : √(κ + δ) ^ 2 = κ + δ := Real.sq_sqrt (by linarith)
  have hb2 : s.ω * (√e + s.α * r * √(κ + δ)) ^ 2 + δ * K ^ 2 ≤
      s.α * s.τx ^ 2 / (8 * (1 + s.ω * B ^ 2)) + C₁ * (E + δ) := by
    have h1 := sq_add_le_two' (√e) (s.α * r * √(κ + δ))
    have h2 : (s.α * r * √(κ + δ)) ^ 2 = s.α ^ 2 * r ^ 2 * κ + s.α ^ 2 * r ^ 2 * δ := by
      rw [mul_pow, mul_pow, hsqk]; ring
    have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr1
    have h3 : s.α ^ 2 * r ^ 2 * δ ≤ s.α ^ 2 * δ := by
      have := mul_le_mul_of_nonneg_left hr2 (mul_nonneg (sq_nonneg s.α) hδ0); linarith
    have h4 : s.ω * (√e + s.α * r * √(κ + δ)) ^ 2 ≤
        2 * s.ω * e + 2 * s.ω * s.α ^ 2 * r ^ 2 * κ + 2 * s.ω * (s.α ^ 2 * δ) := by
      have := mul_le_mul_of_nonneg_left h1 hω.le
      rw [hsqe, h2] at this
      have := mul_le_mul_of_nonneg_left h3 hω.le
      linarith
    have h5 : 2 * s.ω * e ≤ 2 * s.ω * e₁ * (E + δ) := by
      have := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 2 * s.ω)
      linarith
    have h6 : C₁ * (E + δ) = (e₁ + B ^ 2 + s.α ^ 2 / s.ω) * (E + δ) + 2 * s.ω * e₁ * (E + δ)
        + 2 * s.ω * s.α ^ 2 * (E + δ) + K ^ 2 * (E + δ) + s.α ^ 2 * (E + δ) := by rw [hC₁]; ring
    have h7 : 0 ≤ (e₁ + B ^ 2 + s.α ^ 2 / s.ω) * (E + δ) := by positivity
    have h8 : δ * K ^ 2 ≤ K ^ 2 * (E + δ) := by linarith [mul_nonneg (sq_nonneg K) hE0]
    have h9 : 2 * s.ω * (s.α ^ 2 * δ) ≤ 2 * s.ω * s.α ^ 2 * (E + δ) := by
      have : 0 ≤ 2 * s.ω * s.α ^ 2 := by positivity
      linarith [mul_nonneg this hE0]
    have h10 : 0 ≤ s.α ^ 2 * (E + δ) := by positivity
    linarith
  have hlam : s.α * s.τx ^ 2 / (4 * (1 + s.ω * B ^ 2)) ≤ s.lamD θ B κ δ r := by
    have e1 : s.α * s.τx ^ 2 / (4 * (1 + s.ω * B ^ 2)) =
        s.α * s.τx ^ 2 / (2 * (1 + s.ω * B ^ 2)) - 2 * (s.α * s.τx ^ 2 / (8 * (1 + s.ω * B ^ 2)))
      := by field_simp; ring
    have e2 : s.lamD θ B κ δ r = (s.α * s.τx ^ 2 / v - s.matchedC1 B * r)
        - (s.ω * (√e + s.α * r * √(κ + δ)) ^ 2 + δ * K ^ 2) := by
      simp only [lamD, v, e, K]; ring
    rw [e1, e2]
    linarith
  have hlam0 : 0 < s.lamD θ B κ δ r := lt_of_lt_of_le (by positivity) hlam
  -- h_D
  have hhD : s.hD θ B κ δ r ≤ C₂ * E + s.calC3 B / n := by
    have hnum0 : 0 ≤ (s.α * (1 - s.α) / v + s.ω * (1 - s.α) ^ 2 * sqNorm θ.β0 / v ^ 2) * E
        + B / (n * s.σ ^ 2 * s.τβ ^ 2) := by
      have : 0 ≤ s.α * (1 - s.α) / v + s.ω * (1 - s.α) ^ 2 * sqNorm θ.β0 / v ^ 2 := by
        have := s.v_pos θ.β0; positivity
      positivity
    have hk1 : s.α * (1 - s.α) / v ≤ s.α * (1 - s.α) :=
      div_le_self (mul_nonneg hα.le h1α) hv1
    have hk2 : s.ω * (1 - s.α) ^ 2 * sqNorm θ.β0 / v ^ 2 ≤ s.ω * (1 - s.α) ^ 2 * B ^ 2 :=
      (div_le_self (by positivity) (one_le_pow₀ hv1)).trans
        (mul_le_mul_of_nonneg_left hm (by positivity))
    have hnum : (s.α * (1 - s.α) / v + s.ω * (1 - s.α) ^ 2 * sqNorm θ.β0 / v ^ 2) * E
        + B / (n * s.σ ^ 2 * s.τβ ^ 2) ≤
        (s.α * (1 - s.α) + s.ω * (1 - s.α) ^ 2 * B ^ 2) * E + B / (n * s.σ ^ 2 * s.τβ ^ 2) := by
      have := mul_le_mul_of_nonneg_right (add_le_add hk1 hk2) hE0
      linarith
    calc s.hD θ B κ δ r
        ≤ ((s.α * (1 - s.α) / v + s.ω * (1 - s.α) ^ 2 * sqNorm θ.β0 / v ^ 2) * E
          + B / (n * s.σ ^ 2 * s.τβ ^ 2)) / (s.α * s.τx ^ 2 / (4 * (1 + s.ω * B ^ 2))) :=
          div_le_div_of_nonneg_left hnum0 (by positivity) hlam
      _ ≤ ((s.α * (1 - s.α) + s.ω * (1 - s.α) ^ 2 * B ^ 2) * E + B / (n * s.σ ^ 2 * s.τβ ^ 2))
          / (s.α * s.τx ^ 2 / (4 * (1 + s.ω * B ^ 2))) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = C₂ * E + s.calC3 B / n := by
          simp only [C₂, calC2, calC3]; field_simp
  have hY' : C₂ * E ≤ min (r / 8) (r₃ / 4) := (mul_le_mul_of_nonneg_left hE hC₂0).trans hY
  refine ⟨by linarith, ?_, ?_, ?_, ⟨?_, ?_⟩, hlam, hhD⟩
  · -- D2a
    show e / (2 * v) + δ * (B ^ 2 + s.α ^ 2 / s.ω) + B ^ 2 / (2 * n * s.σ ^ 2 * s.τβ ^ 2)
      ≤ (1 - 1 / 2) * s.DeltaM B r
    have h1 : e / (2 * v) ≤ e := div_le_self he0 (by linarith)
    have h2 : δ * (B ^ 2 + s.α ^ 2 / s.ω) ≤ (B ^ 2 + s.α ^ 2 / s.ω) * (E + δ) := by
      linarith [mul_nonneg (add_nonneg (sq_nonneg B) hq0) hE0]
    have h6 : C₁ * (E + δ) = e₁ * (E + δ) + (B ^ 2 + s.α ^ 2 / s.ω) * (E + δ)
        + (2 * s.ω * e₁ + 2 * s.ω * s.α ^ 2 + K ^ 2 + s.α ^ 2) * (E + δ) := by rw [hC₁]; ring
    have h7 : 0 ≤ (2 * s.ω * e₁ + 2 * s.ω * s.α ^ 2 + K ^ 2 + s.α ^ 2) * (E + δ) := by positivity
    linarith
  · -- D2b
    show s.ω * (√e + s.α * r * √(κ + δ)) ^ 2 + δ * K ^ 2
      ≤ (1 - 1 / 2) * (s.α * s.τx ^ 2 / v - s.matchedC1 B * r)
    have e1 : s.α * s.τx ^ 2 / (2 * (1 + s.ω * B ^ 2)) =
        2 * (s.α * s.τx ^ 2 / (8 * (1 + s.ω * B ^ 2))) * 2 := by field_simp; ring
    linarith
  · -- D2c
    show s.hD θ B κ δ r ≤ r / 4
    have := min_le_left (r / 8) (r₃ / 4)
    linarith
  · -- D3, first inequality
    have h1 := sq_add_le_two' (√e) (s.α * √(κ + δ) * r₃)
    have h2 : (s.α * √(κ + δ) * r₃) ^ 2 = s.α ^ 2 * κ * r₃ ^ 2 + s.α ^ 2 * δ * r₃ ^ 2 := by
      rw [mul_pow, mul_pow, hsqk]; ring
    have hr32 : r₃ ^ 2 ≤ r₃ := by rw [sq]; exact mul_le_of_le_one_left h3pos.le h31
    have h3 : s.ω * ((√e + s.α * √(κ + δ) * r₃) ^ 2 + s.α * s.τx ^ 2 * r₃ ^ 2 + 2 * s.ω * B * r₃)
        ≤ s.ω * r₃ * (2 * s.α ^ 2 * κ + s.α * s.τx ^ 2 + 2 * s.ω * B) + 2 * s.ω * e
          + 2 * s.ω * s.α ^ 2 * δ := by
      rw [hsqe, h2] at h1
      have k1 : s.α ^ 2 * κ * r₃ ^ 2 ≤ s.α ^ 2 * κ * r₃ :=
        mul_le_mul_of_nonneg_left hr32 (by positivity)
      have k2 : s.α ^ 2 * δ * r₃ ^ 2 ≤ s.α ^ 2 * δ :=
        mul_le_of_le_one_right (by positivity) (hr32.trans h31)
      have k3 : s.α * s.τx ^ 2 * r₃ ^ 2 ≤ s.α * s.τx ^ 2 * r₃ :=
        mul_le_mul_of_nonneg_left hr32 ha.le
      have : (√e + s.α * √(κ + δ) * r₃) ^ 2 + s.α * s.τx ^ 2 * r₃ ^ 2 + 2 * s.ω * B * r₃ ≤
          r₃ * (2 * s.α ^ 2 * κ + s.α * s.τx ^ 2 + 2 * s.ω * B) + 2 * e + 2 * s.α ^ 2 * δ := by
        linarith
      have := mul_le_mul_of_nonneg_left this hω.le
      linarith
    have h5 : 2 * s.ω * e ≤ 2 * s.ω * e₁ * (E + δ) := by
      have := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 2 * s.ω)
      linarith
    have h6 : C₁ * (E + δ) = (e₁ + B ^ 2 + s.α ^ 2 / s.ω + K ^ 2) * (E + δ)
        + 2 * s.ω * e₁ * (E + δ) + 2 * s.ω * s.α ^ 2 * (E + δ) + s.α ^ 2 * (E + δ) := by
      rw [hC₁]; ring
    have h7 : 0 ≤ (e₁ + B ^ 2 + s.α ^ 2 / s.ω + K ^ 2) * (E + δ) := by positivity
    have h9 : 2 * s.ω * s.α ^ 2 * δ ≤ 2 * s.ω * s.α ^ 2 * (E + δ) := by
      have : 0 ≤ 2 * s.ω * s.α ^ 2 := by positivity
      linarith [mul_nonneg this hE0]
    have h10 : s.α ^ 2 * δ ≤ s.α ^ 2 * (E + δ) := by linarith [mul_nonneg (sq_nonneg s.α) hE0]
    have h11 : s.α * s.τx ^ 2 / (8 * (1 + s.ω * B ^ 2)) ≤ s.α * s.τx ^ 2 / 8 :=
      div_le_div_of_nonneg_left ha.le (by norm_num) (by linarith)
    linarith
  · -- D3, second inequality
    have := min_le_right (r / 8) (r₃ / 4)
    linarith

/-- `C₁ ≥ 0`. -/
lemma calC1_nonneg {B : ℝ} (hB0 : 0 ≤ B) : 0 ≤ s.calC1 B := by
  have hω := s.ω_pos
  have hq0 : 0 ≤ s.α ^ 2 / s.ω := by positivity
  unfold calC1; positivity

/-- `C₂ ≥ 0`. -/
lemma calC2_nonneg (B : ℝ) : 0 ≤ s.calC2 B := by
  have hω := s.ω_pos
  have hα := s.α_pos
  have h1α : 0 ≤ 1 - s.α := by linarith [s.α_lt_one]
  have hτ := pow_pos s.τx_pos 2
  have : 0 ≤ s.α * (1 - s.α) + s.ω * (1 - s.α) ^ 2 * B ^ 2 := by positivity
  exact mul_nonneg this (by positivity)

end Scales

namespace Problem

variable (P : Problem) (s : Scales)

/-- Condition `cond:calibration` (Calibration), with its parameters explicit: fixed `κ ≥ 0` (part
of D1), a margin `ε₀ ∈ (0, 1)`, a radius `r` satisfying `appC:eq:radius`, a radius `r₃ > 0` and a
sequence `δ_D`, such that D1 holds (`Problem.D1`, which includes `0 ≤ δ_D < τ_x²` for all large
`n`) and D2 and D3 hold at all large `n`. The bound `B` is that of C1. -/
def Calibration (B κ ε₀ r r₃ : ℝ) (δD : ℕ → ℝ) : Prop :=
  0 < ε₀ ∧ ε₀ < 1 ∧ s.RadiusCond B r ∧ 0 < r₃ ∧ P.D1 s κ δD ∧
    ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r ∧ s.D3 (P.θ n) B κ ε₀ (δD n) r r₃

end Problem

namespace Scales

variable (s : Scales)

/-- Lemma `appC:lem:Dprime` (A sufficient condition for calibration). Assume C1 and the band
`(τ_x² - δ_D) I ⪯ G_U ⪯ (τ_x² + κ) I` of D1 with fixed `κ ≥ 0` and eventually `0 ≤ δ_D` (without
assuming `δ_D < τ_x²`), and let `r = rCal`, `r₃ = r3Cal`. There are `c₂ > 0` and `C`, depending
only on the scales, `B` and `κ` (explicitly `c₂ = calThr`, `C = max C₂ C₃`), such that if
eventually `‖(G_{S₀} - τ_x²I)β_{0,S₀}‖ ≤ c₂` and `δ_D ≤ c₂`, then for all large `n`: `δ_D < τ_x²`,
`appC:eq:D2a`–`appC:eq:D3` hold with `ε₀ = ½`, `λ_D ≥ ατ_x²/{4(1 + ωB²)}` and
`h_D ≤ C(‖(G_{S₀} - τ_x²I)β_{0,S₀}‖ + 1/n)`; and Condition `cond:calibration` holds with
`ε₀ = ½` and the radii `r`, `r₃`.

Departure: `0 ≤ B` is a hypothesis (C1 implies it), since `c₂` is chosen before the problem.

Status: proved. -/
theorem calibration_of_small {B κ : ℝ} (hB0 : 0 ≤ B) (hκ : 0 ≤ κ) :
    ∃ c₂ > 0, ∃ C : ℝ, ∀ (P : Problem) (δD : ℕ → ℝ), P.C1 B →
      (∀ᶠ n in atTop, 0 ≤ δD n ∧
        ∀ U ∈ (P.θ n).calU (P.sbar n), ∀ v : Fin (P.p n) → ℝ, (∀ j ∉ U, v j = 0) →
          (s.τx ^ 2 - δD n) * sqNorm v ≤ v ⬝ᵥ ((P.θ n).G s *ᵥ v) ∧
            v ⬝ᵥ ((P.θ n).G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v) →
      (∀ᶠ n in atTop, s.calErr (P.θ n) ≤ c₂ ∧ δD n ≤ c₂) →
      (∀ᶠ n in atTop, δD n < s.τx ^ 2 ∧
        s.D2a (P.θ n) B (1 / 2) (δD n) (s.rCal B κ) ∧
        s.D2b (P.θ n) B κ (1 / 2) (δD n) (s.rCal B κ) ∧
        s.D2c (P.θ n) B κ (δD n) (s.rCal B κ) ∧
        s.D3 (P.θ n) B κ (1 / 2) (δD n) (s.rCal B κ) (s.r3Cal B κ) ∧
        s.α * s.τx ^ 2 / (4 * (1 + s.ω * B ^ 2)) ≤ s.lamD (P.θ n) B κ (δD n) (s.rCal B κ) ∧
        s.hD (P.θ n) B κ (δD n) (s.rCal B κ) ≤ C * (s.calErr (P.θ n) + 1 / n)) ∧
      P.Calibration s B κ (1 / 2) (s.rCal B κ) (s.r3Cal B κ) δD := by
  have hω := s.ω_pos
  have hα := s.α_pos
  have hτ := pow_pos s.τx_pos 2
  have hσ := s.σ_pos
  have hτβ := s.τβ_pos
  have hrad := (s.rCal_props (B := B) hκ).1
  have h3 := (s.r3Cal_props hB0 hκ).1
  have hΔ : 0 < s.DeltaM B (s.rCal B κ) := s.DeltaM_pos hrad.1
  have hr0 := hrad.1
  have hC1 := s.calC1_nonneg hB0
  have hC2 := s.calC2_nonneg B
  have hm₂ : 0 < min (s.rCal B κ / 8) (s.r3Cal B κ / 4) := lt_min (by positivity) (by positivity)
  have hthr : 0 < s.calThr B κ := by
    refine lt_min (by positivity) (lt_min (div_pos (lt_min (by positivity) ?_) (by positivity))
      (div_pos hm₂ (by positivity)))
    have : 0 < 1 + s.ω * B ^ 2 := by positivity
    positivity
  refine ⟨s.calThr B κ, hthr, max (s.calC2 B) (s.calC3 B), fun P δD hC1 hband hsmall ↦ ?_⟩
  have hev : ∀ᶠ n in atTop, δD n < s.τx ^ 2 ∧
      s.D2a (P.θ n) B (1 / 2) (δD n) (s.rCal B κ) ∧
      s.D2b (P.θ n) B κ (1 / 2) (δD n) (s.rCal B κ) ∧
      s.D2c (P.θ n) B κ (δD n) (s.rCal B κ) ∧
      s.D3 (P.θ n) B κ (1 / 2) (δD n) (s.rCal B κ) (s.r3Cal B κ) ∧
      s.α * s.τx ^ 2 / (4 * (1 + s.ω * B ^ 2)) ≤ s.lamD (P.θ n) B κ (δD n) (s.rCal B κ) ∧
      s.hD (P.θ n) B κ (δD n) (s.rCal B κ) ≤
        max (s.calC2 B) (s.calC3 B) * (s.calErr (P.θ n) + 1 / n) := by
    have t1 := (tendsto_order.1 (tendsto_const_div_atTop_nhds_zero_nat
      (B ^ 2 / (2 * s.σ ^ 2 * s.τβ ^ 2)))).2 _ (by positivity : 0 < s.DeltaM B (s.rCal B κ) / 4)
    have t2 := (tendsto_order.1 (tendsto_const_div_atTop_nhds_zero_nat (s.calC3 B))).2 _ hm₂
    filter_upwards [hC1, hband, hsmall, t1, t2, eventually_gt_atTop 0] with n hB hD hs h1 h2 hn
    obtain ⟨hδ0, hU⟩ := hD
    have hS : (P.θ n).supp ∈ (P.θ n).calU (P.sbar n) :=
      Truth.mem_calU.mpr ⟨subset_refl _, by simp⟩
    have hs1 : B ^ 2 / (2 * n * s.σ ^ 2 * s.τβ ^ 2) ≤ s.DeltaM B (s.rCal B κ) / 4 := by
      have e : B ^ 2 / (2 * n * s.σ ^ 2 * s.τβ ^ 2) = B ^ 2 / (2 * s.σ ^ 2 * s.τβ ^ 2) / n := by
        rw [div_div]; congr 1; ring
      rw [e]; exact h1.le
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ :=
      s.dprime_fixed (P.θ n) hn hB hκ (hU _ hS) hδ0 hs.1 hs.2 hs1 h2.le
    refine ⟨a1, a2, a3, a4, a5, a6, a7.trans ?_⟩
    have hE0 : 0 ≤ s.calErr (P.θ n) := Real.sqrt_nonneg _
    have hn0 : (0 : ℝ) ≤ 1 / n := by positivity
    have k1 := mul_le_mul_of_nonneg_right (le_max_left (s.calC2 B) (s.calC3 B)) hE0
    have k2 := mul_le_mul_of_nonneg_right (le_max_right (s.calC2 B) (s.calC3 B)) hn0
    have e : s.calC3 B / n = s.calC3 B * (1 / n) := by ring
    rw [e]
    linarith
  have hD1 : P.D1 s κ δD := ⟨hκ, by
    filter_upwards [hband, hev] with n hD h
    exact ⟨hD.1, h.1, hD.2⟩⟩
  refine ⟨hev, by norm_num, by norm_num, hrad, h3, hD1, ?_⟩
  filter_upwards [hev, hC1] with n h hB
  exact ⟨⟨h.2.1, s.lamD_ge_of_D2b (P.θ n) hB hrad (by norm_num) h.2.2.1, h.2.2.2.1⟩,
    h.2.2.2.2.1⟩

end Scales
end BayesEIVR
