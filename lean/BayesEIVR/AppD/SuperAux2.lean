import BayesEIVR.AppD.SuperAux1

/-!
# Pure supermodels: the shared block

Paper: Appendix D (`app:supermodels`), proof of Theorem `appD:thm:super`, second case, display
`appD:eq:shared`: the mismatch of the shared block,
`(|S₀|/2) log{v(b̂_U)/v(b̂_{S₀})} + ½ log[det{H_{S₀} + κ_{S₀}(b̂_{S₀})I}/det{H_{S₀} + κ_U(b̂_U)I}]`,
is at most `C₃|S₀|(γ_A^{1/2} + γ_A)` (`supShared`), with the explicit constant `supSharedC`.

The determinant ratio is bounded through the eigenvalues of `H_{S₀}` (`supLogDetRatio`):
`det(H + aI) = ∏ᵢ(hᵢ + a)` (`supDet_add_smul`, from the characteristic polynomial), and each
factor `(hᵢ + a)/(hᵢ + b) ≤ 1 + (a - b)₊/K` when `hᵢ + b ≥ K > 0`. The paper's
`|log{v(b̂_{S₀})/v(b̂_U)}| ≤ |v(b̂_{S₀}) - v(b̂_U)|` is used in its one-sided form `log x ≤ x - 1`.
-/

open Matrix

namespace BayesEIVR

section DetRatio

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `det(H + cI) = ∏ᵢ (hᵢ + c)` for a symmetric `H` with eigenvalues `hᵢ`. -/
lemma supDet_add_smul {H : Matrix ι ι ℝ} (hH : Hᵀ = H) (c : ℝ) :
    (H + c • (1 : Matrix ι ι ℝ)).det =
      ∏ i, ((isHermitian_of_transpose hH).eigenvalues i + c) := by
  have hA := isHermitian_of_transpose hH
  have e1 : H + c • (1 : Matrix ι ι ℝ) = -(scalar ι (-c) - H) := by
    rw [neg_sub, scalar_apply, smul_one_eq_diagonal, sub_eq_add_neg, diagonal_neg]
    simp
  have e2 := eval_charpoly H (-c)
  rw [hA.charpoly_eq] at e2
  rw [e1, det_neg, ← e2, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, RCLike.ofReal_real_eq_id,
    id]
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by ring

/-- `log{det(H + aI)/det(H + bI)} ≤ d (a - b)₊/K` when `H + bI ⪰ KI` and `H + aI ⪰ K'I`,
`K, K' > 0`, `d = |ι|`. -/
lemma supLogDetRatio {H : Matrix ι ι ℝ} (hH : Hᵀ = H) {a b K K' : ℝ} (hK : 0 < K) (hK' : 0 < K')
    (hb : ∀ x : ι → ℝ, K * sqNorm x ≤ x ⬝ᵥ ((H + b • (1 : Matrix ι ι ℝ)) *ᵥ x))
    (ha : ∀ x : ι → ℝ, K' * sqNorm x ≤ x ⬝ᵥ ((H + a • (1 : Matrix ι ι ℝ)) *ᵥ x)) :
    Real.log ((H + a • (1 : Matrix ι ι ℝ)).det / (H + b • (1 : Matrix ι ι ℝ)).det) ≤
      Fintype.card ι * (max 0 (a - b) / K) := by
  have hA := isHermitian_of_transpose hH
  have hquad : ∀ (c : ℝ) (x : ι → ℝ),
      x ⬝ᵥ ((H + c • (1 : Matrix ι ι ℝ)) *ᵥ x) = x ⬝ᵥ (H *ᵥ x) + c * sqNorm x := by
    intro c x
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      sqNorm_eq_dot]
  have hlb : ∀ i, K - b ≤ hA.eigenvalues i := by
    refine le_eigenvalue hA fun x ↦ ?_
    have := hb x; rw [hquad] at this; linarith
  have hla : ∀ i, K' - a ≤ hA.eigenvalues i := by
    refine le_eigenvalue hA fun x ↦ ?_
    have := ha x; rw [hquad] at this; linarith
  rw [supDet_add_smul hH, supDet_add_smul hH, ← Finset.prod_div_distrib,
    Real.log_prod (fun i _ ↦ by
      have := hlb i; have := hla i
      exact (div_pos (by linarith) (by linarith)).ne')]
  have hsum : (Fintype.card ι : ℝ) * (max 0 (a - b) / K) = ∑ _i : ι, max 0 (a - b) / K := by
    simp [Finset.sum_const, Finset.card_univ]
  rw [hsum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := hlb i; have h2 := hla i
  have hpos : 0 < hA.eigenvalues i + b := by linarith
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hpos)).trans ?_
  rw [div_sub_one hpos.ne', show hA.eigenvalues i + a - (hA.eigenvalues i + b) = a - b by ring]
  calc (a - b) / (hA.eigenvalues i + b) ≤ max 0 (a - b) / (hA.eigenvalues i + b) :=
        div_le_div_of_nonneg_right (le_max_right _ _) hpos.le
    _ ≤ max 0 (a - b) / K := div_le_div_of_nonneg_left (le_max_left _ _) hK (by linarith)

end DetRatio

namespace Scales

variable (s : Scales) {n p : ℕ}

/-- The constant `C₃` of display `appD:eq:shared`:
`C₃ = {1 + (ω + 2/(σ²τ_β²))/K} ω max{(B + r)(2/λ₋)^{1/2}, 1/λ₋}` with `K = ½ε₀ατ_x²`. -/
noncomputable def supSharedC (B r ε₀ : ℝ) : ℝ :=
  (1 + (s.ω + 2 / (s.σ ^ 2 * s.τβ ^ 2)) / (ε₀ * s.α * s.τx ^ 2 / 2)) * s.ω *
    max ((B + r) * √(2 / s.lamMinus ε₀ B)) (1 / s.lamMinus ε₀ B)

lemma supSharedC_nonneg {B r ε₀ : ℝ} (hε : 0 < ε₀) : 0 ≤ s.supSharedC B r ε₀ := by
  have := s.lamMinus_pos hε B; have := s.ω_pos; have := s.σ_pos; have := s.τβ_pos
  have := s.α_pos; have := s.τx_pos
  unfold supSharedC
  have : 0 ≤ max ((B + r) * √(2 / s.lamMinus ε₀ B)) (1 / s.lamMinus ε₀ B) :=
    (by positivity : (0 : ℝ) ≤ 1 / s.lamMinus ε₀ B).trans (le_max_right _ _)
  positivity

/-- `H_{S'}` is the `S'S'` block of `H_S`: `(x, 0)ᵀH_S(x, 0) = xᵀH_{S'}x`. -/
lemma supH_pad_quad (D : Data n p) {S' S : Finset (Fin p)} (h : S' ⊆ S) (x : S' → ℝ) :
    pad S x ⬝ᵥ (s.H D S *ᵥ pad S x) = x ⬝ᵥ (s.H D S' *ᵥ x) := by
  rw [dotProduct_comm, dot_pad h, dotProduct_comm]
  congr 1
  funext i
  simp only [rS]
  rw [s.H_mulVec_pad D h, s.H_mulVec_apply D]

/-- `log(y/x) ≤ |y - x|` for `x, y ≥ 1`. -/
lemma supLog_div_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : Real.log (y / x) ≤ |y - x| := by
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
  have h1 := le_abs_self (y - x)
  have h2 := abs_nonneg (y - x)
  nlinarith

/-- A Loewner lower bound on `H_S + cI` passes to the principal block `H_{S'} + cI`. -/
lemma supHk_block (D : Data n p) {S' S : Finset (Fin p)} (h : S' ⊆ S) {c K : ℝ}
    (hK : ∀ k : S → ℝ, K * sqNorm k ≤ k ⬝ᵥ (s.Hk D S c *ᵥ k)) (x : S' → ℝ) :
    K * sqNorm x ≤ x ⬝ᵥ (s.Hk D S' c *ᵥ x) := by
  have h1 := hK (pad S x)
  rw [Hk_mulVec, dotProduct_add, s.supH_pad_quad D h, dotProduct_smul, smul_eq_mul,
    ← sqNorm_eq_dot, sqNorm_pad h] at h1
  rw [Hk_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, ← sqNorm_eq_dot]
  exact h1

/-- Display `appD:eq:shared`, first inequality: on the regularity event, for `U = S₀ ∪ A ∈ 𝒰`,
`(|S₀|/2) log{v(b̂_U)/v(b̂_{S₀})} + ½ log[det{H_{S₀} + κ_{S₀}(b̂_{S₀})I}/det{H_{S₀} + κ_U(b̂_U)I}]
≤ C₃|S₀|(γ_A^{1/2} + γ_A)`, `γ_A = min J_{S₀} - min J_U`.

Status: proved. -/
theorem supShared (hn : 0 < n) {θ : Truth n p} {sbar : ℕ} {B κ ε₀ r : ℝ} {D : Data n p}
    (hR : s.RegEvent θ sbar B κ ε₀ r D) {U : Finset (Fin p)} (hS0U : θ.supp ⊆ U)
    (hU : U ∈ θ.calU sbar) (hS0 : θ.supp ∈ θ.calU sbar) (hr : 0 < r) (hε : 0 < ε₀)
    (hM4 : 0 ≤ s.M4reg B κ r) :
    (θ.supp.card : ℝ) / 2 * Real.log (s.v (s.bhat D U) / s.v (s.bhat D θ.supp))
      + Real.log ((s.Hk D θ.supp (s.κ D θ.supp (s.bhat D θ.supp))).det /
          (s.Hk D θ.supp (s.κ D U (s.bhat D U))).det) / 2
      ≤ s.supSharedC B r ε₀ * θ.supp.card *
        (√(s.minJ D θ.supp - s.minJ D U) + (s.minJ D θ.supp - s.minJ D U)) := by
  have hNH := s.supNestedHyp hn hR hU hS0 hr hM4
  obtain ⟨hY, hall⟩ := hR
  obtain ⟨⟨hmin0, -, -, hb0, -⟩, -, -, hiv0, -, -⟩ := hall θ.supp hS0
  obtain ⟨⟨hminU, -, hdU, -, -⟩, -, -, hivU, -, -⟩ := hall U hU
  have hlm := s.lamMinus_pos hε B
  have hω := s.ω_pos; have hσ := s.σ_pos; have hτ := s.τβ_pos
  have hα := s.α_pos; have hτx := s.τx_pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set lm := s.lamMinus ε₀ B with hlmdef
  set b0 := s.bhat D θ.supp
  set bU := s.bhat D U
  set γ := s.minJ D θ.supp - s.minJ D U with hγdef
  have hγ0 : 0 ≤ γ := NestedHyp.gamma_nonneg hS0U
  set K := ε₀ * s.α * s.τx ^ 2 / 2 with hKdef
  have hK : 0 < K := by positivity
  -- the distance `‖b̂_U - (b̂_{S₀}, 0)‖² ≤ 2γ/λ₋`
  have hbUB : √(sqNorm (bU - pad U (restr θ.supp θ.β0))) ≤ r := by
    rw [supPad_restr θ]; linarith
  have hd := hNH.dist_min_le hn hS0U hr hlm hmin0 hminU hbUB
  set δ := bU - pad U b0 with hδ
  have hdδ : sqNorm δ ≤ 2 * γ / lm := by
    rw [hδ, ← neg_sub, sqNorm_neg]; exact hd
  have hsδ : √(sqNorm δ) ≤ √(2 / lm) * √γ := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by rw [show 2 / lm * γ = 2 * γ / lm by ring]; exact hdδ)
  -- the variance difference
  have hvd := s.v_sub_pad hS0U bU b0
  have hdot : |pad U b0 ⬝ᵥ δ| ≤ (B + r) * (√(2 / lm) * √γ) := by
    refine (abs_dot_le _ _).trans ?_
    rw [sqNorm_pad hS0U]
    exact mul_le_mul hb0 hsδ (Real.sqrt_nonneg _) (by linarith [Real.sqrt_nonneg (sqNorm b0)])
  set M := max ((B + r) * √(2 / lm)) (1 / lm) with hM
  have hM1 : (B + r) * √(2 / lm) ≤ M := le_max_left _ _
  have hM2 : 1 / lm ≤ M := le_max_right _ _
  have hΔ : |s.v bU - s.v b0| ≤ 2 * s.ω * M * (√γ + γ) := by
    rw [hvd, abs_mul, abs_of_pos hω]
    have h1 : |2 * (pad U b0 ⬝ᵥ δ) + sqNorm δ| ≤ 2 * ((B + r) * (√(2 / lm) * √γ)) + 2 * γ / lm := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sqNorm_nonneg _)]
      linarith
    have h2 : 2 * ((B + r) * (√(2 / lm) * √γ)) + 2 * γ / lm ≤ 2 * M * (√γ + γ) := by
      have hsγ := Real.sqrt_nonneg γ
      have e : 2 * ((B + r) * (√(2 / lm) * √γ)) + 2 * γ / lm
          = 2 * ((B + r) * √(2 / lm)) * √γ + 2 * (1 / lm) * γ := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_right hM1 hsγ, mul_le_mul_of_nonneg_right hM2 hγ0]
    calc s.ω * |2 * (pad U b0 ⬝ᵥ δ) + sqNorm δ| ≤ s.ω * (2 * M * (√γ + γ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hω.le
      _ = 2 * s.ω * M * (√γ + γ) := by ring
  have hv0 := s.one_le_v b0
  have hvU := s.one_le_v bU
  -- the log term
  have hlog : Real.log (s.v bU / s.v b0) ≤ |s.v bU - s.v b0| := by
    exact supLog_div_le hv0 hvU
  -- the curvature difference
  have hκ : max 0 (s.κ D θ.supp b0 - s.κ D U bU)
      ≤ (s.ω + 2 / (s.σ ^ 2 * s.τβ ^ 2)) * |s.v bU - s.v b0| := by
    have hvar := s.varid D hn hmin0 hminU
    have hl : Real.log (s.v b0 / s.v bU) ≤ |s.v bU - s.v b0| := by
      rw [abs_sub_comm]; exact supLog_div_le hvU hv0
    have e1 : 2 / (n * s.σ ^ 2 * s.τβ ^ 2) ≤ 2 / (s.σ ^ 2 * s.τβ ^ 2) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hn'
    have e2 : s.v b0 - s.v bU ≤ |s.v bU - s.v b0| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have e3 : 0 ≤ |s.v bU - s.v b0| := abs_nonneg _
    have hc : 2 / (n * s.σ ^ 2 * s.τβ ^ 2) * (s.v b0 - s.v bU)
        ≤ 2 / (s.σ ^ 2 * s.τβ ^ 2) * |s.v bU - s.v b0| :=
      (mul_le_mul_of_nonneg_left e2 (by positivity)).trans (mul_le_mul_of_nonneg_right e1 e3)
    have hm : s.minJ D U - s.minJ D θ.supp = -γ := by rw [hγdef]; ring
    rw [hm] at hvar
    refine max_le (by positivity) ?_
    rw [hvar]
    have h4 := mul_le_mul_of_nonneg_left hl hω.le
    have h5 : 0 ≤ 2 * s.ω * γ := by positivity
    have e4 : (s.ω + 2 / (s.σ ^ 2 * s.τβ ^ 2)) * |s.v bU - s.v b0|
        = s.ω * |s.v bU - s.v b0| + 2 / (s.σ ^ 2 * s.τβ ^ 2) * |s.v bU - s.v b0| := by ring
    rw [e4]
    have e5 : 2 * s.ω * -γ = -(2 * s.ω * γ) := by ring
    rw [e5]
    linarith
  -- the determinant ratio
  have hdet := supLogDetRatio (s.H_transpose D θ.supp) (a := s.κ D θ.supp b0)
    (b := s.κ D U bU) hK hK (s.supHk_block D hS0U (fun k ↦ (hivU k).1))
    (fun k ↦ (hiv0 k).1)
  rw [Fintype.card_coe] at hdet
  have hdet' : Real.log ((s.Hk D θ.supp (s.κ D θ.supp b0)).det /
      (s.Hk D θ.supp (s.κ D U bU)).det) ≤
        θ.supp.card * ((s.ω + 2 / (s.σ ^ 2 * s.τβ ^ 2)) * |s.v bU - s.v b0| / K) := by
    refine hdet.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact div_le_div_of_nonneg_right hκ hK.le
  -- assembly
  have hS : (0 : ℝ) ≤ θ.supp.card := Nat.cast_nonneg _
  have hA0 : 0 ≤ |s.v bU - s.v b0| := abs_nonneg _
  have hC : s.supSharedC B r ε₀ = (1 + (s.ω + 2 / (s.σ ^ 2 * s.τβ ^ 2)) / K) * s.ω * M := rfl
  have key : (θ.supp.card : ℝ) / 2 * Real.log (s.v bU / s.v b0)
      + Real.log ((s.Hk D θ.supp (s.κ D θ.supp b0)).det /
          (s.Hk D θ.supp (s.κ D U bU)).det) / 2
      ≤ θ.supp.card / 2 * ((1 + (s.ω + 2 / (s.σ ^ 2 * s.τβ ^ 2)) / K) * |s.v bU - s.v b0|) := by
    have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ θ.supp.card / 2)
    have e : θ.supp.card / 2 * ((1 + (s.ω + 2 / (s.σ ^ 2 * s.τβ ^ 2)) / K) * |s.v bU - s.v b0|)
        = θ.supp.card / 2 * |s.v bU - s.v b0|
          + θ.supp.card * ((s.ω + 2 / (s.σ ^ 2 * s.τβ ^ 2)) * |s.v bU - s.v b0| / K) / 2 := by
      field_simp
    rw [e]; linarith
  refine key.trans ?_
  have hc0 : 0 ≤ 1 + (s.ω + 2 / (s.σ ^ 2 * s.τβ ^ 2)) / K := by positivity
  have := mul_le_mul_of_nonneg_left hΔ (by positivity :
    (0 : ℝ) ≤ θ.supp.card / 2 * (1 + (s.ω + 2 / (s.σ ^ 2 * s.τβ ^ 2)) / K))
  rw [hC]
  calc θ.supp.card / 2 * ((1 + (s.ω + 2 / (s.σ ^ 2 * s.τβ ^ 2)) / K) * |s.v bU - s.v b0|)
      = θ.supp.card / 2 * (1 + (s.ω + 2 / (s.σ ^ 2 * s.τβ ^ 2)) / K) * |s.v bU - s.v b0| := by
        ring
    _ ≤ θ.supp.card / 2 * (1 + (s.ω + 2 / (s.σ ^ 2 * s.τβ ^ 2)) / K)
        * (2 * s.ω * M * (√γ + γ)) := this
    _ = _ := by ring

end Scales

end BayesEIVR
