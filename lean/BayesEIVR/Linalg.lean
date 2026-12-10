import BayesEIVR.AppA.Stats

/-!
# Finite-dimensional linear algebra used throughout

The extreme eigenvalues `λ_min(M)` and `λ_1(M) = λ_max(M)` of a real square matrix are defined by the Rayleigh
quotient, `λ_min(M) = inf_{x ≠ 0} xᵀMx / ‖x‖²` and `λ_max(M) = sup_{x ≠ 0} xᵀMx / ‖x‖²`; for a symmetric matrix these
are its smallest and largest eigenvalues (Courant–Fischer). The paper uses them only through the bounds
`λ_min(M) ‖x‖² ≤ xᵀMx ≤ λ_max(M) ‖x‖²` and their sharpness, which are proved here from the definition.
-/

open Matrix

namespace BayesEIVR

variable {ι : Type*} [Fintype ι]

/-- Cauchy–Schwarz: `(xᵀy)² ≤ ‖x‖² ‖y‖²`. -/
lemma dot_sq_le (x y : ι → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ sqNorm x * sqNorm y := by
  unfold dotProduct sqNorm
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma abs_dot_le (x y : ι → ℝ) : |x ⬝ᵥ y| ≤ Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y) := by
  rw [← Real.sqrt_mul (sqNorm_nonneg x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (dot_sq_le x y)

/-- A crude bound on a quadratic form: `|xᵀMx| ≤ (∑ᵢⱼ |Mᵢⱼ|) ‖x‖²`. -/
lemma abs_quad_le (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ (∑ i, ∑ j, |M i j|) * sqNorm x := by
  have hx : ∀ i, x i ^ 2 ≤ sqNorm x := fun i ↦
    Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  unfold dotProduct mulVec dotProduct
  calc |∑ i, x i * ∑ j, M i j * x j| ≤ ∑ i, ∑ j, |M i j| * sqNorm x := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [show x i * (M i j * x j) = M i j * (x i * x j) by ring, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_mul]
        have h1 := hx i; have h2 := hx j
        nlinarith [abs_nonneg (x i), abs_nonneg (x j), sq_abs (x i), sq_abs (x j),
          sq_nonneg (|x i| - |x j|)]
    _ = (∑ i, ∑ j, |M i j|) * sqNorm x := by
        rw [Finset.sum_mul]; congr 1; ext i; rw [Finset.sum_mul]

/-- `λ_min(M)`, the infimum of the Rayleigh quotient. -/
noncomputable def lamMin (M : Matrix ι ι ℝ) : ℝ :=
  ⨅ x : {x : ι → ℝ // x ≠ 0}, x.1 ⬝ᵥ (M *ᵥ x.1) / sqNorm x.1

/-- `λ_1(M) = λ_max(M)`, the supremum of the Rayleigh quotient. -/
noncomputable def lamMax (M : Matrix ι ι ℝ) : ℝ :=
  ⨆ x : {x : ι → ℝ // x ≠ 0}, x.1 ⬝ᵥ (M *ᵥ x.1) / sqNorm x.1

lemma sqNorm_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < sqNorm x :=
  lt_of_le_of_ne (sqNorm_nonneg x) (Ne.symm ((sqNorm_eq_zero_iff x).not.mpr hx))

lemma rayleigh_abs_le (M : Matrix ι ι ℝ) (x : {x : ι → ℝ // x ≠ 0}) :
    |x.1 ⬝ᵥ (M *ᵥ x.1) / sqNorm x.1| ≤ ∑ i, ∑ j, |M i j| := by
  have hp := sqNorm_pos x.2
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact abs_quad_le M x.1

lemma bddBelow_rayleigh (M : Matrix ι ι ℝ) :
    BddBelow (Set.range fun x : {x : ι → ℝ // x ≠ 0} ↦ x.1 ⬝ᵥ (M *ᵥ x.1) / sqNorm x.1) :=
  ⟨-(∑ i, ∑ j, |M i j|), by
    rintro _ ⟨x, rfl⟩; exact neg_le_of_abs_le (rayleigh_abs_le M x)⟩

lemma bddAbove_rayleigh (M : Matrix ι ι ℝ) :
    BddAbove (Set.range fun x : {x : ι → ℝ // x ≠ 0} ↦ x.1 ⬝ᵥ (M *ᵥ x.1) / sqNorm x.1) :=
  ⟨∑ i, ∑ j, |M i j|, by rintro _ ⟨x, rfl⟩; exact le_of_abs_le (rayleigh_abs_le M x)⟩

/-- `λ_min(M) ‖x‖² ≤ xᵀMx`. -/
lemma lamMin_mul_le_quad (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    lamMin M * sqNorm x ≤ x ⬝ᵥ (M *ᵥ x) := by
  by_cases hx : x = 0
  · subst hx; simp [sqNorm]
  have hp := sqNorm_pos hx
  have := ciInf_le (bddBelow_rayleigh M) ⟨x, hx⟩
  rwa [le_div_iff₀ hp] at this

/-- `xᵀMx ≤ λ_max(M) ‖x‖²`. -/
lemma quad_le_lamMax_mul (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ lamMax M * sqNorm x := by
  by_cases hx : x = 0
  · subst hx; simp [sqNorm]
  have hp := sqNorm_pos hx
  have := le_ciSup (bddAbove_rayleigh M) ⟨x, hx⟩
  rwa [div_le_iff₀ hp] at this

/-- If `μ ‖x‖² ≤ xᵀMx` for every `x`, then `μ ≤ λ_min(M)` (for a nonempty index type). -/
lemma le_lamMin [Nonempty ι] {M : Matrix ι ι ℝ} {μ : ℝ}
    (h : ∀ x : ι → ℝ, μ * sqNorm x ≤ x ⬝ᵥ (M *ᵥ x)) : μ ≤ lamMin M := by
  have : Nonempty {x : ι → ℝ // x ≠ 0} :=
    ⟨⟨fun _ ↦ 1, fun h0 ↦ by
      have := congrFun h0 (Classical.arbitrary ι); simp at this⟩⟩
  refine le_ciInf fun x ↦ ?_
  rw [le_div_iff₀ (sqNorm_pos x.2)]
  exact h x.1

/-- If `xᵀMx ≤ μ ‖x‖²` for every `x`, then `λ_max(M) ≤ μ` (for a nonempty index type). -/
lemma lamMax_le [Nonempty ι] {M : Matrix ι ι ℝ} {μ : ℝ}
    (h : ∀ x : ι → ℝ, x ⬝ᵥ (M *ᵥ x) ≤ μ * sqNorm x) : lamMax M ≤ μ := by
  have : Nonempty {x : ι → ℝ // x ≠ 0} :=
    ⟨⟨fun _ ↦ 1, fun h0 ↦ by
      have := congrFun h0 (Classical.arbitrary ι); simp at this⟩⟩
  refine ciSup_le fun x ↦ ?_
  rw [div_le_iff₀ (sqNorm_pos x.2)]
  exact h x.1

lemma lamMin_le_lamMax [Nonempty ι] (M : Matrix ι ι ℝ) : lamMin M ≤ lamMax M := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hx : (fun _ ↦ 1 : ι → ℝ) ≠ 0 := by
    intro h; have := congrFun h i; simp at this
  have h1 := lamMin_mul_le_quad M (fun _ ↦ 1)
  have h2 := quad_le_lamMax_mul M (fun _ ↦ 1)
  have hp := sqNorm_pos hx
  nlinarith

/-- For a symmetric `M` with `μ ‖x‖² ≤ xᵀMx`, `μ > 0`: `yᵀ M⁻¹ y ≤ ‖y‖² / μ`. -/
lemma quad_inv_le [DecidableEq ι] {M : Matrix ι ι ℝ} {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ x : ι → ℝ, μ * sqNorm x ≤ x ⬝ᵥ (M *ᵥ x)) (hdet : IsUnit M.det) (y : ι → ℝ) :
    y ⬝ᵥ (M⁻¹ *ᵥ y) ≤ sqNorm y / μ := by
  set x := M⁻¹ *ᵥ y
  have hy : M *ᵥ x = y := by simp [x, mulVec_mulVec, mul_nonsing_inv _ hdet]
  have hxy : x ⬝ᵥ (M *ᵥ x) = y ⬝ᵥ x := by rw [hy, dotProduct_comm]
  have hcs := dot_sq_le y x
  have h1 := h x
  rw [hxy] at h1
  have hyx0 : 0 ≤ y ⬝ᵥ x := le_trans (mul_nonneg hμ.le (sqNorm_nonneg x)) h1
  -- (yᵀx)² ≤ ‖y‖²‖x‖² ≤ ‖y‖² (yᵀx)/μ
  have h2 : (y ⬝ᵥ x) ^ 2 ≤ sqNorm y * ((y ⬝ᵥ x) / μ) := by
    calc (y ⬝ᵥ x) ^ 2 ≤ sqNorm y * sqNorm x := hcs
      _ ≤ sqNorm y * ((y ⬝ᵥ x) / μ) := by
        apply mul_le_mul_of_nonneg_left _ (sqNorm_nonneg y)
        rw [le_div_iff₀ hμ]; linarith
  rw [le_div_iff₀ hμ]
  rcases eq_or_lt_of_le hyx0 with h0 | hpos
  · rw [← h0]; nlinarith [sqNorm_nonneg y]
  · have : y ⬝ᵥ x ≤ sqNorm y / μ := by
      have := h2; rw [sq, mul_div_assoc'] at this
      rw [le_div_iff₀ hμ]
      have h3 : y ⬝ᵥ x * (y ⬝ᵥ x) * μ ≤ sqNorm y * (y ⬝ᵥ x) := by
        rw [le_div_iff₀ hμ] at this; linarith
      nlinarith
    rw [le_div_iff₀ hμ] at this
    linarith

end BayesEIVR
