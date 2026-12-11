import BayesEIVR.AppG.GordonAux2
import BayesEIVR.AppB.Nets
import BayesEIVR.Conditions

/-!
# Extreme singular values, standard Gaussian matrices, and ε-net reductions

Reference: Vershynin (2012), Section 5.3.2 (Theorem 5.32); Vershynin (2018), Section 7.3.1.

We define the standard Gaussian matrix law `stdGaussMatrix P d` on `Fin P → Fin d → ℝ`
(definitionally `Matrix (Fin P) (Fin d) ℝ`, matching the matrix noise factor of
`BayesEIVR.noiseLaw`) and the extreme singular values `singMax A = sup_{‖u‖ = 1} ‖A u‖` and
`singMin A = inf_{‖u‖ = 1} ‖A u‖`.

We prove:
- Equivalence with the library's existing definitions: `singMax A = opNormRect A`,
  `singMax A = √(lamMax (Aᵀ * A))` and `singMin A = √(lamMin (Aᵀ * A))` (for `0 < d`).
- Lipschitz continuity and integrability of `singMax` and `singMin` under `stdGaussMatrix P d`.
- Increment comparison between `X_{u,v} = vᵀ A u` (`matX`) and `Y_{u,v} = gᵀ u + hᵀ v` (`matY`):
  exact equality within each `u`-fibre and `E(X_{u,v} - X_{u',v'})² ≤ E(Y_{u,v} - Y_{u',v'})²`
  across all pairs.
- Deterministic `ε`-net reductions connecting `(singMax, singMin)` to finite maxima and min-maxes
  over `ε`-nets of the unit spheres.
-/

open MeasureTheory ProbabilityTheory Real Set Matrix

namespace BayesEIVR.Gordon

/-! ### Standard Gaussian matrix law -/

/-- The law of a `P × d` matrix with i.i.d. standard normal `N(0, 1)` entries, on
`Fin P → Fin d → ℝ` (definitionally `Matrix (Fin P) (Fin d) ℝ`, matching `noiseLaw`). -/
noncomputable def stdGaussMatrix (P d : ℕ) : Measure (Fin P → Fin d → ℝ) :=
  Measure.pi fun _ : Fin P ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1

instance stdGaussMatrix_isProbabilityMeasure (P d : ℕ) :
    IsProbabilityMeasure (stdGaussMatrix P d) := by
  unfold stdGaussMatrix; infer_instance

lemma measurePreserving_curry_matrix (P d : ℕ) :
    MeasurePreserving (curryMeasurableEquiv (Fin P) (Fin d))
      (stdGauss (Fin P × Fin d)) (stdGaussMatrix P d) :=
  measurePreserving_curry_stdGauss (Fin P) (Fin d)

/-! ### Extreme singular values `singMax` and `singMin` -/

/-- The largest singular value (Euclidean operator norm)
`‖A‖_op = sup {√(sqNorm (A *ᵥ u)) : sqNorm u = 1}` (`0` when `d = 0`). -/
noncomputable def singMax {P d : ℕ} (A : Matrix (Fin P) (Fin d) ℝ) : ℝ :=
  ⨆ u : {u : Fin d → ℝ // sqNorm u = 1}, √(sqNorm (A *ᵥ u.1))

/-- The smallest singular value `s_min(A) = inf {√(sqNorm (A *ᵥ u)) : sqNorm u = 1}`
(`0` when `d = 0`). -/
noncomputable def singMin {P d : ℕ} (A : Matrix (Fin P) (Fin d) ℝ) : ℝ :=
  ⨅ u : {u : Fin d → ℝ // sqNorm u = 1}, √(sqNorm (A *ᵥ u.1))

section SingularValues

variable {P d : ℕ}

lemma unit_nonempty_of_pos (hd : 0 < d) : Nonempty {u : Fin d → ℝ // sqNorm u = 1} := by
  classical
  refine ⟨⟨Pi.single ⟨0, hd⟩ 1, ?_⟩⟩
  simp [sqNorm, Pi.single_apply]

private lemma sqNorm_normalize_vec {ι : Type*} [Fintype ι] {z : ι → ℝ} (hz : z ≠ 0) :
    sqNorm ((√(sqNorm z))⁻¹ • z) = 1 := by
  rw [sqNorm_smul, inv_pow, Real.sq_sqrt (sqNorm_nonneg z)]
  exact inv_mul_cancel₀ (sqNorm_pos hz).ne'

private lemma dot_normalize_vec {ι : Type*} [Fintype ι] {z : ι → ℝ} (hz : z ≠ 0) :
    ((√(sqNorm z))⁻¹ • z) ⬝ᵥ z = √(sqNorm z) := by
  simp only [smul_dotProduct, ← sqNorm_eq_dot, smul_eq_mul]
  set r := √(sqNorm z)
  have hpos : 0 < r := Real.sqrt_pos.2 (sqNorm_pos hz)
  have hsq : r * r = sqNorm z := Real.mul_self_sqrt (sqNorm_nonneg z)
  rw [← hsq]
  field_simp

lemma sqrt_sqNorm_mulVec_le_sum_abs (A : Matrix (Fin P) (Fin d) ℝ) {u : Fin d → ℝ}
    (hu : sqNorm u = 1) : √(sqNorm (A *ᵥ u)) ≤ ∑ i, ∑ j, |A i j| := by
  refine (sqrt_sqNorm_le_sum_abs (A *ᵥ u)).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  simp only [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le_one_of_sqNorm_eq_one hu j)

lemma bddAbove_singSet (A : Matrix (Fin P) (Fin d) ℝ) :
    BddAbove (Set.range fun u : {u : Fin d → ℝ // sqNorm u = 1} ↦ √(sqNorm (A *ᵥ u.1))) :=
  ⟨∑ i, ∑ j, |A i j|, by rintro _ ⟨u, rfl⟩; exact sqrt_sqNorm_mulVec_le_sum_abs A u.2⟩

lemma bddBelow_singSet (A : Matrix (Fin P) (Fin d) ℝ) :
    BddBelow (Set.range fun u : {u : Fin d → ℝ // sqNorm u = 1} ↦ √(sqNorm (A *ᵥ u.1))) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact Real.sqrt_nonneg _⟩

lemma singMax_nonneg (A : Matrix (Fin P) (Fin d) ℝ) : 0 ≤ singMax A :=
  Real.iSup_nonneg fun _ ↦ Real.sqrt_nonneg _

lemma singMin_nonneg (A : Matrix (Fin P) (Fin d) ℝ) : 0 ≤ singMin A :=
  Real.iInf_nonneg fun _ ↦ Real.sqrt_nonneg _

lemma singMax_le_sum_abs (A : Matrix (Fin P) (Fin d) ℝ) :
    singMax A ≤ ∑ i, ∑ j, |A i j| :=
  Real.iSup_le (fun u ↦ sqrt_sqNorm_mulVec_le_sum_abs A u.2)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

lemma singMin_le_singMax (A : Matrix (Fin P) (Fin d) ℝ) : singMin A ≤ singMax A := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : IsEmpty {u : Fin 0 → ℝ // sqNorm u = 1} := ⟨fun u ↦ by
      have h := u.2; simp [sqNorm] at h⟩
    simp [singMin, singMax]
  · obtain ⟨u₀⟩ := unit_nonempty_of_pos hd
    exact (ciInf_le (bddBelow_singSet A) u₀).trans (le_ciSup (bddAbove_singSet A) u₀)

lemma sqrt_sqNorm_mulVec_le_singMax (A : Matrix (Fin P) (Fin d) ℝ) (x : Fin d → ℝ) :
    √(sqNorm (A *ᵥ x)) ≤ singMax A * √(sqNorm x) := by
  by_cases hx : x = 0
  · subst hx; simp [sqNorm]
  have hp : 0 < √(sqNorm x) := Real.sqrt_pos.2 (sqNorm_pos hx)
  set u : Fin d → ℝ := (√(sqNorm x))⁻¹ • x
  have hu : sqNorm u = 1 := sqNorm_normalize_vec hx
  have hle : √(sqNorm (A *ᵥ u)) ≤ singMax A :=
    le_ciSup (bddAbove_singSet A) ⟨u, hu⟩
  have hsc : √(sqNorm (A *ᵥ u)) = (√(sqNorm x))⁻¹ * √(sqNorm (A *ᵥ x)) := by
    simp only [u, mulVec_smul, sqNorm_smul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (inv_nonneg.2 hp.le)]
  rw [hsc, inv_mul_le_iff₀ hp, mul_comm] at hle
  exact hle

lemma singMax_add_le (A B : Matrix (Fin P) (Fin d) ℝ) :
    singMax (A + B) ≤ singMax A + singMax B := by
  refine Real.iSup_le (fun u ↦ ?_) (add_nonneg (singMax_nonneg A) (singMax_nonneg B))
  rw [add_mulVec]
  refine (sqrt_sqNorm_add_le (A *ᵥ u.1) (B *ᵥ u.1)).trans (add_le_add ?_ ?_)
  · exact le_ciSup (bddAbove_singSet A) u
  · exact le_ciSup (bddAbove_singSet B) u

lemma singMax_sub_comm (A B : Matrix (Fin P) (Fin d) ℝ) :
    singMax (B - A) = singMax (A - B) := by
  unfold singMax
  congr 1; ext u
  have hmul : (B - A) *ᵥ u.1 = -((A - B) *ᵥ u.1) := by
    rw [show B - A = -(A - B) by abel, neg_mulVec]
  rw [hmul]
  simp [sqNorm]

lemma abs_singMax_sub_le (A B : Matrix (Fin P) (Fin d) ℝ) :
    |singMax A - singMax B| ≤ singMax (A - B) := by
  have h1 : singMax A ≤ singMax B + singMax (A - B) := by
    have := singMax_add_le B (A - B)
    rwa [add_sub_cancel] at this
  have h2 : singMax B ≤ singMax A + singMax (A - B) := by
    have := singMax_add_le A (B - A)
    rwa [add_sub_cancel, singMax_sub_comm] at this
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma abs_singMin_sub_le (A B : Matrix (Fin P) (Fin d) ℝ) :
    |singMin A - singMin B| ≤ singMax (A - B) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : IsEmpty {u : Fin 0 → ℝ // sqNorm u = 1} := ⟨fun u ↦ by
      have h := u.2; simp [sqNorm] at h⟩
    simp [singMin, singMax]
  have : Nonempty {u : Fin d → ℝ // sqNorm u = 1} := unit_nonempty_of_pos hd
  have hstep : ∀ X Y : Matrix (Fin P) (Fin d) ℝ, singMin X ≤ singMin Y + singMax (X - Y) := by
    intro X Y
    have hle : ∀ u : {u : Fin d → ℝ // sqNorm u = 1},
        singMin X - singMax (X - Y) ≤ √(sqNorm (Y *ᵥ u.1)) := by
      intro u
      have h1 : singMin X ≤ √(sqNorm (X *ᵥ u.1)) := ciInf_le (bddBelow_singSet X) u
      have h2 : √(sqNorm (X *ᵥ u.1)) ≤ √(sqNorm (Y *ᵥ u.1)) + √(sqNorm ((X - Y) *ᵥ u.1)) := by
        have heq : X *ᵥ u.1 = Y *ᵥ u.1 + (X - Y) *ᵥ u.1 := by rw [← add_mulVec, add_sub_cancel]
        rw [heq]; exact sqrt_sqNorm_add_le _ _
      have h3 : √(sqNorm ((X - Y) *ᵥ u.1)) ≤ singMax (X - Y) :=
        le_ciSup (bddAbove_singSet (X - Y)) u
      linarith
    have hinf : singMin X - singMax (X - Y) ≤ singMin Y := le_ciInf hle
    linarith
  have h1 := hstep A B
  have h2 := hstep B A
  rw [singMax_sub_comm] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma continuous_singMax : Continuous (fun A : Fin P → Fin d → ℝ ↦ singMax (Matrix.of A)) := by
  rw [Metric.continuous_iff]
  intro A ε hε
  set M : ℝ := (P * d : ℕ) + 1
  have hM : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM, fun B hBA ↦ ?_⟩
  rw [Real.dist_eq]
  have hsum : ∑ i : Fin P, ∑ j : Fin d, |B i j - A i j| ≤ (P * d : ℕ) * (ε / M) := by
    have hentry : ∀ i : Fin P, ∀ j : Fin d, |B i j - A i j| ≤ ε / M := by
      intro i j
      have h1 : dist (B i) (A i) < ε / M := (dist_pi_lt_iff (div_pos hε hM)).1 hBA i
      have h2 : dist (B i j) (A i j) < ε / M := (dist_pi_lt_iff (div_pos hε hM)).1 h1 j
      exact (Real.dist_eq _ _ ▸ h2).le
    calc ∑ i : Fin P, ∑ j : Fin d, |B i j - A i j|
        ≤ ∑ _i : Fin P, ∑ _j : Fin d, (ε / M) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = (P * d : ℕ) * (ε / M) := by simp [mul_assoc]
  have h1 : |singMax (Matrix.of B) - singMax (Matrix.of A)| ≤ singMax (Matrix.of B - Matrix.of A) :=
    abs_singMax_sub_le (Matrix.of B) (Matrix.of A)
  have h2 : singMax (Matrix.of B - Matrix.of A) ≤ ∑ i : Fin P, ∑ j : Fin d, |B i j - A i j| :=
    singMax_le_sum_abs (Matrix.of B - Matrix.of A)
  have h3 : (P * d : ℕ) * (ε / M) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hM]
    have hpd : ((P * d : ℕ) : ℝ) < M := by simp [M]
    nlinarith
  linarith

lemma continuous_singMin : Continuous (fun A : Fin P → Fin d → ℝ ↦ singMin (Matrix.of A)) := by
  rw [Metric.continuous_iff]
  intro A ε hε
  set M : ℝ := (P * d : ℕ) + 1
  have hM : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM, fun B hBA ↦ ?_⟩
  rw [Real.dist_eq]
  have hsum : ∑ i : Fin P, ∑ j : Fin d, |B i j - A i j| ≤ (P * d : ℕ) * (ε / M) := by
    have hentry : ∀ i : Fin P, ∀ j : Fin d, |B i j - A i j| ≤ ε / M := by
      intro i j
      have h1 : dist (B i) (A i) < ε / M := (dist_pi_lt_iff (div_pos hε hM)).1 hBA i
      have h2 : dist (B i j) (A i j) < ε / M := (dist_pi_lt_iff (div_pos hε hM)).1 h1 j
      exact (Real.dist_eq _ _ ▸ h2).le
    calc ∑ i : Fin P, ∑ j : Fin d, |B i j - A i j|
        ≤ ∑ _i : Fin P, ∑ _j : Fin d, (ε / M) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = (P * d : ℕ) * (ε / M) := by simp [mul_assoc]
  have h1 : |singMin (Matrix.of B) - singMin (Matrix.of A)| ≤ singMax (Matrix.of B - Matrix.of A) :=
    abs_singMin_sub_le (Matrix.of B) (Matrix.of A)
  have h2 : singMax (Matrix.of B - Matrix.of A) ≤ ∑ i : Fin P, ∑ j : Fin d, |B i j - A i j| :=
    singMax_le_sum_abs (Matrix.of B - Matrix.of A)
  have h3 : (P * d : ℕ) * (ε / M) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hM]
    have hpd : ((P * d : ℕ) : ℝ) < M := by simp [M]
    nlinarith
  linarith

lemma integrable_singMax (P d : ℕ) :
    Integrable (fun A : Fin P → Fin d → ℝ ↦ singMax (Matrix.of A)) (stdGaussMatrix P d) := by
  have hentry : ∀ i : Fin P, ∀ j : Fin d,
      Integrable (fun A : Fin P → Fin d → ℝ ↦ |A i j|) (stdGaussMatrix P d) := by
    intro i j
    have hg : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
    have hmp : MeasurePreserving (fun A : Fin P → Fin d → ℝ ↦ A i j)
        (stdGaussMatrix P d) (gaussianReal 0 1) :=
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) j).comp
        (measurePreserving_eval (fun _ : Fin P ↦ Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) i)
    exact ((hg.comp_measurePreserving hmp).integrable (by norm_num)).abs
  have hdom : Integrable (fun A : Fin P → Fin d → ℝ ↦ ∑ i, ∑ j, |A i j|)
      (stdGaussMatrix P d) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hentry i j
  refine Integrable.mono' hdom continuous_singMax.aestronglyMeasurable (ae_of_all _ fun A ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (singMax_nonneg (Matrix.of A))]
  exact singMax_le_sum_abs (Matrix.of A)

lemma integrable_singMin (P d : ℕ) :
    Integrable (fun A : Fin P → Fin d → ℝ ↦ singMin (Matrix.of A)) (stdGaussMatrix P d) := by
  refine Integrable.mono' (integrable_singMax P d) continuous_singMin.aestronglyMeasurable
    (ae_of_all _ fun A ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (singMin_nonneg (Matrix.of A))]
  exact singMin_le_singMax (Matrix.of A)

lemma singMax_zero_left (A : Matrix (Fin 0) (Fin d) ℝ) : singMax A = 0 := by
  unfold singMax sqNorm
  simp

lemma singMax_zero_right (A : Matrix (Fin P) (Fin 0) ℝ) : singMax A = 0 := by
  have : IsEmpty {u : Fin 0 → ℝ // sqNorm u = 1} := ⟨fun u ↦ by
    have h := u.2; simp [sqNorm] at h⟩
  simp [singMax]

lemma singMin_zero_left (A : Matrix (Fin 0) (Fin d) ℝ) : singMin A = 0 := by
  unfold singMin sqNorm
  simp

/-! ### Equivalences with `opNormRect`, `lamMax`, and `lamMin` -/

/-- `singMax A = opNormRect A` for every `P × d` matrix `A`.

Status: proved. -/
theorem singMax_eq_opNormRect (A : Matrix (Fin P) (Fin d) ℝ) : singMax A = opNormRect A := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · rw [singMax_zero_left]
    have : IsEmpty {x : Fin 0 → ℝ // sqNorm x = 1} := ⟨fun x ↦ by
      have h := x.2; simp [sqNorm] at h⟩
    simp [opNormRect]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [singMax_zero_right]
    have : IsEmpty {y : Fin 0 → ℝ // sqNorm y = 1} := ⟨fun y ↦ by
      have h := y.2; simp [sqNorm] at h⟩
    simp [opNormRect]
  refine le_antisymm ?_ ?_
  · refine Real.iSup_le (fun u ↦ ?_) (opNormRect_nonneg A)
    by_cases hz : A *ᵥ u.1 = 0
    · rw [hz, show sqNorm (0 : Fin P → ℝ) = 0 by simp [sqNorm], Real.sqrt_zero]
      exact opNormRect_nonneg A
    · set v : Fin P → ℝ := (√(sqNorm (A *ᵥ u.1)))⁻¹ • (A *ᵥ u.1)
      have hv : sqNorm v = 1 := sqNorm_normalize_vec hz
      have hdot : v ⬝ᵥ (A *ᵥ u.1) = √(sqNorm (A *ᵥ u.1)) := dot_normalize_vec hz
      rw [← hdot]
      exact (le_abs_self _).trans (abs_dot_le_opNormRect_of_unit A hv u.2)
  · refine Real.iSup_le (fun v ↦ Real.iSup_le (fun u ↦ ?_) (singMax_nonneg A)) (singMax_nonneg A)
    have h1 := abs_dot_le v.1 (A *ᵥ u.1)
    rw [v.2, Real.sqrt_one, one_mul] at h1
    exact h1.trans (le_ciSup (bddAbove_singSet A) u)

/-- `singMax A = √(lamMax (Aᵀ * A))` when `0 < d`.

Status: proved. -/
theorem singMax_eq_sqrt_lamMax (hd : 0 < d) (A : Matrix (Fin P) (Fin d) ℝ) :
    singMax A = √(lamMax (Aᵀ * A)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hquad : ∀ x : Fin d → ℝ, x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = sqNorm (A *ᵥ x) := fun x ↦ by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, sqNorm_eq_dot]
  have hlam0 : 0 ≤ lamMax (Aᵀ * A) := by
    obtain ⟨u₀⟩ := unit_nonempty_of_pos hd
    have h := quad_le_lamMax_mul (Aᵀ * A) u₀.1
    rw [hquad, u₀.2, mul_one] at h
    exact (sqNorm_nonneg _).trans h
  refine le_antisymm ?_ ?_
  · refine Real.iSup_le (fun u ↦ ?_) (Real.sqrt_nonneg _)
    refine Real.sqrt_le_sqrt ?_
    have h := quad_le_lamMax_mul (Aᵀ * A) u.1
    rwa [hquad, u.2, mul_one] at h
  · rw [Real.sqrt_le_left (singMax_nonneg A)]
    refine lamMax_le fun x ↦ ?_
    rw [hquad]
    have h := sqrt_sqNorm_mulVec_le_singMax A x
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt (sqNorm_nonneg _), mul_pow, Real.sq_sqrt (sqNorm_nonneg _)] at hsq

/-- `singMin A = √(lamMin (Aᵀ * A))` when `0 < d`.

Status: proved. -/
theorem singMin_eq_sqrt_lamMin (hd : 0 < d) (A : Matrix (Fin P) (Fin d) ℝ) :
    singMin A = √(lamMin (Aᵀ * A)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty {u : Fin d → ℝ // sqNorm u = 1} := unit_nonempty_of_pos hd
  have hquad : ∀ x : Fin d → ℝ, x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = sqNorm (A *ᵥ x) := fun x ↦ by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, sqNorm_eq_dot]
  have hlam0 : 0 ≤ lamMin (Aᵀ * A) := le_lamMin fun x ↦ by
    rw [zero_mul, hquad]; exact sqNorm_nonneg _
  refine le_antisymm ?_ ?_
  · rw [Real.le_sqrt (singMin_nonneg A) hlam0]
    refine le_lamMin fun x ↦ ?_
    rw [hquad]
    by_cases hx : x = 0
    · subst hx; simp [sqNorm]
    have hp : 0 < √(sqNorm x) := Real.sqrt_pos.2 (sqNorm_pos hx)
    set u : Fin d → ℝ := (√(sqNorm x))⁻¹ • x
    have hu : sqNorm u = 1 := sqNorm_normalize_vec hx
    have hle : singMin A ≤ √(sqNorm (A *ᵥ u)) := ciInf_le (bddBelow_singSet A) ⟨u, hu⟩
    have hsc : √(sqNorm (A *ᵥ u)) = (√(sqNorm x))⁻¹ * √(sqNorm (A *ᵥ x)) := by
      simp only [u, mulVec_smul, sqNorm_smul, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (inv_nonneg.2 hp.le)]
    rw [hsc, le_inv_mul_iff₀ hp] at hle
    have hsq := pow_le_pow_left₀ (mul_nonneg hp.le (singMin_nonneg A)) hle 2
    rw [mul_pow, Real.sq_sqrt (sqNorm_nonneg x), Real.sq_sqrt (sqNorm_nonneg _), mul_comm] at hsq
    exact hsq
  · refine le_ciInf fun u ↦ ?_
    refine Real.sqrt_le_sqrt ?_
    have h := lamMin_mul_le_quad (Aᵀ * A) u.1
    rwa [hquad, u.2, mul_one] at h

end SingularValues

/-! ### Gaussian processes `X_{u,v} = vᵀ A u` and `Y_{u,v} = gᵀ u + hᵀ v` on finite sets -/

section Processes

variable {P d : ℕ}

/-- Linear map matrix representing `X_{u,v} = vᵀ A u` as `matX U V *ᵥ ξ` for
`ξ : Fin P × Fin d → ℝ`. -/
def matX (U : Finset (Fin d → ℝ)) (V : Finset (Fin P → ℝ)) :
    Matrix (↥U × ↥V) (Fin P × Fin d) ℝ :=
  fun p q ↦ p.2.1 q.1 * p.1.1 q.2

/-- Linear map matrix representing `Y_{u,v} = gᵀ u + hᵀ v` as `matY U V *ᵥ η` for
`η : Fin d ⊕ Fin P → ℝ`. -/
def matY (U : Finset (Fin d → ℝ)) (V : Finset (Fin P → ℝ)) :
    Matrix (↥U × ↥V) (Fin d ⊕ Fin P) ℝ :=
  fun p q ↦ Sum.elim p.1.1 p.2.1 q

lemma matX_mulVec_apply (U : Finset (Fin d → ℝ)) (V : Finset (Fin P → ℝ))
    (ξ : Fin P × Fin d → ℝ) (p : ↥U × ↥V) :
    (matX U V *ᵥ ξ) p =
      p.2.1 ⬝ᵥ (Matrix.of (curryMeasurableEquiv (Fin P) (Fin d) ξ) *ᵥ p.1.1) := by
  simp only [matX, mulVec, dotProduct, Fintype.sum_prod_type, curryMeasurableEquiv,
    MeasurableEquiv.coe_mk, Equiv.curry_apply, Function.curry_apply, Matrix.of_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

lemma matY_mulVec_apply (U : Finset (Fin d → ℝ)) (V : Finset (Fin P → ℝ))
    (η : Fin d ⊕ Fin P → ℝ) (p : ↥U × ↥V) :
    (matY U V *ᵥ η) p = (η ∘ Sum.inl) ⬝ᵥ p.1.1 + (η ∘ Sum.inr) ⬝ᵥ p.2.1 := by
  simp only [matY, mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ by ring
  · refine Finset.sum_congr rfl fun i _ ↦ by ring

lemma sqNorm_matX_sub (U : Finset (Fin d → ℝ)) (V : Finset (Fin P → ℝ))
    (hU : ∀ u ∈ U, sqNorm u = 1) (hV : ∀ v ∈ V, sqNorm v = 1) (p q : ↥U × ↥V) :
    sqNorm (matX U V p - matX U V q) = 2 - 2 * (p.1.1 ⬝ᵥ q.1.1) * (p.2.1 ⬝ᵥ q.2.1) := by
  have hdot : ∀ a b : ↥U × ↥V, matX U V a ⬝ᵥ matX U V b = (a.1.1 ⬝ᵥ b.1.1) * (a.2.1 ⬝ᵥ b.2.1) := by
    intro a b
    simp only [matX, dotProduct, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [sqNorm_sub, sqNorm_eq_dot, sqNorm_eq_dot, hdot, hdot, hdot]
  rw [← sqNorm_eq_dot, ← sqNorm_eq_dot, ← sqNorm_eq_dot, ← sqNorm_eq_dot,
    hU p.1.1 p.1.2, hV p.2.1 p.2.2, hU q.1.1 q.1.2, hV q.2.1 q.2.2]
  ring

lemma sqNorm_matY_sub (U : Finset (Fin d → ℝ)) (V : Finset (Fin P → ℝ))
    (hU : ∀ u ∈ U, sqNorm u = 1) (hV : ∀ v ∈ V, sqNorm v = 1) (p q : ↥U × ↥V) :
    sqNorm (matY U V p - matY U V q) = 4 - 2 * (p.1.1 ⬝ᵥ q.1.1) - 2 * (p.2.1 ⬝ᵥ q.2.1) := by
  have hdot : ∀ a b : ↥U × ↥V, matY U V a ⬝ᵥ matY U V b = a.1.1 ⬝ᵥ b.1.1 + a.2.1 ⬝ᵥ b.2.1 := by
    intro a b
    simp only [matY, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [sqNorm_sub, sqNorm_eq_dot, sqNorm_eq_dot, hdot, hdot, hdot]
  rw [← sqNorm_eq_dot, ← sqNorm_eq_dot, ← sqNorm_eq_dot, ← sqNorm_eq_dot,
    hU p.1.1 p.1.2, hV p.2.1 p.2.2, hU q.1.1 q.1.2, hV q.2.1 q.2.2]
  ring

/-- Increments of `X_{u,v} = vᵀ A u` are dominated by those of `Y_{u,v} = gᵀ u + hᵀ v` for all
unit pairs `(u, v), (u', v')`, with equality when `u = u'`.

Status: proved. -/
lemma sqNorm_matX_sub_le_matY_sub (U : Finset (Fin d → ℝ)) (V : Finset (Fin P → ℝ))
    (hU : ∀ u ∈ U, sqNorm u = 1) (hV : ∀ v ∈ V, sqNorm v = 1) (p q : ↥U × ↥V) :
    sqNorm (matX U V p - matX U V q) ≤ sqNorm (matY U V p - matY U V q) := by
  rw [sqNorm_matX_sub U V hU hV, sqNorm_matY_sub U V hU hV]
  have hu : p.1.1 ⬝ᵥ q.1.1 ≤ 1 := by
    have h := (le_abs_self _).trans (abs_dot_le p.1.1 q.1.1)
    rwa [hU p.1.1 p.1.2, hU q.1.1 q.1.2, Real.sqrt_one, mul_one] at h
  have hv : p.2.1 ⬝ᵥ q.2.1 ≤ 1 := by
    have h := (le_abs_self _).trans (abs_dot_le p.2.1 q.2.1)
    rwa [hV p.2.1 p.2.2, hV q.2.1 q.2.2, Real.sqrt_one, mul_one] at h
  nlinarith

lemma sqNorm_matX_sub_eq_matY_sub_same (U : Finset (Fin d → ℝ)) (V : Finset (Fin P → ℝ))
    (hU : ∀ u ∈ U, sqNorm u = 1) (hV : ∀ v ∈ V, sqNorm v = 1) (u : ↥U) (v v' : ↥V) :
    sqNorm (matX U V (u, v) - matX U V (u, v')) = sqNorm (matY U V (u, v) - matY U V (u, v')) := by
  rw [sqNorm_matX_sub U V hU hV, sqNorm_matY_sub U V hU hV, ← sqNorm_eq_dot, hU u.1 u.2]
  ring

end Processes

/-! ### Deterministic ε-net reductions -/

section NetReduction

variable {P d : ℕ}

/-- Upper net reduction for `singMax`: for `ε`-nets `U` of `S^{d-1}` and `V` of `S^{P-1}`,
`(1 - 2ε) singMax A ≤ max_{(u,v) ∈ U × V} vᵀ A u`.

Status: proved. -/
theorem one_sub_two_mul_singMax_le_net (hP : 0 < P) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    {U : Finset (Fin d → ℝ)} {V : Finset (Fin P → ℝ)} [Nonempty ↥U] [Nonempty ↥V]
    (hU : IsNet ε U) (hV : IsNet ε V) (A : Matrix (Fin P) (Fin d) ℝ) :
    (1 - 2 * ε) * singMax A ≤ finMax fun p : ↥U × ↥V ↦ p.2.1 ⬝ᵥ (A *ᵥ p.1.1) := by
  have : Nonempty {u : Fin d → ℝ // sqNorm u = 1} := unit_nonempty_of_pos hd
  set M := finMax fun p : ↥U × ↥V ↦ p.2.1 ⬝ᵥ (A *ᵥ p.1.1)
  suffices h : singMax A ≤ M + 2 * ε * singMax A by linarith
  refine ciSup_le fun u ↦ ?_
  have hbilin : ∀ v : Fin P → ℝ, sqNorm v = 1 → v ⬝ᵥ (A *ᵥ u.1) ≤ M + 2 * ε * singMax A := by
    intro v hv
    obtain ⟨u', hu', huu'⟩ := hU.2 u.1 u.2
    obtain ⟨v', hv', hvv'⟩ := hV.2 v hv
    have hdu : √(sqNorm (u.1 - u')) ≤ ε := by
      rw [← Real.sqrt_sq hε.le]; exact Real.sqrt_le_sqrt huu'
    have hdv : √(sqNorm (v - v')) ≤ ε := by
      rw [← Real.sqrt_sq hε.le]; exact Real.sqrt_le_sqrt hvv'
    have hsplit : v ⬝ᵥ (A *ᵥ u.1) =
        v' ⬝ᵥ (A *ᵥ u') + (v - v') ⬝ᵥ (A *ᵥ u.1) + v' ⬝ᵥ (A *ᵥ (u.1 - u')) := by
      simp only [sub_dotProduct, mulVec_sub, dotProduct_sub]; ring
    have hb1 : |(v - v') ⬝ᵥ (A *ᵥ u.1)| ≤ ε * singMax A := by
      have h1 := abs_dot_le (v - v') (A *ᵥ u.1)
      have h2 : √(sqNorm (A *ᵥ u.1)) ≤ singMax A := le_ciSup (bddAbove_singSet A) u
      exact h1.trans (mul_le_mul hdv h2 (Real.sqrt_nonneg _) hε.le)
    have hb2 : |v' ⬝ᵥ (A *ᵥ (u.1 - u'))| ≤ ε * singMax A := by
      have h1 := abs_dot_le v' (A *ᵥ (u.1 - u'))
      rw [hV.1 v' hv', Real.sqrt_one, one_mul] at h1
      have h2 := sqrt_sqNorm_mulVec_le_singMax A (u.1 - u')
      have h3 := mul_le_mul_of_nonneg_left hdu (singMax_nonneg A)
      linarith
    have hm : v' ⬝ᵥ (A *ᵥ u') ≤ M := le_finMax (fun p : ↥U × ↥V ↦ p.2.1 ⬝ᵥ (A *ᵥ p.1.1))
      (⟨u', hu'⟩, ⟨v', hv'⟩)
    linarith [le_abs_self ((v - v') ⬝ᵥ (A *ᵥ u.1)), le_abs_self (v' ⬝ᵥ (A *ᵥ (u.1 - u')))]
  by_cases hz : A *ᵥ u.1 = 0
  · obtain ⟨v₀⟩ := unit_nonempty_of_pos hP
    have h0 := hbilin v₀.1 v₀.2
    rw [hz, dotProduct_zero] at h0
    rw [hz, show sqNorm (0 : Fin P → ℝ) = 0 by simp [sqNorm], Real.sqrt_zero]
    exact h0
  · set v : Fin P → ℝ := (√(sqNorm (A *ᵥ u.1)))⁻¹ • (A *ᵥ u.1)
    have hv : sqNorm v = 1 := sqNorm_normalize_vec hz
    have hdot : v ⬝ᵥ (A *ᵥ u.1) = √(sqNorm (A *ᵥ u.1)) := dot_normalize_vec hz
    rw [← hdot]
    exact hbilin v hv

/-- Lower net reduction for `singMin`: for `ε`-nets `U` of `S^{d-1}` and `V` of `S^{P-1}`,
`min_{u ∈ U} max_{v ∈ V} vᵀ A u - ε singMax A ≤ singMin A`.

Status: proved. -/
theorem net_sub_eps_mul_singMax_le_singMin (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    {U : Finset (Fin d → ℝ)} {V : Finset (Fin P → ℝ)} [Nonempty ↥U] [Nonempty ↥V]
    (hU : IsNet ε U) (hV : IsNet ε V) (A : Matrix (Fin P) (Fin d) ℝ) :
    finMinMax (fun p : ↥U × ↥V ↦ p.2.1 ⬝ᵥ (A *ᵥ p.1.1)) - ε * singMax A ≤ singMin A := by
  have : Nonempty {u : Fin d → ℝ // sqNorm u = 1} := unit_nonempty_of_pos hd
  refine le_ciInf fun u ↦ ?_
  obtain ⟨u', hu', huu'⟩ := hU.2 u.1 u.2
  have hdu : √(sqNorm (u' - u.1)) ≤ ε := by
    have hcomm : sqNorm (u' - u.1) = sqNorm (u.1 - u') := by
      unfold sqNorm
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.sub_apply]; ring
    rw [hcomm, ← Real.sqrt_sq hε.le]; exact Real.sqrt_le_sqrt huu'
  have hmin : finMinMax (fun p : ↥U × ↥V ↦ p.2.1 ⬝ᵥ (A *ᵥ p.1.1)) ≤
      finMax (fun v : ↥V ↦ v.1 ⬝ᵥ (A *ᵥ u')) :=
    finMin_le (fun u'' : ↥U ↦ finMax fun v : ↥V ↦ v.1 ⬝ᵥ (A *ᵥ u''.1)) ⟨u', hu'⟩
  have hmax : finMax (fun v : ↥V ↦ v.1 ⬝ᵥ (A *ᵥ u')) ≤ √(sqNorm (A *ᵥ u')) := by
    refine finMax_le fun v ↦ ?_
    have h1 := (le_abs_self _).trans (abs_dot_le v.1 (A *ᵥ u'))
    rwa [hV.1 v.1 v.2, Real.sqrt_one, one_mul] at h1
  have htri : √(sqNorm (A *ᵥ u')) ≤ √(sqNorm (A *ᵥ u.1)) + ε * singMax A := by
    have heq : A *ᵥ u' = A *ᵥ u.1 + A *ᵥ (u' - u.1) := by rw [← mulVec_add, add_sub_cancel]
    have h1 := heq ▸ sqrt_sqNorm_add_le (A *ᵥ u.1) (A *ᵥ (u' - u.1))
    have h2 := sqrt_sqNorm_mulVec_le_singMax A (u' - u.1)
    have h3 := mul_le_mul_of_nonneg_left hdu (singMax_nonneg A)
    linarith
  linarith

/-- Pointwise upper bound for the comparison process `Y`:
`max_{(u,v) ∈ U × V} (gᵀ u + hᵀ v) ≤ ‖g‖ + ‖h‖`. -/
lemma net_Y_max_le {U : Finset (Fin d → ℝ)} {V : Finset (Fin P → ℝ)}
    [Nonempty ↥U] [Nonempty ↥V]
    (hU : ∀ u ∈ U, sqNorm u = 1) (hV : ∀ v ∈ V, sqNorm v = 1)
    (g : Fin d → ℝ) (h : Fin P → ℝ) :
    finMax (fun p : ↥U × ↥V ↦ g ⬝ᵥ p.1.1 + h ⬝ᵥ p.2.1) ≤ √(sqNorm g) + √(sqNorm h) := by
  refine finMax_le fun p ↦ add_le_add ?_ ?_
  · have h1 := (le_abs_self _).trans (abs_dot_le g p.1.1)
    rwa [hU p.1.1 p.1.2, Real.sqrt_one, mul_one] at h1
  · have h2 := (le_abs_self _).trans (abs_dot_le h p.2.1)
    rwa [hV p.2.1 p.2.2, Real.sqrt_one, mul_one] at h2

/-- Pointwise lower bound for the comparison process `Y`:
`(1 - ε) ‖h‖ - ‖g‖ ≤ min_{u ∈ U} max_{v ∈ V} (gᵀ u + hᵀ v)` when `V` is an `ε`-net. -/
lemma net_Y_minMax_ge {ε : ℝ} (hε : 0 < ε) {U : Finset (Fin d → ℝ)} {V : Finset (Fin P → ℝ)}
    [Nonempty ↥U] [Nonempty ↥V]
    (hU : ∀ u ∈ U, sqNorm u = 1) (hV : IsNet ε V) (g : Fin d → ℝ) (h : Fin P → ℝ) :
    (1 - ε) * √(sqNorm h) - √(sqNorm g) ≤
      finMinMax (fun p : ↥U × ↥V ↦ g ⬝ᵥ p.1.1 + h ⬝ᵥ p.2.1) := by
  have hv_exists : ∃ v : ↥V, (1 - ε) * √(sqNorm h) ≤ h ⬝ᵥ v.1 := by
    by_cases hh : h = 0
    · obtain ⟨v₀⟩ := ‹Nonempty ↥V›
      refine ⟨v₀, ?_⟩
      simp [hh, sqNorm]
    · set x : Fin P → ℝ := (√(sqNorm h))⁻¹ • h
      have hx : sqNorm x = 1 := sqNorm_normalize_vec hh
      obtain ⟨v, hv, hxv⟩ := hV.2 x hx
      refine ⟨⟨v, hv⟩, ?_⟩
      have hdx : √(sqNorm (x - v)) ≤ ε := by
        rw [← Real.sqrt_sq hε.le]; exact Real.sqrt_le_sqrt hxv
      have hdot_x : h ⬝ᵥ x = √(sqNorm h) := by
        rw [dotProduct_comm]; exact dot_normalize_vec hh
      have hdiff : |h ⬝ᵥ (x - v)| ≤ ε * √(sqNorm h) := by
        have h1 := abs_dot_le h (x - v)
        have h2 := mul_le_mul_of_nonneg_left hdx (Real.sqrt_nonneg (sqNorm h))
        linarith
      have hsplit : h ⬝ᵥ v = h ⬝ᵥ x - h ⬝ᵥ (x - v) := by rw [dotProduct_sub]; ring
      linarith [le_abs_self (h ⬝ᵥ (x - v))]
  obtain ⟨v₀, hv₀⟩ := hv_exists
  refine le_finMin fun u ↦ ?_
  have hgu : -√(sqNorm g) ≤ g ⬝ᵥ u.1 := by
    have h1 := neg_le_of_abs_le (abs_dot_le g u.1)
    rwa [hU u.1 u.2, Real.sqrt_one, mul_one] at h1
  exact (by linarith : (1 - ε) * √(sqNorm h) - √(sqNorm g) ≤ g ⬝ᵥ u.1 + h ⬝ᵥ v₀.1).trans
    (le_finMax (fun v : ↥V ↦ g ⬝ᵥ u.1 + h ⬝ᵥ v.1) v₀)

end NetReduction

end BayesEIVR.Gordon
