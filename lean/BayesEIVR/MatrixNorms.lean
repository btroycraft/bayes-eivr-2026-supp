import BayesEIVR.Linalg

/-!
# Operator norm and smallest singular value of rectangular matrices

Canonical definitions of the Euclidean operator norm `opNormRect` and smallest singular value
`sMinRect` of a rectangular real matrix `Matrix α β ℝ`, together with their basic properties:
equivalence of `opNormRect` with `sup_{‖u‖=1} ‖M u‖` and `√(λ_max(Mᵀ M))`, equivalence of
`sMinRect` with `√(λ_min(Mᵀ M))`, subadditivity, and reverse triangle inequalities.
-/

open Matrix

namespace BayesEIVR

section MatrixNorms

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The Euclidean operator norm `‖M‖_op = sup {|xᵀ M y| : ‖x‖ = ‖y‖ = 1}` of a rectangular matrix
(`0` when there is no unit vector). -/
noncomputable def opNormRect (M : Matrix α β ℝ) : ℝ :=
  ⨆ (x : {x : α → ℝ // sqNorm x = 1}) (y : {y : β → ℝ // sqNorm y = 1}), |x.1 ⬝ᵥ (M *ᵥ y.1)|

/-- The smallest singular value `s_min(M) = inf {‖M u‖ : ‖u‖ = 1}` of a rectangular matrix
(`0` when `β` is empty). -/
noncomputable def sMinRect (M : Matrix α β ℝ) : ℝ :=
  ⨅ u : {u : β → ℝ // sqNorm u = 1}, √(sqNorm (M *ᵥ u.1))

lemma abs_le_one_of_sqNorm_eq_one {x : α → ℝ} (hx : sqNorm x = 1) (i : α) : |x i| ≤ 1 := by
  have : x i ^ 2 ≤ sqNorm x :=
    Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [hx] at this
  exact (sq_le_one_iff_abs_le_one _).mp this

lemma abs_dot_mulVec_le_sum (M : Matrix α β ℝ) {x : α → ℝ} {y : β → ℝ} (hx : sqNorm x = 1)
    (hy : sqNorm y = 1) : |x ⬝ᵥ (M *ᵥ y)| ≤ ∑ i, ∑ j, |M i j| := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_mul]
  calc |x i| * (|M i j| * |y j|) ≤ 1 * (|M i j| * 1) := by
        gcongr
        · exact abs_le_one_of_sqNorm_eq_one hx i
        · exact abs_le_one_of_sqNorm_eq_one hy j
    _ = |M i j| := by ring

lemma opNormRect_nonneg (M : Matrix α β ℝ) : 0 ≤ opNormRect M :=
  Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _

lemma sMinRect_nonneg (M : Matrix α β ℝ) : 0 ≤ sMinRect M :=
  Real.iInf_nonneg fun _ ↦ Real.sqrt_nonneg _

lemma abs_dot_le_opNormRect_of_unit (M : Matrix α β ℝ) {x : α → ℝ} {y : β → ℝ}
    (hx : sqNorm x = 1) (hy : sqNorm y = 1) : |x ⬝ᵥ (M *ᵥ y)| ≤ opNormRect M := by
  have hsum : 0 ≤ ∑ i, ∑ j, |M i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hin : ∀ x' : {x : α → ℝ // sqNorm x = 1},
      (⨆ y : {y : β → ℝ // sqNorm y = 1}, |x'.1 ⬝ᵥ (M *ᵥ y.1)|) ≤ ∑ i, ∑ j, |M i j| :=
    fun x' ↦ Real.iSup_le (fun y ↦ abs_dot_mulVec_le_sum M x'.2 y.2) hsum
  have h1 : |x ⬝ᵥ (M *ᵥ y)| ≤ ⨆ y' : {y : β → ℝ // sqNorm y = 1}, |x ⬝ᵥ (M *ᵥ y'.1)| :=
    le_ciSup (f := fun y' : {y : β → ℝ // sqNorm y = 1} ↦ |x ⬝ᵥ (M *ᵥ y'.1)|)
      ⟨∑ i, ∑ j, |M i j|, by rintro _ ⟨y', rfl⟩; exact abs_dot_mulVec_le_sum M hx y'.2⟩ ⟨y, hy⟩
  exact h1.trans (le_ciSup (f := fun x' : {x : α → ℝ // sqNorm x = 1} ↦
      ⨆ y : {y : β → ℝ // sqNorm y = 1}, |x'.1 ⬝ᵥ (M *ᵥ y.1)|)
    ⟨∑ i, ∑ j, |M i j|, by rintro _ ⟨x', rfl⟩; exact hin x'⟩ ⟨x, hx⟩)

/-- `|xᵀ M y| ≤ ‖M‖_op ‖x‖ ‖y‖`. -/
lemma abs_dot_le_opNormRect (M : Matrix α β ℝ) (x : α → ℝ) (y : β → ℝ) :
    |x ⬝ᵥ (M *ᵥ y)| ≤ opNormRect M * √(sqNorm x) * √(sqNorm y) := by
  by_cases hx : sqNorm x = 0
  · rw [(sqNorm_eq_zero_iff x).mp hx]; simp [sqNorm]
  by_cases hy : sqNorm y = 0
  · rw [(sqNorm_eq_zero_iff y).mp hy]; simp [sqNorm]
  have hcx : 0 < √(sqNorm x) := Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm hx))
  have hcy : 0 < √(sqNorm y) := Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm hy))
  have hux : sqNorm ((√(sqNorm x))⁻¹ • x) = 1 := by
    rw [sqNorm_smul, inv_pow, Real.sq_sqrt (sqNorm_nonneg _), inv_mul_cancel₀ hx]
  have huy : sqNorm ((√(sqNorm y))⁻¹ • y) = 1 := by
    rw [sqNorm_smul, inv_pow, Real.sq_sqrt (sqNorm_nonneg _), inv_mul_cancel₀ hy]
  have h := abs_dot_le_opNormRect_of_unit M hux huy
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
    abs_inv, abs_inv, abs_of_pos hcx, abs_of_pos hcy] at h
  have : |x ⬝ᵥ (M *ᵥ y)| = √(sqNorm x) * (√(sqNorm y) *
      ((√(sqNorm x))⁻¹ * ((√(sqNorm y))⁻¹ * |x ⬝ᵥ (M *ᵥ y)|))) := by
    field_simp
  rw [this]
  calc √(sqNorm x) * (√(sqNorm y) * ((√(sqNorm x))⁻¹ * ((√(sqNorm y))⁻¹ * |x ⬝ᵥ (M *ᵥ y)|)))
      ≤ √(sqNorm x) * (√(sqNorm y) * opNormRect M) := by
        gcongr
        calc (√(sqNorm x))⁻¹ * ((√(sqNorm y))⁻¹ * |x ⬝ᵥ (M *ᵥ y)|)
            = (√(sqNorm y))⁻¹ * ((√(sqNorm x))⁻¹ * |x ⬝ᵥ (M *ᵥ y)|) := by ring
          _ ≤ opNormRect M := h
    _ = opNormRect M * √(sqNorm x) * √(sqNorm y) := by ring

/-- A bound on `|xᵀ M y|` over unit vectors bounds `‖M‖_op`. -/
lemma opNormRect_le (M : Matrix α β ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y, sqNorm x = 1 → sqNorm y = 1 → |x ⬝ᵥ (M *ᵥ y)| ≤ c) : opNormRect M ≤ c :=
  Real.iSup_le (fun x ↦ Real.iSup_le (fun y ↦ h x.1 y.1 x.2 y.2) hc) hc

private lemma sqrt_sqNorm_add_le_aux {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    √(sqNorm (a + b)) ≤ √(sqNorm a) + √(sqNorm b) := by
  have h1 : sqNorm (a + b) = sqNorm a + 2 * (a ⬝ᵥ b) + sqNorm b := by
    simp only [sqNorm_eq_dot, dotProduct_add, add_dotProduct, dotProduct_comm b a]; ring
  have h2 : a ⬝ᵥ b ≤ √(sqNorm a) * √(sqNorm b) := (le_abs_self _).trans (abs_dot_le a b)
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt (sqNorm_nonneg a), Real.sq_sqrt (sqNorm_nonneg b)]

private lemma nonempty_unit_of_nonempty [Nonempty β] :
    Nonempty {u : β → ℝ // sqNorm u = 1} := by
  classical
  obtain ⟨j⟩ := ‹Nonempty β›
  exact ⟨⟨Pi.single j 1, by simp [sqNorm, Pi.single_apply]⟩⟩

private lemma isEmpty_unit_of_isEmpty [IsEmpty β] : IsEmpty {u : β → ℝ // sqNorm u = 1} :=
  ⟨fun u ↦ by
    have h0 : sqNorm u.1 = 0 := by simp [sqNorm]
    linarith [u.2]⟩

private lemma sqrt_sqNorm_le_sum_abs_aux {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    √(sqNorm x) ≤ ∑ i, |x i| := by
  have hnonneg : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  rw [Real.sqrt_le_left hnonneg, sqNorm, sq, Finset.sum_mul_sum]
  have hdiag : ∑ i, x i ^ 2 = ∑ i, |x i| * |x i| :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← sq, sq_abs]
  rw [hdiag]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Finset.single_le_sum (f := fun j ↦ |x i| * |x j|)
    (fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)

lemma sqrt_sqNorm_mulVec_le_sum_abs (A : Matrix α β ℝ) {u : β → ℝ} (hu : sqNorm u = 1) :
    √(sqNorm (A *ᵥ u)) ≤ ∑ i, ∑ j, |A i j| := by
  refine (sqrt_sqNorm_le_sum_abs_aux (A *ᵥ u)).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  simp only [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le_one_of_sqNorm_eq_one hu j)

lemma bddAbove_matMulVec_unit (A : Matrix α β ℝ) :
    BddAbove (Set.range fun u : {u : β → ℝ // sqNorm u = 1} ↦ √(sqNorm (A *ᵥ u.1))) :=
  ⟨∑ i, ∑ j, |A i j|, by rintro _ ⟨u, rfl⟩; exact sqrt_sqNorm_mulVec_le_sum_abs A u.2⟩

lemma bddBelow_matMulVec_unit (A : Matrix α β ℝ) :
    BddBelow (Set.range fun u : {u : β → ℝ // sqNorm u = 1} ↦ √(sqNorm (A *ᵥ u.1))) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact Real.sqrt_nonneg _⟩

/-- `opNormRect A = sup_{‖u‖ = 1} ‖A u‖`, the operator norm as a supremum over unit vectors.

Status: proved. -/
theorem opNormRect_eq_iSup_mulVec (A : Matrix α β ℝ) :
    opNormRect A = ⨆ u : {u : β → ℝ // sqNorm u = 1}, √(sqNorm (A *ᵥ u.1)) := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have := isEmpty_unit_of_isEmpty (β := β)
    unfold opNormRect
    simp
  rcases isEmpty_or_nonempty α with hα | hα
  · have := isEmpty_unit_of_isEmpty (β := α)
    have h0 : ∀ u : {u : β → ℝ // sqNorm u = 1}, √(sqNorm (A *ᵥ u.1)) = 0 := fun u ↦ by
      simp [sqNorm]
    unfold opNormRect
    simp [h0]
  have := nonempty_unit_of_nonempty (β := β)
  refine le_antisymm ?_ ?_
  · refine opNormRect_le A (Real.iSup_nonneg fun _ ↦ Real.sqrt_nonneg _) fun x u hx hu ↦ ?_
    calc |x ⬝ᵥ (A *ᵥ u)| ≤ √(sqNorm x) * √(sqNorm (A *ᵥ u)) := abs_dot_le x (A *ᵥ u)
      _ = √(sqNorm (A *ᵥ u)) := by rw [hx, Real.sqrt_one, one_mul]
      _ ≤ ⨆ u : {u : β → ℝ // sqNorm u = 1}, √(sqNorm (A *ᵥ u.1)) :=
          le_ciSup (bddAbove_matMulVec_unit A) ⟨u, hu⟩
  · refine ciSup_le fun u ↦ ?_
    by_cases hAu : A *ᵥ u.1 = 0
    · rw [hAu, show sqNorm (0 : α → ℝ) = 0 by simp [sqNorm], Real.sqrt_zero]
      exact opNormRect_nonneg A
    · have hpos : 0 < sqNorm (A *ᵥ u.1) := sqNorm_pos hAu
      set r := √(sqNorm (A *ᵥ u.1))
      have hr : 0 < r := Real.sqrt_pos.mpr hpos
      set x : α → ℝ := r⁻¹ • (A *ᵥ u.1)
      have hx1 : sqNorm x = 1 := by
        rw [sqNorm_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      have hdot : x ⬝ᵥ (A *ᵥ u.1) = r := by
        rw [smul_dotProduct, ← sqNorm_eq_dot, smul_eq_mul,
          show sqNorm (A *ᵥ u.1) = r ^ 2 from (Real.sq_sqrt hpos.le).symm]
        field_simp
      have hle := abs_dot_le_opNormRect_of_unit A hx1 u.2
      rwa [hdot, abs_of_pos hr] at hle

lemma sqrt_sqNorm_mulVec_le_opNormRect_of_unit (A : Matrix α β ℝ) {u : β → ℝ}
    (hu : sqNorm u = 1) : √(sqNorm (A *ᵥ u)) ≤ opNormRect A := by
  rw [opNormRect_eq_iSup_mulVec]
  exact le_ciSup (bddAbove_matMulVec_unit A) ⟨u, hu⟩

lemma sqrt_sqNorm_mulVec_le_opNormRect (A : Matrix α β ℝ) (x : β → ℝ) :
    √(sqNorm (A *ᵥ x)) ≤ opNormRect A * √(sqNorm x) := by
  by_cases hx : x = 0
  · subst hx; simp [sqNorm]
  have hp : 0 < √(sqNorm x) := Real.sqrt_pos.2 (sqNorm_pos hx)
  set u : β → ℝ := (√(sqNorm x))⁻¹ • x
  have hu : sqNorm u = 1 := by
    rw [sqNorm_smul, inv_pow, Real.sq_sqrt (sqNorm_nonneg x), inv_mul_cancel₀ (sqNorm_pos hx).ne']
  have hle : √(sqNorm (A *ᵥ u)) ≤ opNormRect A :=
    sqrt_sqNorm_mulVec_le_opNormRect_of_unit A hu
  have hsc : √(sqNorm (A *ᵥ u)) = (√(sqNorm x))⁻¹ * √(sqNorm (A *ᵥ x)) := by
    simp only [u, mulVec_smul, sqNorm_smul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (inv_nonneg.2 hp.le)]
  rw [hsc, inv_mul_le_iff₀ hp, mul_comm] at hle
  exact hle

lemma sMinRect_le_sqrt_sqNorm_mulVec_of_unit (A : Matrix α β ℝ) {u : β → ℝ}
    (hu : sqNorm u = 1) : sMinRect A ≤ √(sqNorm (A *ᵥ u)) :=
  ciInf_le (bddBelow_matMulVec_unit A) ⟨u, hu⟩

lemma opNormRect_le_sum_abs (A : Matrix α β ℝ) : opNormRect A ≤ ∑ i, ∑ j, |A i j| :=
  opNormRect_le A (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    fun _ _ hx hy ↦ abs_dot_mulVec_le_sum A hx hy

lemma sMinRect_le_opNormRect (A : Matrix α β ℝ) : sMinRect A ≤ opNormRect A := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have := isEmpty_unit_of_isEmpty (β := β)
    rw [opNormRect_eq_iSup_mulVec]
    simp [sMinRect]
  · obtain ⟨u₀⟩ := nonempty_unit_of_nonempty (β := β)
    exact (sMinRect_le_sqrt_sqNorm_mulVec_of_unit A u₀.2).trans
      (sqrt_sqNorm_mulVec_le_opNormRect_of_unit A u₀.2)

lemma opNormRect_add_le (A B : Matrix α β ℝ) :
    opNormRect (A + B) ≤ opNormRect A + opNormRect B := by
  rw [opNormRect_eq_iSup_mulVec]
  refine Real.iSup_le (fun u ↦ ?_) (add_nonneg (opNormRect_nonneg A) (opNormRect_nonneg B))
  rw [add_mulVec]
  exact (sqrt_sqNorm_add_le_aux (A *ᵥ u.1) (B *ᵥ u.1)).trans
    (add_le_add (sqrt_sqNorm_mulVec_le_opNormRect_of_unit A u.2)
      (sqrt_sqNorm_mulVec_le_opNormRect_of_unit B u.2))

lemma opNormRect_sub_comm (A B : Matrix α β ℝ) : opNormRect (B - A) = opNormRect (A - B) := by
  simp only [opNormRect_eq_iSup_mulVec]
  congr 1; ext u
  have hmul : (B - A) *ᵥ u.1 = -((A - B) *ᵥ u.1) := by
    rw [show B - A = -(A - B) by abel, neg_mulVec]
  rw [hmul]; simp [sqNorm]

lemma abs_opNormRect_sub_le (A B : Matrix α β ℝ) :
    |opNormRect A - opNormRect B| ≤ opNormRect (A - B) := by
  have h1 : opNormRect A ≤ opNormRect B + opNormRect (A - B) := by
    have := opNormRect_add_le B (A - B)
    rwa [add_sub_cancel] at this
  have h2 : opNormRect B ≤ opNormRect A + opNormRect (A - B) := by
    have := opNormRect_add_le A (B - A)
    rwa [add_sub_cancel, opNormRect_sub_comm] at this
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma abs_sMinRect_sub_le (A B : Matrix α β ℝ) :
    |sMinRect A - sMinRect B| ≤ opNormRect (A - B) := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have := isEmpty_unit_of_isEmpty (β := β)
    rw [opNormRect_eq_iSup_mulVec]
    simp [sMinRect]
  have := nonempty_unit_of_nonempty (β := β)
  have hstep : ∀ X Y : Matrix α β ℝ, sMinRect X ≤ sMinRect Y + opNormRect (X - Y) := by
    intro X Y
    have hinf : sMinRect X - opNormRect (X - Y) ≤ sMinRect Y := by
      refine le_ciInf fun u ↦ ?_
      have h1 : sMinRect X ≤ √(sqNorm (X *ᵥ u.1)) :=
        sMinRect_le_sqrt_sqNorm_mulVec_of_unit X u.2
      have h2 : √(sqNorm (X *ᵥ u.1)) ≤ √(sqNorm (Y *ᵥ u.1)) + √(sqNorm ((X - Y) *ᵥ u.1)) := by
        have heq : X *ᵥ u.1 = Y *ᵥ u.1 + (X - Y) *ᵥ u.1 := by rw [← add_mulVec, add_sub_cancel]
        rw [heq]; exact sqrt_sqNorm_add_le_aux _ _
      have h3 : √(sqNorm ((X - Y) *ᵥ u.1)) ≤ opNormRect (X - Y) :=
        sqrt_sqNorm_mulVec_le_opNormRect_of_unit (X - Y) u.2
      linarith
    linarith
  have h1 := hstep A B
  have h2 := hstep B A
  rw [opNormRect_sub_comm] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma opNormRect_of_isEmpty_left [IsEmpty α] (A : Matrix α β ℝ) : opNormRect A = 0 := by
  have := isEmpty_unit_of_isEmpty (β := α)
  unfold opNormRect; simp

lemma opNormRect_of_isEmpty_right [IsEmpty β] (A : Matrix α β ℝ) : opNormRect A = 0 := by
  have := isEmpty_unit_of_isEmpty (β := β)
  unfold opNormRect; simp

lemma sMinRect_of_isEmpty_left [IsEmpty α] (A : Matrix α β ℝ) : sMinRect A = 0 := by
  unfold sMinRect sqNorm; simp

lemma sMinRect_of_isEmpty_right [IsEmpty β] (A : Matrix α β ℝ) : sMinRect A = 0 := by
  have := isEmpty_unit_of_isEmpty (β := β)
  unfold sMinRect; simp

private lemma dot_transpose_mul_self (A : Matrix α β ℝ) (u : β → ℝ) :
    u ⬝ᵥ ((Aᵀ * A) *ᵥ u) = sqNorm (A *ᵥ u) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, sqNorm_eq_dot]

/-- `opNormRect A = √(lamMax (Aᵀ * A))`.

Status: proved. -/
theorem opNormRect_eq_sqrt_lamMax (A : Matrix α β ℝ) :
    opNormRect A = √(lamMax (Aᵀ * A)) := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have := isEmpty_unit_of_isEmpty (β := β)
    have hu2 : IsEmpty {u : β → ℝ // u ≠ 0} :=
      ⟨fun u ↦ u.2 (funext fun j ↦ isEmptyElim j)⟩
    rw [opNormRect_eq_iSup_mulVec]
    unfold lamMax
    simp
  have := nonempty_unit_of_nonempty (β := β)
  refine le_antisymm ?_ ?_
  · rw [opNormRect_eq_iSup_mulVec]
    refine ciSup_le fun u ↦ ?_
    have h1 := quad_le_lamMax_mul (Aᵀ * A) u.1
    rw [u.2, mul_one, dot_transpose_mul_self] at h1
    exact Real.sqrt_le_sqrt h1
  · have hsq : lamMax (Aᵀ * A) ≤ opNormRect A ^ 2 := by
      refine lamMax_le fun u ↦ ?_
      rw [dot_transpose_mul_self]
      have h := sqrt_sqNorm_mulVec_le_opNormRect A u
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt (sqNorm_nonneg _), mul_pow, Real.sq_sqrt (sqNorm_nonneg _)] at h2
    calc √(lamMax (Aᵀ * A)) ≤ √(opNormRect A ^ 2) := Real.sqrt_le_sqrt hsq
      _ = opNormRect A := Real.sqrt_sq (opNormRect_nonneg A)

/-- `sMinRect A = √(lamMin (Aᵀ * A))`, matching the paper's `λ_min(AᵀA)^{1/2}`.

Status: proved. -/
theorem sMinRect_eq_sqrt_lamMin (A : Matrix α β ℝ) :
    sMinRect A = √(lamMin (Aᵀ * A)) := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have := isEmpty_unit_of_isEmpty (β := β)
    have hu2 : IsEmpty {u : β → ℝ // u ≠ 0} :=
      ⟨fun u ↦ u.2 (funext fun j ↦ isEmptyElim j)⟩
    unfold sMinRect lamMin
    simp
  have := nonempty_unit_of_nonempty (β := β)
  refine le_antisymm ?_ ?_
  · have hsq : sMinRect A ^ 2 ≤ lamMin (Aᵀ * A) := by
      refine le_lamMin fun u ↦ ?_
      rw [dot_transpose_mul_self]
      by_cases hu : u = 0
      · subst hu; simp [sqNorm]
      · have hpos : 0 < sqNorm u := sqNorm_pos hu
        set w : β → ℝ := (√(sqNorm u))⁻¹ • u
        have hw : sqNorm w = 1 := by
          rw [sqNorm_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
        have h1 : sMinRect A ≤ √(sqNorm (A *ᵥ w)) :=
          sMinRect_le_sqrt_sqNorm_mulVec_of_unit A hw
        have h2 : sMinRect A ^ 2 ≤ sqNorm (A *ᵥ w) := by
          have := pow_le_pow_left₀ (sMinRect_nonneg A) h1 2
          rwa [Real.sq_sqrt (sqNorm_nonneg _)] at this
        rw [mulVec_smul, sqNorm_smul, inv_pow, Real.sq_sqrt hpos.le] at h2
        have := mul_le_mul_of_nonneg_right h2 hpos.le
        rwa [mul_comm (sqNorm u)⁻¹, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this
    calc sMinRect A = √(sMinRect A ^ 2) := (Real.sqrt_sq (sMinRect_nonneg A)).symm
      _ ≤ √(lamMin (Aᵀ * A)) := Real.sqrt_le_sqrt hsq
  · refine le_ciInf fun u ↦ ?_
    have h1 := lamMin_mul_le_quad (Aᵀ * A) u.1
    rw [u.2, mul_one, dot_transpose_mul_self] at h1
    exact Real.sqrt_le_sqrt h1

end MatrixNorms

end BayesEIVR
