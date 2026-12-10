import BayesEIVR.AppA.NestedAux1
import BayesEIVR.AppA.DetCompare
import BayesEIVR.AppB.Transfer
import BayesEIVR.AppC.Schur

/-!
# Tools for the relative nested bound, II: the criterion on a nested pair

Paper: Appendix A, proof of Theorem `appA:thm:nested` (Relative nested bound), first paragraph and
the paragraphs on the score of the added coordinates.

For `S' ⊆ S` and `D = S \ S'`: the block maps (`pad`, `padD`, `rS`, `rD`), the derivative tensors
of `J_{S'}` as those of `J_S` at padded points, Taylor bounds for `∇J_S` and `∇²J_S` along
segments under operator-norm bounds, the bilinear form of the Hessian (`hess_bilin`), the score of
the added coordinates and the cross block of `∇²J_S(b̂_{S'}, 0_D)`.
-/

open MeasureTheory Set Matrix

namespace BayesEIVR

/-! ### Derivative tensors along segments -/

section Tensor

variable {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}

lemma abs_iteratedFDeriv_cons_le {k : ℕ} {y l : ι → ℝ} {M : ℝ} (h : OpBound (k + 1) f y M)
    (u : Fin k → ι → ℝ) :
    |iteratedFDeriv ℝ (k + 1) f y (Fin.cons l u)|
      ≤ M * (√(sqNorm l) * ∏ a, √(sqNorm (u a))) := by
  have := h (Fin.cons l u)
  rwa [Fin.prod_univ_succ, Fin.cons_zero, show (fun i : Fin k ↦ √(sqNorm
    ((Fin.cons l u : Fin (k + 1) → ι → ℝ) i.succ))) = fun i ↦ √(sqNorm (u i)) from
    funext fun i ↦ by rw [Fin.cons_succ]] at this

/-- `|D^k f(x + l)[u] - D^k f(x)[u]| ≤ M ‖l‖ ∏ ‖u_a‖` if `‖D^{k+1} f‖_op ≤ M` on the segment. -/
lemma iteratedFDeriv_increment_le (hf : ContDiff ℝ (⊤ : WithTop ℕ∞) f) (k : ℕ) (x l : ι → ℝ)
    (u : Fin k → ι → ℝ) {M : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) 1, OpBound (k + 1) f (x + t • l) M) :
    |iteratedFDeriv ℝ k f (x + l) u - iteratedFDeriv ℝ k f x u|
      ≤ M * (√(sqNorm l) * ∏ a, √(sqNorm (u a))) := by
  have := increment_abs (φ₁ := fun t : ℝ ↦ iteratedFDeriv ℝ k f (x + t • l) u)
    (φ₂ := fun t ↦ iteratedFDeriv ℝ (k + 1) f (x + t • l) (Fin.cons l u))
    (fun t ↦ hasDerivAt_iteratedFDeriv_line hf k x l u t)
    (fun t ht ↦ abs_iteratedFDeriv_cons_le (hM t ht) u)
  simpa using this

/-- Second-order Taylor bound for `D^k f` along a segment. -/
lemma iteratedFDeriv_taylor2_le (hf : ContDiff ℝ (⊤ : WithTop ℕ∞) f) (k : ℕ) (x l : ι → ℝ)
    (u : Fin k → ι → ℝ) {M : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) 1, OpBound (k + 2) f (x + t • l) M) :
    |iteratedFDeriv ℝ k f (x + l) u - iteratedFDeriv ℝ k f x u
        - iteratedFDeriv ℝ (k + 1) f x (Fin.cons l u)|
      ≤ M / 2 * (√(sqNorm l) ^ 2 * ∏ a, √(sqNorm (u a))) := by
  have := taylor2_abs (φ := fun t : ℝ ↦ iteratedFDeriv ℝ k f (x + t • l) u)
    (φ₁ := fun t ↦ iteratedFDeriv ℝ (k + 1) f (x + t • l) (Fin.cons l u))
    (φ₂ := fun t ↦ iteratedFDeriv ℝ (k + 2) f (x + t • l) (Fin.cons l (Fin.cons l u)))
    (fun t ↦ hasDerivAt_iteratedFDeriv_line hf k x l u t)
    (fun t ↦ hasDerivAt_iteratedFDeriv_line hf (k + 1) x l (Fin.cons l u) t)
    (K := M * (√(sqNorm l) ^ 2 * ∏ a, √(sqNorm (u a))))
    (fun t ht ↦ by
      have h1 := abs_iteratedFDeriv_cons_le (l := l) (hM t ht) (Fin.cons l u)
      rw [Fin.prod_univ_succ, Fin.cons_zero, show (fun i : Fin k ↦ √(sqNorm
        ((Fin.cons l u : Fin (k + 1) → ι → ℝ) i.succ))) = fun i ↦ √(sqNorm (u i)) from
        funext fun i ↦ by rw [Fin.cons_succ]] at h1
      rw [sq, mul_assoc]; exact h1)
  simp only [one_smul, zero_smul, add_zero] at this
  rw [mul_div_right_comm] at this
  exact this

/-- Third-order Taylor bound for `D^k f` along a segment. -/
lemma iteratedFDeriv_taylor3_le (hf : ContDiff ℝ (⊤ : WithTop ℕ∞) f) (k : ℕ) (x l : ι → ℝ)
    (u : Fin k → ι → ℝ) {M : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) 1, OpBound (k + 3) f (x + t • l) M) :
    |iteratedFDeriv ℝ k f (x + l) u - iteratedFDeriv ℝ k f x u
        - iteratedFDeriv ℝ (k + 1) f x (Fin.cons l u)
        - iteratedFDeriv ℝ (k + 2) f x (Fin.cons l (Fin.cons l u)) / 2|
      ≤ M / 6 * (√(sqNorm l) ^ 3 * ∏ a, √(sqNorm (u a))) := by
  have := taylor3_abs (φ := fun t : ℝ ↦ iteratedFDeriv ℝ k f (x + t • l) u)
    (φ₁ := fun t ↦ iteratedFDeriv ℝ (k + 1) f (x + t • l) (Fin.cons l u))
    (φ₂ := fun t ↦ iteratedFDeriv ℝ (k + 2) f (x + t • l) (Fin.cons l (Fin.cons l u)))
    (φ₃ := fun t ↦ iteratedFDeriv ℝ (k + 3) f (x + t • l)
      (Fin.cons l (Fin.cons l (Fin.cons l u))))
    (fun t ↦ hasDerivAt_iteratedFDeriv_line hf k x l u t)
    (fun t ↦ hasDerivAt_iteratedFDeriv_line hf (k + 1) x l (Fin.cons l u) t)
    (fun t ↦ hasDerivAt_iteratedFDeriv_line hf (k + 2) x l (Fin.cons l (Fin.cons l u)) t)
    (K := M * (√(sqNorm l) ^ 3 * ∏ a, √(sqNorm (u a))))
    (fun t ht ↦ by
      have h1 := abs_iteratedFDeriv_cons_le (l := l) (hM t ht) (Fin.cons l (Fin.cons l u))
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ] at h1
      simp only [Fin.cons_zero, Fin.cons_succ] at h1
      have e : √(sqNorm l) ^ 3 * ∏ a, √(sqNorm (u a))
          = √(sqNorm l) * (√(sqNorm l) * (√(sqNorm l) * ∏ a, √(sqNorm (u a)))) := by ring
      rw [e]; exact h1)
  simp only [one_smul, zero_smul, add_zero] at this
  rw [mul_div_right_comm] at this
  exact this

end Tensor

/-! ### Blocks of a nested pair -/

section Blocks

variable {p : ℕ} {S' S : Finset (Fin p)}

/-- The embedding `d ↦ (0_{S'}, d)` of the added block. -/
def padD (S' : Finset (Fin p)) {S : Finset (Fin p)} (d : Blk S' S → ℝ) : S → ℝ :=
  join (0 : S' → ℝ) d

/-- The `S'` block of a vector on `S`. -/
def rS (h : S' ⊆ S) (x : S → ℝ) : S' → ℝ := fun i ↦ x ⟨i, h i.2⟩

/-- The `D` block of a vector on `S`. -/
def rD (S' : Finset (Fin p)) {S : Finset (Fin p)} (x : S → ℝ) : Blk S' S → ℝ := fun j ↦ x j.1

lemma padD_mem (d : Blk S' S → ℝ) (j : S) (hj : (j : Fin p) ∈ S') : padD S' d j = 0 := by
  simp [padD, join, hj]

lemma padD_not_mem (d : Blk S' S → ℝ) (j : S) (hj : (j : Fin p) ∉ S') :
    padD S' d j = d ⟨j, hj⟩ := by
  simp [padD, join, hj]

lemma join_eq (b' : S' → ℝ) (d : Blk S' S → ℝ) : join b' d = pad S b' + padD S' d := by
  funext j
  by_cases hj : (j : Fin p) ∈ S'
  · simp [join, pad, padD, hj]
  · simp [join, pad, padD, hj]

lemma pad_add (a b : S' → ℝ) : pad S (a + b) = pad S a + pad S b := by
  funext j
  by_cases hj : (j : Fin p) ∈ S' <;> simp [pad, join, hj]

lemma pad_smul (c : ℝ) (a : S' → ℝ) : pad S (c • a) = c • pad S a := by
  funext j
  by_cases hj : (j : Fin p) ∈ S' <;> simp [pad, join, hj]

lemma pad_sub (a b : S' → ℝ) : pad S (a - b) = pad S a - pad S b := by
  funext j
  by_cases hj : (j : Fin p) ∈ S' <;> simp [pad, join, hj]

lemma padD_add (a b : Blk S' S → ℝ) : padD S' (a + b) = padD S' a + padD S' b := by
  funext j
  by_cases hj : (j : Fin p) ∈ S' <;> simp [padD, join, hj]

lemma padD_smul (c : ℝ) (a : Blk S' S → ℝ) : padD S' (c • a) = c • padD S' a := by
  funext j
  by_cases hj : (j : Fin p) ∈ S' <;> simp [padD, join, hj]

lemma sum_split (h : S' ⊆ S) (f : S → ℝ) :
    ∑ j, f j = ∑ i : S', f ⟨i, h i.2⟩ + ∑ j : Blk S' S, f j.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j : S ↦ (j : Fin p) ∈ S') f]
  congr 1
  exact Equiv.sum_comp (restrictEquiv h) (fun i : S' ↦ f ⟨i, h i.2⟩)

lemma dot_split (h : S' ⊆ S) (x y : S → ℝ) :
    x ⬝ᵥ y = rS h x ⬝ᵥ rS h y + rD S' x ⬝ᵥ rD S' y := by
  unfold dotProduct
  rw [sum_split h]
  rfl

lemma sqNorm_split (h : S' ⊆ S) (x : S → ℝ) :
    sqNorm x = sqNorm (rS h x) + sqNorm (rD S' x) := by
  unfold sqNorm
  rw [sum_split h]
  rfl

lemma rS_pad (h : S' ⊆ S) (a : S' → ℝ) : rS h (pad S a) = a := by
  funext i; simp [rS, pad, join, i.2]

lemma rD_pad (a : S' → ℝ) : rD S' (pad S a) = 0 := by
  funext j; simp [rD, pad, join, j.2]

lemma rS_padD (h : S' ⊆ S) (d : Blk S' S → ℝ) : rS h (padD S' d) = 0 := by
  funext i; simp [rS, padD, join, i.2]

lemma rD_padD (d : Blk S' S → ℝ) : rD S' (padD S' d) = d := by
  funext j; simp [rD, padD, join, j.2]

lemma dot_pad (h : S' ⊆ S) (x : S → ℝ) (a : S' → ℝ) : x ⬝ᵥ pad S a = rS h x ⬝ᵥ a := by
  rw [dot_split h, rS_pad, rD_pad, dotProduct_zero, add_zero]

lemma pad_dot' (h : S' ⊆ S) (a : S' → ℝ) (x : S → ℝ) : pad S a ⬝ᵥ x = a ⬝ᵥ rS h x := by
  rw [dotProduct_comm, dot_pad h, dotProduct_comm]

lemma dot_padD (h : S' ⊆ S) (x : S → ℝ) (d : Blk S' S → ℝ) :
    x ⬝ᵥ padD S' d = rD S' x ⬝ᵥ d := by
  rw [dot_split h, rS_padD, rD_padD, dotProduct_zero, zero_add]

lemma padD_dot (h : S' ⊆ S) (d : Blk S' S → ℝ) (x : S → ℝ) :
    padD S' d ⬝ᵥ x = d ⬝ᵥ rD S' x := by
  rw [dotProduct_comm, dot_padD h, dotProduct_comm]

lemma pad_dot_pad (h : S' ⊆ S) (a b : S' → ℝ) : pad S a ⬝ᵥ pad S b = a ⬝ᵥ b := by
  rw [dot_pad h, rS_pad]

lemma pad_dot_padD (h : S' ⊆ S) (a : S' → ℝ) (d : Blk S' S → ℝ) :
    pad S a ⬝ᵥ padD S' d = 0 := by
  rw [dot_padD h, rD_pad, zero_dotProduct]

lemma sqNorm_padD (h : S' ⊆ S) (d : Blk S' S → ℝ) : sqNorm (padD S' d) = sqNorm d := by
  rw [sqNorm_split h, rS_padD, rD_padD]; simp [sqNorm]

lemma sqNorm_join (h : S' ⊆ S) (b' : S' → ℝ) (d : Blk S' S → ℝ) :
    sqNorm (join b' d) = sqNorm b' + sqNorm d := by
  rw [sqNorm_split h]
  congr 2
  · funext i; simp [rS, join, i.2]
  · funext j; simp [rD, join, j.2]

lemma sqNorm_rS_le (h : S' ⊆ S) (x : S → ℝ) : sqNorm (rS h x) ≤ sqNorm x := by
  rw [sqNorm_split h x]; linarith [sqNorm_nonneg (rD S' x)]

lemma sqNorm_rD_le (h : S' ⊆ S) (x : S → ℝ) : sqNorm (rD S' x) ≤ sqNorm x := by
  rw [sqNorm_split h x]; linarith [sqNorm_nonneg (rS h x)]

/-- Padding with zeros as a continuous linear map. -/
noncomputable def padL (S' S : Finset (Fin p)) : (S' → ℝ) →L[ℝ] (S → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := pad S
      map_add' := pad_add
      map_smul' := fun c a ↦ by simp [pad_smul] }

lemma padL_apply (a : S' → ℝ) : padL S' S a = pad S a := rfl

end Blocks

/-! ### Symmetric forms -/

section Forms

variable {ι : Type*} [Fintype ι]

/-- `|uᵀMw| ≤ L ‖u‖ ‖w‖` for a symmetric positive semidefinite `M ⪯ L I`. -/
lemma abs_bilin_le {M : Matrix ι ι ℝ} (hT : Mᵀ = M) (hq : ∀ x, 0 ≤ x ⬝ᵥ M *ᵥ x) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ x, x ⬝ᵥ M *ᵥ x ≤ L * sqNorm x) (u w : ι → ℝ) :
    |u ⬝ᵥ M *ᵥ w| ≤ L * (√(sqNorm u) * √(sqNorm w)) := by
  have h1 := psd_cauchy_schwarz hT hq u w
  have h2 : (u ⬝ᵥ M *ᵥ w) ^ 2 ≤ (L * (√(sqNorm u) * √(sqNorm w))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (sqNorm_nonneg _), Real.sq_sqrt (sqNorm_nonneg _)]
    calc _ ≤ (u ⬝ᵥ M *ᵥ u) * (w ⬝ᵥ M *ᵥ w) := h1
      _ ≤ (L * sqNorm u) * (L * sqNorm w) :=
          mul_le_mul (hL u) (hL w) (hq w) (mul_nonneg hL0 (sqNorm_nonneg _))
      _ = L ^ 2 * (sqNorm u * sqNorm w) := by ring
  exact abs_le_of_sq_le_sq h2 (by positivity)

/-- Young's inequality for a symmetric positive semidefinite form. -/
lemma quad_add_le_young {M : Matrix ι ι ℝ} (hT : Mᵀ = M) (hq : ∀ x, 0 ≤ x ⬝ᵥ M *ᵥ x) {t : ℝ}
    (ht : 0 < t) (a b : ι → ℝ) :
    (a + b) ⬝ᵥ M *ᵥ (a + b) ≤ (1 + t) * (a ⬝ᵥ M *ᵥ a) + (1 + t⁻¹) * (b ⬝ᵥ M *ᵥ b) := by
  have hsym : b ⬝ᵥ M *ᵥ a = a ⬝ᵥ M *ᵥ b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  have h := hq (t • a - b)
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hsym] at h
  simp only [mulVec_add, add_dotProduct, dotProduct_add, hsym]
  set A := a ⬝ᵥ M *ᵥ a
  set Bq := a ⬝ᵥ M *ᵥ b
  set C := b ⬝ᵥ M *ᵥ b
  have h4 : 0 ≤ t⁻¹ * (t * (t * A - Bq) - (t * Bq - C)) := mul_nonneg (inv_nonneg.mpr ht.le) h
  have e : t⁻¹ * (t * (t * A - Bq) - (t * Bq - C)) = t * A + t⁻¹ * C - 2 * Bq := by
    field_simp; ring
  linarith

end Forms

namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p)

/-! ### Tensors of the criterion -/

section Lines

variable (S : Finset (Fin p))

lemma iteratedFDeriv_one_J_apply (hn : 0 < n) (x : S → ℝ) (u : Fin 1 → S → ℝ) :
    iteratedFDeriv ℝ 1 (s.J D S) x u = s.grad D S x ⬝ᵥ u 0 := by
  have e : u = fun _ ↦ u 0 := by funext i; rw [Subsingleton.elim i 0]
  conv_lhs => rw [e]
  exact s.iteratedFDeriv_one_J D S hn x (u 0)

lemma hess_symm_dot (x u w : S → ℝ) :
    u ⬝ᵥ (s.hess D S x *ᵥ w) = w ⬝ᵥ (s.hess D S x *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, s.hess_transpose, dotProduct_comm]

/-- The bilinear form of `D²J_S(x)` is that of the Hessian matrix `hess`. -/
lemma iteratedFDeriv_two_J_apply (hn : 0 < n) (x : S → ℝ) (w : Fin 2 → S → ℝ) :
    iteratedFDeriv ℝ 2 (s.J D S) x w = w 0 ⬝ᵥ (s.hess D S x *ᵥ w 1) := by
  set B := fderiv ℝ (fderiv ℝ (s.J D S)) x
  have hT : ∀ w : Fin 2 → S → ℝ, iteratedFDeriv ℝ 2 (s.J D S) x w = B (w 0) (w 1) :=
    fun w ↦ iteratedFDeriv_two_apply _ x w
  have hsym : ∀ h k, B h k = B k h := by
    intro h k
    have := iteratedFDeriv_symm (s.contDiff_J D S hn) x ![h, k] (Equiv.swap 0 1)
    rw [hT, hT] at this
    simpa using this.symm
  have hdiag : ∀ h, B h h = h ⬝ᵥ (s.hess D S x *ᵥ h) := fun h ↦ by
    rw [← s.iteratedFDeriv_two_J D S hn x h, hT]
  rw [hT]
  set a := w 0
  set b := w 1
  have e : 2 * B a b = B (a + b) (a + b) - B a a - B b b := by
    simp only [map_add, FunLike.coe_add, Pi.add_apply, hsym b a]
    ring
  rw [hdiag, hdiag, hdiag] at e
  simp only [mulVec_add, add_dotProduct, dotProduct_add, s.hess_symm_dot D S x b a] at e
  linarith

lemma grad_increment_le (hn : 0 < n) (x l w : S → ℝ) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, OpBound 2 (s.J D S) (x + t • l) M) :
    |s.grad D S (x + l) ⬝ᵥ w - s.grad D S x ⬝ᵥ w| ≤ M * (√(sqNorm l) * √(sqNorm w)) := by
  have := iteratedFDeriv_increment_le (s.contDiff_J D S hn) 1 x l (fun _ ↦ w) hM
  simpa [s.iteratedFDeriv_one_J_apply D S hn] using this

lemma grad_taylor2_le (hn : 0 < n) (x l w : S → ℝ) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, OpBound 3 (s.J D S) (x + t • l) M) :
    |s.grad D S (x + l) ⬝ᵥ w - s.grad D S x ⬝ᵥ w - l ⬝ᵥ (s.hess D S x *ᵥ w)|
      ≤ M / 2 * (√(sqNorm l) ^ 2 * √(sqNorm w)) := by
  have := iteratedFDeriv_taylor2_le (s.contDiff_J D S hn) 1 x l (fun _ ↦ w) hM
  simpa [s.iteratedFDeriv_one_J_apply D S hn, s.iteratedFDeriv_two_J_apply D S hn] using this

lemma grad_taylor3_le (hn : 0 < n) (x l w : S → ℝ) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, OpBound 4 (s.J D S) (x + t • l) M) :
    |s.grad D S (x + l) ⬝ᵥ w - s.grad D S x ⬝ᵥ w - l ⬝ᵥ (s.hess D S x *ᵥ w)
        - iteratedFDeriv ℝ 3 (s.J D S) x (Fin.cons l (Fin.cons l (fun _ : Fin 1 ↦ w))) / 2|
      ≤ M / 6 * (√(sqNorm l) ^ 3 * √(sqNorm w)) := by
  have := iteratedFDeriv_taylor3_le (s.contDiff_J D S hn) 1 x l (fun _ ↦ w) hM
  simpa [s.iteratedFDeriv_one_J_apply D S hn, s.iteratedFDeriv_two_J_apply D S hn] using this

lemma hess_increment_le (hn : 0 < n) (x l u w : S → ℝ) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, OpBound 3 (s.J D S) (x + t • l) M) :
    |u ⬝ᵥ (s.hess D S (x + l) *ᵥ w) - u ⬝ᵥ (s.hess D S x *ᵥ w)|
      ≤ M * (√(sqNorm l) * (√(sqNorm u) * √(sqNorm w))) := by
  have := iteratedFDeriv_increment_le (s.contDiff_J D S hn) 2 x l ![u, w] hM
  simpa [s.iteratedFDeriv_two_J_apply D S hn, Fin.prod_univ_two] using this

lemma J_taylor_lower (hn : 0 < n) (x l : S → ℝ) {lo : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, lo ≤ l ⬝ᵥ (s.hess D S (x + t • l) *ᵥ l)) :
    s.J D S x + s.grad D S x ⬝ᵥ l + lo / 2 ≤ s.J D S (x + l) := by
  have := taylor_lower (φ := fun t : ℝ ↦ s.J D S (x + t • l))
    (φ' := fun t ↦ s.grad D S (x + t • l) ⬝ᵥ l)
    (φ'' := fun t ↦ l ⬝ᵥ (s.hess D S (x + t • l) *ᵥ l))
    (fun t ↦ s.hasDerivAt_J_line D S hn x l t) (fun t ↦ s.hasDerivAt_grad_line D hn x l t) h
  simpa using this

lemma J_taylor_upper (hn : 0 < n) (x l : S → ℝ) {hi : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, l ⬝ᵥ (s.hess D S (x + t • l) *ᵥ l) ≤ hi) :
    s.J D S (x + l) ≤ s.J D S x + s.grad D S x ⬝ᵥ l + hi / 2 := by
  have := taylor_upper (φ := fun t : ℝ ↦ s.J D S (x + t • l))
    (φ' := fun t ↦ s.grad D S (x + t • l) ⬝ᵥ l)
    (φ'' := fun t ↦ l ⬝ᵥ (s.hess D S (x + t • l) *ᵥ l))
    (fun t ↦ s.hasDerivAt_J_line D S hn x l t) (fun t ↦ s.hasDerivAt_grad_line D hn x l t) h
  simpa using this

/-- `‖D²J_S(b)‖_op ≤ λ₊` from `0 ⪯ ∇²J_S(b) ⪯ λ₊ I`. -/
lemma opBound_two_of_hess (hn : 0 < n) {b : S → ℝ} {lp : ℝ}
    (h0 : ∀ z, 0 ≤ z ⬝ᵥ (s.hess D S b *ᵥ z))
    (hup : ∀ z, z ⬝ᵥ (s.hess D S b *ᵥ z) ≤ lp * sqNorm z) : OpBound 2 (s.J D S) b lp := by
  refine opBound_two_of_diag (s.contDiff_J D S hn) fun h ↦ ?_
  rw [s.iteratedFDeriv_two_J D S hn, Real.sq_sqrt (sqNorm_nonneg _), abs_of_nonneg (h0 h)]
  exact hup h

/-- `D³J_S(b̂)[h, h, k]` at a global minimizer, through the matrix `Q₃` of
`appA:lem:derivs`(i). -/
lemma d3_at_min (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh) (h k : S → ℝ) :
    iteratedFDeriv ℝ 3 (s.J D S) bh (Fin.cons h (Fin.cons h (fun _ : Fin 1 ↦ k))) =
      (1 / 3) * ((h ⬝ᵥ (s.Q3 D S bh *ᵥ h)) * (bh ⬝ᵥ k)
        + 2 * (bh ⬝ᵥ h) * (h ⬝ᵥ (s.Q3 D S bh *ᵥ k))) := by
  have hsym := iteratedFDeriv_symm (s.contDiff_J D S hn) bh
    (Fin.cons k (fun _ : Fin 2 ↦ h)) (Equiv.swap 0 2)
  have e : (Fin.cons k (fun _ : Fin 2 ↦ h) : Fin 3 → S → ℝ) ∘ (Equiv.swap 0 2)
      = Fin.cons h (Fin.cons h (fun _ : Fin 1 ↦ k)) := by
    funext i; fin_cases i <;> rfl
  rw [e] at hsym
  rw [hsym]
  have h1 := hasDerivAt_iteratedFDeriv_line (s.contDiff_J D S hn) 2 bh k (fun _ ↦ h) 0
  simp only [zero_smul, add_zero] at h1
  have h2 := s.hasDerivAt_hess_dir_at_min D S hn hbh h k
  have e2 : (fun t : ℝ ↦ iteratedFDeriv ℝ 2 (s.J D S) (bh + t • k) (fun _ ↦ h))
      = fun t ↦ h ⬝ᵥ (s.hess D S (bh + t • k) *ᵥ h) := by
    funext t; exact s.iteratedFDeriv_two_J D S hn _ h
  rw [e2] at h1
  exact h1.unique h2

lemma dot_vecMulVec' (x y u w : S → ℝ) :
    u ⬝ᵥ (vecMulVec x y *ᵥ w) = (u ⬝ᵥ x) * (y ⬝ᵥ w) := by
  simp only [dotProduct, mulVec, vecMulVec, of_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The bilinear form of the Hessian matrix of `appA:eq:hessgen`. -/
lemma hess_bilin (b u w : S → ℝ) :
    u ⬝ᵥ (s.hess D S b *ᵥ w) =
      (u ⬝ᵥ (s.H D S *ᵥ w) + s.κ D S b * (u ⬝ᵥ w)) / s.v b
        - 2 * s.ω / s.v b ^ 2 * ((u ⬝ᵥ b) * ((s.H D S *ᵥ b - s.g D S) ⬝ᵥ w)
          + (u ⬝ᵥ (s.H D S *ᵥ b - s.g D S)) * (b ⬝ᵥ w))
        + 2 * s.ω ^ 2 / s.v b ^ 2 * (2 * s.r D S b / s.v b - 1) * ((u ⬝ᵥ b) * (b ⬝ᵥ w)) := by
  have hv := s.v_pos b
  simp only [hess, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, dot_vecMulVec']
  field_simp

end Lines

end Scales

/-! ### The Schur complement of the added block -/

section SchurD

variable {p : ℕ} {S' S : Finset (Fin p)}

/-- The predicate of the added block `D = S \ S'` on `S`. -/
abbrev Dpred (S' S : Finset (Fin p)) : S → Prop := fun j ↦ (j : Fin p) ∉ S'

variable {M : Matrix S S ℝ} {lm lp : ℝ}

lemma quad_blkD (M : Matrix S S ℝ) (d : Blk S' S → ℝ) :
    d ⬝ᵥ (blk₁₁ (Dpred S' S) M *ᵥ d) = padD S' d ⬝ᵥ (M *ᵥ padD S' d) := by
  have := Scales.quad_inv_block (S' := S') M (padD S' d) fun j hj ↦ padD_mem d j hj
  rw [this]
  have e : (fun j : Blk S' S ↦ padD S' d j) = d := rD_padD d
  rw [e]
  rfl

/-- `λ₋ I ⪯ {(M⁻¹)_{DD}}⁻¹ ⪯ M_{DD} ⪯ λ₊ I`. -/
lemma schurD_bounds (hM : Mᵀ = M) (hlm : 0 < lm) (hpos : ∀ x, lm * sqNorm x ≤ x ⬝ᵥ (M *ᵥ x))
    (hup : ∀ x, x ⬝ᵥ (M *ᵥ x) ≤ lp * sqNorm x) (d : Blk S' S → ℝ) :
    lm * sqNorm d ≤ d ⬝ᵥ (omitCurv (Dpred S' S) M *ᵥ d) ∧
      d ⬝ᵥ (omitCurv (Dpred S' S) M *ᵥ d) ≤ padD S' d ⬝ᵥ (M *ᵥ padD S' d) ∧
      padD S' d ⬝ᵥ (M *ᵥ padD S' d) ≤ lp * sqNorm d := by
  have := omitCurv_bounds (Dpred S' S) hM hlm hpos hup d
  rw [quad_blkD] at this
  exact this

/-- The cross block is dominated by the `S'` block and the gap between the `D` block and the
Schur complement: `(δᵀM_{S'D}d)² ≤ δᵀM_{S'S'}δ · dᵀ(M_{DD} - {(M⁻¹)_{DD}}⁻¹)d`. -/
lemma schurD_cross_sq (hM : Mᵀ = M) (hlm : 0 < lm)
    (hpos : ∀ x, lm * sqNorm x ≤ x ⬝ᵥ (M *ᵥ x)) (δ : S' → ℝ) (d : Blk S' S → ℝ) :
    (pad S δ ⬝ᵥ (M *ᵥ padD S' d)) ^ 2 ≤ (pad S δ ⬝ᵥ (M *ᵥ pad S δ)) *
      (padD S' d ⬝ᵥ (M *ᵥ padD S' d) - d ⬝ᵥ (omitCurv (Dpred S' S) M *ᵥ d)) := by
  have hsym : padD S' d ⬝ᵥ (M *ᵥ pad S δ) = pad S δ ⬝ᵥ (M *ᵥ padD S' d) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  have key : ∀ t : ℝ, 0 ≤ (pad S δ ⬝ᵥ (M *ᵥ pad S δ)) * (t * t)
      + 2 * (pad S δ ⬝ᵥ (M *ᵥ padD S' d)) * t
      + (padD S' d ⬝ᵥ (M *ᵥ padD S' d) - d ⬝ᵥ (omitCurv (Dpred S' S) M *ᵥ d)) := by
    intro t
    have h1 := omitCurv_le_quad (Dpred S' S) hM hlm hpos d (t • pad S δ + padD S' d)
      (fun j ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pad_not_mem δ j.1 j.2,
          padD_not_mem d j.1 j.2, mul_zero, zero_add])
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hsym] at h1
    linarith
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith

lemma schurD_inv (hM : Mᵀ = M) (hlm : 0 < lm) (hpos : ∀ x, lm * sqNorm x ≤ x ⬝ᵥ (M *ᵥ x)) :
    (omitCurv (Dpred S' S) M)⁻¹ = blk₁₁ (Dpred S' S) M⁻¹ := by
  unfold omitCurv
  exact Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_blk₁₁_inv (Dpred S' S) hM hlm hpos))

lemma quad_inv_schurD (hM : Mᵀ = M) (hlm : 0 < lm)
    (hpos : ∀ x, lm * sqNorm x ≤ x ⬝ᵥ (M *ᵥ x)) (x : S → ℝ)
    (hx : ∀ j : S, (j : Fin p) ∈ S' → x j = 0) :
    x ⬝ᵥ (M⁻¹ *ᵥ x) = rD S' x ⬝ᵥ ((omitCurv (Dpred S' S) M)⁻¹ *ᵥ rD S' x) := by
  rw [schurD_inv hM hlm hpos]
  exact Scales.quad_inv_block M⁻¹ x hx

end SchurD

namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p) {S' S : Finset (Fin p)}

/-! ### The nested pair -/

section NestedId

/-- The derivative tensors of `J_{S'}` are those of `J_S` at padded points and directions. -/
lemma iteratedFDeriv_J_pad (hn : 0 < n) (h : S' ⊆ S) (k : ℕ) (x : S' → ℝ)
    (u : Fin k → S' → ℝ) :
    iteratedFDeriv ℝ k (s.J D S') x u
      = iteratedFDeriv ℝ k (s.J D S) (pad S x) (fun a ↦ pad S (u a)) := by
  have e : s.J D S' = s.J D S ∘ (padL S' S) := by
    funext b; exact (s.J_pad D h b).symm
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ (s.contDiff_J D S hn) _ le_top]
  rfl

lemma opBound_J_pad (hn : 0 < n) (h : S' ⊆ S) {k : ℕ} {x : S' → ℝ} {M : ℝ}
    (hM : OpBound k (s.J D S) (pad S x) M) : OpBound k (s.J D S') x M := by
  intro u
  rw [s.iteratedFDeriv_J_pad D hn h]
  have := hM (fun a ↦ pad S (u a))
  simpa only [sqNorm_pad h] using this

lemma hess_pad_dot_pad (hn : 0 < n) (h : S' ⊆ S) (b' u w : S' → ℝ) :
    pad S u ⬝ᵥ (s.hess D S (pad S b') *ᵥ pad S w) = u ⬝ᵥ (s.hess D S' b' *ᵥ w) := by
  have := s.iteratedFDeriv_J_pad D hn h 2 b' ![u, w]
  rw [s.iteratedFDeriv_two_J_apply D S' hn, s.iteratedFDeriv_two_J_apply D S hn] at this
  simpa using this.symm

lemma grad_pad_dot_pad (h : S' ⊆ S) (b' u : S' → ℝ) :
    s.grad D S (pad S b') ⬝ᵥ pad S u = s.grad D S' b' ⬝ᵥ u := by
  rw [dot_pad h]
  congr 1
  funext i
  exact s.grad_pad_mem D h b' _ i.2

/-- The gradient in the added coordinates at a padded point:
`∇_D J_S(b', 0) = (H_{DS'} b' - g_D)/v(b')`. -/
lemma grad_pad_dot_padD (h : S' ⊆ S) (b' : S' → ℝ) (y : Blk S' S → ℝ) :
    s.grad D S (pad S b') ⬝ᵥ padD S' y
      = ((s.H D S *ᵥ pad S b' - s.g D S) ⬝ᵥ padD S' y) / s.v b' := by
  rw [s.grad_dot, pad_dot_padD h, mul_zero, add_zero, s.v_pad h]

/-- `appA:lem:shared`(ii) as a bilinear form: the cross block of `∇²J_S(b̂_{S'}, 0_D)`. -/
lemma hess_cross (h : S' ⊆ S) (bh u : S' → ℝ) (y : Blk S' S → ℝ) :
    pad S u ⬝ᵥ (s.hess D S (pad S bh) *ᵥ padD S' y) =
      (pad S u ⬝ᵥ (s.H D S *ᵥ padD S' y)) / s.v bh
        - 2 * s.ω / s.v bh * (bh ⬝ᵥ u) * (s.grad D S (pad S bh) ⬝ᵥ padD S' y) := by
  have hv := s.v_pos bh
  rw [s.hess_bilin, s.grad_pad_dot_padD D h, pad_dot_padD h, pad_dot_padD h, s.v_pad h,
    pad_dot_pad h, dotProduct_comm u bh]
  field_simp
  ring

/-- `H_{DS'}u` through the cross block of the Hessian and the gradient. -/
lemma Hpad_dot_padD (h : S' ⊆ S) (bh u : S' → ℝ) (y : Blk S' S → ℝ) :
    (s.H D S *ᵥ pad S u) ⬝ᵥ padD S' y =
      s.v bh * (pad S u ⬝ᵥ (s.hess D S (pad S bh) *ᵥ padD S' y))
        + 2 * s.ω * (bh ⬝ᵥ u) * (s.grad D S (pad S bh) ⬝ᵥ padD S' y) := by
  have hv := s.v_pos bh
  rw [s.hess_cross D h bh, ← s.dot_H_comm' D S]
  field_simp
  ring

/-- The realized score bias `L̃_D = H_{DS'}{∇²J_{S'}(b̂_{S'})}⁻¹b̂_{S'}` of `appA:eq:leak`: the `D`
block of `H_S` applied to the padded vector `({∇²J_{S'}(b̂_{S'})}⁻¹b̂_{S'}, 0_D)`. -/
noncomputable def Ltilde (S' S : Finset (Fin p)) (bh : S' → ℝ) : Blk S' S → ℝ :=
  rD S' (s.H D S *ᵥ pad S ((s.hess D S' bh)⁻¹ *ᵥ bh))

lemma dot_inv_cross (h : S' ⊆ S) (bh : S' → ℝ) (y : Blk S' S → ℝ) :
    pad S ((s.hess D S' bh)⁻¹ *ᵥ bh) ⬝ᵥ (s.hess D S (pad S bh) *ᵥ padD S' y) =
      (s.Ltilde D S' S bh ⬝ᵥ y) / s.v bh
        - 2 * s.ω / s.v bh * (bh ⬝ᵥ ((s.hess D S' bh)⁻¹ *ᵥ bh))
          * (s.grad D S (pad S bh) ⬝ᵥ padD S' y) := by
  rw [s.hess_cross D h bh, s.dot_H_comm' D S, dot_padD h]
  rfl

/-- The algebra of the second-order remainder of the score. -/
lemma score_alg {ω vh vH c q W₀ ℓ Bbar ρ : ℝ} (hω : 0 < ω) (hv : 1 ≤ vh)
    (hvH : vH = vh + ω * (2 * c + q)) (hvH1 : 1 ≤ vH) (hB : 0 ≤ Bbar) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hq : q = ρ ^ 2) (hc : |c| ≤ Bbar * ρ) :
    |(W₀ + ℓ) * (1 / vh - 1 / vH) - 2 * ω / vh ^ 2 * c * W₀ - 2 * ω / vh ^ 2 * ℓ * c|
      ≤ (2 * ω ^ 2 * Bbar * (2 * Bbar + 1) + ω) * ρ ^ 2 * |W₀ + ℓ| := by
  have hvh0 : vh ≠ 0 := by linarith
  have hvH0 : vH ≠ 0 := by linarith
  have hden : 0 < vh ^ 2 * vH := by positivity
  have hE : (W₀ + ℓ) * (1 / vh - 1 / vH) - 2 * ω / vh ^ 2 * c * W₀ - 2 * ω / vh ^ 2 * ℓ * c
      = (W₀ + ℓ) * ((ω * q * vh - 2 * ω ^ 2 * c * (2 * c + q)) / (vh ^ 2 * vH)) := by
    field_simp
    rw [hvH]; ring
  rw [hE, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hc0 : 0 ≤ Bbar * ρ := mul_nonneg hB hρ0
  have h1 : |ω * q * vh - 2 * ω ^ 2 * c * (2 * c + q)|
      ≤ ω * q * vh + 2 * ω ^ 2 * (Bbar * ρ) * (2 * (Bbar * ρ) + q) := by
    have ha : |ω * q * vh| = ω * q * vh := abs_of_nonneg (by positivity)
    have hb : |2 * ω ^ 2 * c * (2 * c + q)| ≤ 2 * ω ^ 2 * (Bbar * ρ) * (2 * (Bbar * ρ) + q) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ω ^ 2)]
      have h2 : |2 * c + q| ≤ 2 * (Bbar * ρ) + q := by
        rw [abs_le]; constructor <;> linarith [(abs_le.mp hc).1, (abs_le.mp hc).2]
      have := mul_le_mul hc h2 (abs_nonneg _) hc0
      nlinarith [sq_nonneg ω]
    calc _ ≤ |ω * q * vh| + |2 * ω ^ 2 * c * (2 * c + q)| := abs_sub _ _
      _ ≤ _ := by rw [ha]; linarith
  have h3 : vh ≤ vh ^ 2 * vH := by nlinarith
  have h4 : 1 ≤ vh ^ 2 * vH := by nlinarith
  have h5 : 2 * ω ^ 2 * (Bbar * ρ) * (2 * (Bbar * ρ) + q)
      ≤ 2 * ω ^ 2 * Bbar * (2 * Bbar + 1) * ρ ^ 2 := by
    rw [hq]
    have : ρ ^ 3 ≤ ρ ^ 2 := by nlinarith [sq_nonneg ρ]
    have h6 : 0 ≤ 2 * ω ^ 2 * Bbar := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h6]
  have h7 : 0 ≤ 2 * ω ^ 2 * Bbar * (2 * Bbar + 1) * ρ ^ 2 := by positivity
  calc _ ≤ ω * q * vh + 2 * ω ^ 2 * Bbar * (2 * Bbar + 1) * ρ ^ 2 := by linarith
    _ ≤ ω * q * (vh ^ 2 * vH) + 2 * ω ^ 2 * Bbar * (2 * Bbar + 1) * ρ ^ 2 * (vh ^ 2 * vH) := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ω * q)
        have := mul_le_mul_of_nonneg_left h4 h7
        linarith
    _ = _ := by rw [hq]; ring

/-- Second-order expansion of the score of the added coordinates around `b̂_{S'}`
(the paragraph after `appA:eq:nest-v`): with `h = x - b̂_{S'}`,
`s(x) - ŝ + Pᵀh = 2ω H_{DS'}h hᵀb̂/v̂² + O(‖h‖²)(g_D - H_{DS'}x)`. -/
lemma score_expansion (h : S' ⊆ S) (bh : S' → ℝ)
    {Bbar : ℝ} (hB0 : 0 ≤ Bbar) (hB : sqNorm bh ≤ Bbar ^ 2) (x : S' → ℝ)
    (hx : sqNorm (x - bh) ≤ 1) (y : Blk S' S → ℝ) :
    |(-(s.grad D S (pad S x) ⬝ᵥ padD S' y) + s.grad D S (pad S bh) ⬝ᵥ padD S' y
        + pad S (x - bh) ⬝ᵥ (s.hess D S (pad S bh) *ᵥ padD S' y))
      - 2 * s.ω / s.v bh ^ 2 * ((s.H D S *ᵥ pad S (x - bh)) ⬝ᵥ padD S' y) * (bh ⬝ᵥ (x - bh))|
      ≤ (2 * s.ω ^ 2 * Bbar * (2 * Bbar + 1) + s.ω) * sqNorm (x - bh)
        * (s.v x * |s.grad D S (pad S x) ⬝ᵥ padD S' y|) := by
  have hω := s.ω_pos
  have hv := s.one_le_v bh
  have hvx := s.one_le_v x
  set hh := x - bh with hhdef
  set W₀ := (s.H D S *ᵥ pad S bh - s.g D S) ⬝ᵥ padD S' y with hW₀
  set ℓ := (s.H D S *ᵥ pad S hh) ⬝ᵥ padD S' y with hℓ
  set c := bh ⬝ᵥ hh with hc
  set ρ := √(sqNorm hh) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = sqNorm hh := Real.sq_sqrt (sqNorm_nonneg _)
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
  have hxe : x = bh + (1 : ℝ) • hh := by rw [one_smul, hhdef]; abel
  have hvH : s.v x = s.v bh + s.ω * (2 * c + sqNorm hh) := by
    conv_lhs => rw [hxe]
    rw [s.v_line S' bh hh 1]; ring
  have hWx : (s.H D S *ᵥ pad S x - s.g D S) ⬝ᵥ padD S' y = W₀ + ℓ := by
    conv_lhs => rw [hxe]
    rw [one_smul, pad_add, mulVec_add, hW₀, hℓ]
    simp only [sub_dotProduct, add_dotProduct]
    ring
  have hcb : |c| ≤ Bbar * ρ := by
    have h1 := abs_dot_le bh hh
    have h2 : √(sqNorm bh) ≤ Bbar := (sqNorm_le_sq_iff hB0).mp hB
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hρ0)
  have key := score_alg (W₀ := W₀) (ℓ := ℓ) hω hv hvH hvx hB0 hρ0 hρ1 hρ2.symm hcb
  have e1 : s.grad D S (pad S x) ⬝ᵥ padD S' y = (W₀ + ℓ) / s.v x := by
    rw [s.grad_pad_dot_padD D h, hWx]
  have e2 : s.grad D S (pad S bh) ⬝ᵥ padD S' y = W₀ / s.v bh := s.grad_pad_dot_padD D h bh y
  have e3 : pad S hh ⬝ᵥ (s.hess D S (pad S bh) *ᵥ padD S' y)
      = ℓ / s.v bh - 2 * s.ω / s.v bh * c * (W₀ / s.v bh) := by
    rw [s.hess_cross D h bh, e2, s.dot_H_comm' D S]
  have hvne : s.v bh ≠ 0 := by linarith
  have hvxne : s.v x ≠ 0 := by linarith
  rw [e3, e2, e1]
  have e4 : -((W₀ + ℓ) / s.v x) + W₀ / s.v bh
        + (ℓ / s.v bh - 2 * s.ω / s.v bh * c * (W₀ / s.v bh))
      - 2 * s.ω / s.v bh ^ 2 * ℓ * c
      = (W₀ + ℓ) * (1 / s.v bh - 1 / s.v x) - 2 * s.ω / s.v bh ^ 2 * c * W₀
        - 2 * s.ω / s.v bh ^ 2 * ℓ * c := by
    field_simp; ring
  rw [e4]
  have e5 : s.v x * |(W₀ + ℓ) / s.v x| = |W₀ + ℓ| := by
    rw [abs_div, abs_of_pos (by linarith : 0 < s.v x)]; field_simp
  rw [e5, ← hρ2]
  exact key

end NestedId

end Scales

end BayesEIVR
