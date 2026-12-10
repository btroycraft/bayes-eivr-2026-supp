import BayesEIVR.AppA.OmitAux1

/-!
# Tools for the omission comparison, II: slices and the exact score identities

Paper: Appendix A, proof of Theorem `appA:thm:omit` (Omission comparison): the block notation of
the subsection, display `appA:eq:hessgrad`, and the exact-score identities (a)-(d) with display
`appA:eq:exact` and the identity before `appA:eq:mean-lin`.

For `S ⊆ U` and `O = U \ S` (the type `Blk S U`) a vector on `U` is `x = (b, d) = join b d`.
* `subS h M` and `blkOS h M` are the `SS` and `OS` blocks of a matrix on `U`.
* `Js d` is the slice `b ↦ J_U(b, d)`; its derivative tensors are those of `J_U` at `(b, d)` in
  padded directions.
* `hess_bilin_grad` is `appA:eq:hessgrad` as a bilinear form; `exact_score` is the pointwise
  identity behind `appA:eq:exact`; `mean_lin_pt` is the pointwise identity behind
  `appA:eq:mean-lin`; `upsilon_decomp` is part (c), the decomposition `Υ = 2θP₁(v_x) + P₂`.
* `hasDerivAt_κ_line_zero` is the gradient of `κ_U` used in part (b) of the variance bounds.
-/

open MeasureTheory Set Matrix

namespace BayesEIVR

/-! ### Blocks -/

section Blocks

variable {p : ℕ} {S U : Finset (Fin p)}

lemma rD_join (b : S → ℝ) (d : Blk S U → ℝ) : rD S (join b d) = d := by
  funext j
  simp [rD, join, j.2]

lemma join_rS_rD (h : S ⊆ U) (x : U → ℝ) : join (rS h x) (rD S x) = x := by
  funext j
  by_cases hj : (j : Fin p) ∈ S <;> simp [join, rS, rD, hj]

lemma join_sub (b b' : S → ℝ) (d d' : Blk S U → ℝ) :
    join b d - join b' d' = join (b - b') (d - d') := by
  funext j
  by_cases hj : (j : Fin p) ∈ S <;> simp [join, hj]

lemma join_add_pad (b e : S → ℝ) (d : Blk S U → ℝ) : join (b + e) d = join b d + pad U e := by
  rw [join_eq, join_eq, pad_add]; abel

lemma join_add_padD (b : S → ℝ) (d u : Blk S U → ℝ) :
    join b (d + u) = join b d + padD S u := by
  rw [join_eq, join_eq, padD_add]; abel

lemma join_zero_right (b : S → ℝ) : join b (0 : Blk S U → ℝ) = pad U b := rfl

lemma sqNorm_join_sub (h : S ⊆ U) (b b' : S → ℝ) (d d' : Blk S U → ℝ) :
    sqNorm (join b d - join b' d') = sqNorm (b - b') + sqNorm (d - d') := by
  rw [join_sub, sqNorm_join h]

lemma continuous_join : Continuous fun q : (S → ℝ) × (Blk S U → ℝ) ↦ join q.1 q.2 := by
  have e : (fun q : (S → ℝ) × (Blk S U → ℝ) ↦ join q.1 q.2)
      = fun q ↦ pad U q.1 + padD S q.2 := funext fun q ↦ join_eq q.1 q.2
  rw [e]
  exact (continuous_pad.comp continuous_fst).add (continuous_padD.comp continuous_snd)

lemma continuous_join_left (d : Blk S U → ℝ) : Continuous fun b : S → ℝ ↦ join b d :=
  continuous_join.comp (continuous_id.prodMk continuous_const)

/-- The `SS` block of a matrix on `U`. -/
def subS (h : S ⊆ U) (M : Matrix U U ℝ) : Matrix S S ℝ := fun i j ↦ M ⟨i, h i.2⟩ ⟨j, h j.2⟩

/-- The `OS` block of a matrix on `U`, `O = U \ S`. -/
def blkOS (h : S ⊆ U) (M : Matrix U U ℝ) : Matrix (Blk S U) S ℝ := fun j i ↦ M j.1 ⟨i, h i.2⟩

lemma mulVec_pad_apply (h : S ⊆ U) (M : Matrix U U ℝ) (a : S → ℝ) (j : U) :
    (M *ᵥ pad U a) j = ∑ i : S, M j ⟨i, h i.2⟩ * a i := by
  simp only [mulVec, dotProduct]
  rw [sum_split h]
  have h2 : ∑ k : Blk S U, M j k.1 * pad U a k.1 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [pad_not_mem a k.1 k.2, mul_zero]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pad_mem a ⟨i, h i.2⟩ i.2]

lemma rS_mulVec_pad (h : S ⊆ U) (M : Matrix U U ℝ) (a : S → ℝ) :
    rS h (M *ᵥ pad U a) = subS h M *ᵥ a := by
  funext i
  rw [rS, mulVec_pad_apply h]
  rfl

lemma rD_mulVec_pad (h : S ⊆ U) (M : Matrix U U ℝ) (a : S → ℝ) :
    rD S (M *ᵥ pad U a) = blkOS h M *ᵥ a := by
  funext j
  rw [rD, mulVec_pad_apply h]
  rfl

/-- `a'ᵀM_{SS}a = (a', 0)ᵀM(a, 0)`. -/
lemma dot_subS (h : S ⊆ U) (M : Matrix U U ℝ) (a' a : S → ℝ) :
    a' ⬝ᵥ (subS h M *ᵥ a) = pad U a' ⬝ᵥ (M *ᵥ pad U a) := by
  rw [pad_dot' h, rS_mulVec_pad]

/-- `uᵀM_{OS}a = (0, u)ᵀM(a, 0)`. -/
lemma dot_blkOS (h : S ⊆ U) (M : Matrix U U ℝ) (u : Blk S U → ℝ) (a : S → ℝ) :
    u ⬝ᵥ (blkOS h M *ᵥ a) = padD S u ⬝ᵥ (M *ᵥ pad U a) := by
  rw [padD_dot h, rD_mulVec_pad]

lemma subS_transpose (h : S ⊆ U) {M : Matrix U U ℝ} (hM : Mᵀ = M) :
    (subS h M)ᵀ = subS h M := by
  ext i j
  have := congrFun (congrFun hM ⟨j, h j.2⟩) ⟨i, h i.2⟩
  simpa [subS, transpose_apply] using this.symm

/-- Loewner bounds pass to the `SS` block. -/
lemma subS_bounds (h : S ⊆ U) {M : Matrix U U ℝ} {lm lp : ℝ}
    (hM : ∀ z : U → ℝ, lm * sqNorm z ≤ z ⬝ᵥ (M *ᵥ z) ∧ z ⬝ᵥ (M *ᵥ z) ≤ lp * sqNorm z)
    (a : S → ℝ) :
    lm * sqNorm a ≤ a ⬝ᵥ (subS h M *ᵥ a) ∧ a ⬝ᵥ (subS h M *ᵥ a) ≤ lp * sqNorm a := by
  rw [dot_subS, ← sqNorm_pad h a]
  exact hM _

end Blocks

namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p) {S U : Finset (Fin p)}

/-! ### The slice of the criterion -/

/-- The slice `b ↦ J_U(b, d)` of the criterion at fixed omitted coordinates `d`. -/
noncomputable def Js (U : Finset (Fin p)) {S : Finset (Fin p)} (d : Blk S U → ℝ) :
    (S → ℝ) → ℝ := fun b ↦ s.J D U (join b d)

lemma Js_eq (d : Blk S U → ℝ) :
    s.Js D U d = (fun z ↦ s.J D U (z + padD S d)) ∘ (padL S U) := by
  funext b
  simp [Js, join_eq, padL_apply]

lemma contDiff_Js (hn : 0 < n) (d : Blk S U → ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (s.Js D U d) := by
  rw [Js_eq]
  exact ((s.contDiff_J D U hn).comp (contDiff_id.add contDiff_const)).comp (padL S U).contDiff

lemma continuous_Js (hn : 0 < n) (d : Blk S U → ℝ) : Continuous (s.Js D U d) :=
  (s.contDiff_Js D hn d).continuous

/-- The derivative tensors of the slice are those of `J_U` at `(b, d)` in padded directions. -/
lemma iteratedFDeriv_Js (hn : 0 < n) (d : Blk S U → ℝ) (k : ℕ) (b : S → ℝ)
    (u : Fin k → S → ℝ) :
    iteratedFDeriv ℝ k (s.Js D U d) b u
      = iteratedFDeriv ℝ k (s.J D U) (join b d) (fun a ↦ pad U (u a)) := by
  have hf : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun z ↦ s.J D U (z + padD S d)) :=
    (s.contDiff_J D U hn).comp (contDiff_id.add contDiff_const)
  rw [Js_eq, ContinuousLinearMap.iteratedFDeriv_comp_right _ hf _ le_top,
    iteratedFDeriv_comp_add_right]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, padL_apply, join_eq]

lemma fderiv_Js_apply (hn : 0 < n) (d : Blk S U → ℝ) (b e : S → ℝ) :
    fderiv ℝ (s.Js D U d) b e = s.grad D U (join b d) ⬝ᵥ pad U e := by
  have := s.iteratedFDeriv_Js D hn d 1 b (fun _ ↦ e)
  rw [iteratedFDeriv_one_apply, s.iteratedFDeriv_one_J_apply D U hn] at this
  exact this

lemma iteratedFDeriv_two_Js (hn : 0 < n) (d : Blk S U → ℝ) (b : S → ℝ)
    (w : Fin 2 → S → ℝ) :
    iteratedFDeriv ℝ 2 (s.Js D U d) b w
      = pad U (w 0) ⬝ᵥ (s.hess D U (join b d) *ᵥ pad U (w 1)) := by
  rw [s.iteratedFDeriv_Js D hn, s.iteratedFDeriv_two_J_apply D U hn]

/-- The potential `V(b) = n J_U(b, d)` of the conditional measure `ν_d ∝ e^{-V} 1_K`. -/
noncomputable def Vs (U : Finset (Fin p)) {S : Finset (Fin p)} (d : Blk S U → ℝ) :
    (S → ℝ) → ℝ := fun b ↦ (n : ℝ) * s.Js D U d b

lemma contDiff_Vs (hn : 0 < n) (d : Blk S U → ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (s.Vs D U d) :=
  contDiff_const.mul (s.contDiff_Js D hn d)

lemma continuous_Vs (hn : 0 < n) (d : Blk S U → ℝ) : Continuous (s.Vs D U d) :=
  (s.contDiff_Vs D hn d).continuous

lemma iteratedFDeriv_two_Vs (hn : 0 < n) (d : Blk S U → ℝ) (b : S → ℝ)
    (w : Fin 2 → S → ℝ) :
    iteratedFDeriv ℝ 2 (s.Vs D U d) b w
      = n * (pad U (w 0) ⬝ᵥ (s.hess D U (join b d) *ᵥ pad U (w 1))) := by
  have e : s.Vs D U d = (n : ℝ) • s.Js D U d := rfl
  rw [e, iteratedFDeriv_const_smul_apply ((s.contDiff_Js D hn d).contDiffAt.of_le le_top)]
  simp [s.iteratedFDeriv_two_Js D hn]

lemma fderiv_exp_neg_Vs (hn : 0 < n) (d : Blk S U → ℝ) (b e : S → ℝ) :
    fderiv ℝ (fun x ↦ Real.exp (-(s.Vs D U d x))) b e
      = -(n * (s.grad D U (join b d) ⬝ᵥ pad U e)) * Real.exp (-(s.Vs D U d b)) := by
  have hJ : HasFDerivAt (s.Js D U d) (fderiv ℝ (s.Js D U d) b) b :=
    ((s.contDiff_Js D hn d).differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt (fun x ↦ -(s.Vs D U d x)) (-((n : ℝ) • fderiv ℝ (s.Js D U d) b)) b :=
    (hJ.const_mul (n : ℝ)).neg
  rw [h1.exp.fderiv]
  simp only [smul_apply, neg_apply, smul_eq_mul, s.fderiv_Js_apply D hn]
  ring

/-! ### Increments of the statistics -/

section Incr

variable (U)

lemma v_add (x hh : U → ℝ) :
    s.v (x + hh) = s.v x + s.ω * (2 * (x ⬝ᵥ hh) + sqNorm hh) := by
  have := s.v_line U x hh 1
  rw [one_smul] at this
  rw [this]; ring

lemma r_add (x hh : U → ℝ) :
    s.r D U (x + hh) = s.r D U x + 2 * ((s.H D U *ᵥ x - s.g D U) ⬝ᵥ hh)
      + hh ⬝ᵥ (s.H D U *ᵥ hh) := by
  have := s.r_line D U x hh 1
  rw [one_smul] at this
  rw [this]; ring

/-- `(H_U x - g_U)ᵀw = v(x) ∇J_U(x)ᵀw - κ_U(x) xᵀw` (`appA:lem:expansion`(i)). -/
lemma Hg_dot (x w : U → ℝ) :
    (s.H D U *ᵥ x - s.g D U) ⬝ᵥ w = s.v x * (s.grad D U x ⬝ᵥ w) - s.κ D U x * (x ⬝ᵥ w) := by
  have hv := s.v_pos x
  rw [s.grad_dot]
  field_simp
  ring

/-- The gradient at a shifted point, part (a) of the exact-score identities in the proof of
`appA:thm:omit`: `v(x + h) ∇J(x + h) = v(x) ∇J(x) + H h + κ(x + h) h + {κ(x + h) - κ(x)} x`. -/
lemma grad_shift (x hh w : U → ℝ) :
    s.v (x + hh) * (s.grad D U (x + hh) ⬝ᵥ w)
      = s.v x * (s.grad D U x ⬝ᵥ w) + (s.H D U *ᵥ hh) ⬝ᵥ w + s.κ D U (x + hh) * (hh ⬝ᵥ w)
        + (s.κ D U (x + hh) - s.κ D U x) * (x ⬝ᵥ w) := by
  have hv := s.v_pos (x + hh)
  have h1 := s.Hg_dot D U x w
  rw [s.grad_dot D U (x + hh)]
  simp only [mulVec_add, add_dotProduct, sub_dotProduct] at h1 ⊢
  field_simp
  linarith

/-- Display `appA:eq:hessgrad` as a bilinear form: the Hessian of `J_U` at any point, written
with the gradient there. -/
lemma hess_bilin_grad (hn : 0 < n) (x u w : U → ℝ) :
    u ⬝ᵥ (s.hess D U x *ᵥ w)
      = (u ⬝ᵥ (s.H D U *ᵥ w) + s.κ D U x * (u ⬝ᵥ w)) / s.v x
        - 2 * s.ω / s.v x * ((u ⬝ᵥ x) * (s.grad D U x ⬝ᵥ w) + (s.grad D U x ⬝ᵥ u) * (x ⬝ᵥ w))
        + s.rankOneCoef n x * ((u ⬝ᵥ x) * (x ⬝ᵥ w)) := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos x
  have h1 := s.Hg_dot D U x w
  have h2 := s.Hg_dot D U x u
  rw [dotProduct_comm x u] at h2
  rw [s.hess_bilin, dotProduct_comm u (s.H D U *ᵥ x - s.g D U), h1, h2]
  simp only [rankOneCoef, κ]
  field_simp
  ring

end Incr

/-! ### The exact score identities at a point stationary in `b` -/

section Exact

variable {D}

/-- The pointwise identity behind `appA:eq:exact` (part (d) of the exact-score identities in the
proof of `appA:thm:omit`). At `x⋆ = (b⋆, d)` with `∇_b J_U(x⋆) = 0`, for `a = 𝐇_bb⁻¹𝐇_bd u`,
`h = b - b⋆`, `θ = b⋆ᵀh`, `ψ = aᵀh` and `uᵀw = dᵀu - b⋆ᵀa`:
`uᵀ∇_d J_U(b, d) - uᵀ𝐠 = aᵀ∇_b J_U(b, d) + z_u θ/v_x + (v⋆/v_x - 1) 𝐠ᵀu + Υ (uᵀw - ψ)`,
`z_u = 2ω 𝐠ᵀu - v⋆ι⋆ uᵀw`. -/
lemma exact_score (hn : 0 < n) (h : S ⊆ U) {bs : S → ℝ} {d : Blk S U → ℝ}
    (hst : ∀ e : S → ℝ, s.grad D U (join bs d) ⬝ᵥ pad U e = 0) {a : S → ℝ}
    {u : Blk S U → ℝ}
    (ha : ∀ a' : S → ℝ, pad U a' ⬝ᵥ (s.hess D U (join bs d) *ᵥ pad U a)
      = pad U a' ⬝ᵥ (s.hess D U (join bs d) *ᵥ padD S u)) (b : S → ℝ) :
    s.grad D U (join b d) ⬝ᵥ padD S u - s.grad D U (join bs d) ⬝ᵥ padD S u
      = s.grad D U (join b d) ⬝ᵥ pad U a
        + (bs ⬝ᵥ (b - bs)) / s.v (join b d)
            * (2 * s.ω * (s.grad D U (join bs d) ⬝ᵥ padD S u)
              - s.v (join bs d) * s.rankOneCoef n (join bs d) * (d ⬝ᵥ u - bs ⬝ᵥ a))
        + (s.v (join bs d) / s.v (join b d) - 1) * (s.grad D U (join bs d) ⬝ᵥ padD S u)
        + (s.κ D U (join b d) - s.κ D U (join bs d)) / s.v (join b d)
            * ((d ⬝ᵥ u - bs ⬝ᵥ a) - a ⬝ᵥ (b - bs)) := by
  have hx : join b d = join bs d + pad U (b - bs) := by
    rw [← join_add_pad]; congr 1; abel
  set X := join bs d with hX
  set η := b - bs with hη
  have hv := s.v_pos X
  have hvx := s.v_pos (X + pad U η)
  rw [hx]
  have e1 := s.grad_shift D U X (pad U η) (padD S u)
  have e2 := s.grad_shift D U X (pad U η) (pad U a)
  have e3 := s.hess_bilin_grad D U hn X (pad U η) (pad U a)
  have e4 := s.hess_bilin_grad D U hn X (pad U η) (padD S u)
  have eA := ha η
  have hXa : X ⬝ᵥ pad U a = bs ⬝ᵥ a := by rw [dot_pad h, hX, rS_join h]
  have hXu : X ⬝ᵥ padD S u = d ⬝ᵥ u := by rw [dot_padD h, hX, rD_join]
  have hηX : pad U η ⬝ᵥ X = bs ⬝ᵥ η := by rw [pad_dot' h, hX, rS_join h, dotProduct_comm]
  rw [pad_dot_padD h, hXu] at e1
  rw [hst a, pad_dot_pad h, hXa] at e2
  rw [hst a, hst η, pad_dot_pad h, hηX, hXa, s.dot_H_comm' D U] at e3
  rw [hst η, pad_dot_padD h, hηX, hXu, s.dot_H_comm' D U] at e4
  rw [e3, e4] at eA
  have hgu : s.grad D U (X + pad U η) ⬝ᵥ padD S u
      = (s.v X * (s.grad D U X ⬝ᵥ padD S u) + (s.H D U *ᵥ pad U η) ⬝ᵥ padD S u
        + (s.κ D U (X + pad U η) - s.κ D U X) * (d ⬝ᵥ u)) / s.v (X + pad U η) := by
    rw [eq_div_iff hvx.ne']; linarith
  have hga : s.grad D U (X + pad U η) ⬝ᵥ pad U a
      = ((s.H D U *ᵥ pad U η) ⬝ᵥ pad U a + s.κ D U (X + pad U η) * (η ⬝ᵥ a)
        + (s.κ D U (X + pad U η) - s.κ D U X) * (bs ⬝ᵥ a)) / s.v (X + pad U η) := by
    rw [eq_div_iff hvx.ne']; linarith
  have eA' : (s.H D U *ᵥ pad U η) ⬝ᵥ padD S u
      = (s.H D U *ᵥ pad U η) ⬝ᵥ pad U a + s.κ D U X * (η ⬝ᵥ a)
        + 2 * s.ω * (bs ⬝ᵥ η) * (s.grad D U X ⬝ᵥ padD S u)
        - s.v X * s.rankOneCoef n X * (bs ⬝ᵥ η) * (d ⬝ᵥ u - bs ⬝ᵥ a) := by
    field_simp at eA
    linarith
  rw [hgu, hga, eA', dotProduct_comm a η]
  field_simp
  ring

/-- The pointwise identity behind `appA:eq:mean-lin` in the proof of `appA:thm:omit`:
`eᵀ∇_b J_U(b, d) = (v⋆/v_x) hᵀ𝐇_bb e - (v⋆/v_x) ι⋆ θ b⋆ᵀe + Υ (h + b⋆)ᵀe`. -/
lemma mean_lin_pt (hn : 0 < n) (h : S ⊆ U) {bs : S → ℝ} {d : Blk S U → ℝ}
    (hst : ∀ e : S → ℝ, s.grad D U (join bs d) ⬝ᵥ pad U e = 0) (b e : S → ℝ) :
    s.grad D U (join b d) ⬝ᵥ pad U e
      = s.v (join bs d) / s.v (join b d)
          * (pad U (b - bs) ⬝ᵥ (s.hess D U (join bs d) *ᵥ pad U e))
        - s.v (join bs d) / s.v (join b d) * s.rankOneCoef n (join bs d)
          * (bs ⬝ᵥ (b - bs)) * (bs ⬝ᵥ e)
        + (s.κ D U (join b d) - s.κ D U (join bs d)) / s.v (join b d)
          * ((b - bs) ⬝ᵥ e + bs ⬝ᵥ e) := by
  have hx : join b d = join bs d + pad U (b - bs) := by
    rw [← join_add_pad]; congr 1; abel
  set X := join bs d with hX
  set η := b - bs with hη
  have hv := s.v_pos X
  have hvx := s.v_pos (X + pad U η)
  rw [hx]
  have e2 := s.grad_shift D U X (pad U η) (pad U e)
  have e3 := s.hess_bilin_grad D U hn X (pad U η) (pad U e)
  have hXe : X ⬝ᵥ pad U e = bs ⬝ᵥ e := by rw [dot_pad h, hX, rS_join h]
  have hηX : pad U η ⬝ᵥ X = bs ⬝ᵥ η := by rw [pad_dot' h, hX, rS_join h, dotProduct_comm]
  rw [hst e, pad_dot_pad h, hXe] at e2
  rw [hst e, hst η, pad_dot_pad h, hηX, hXe, s.dot_H_comm' D U] at e3
  have hga : s.grad D U (X + pad U η) ⬝ᵥ pad U e
      = ((s.H D U *ᵥ pad U η) ⬝ᵥ pad U e + s.κ D U (X + pad U η) * (η ⬝ᵥ e)
        + (s.κ D U (X + pad U η) - s.κ D U X) * (bs ⬝ᵥ e)) / s.v (X + pad U η) := by
    rw [eq_div_iff hvx.ne']; linarith
  rw [hga, e3]
  field_simp
  ring

/-- Part (c) of the exact-score identities: the increments of `v` and `r_U` along the slice. -/
lemma v_r_slice (h : S ⊆ U) {bs : S → ℝ} {d : Blk S U → ℝ}
    (hst : ∀ e : S → ℝ, s.grad D U (join bs d) ⬝ᵥ pad U e = 0) (b : S → ℝ) :
    s.v (join b d) = s.v (join bs d) + s.ω * (2 * (bs ⬝ᵥ (b - bs)) + sqNorm (b - bs)) ∧
    s.r D U (join b d) = s.r D U (join bs d)
      - 2 * s.κ D U (join bs d) * (bs ⬝ᵥ (b - bs))
      + pad U (b - bs) ⬝ᵥ (s.H D U *ᵥ pad U (b - bs)) := by
  have hx : join b d = join bs d + pad U (b - bs) := by
    rw [← join_add_pad]; congr 1; abel
  have hXη : join bs d ⬝ᵥ pad U (b - bs) = bs ⬝ᵥ (b - bs) := by rw [dot_pad h, rS_join h]
  constructor
  · rw [hx, s.v_add U, hXη, sqNorm_pad h]
  · rw [hx, s.r_add D U, s.Hg_dot D U, hst, hXη]
    ring

end Exact

/-- Part (c) of the exact-score identities in the proof of `appA:thm:omit`, in scalar form:
`Υ = (κ_x - κ⋆)/v_x = 2θ P₁(v_x) + P₂`. -/
lemma upsilon_decomp {ω N vx vs rx rs κs θ q Q : ℝ} (hvx : 0 < vx) (hvs : 0 < vs)
    (hv : vx = vs + ω * (2 * θ + q)) (hr : rx = rs - 2 * κs * θ + Q)
    (hκs : κs = ω * (1 - rs / vs) + vs / N) :
    (ω * (1 - rx / vx) + vx / N - κs) / vx
      = 2 * θ * (ω * κs / vx ^ 2 + ω ^ 2 * (rs / vs) / vx ^ 2 + ω / (N * vx))
        + (-(ω * Q) / vx ^ 2 + ω ^ 2 * (rs / vs) * q / vx ^ 2 + ω * q / (N * vx)) := by
  by_cases hN : N = 0
  · subst hN
    simp only [div_zero, add_zero, zero_mul] at hκs ⊢
    rw [hr, hκs]
    have hq : ω * q = vx - vs - 2 * ω * θ := by rw [hv]; ring
    field_simp
    linear_combination (-(ω * rs)) * hq
  · rw [hr, hκs]
    have hq : ω * q = vx - vs - 2 * ω * θ := by rw [hv]; ring
    field_simp
    linear_combination (-(ω * rs * N) - vx * vs) * hq

/-! ### Line derivatives of `v` and `κ` -/

section Kappa

variable (U)

lemma hasDerivAt_v_line_zero (x w : U → ℝ) :
    HasDerivAt (fun u : ℝ ↦ s.v (x + u • w)) (2 * s.ω * (x ⬝ᵥ w)) 0 := by
  have hfun : (fun u : ℝ ↦ s.v (x + u • w))
      = fun u ↦ s.v x + 2 * s.ω * u * (x ⬝ᵥ w) + s.ω * u ^ 2 * sqNorm w := by
    funext u; exact s.v_line U x w u
  rw [hfun]
  have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * s.ω * (x ⬝ᵥ w))).add
    (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (s.ω * sqNorm w)))
  convert (this.const_add (s.v x)) using 1
  · funext u; simp; ring
  · simp

/-- The gradient of `κ_U` (the formula used in part (b) of the variance bounds in the proof of
`appA:thm:omit`): `∇κ_U(x) = -2ω∇J_U(x) + 2ω{ω + 2v/(nσ²τ_β²)}x/v`. -/
lemma hasDerivAt_κ_line_zero (hn : 0 < n) (x w : U → ℝ) :
    HasDerivAt (fun u : ℝ ↦ s.κ D U (x + u • w))
      (-(2 * s.ω * (s.grad D U x ⬝ᵥ w)) + s.v x * s.rankOneCoef n x * (x ⬝ᵥ w)) 0 := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos x
  set W := (s.H D U *ᵥ x - s.g D U) ⬝ᵥ w
  set c := x ⬝ᵥ w
  set q := w ⬝ᵥ (s.H D U *ᵥ w)
  set m := sqNorm w
  set N := (n : ℝ) * s.σ ^ 2 * s.τβ ^ 2
  have hfun : (fun u : ℝ ↦ s.κ D U (x + u • w)) = fun u ↦
      s.ω * (1 - (s.r D U x + 2 * u * W + u ^ 2 * q)
          / (s.v x + 2 * s.ω * u * c + s.ω * u ^ 2 * m))
        + (s.v x + 2 * s.ω * u * c + s.ω * u ^ 2 * m) / N := by
    funext u
    rw [κ, s.v_line U, s.r_line D U]
  rw [hfun]
  have hP : HasDerivAt (fun u : ℝ ↦ s.v x + 2 * s.ω * u * c + s.ω * u ^ 2 * m)
      (2 * s.ω * c) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * s.ω * c)).add
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (s.ω * m)))
    convert (this.const_add (s.v x)) using 1
    · funext u; simp; ring
    · simp
  have hR : HasDerivAt (fun u : ℝ ↦ s.r D U x + 2 * u * W + u ^ 2 * q) (2 * W) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * W)).add
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul q))
    convert (this.const_add (s.r D U x)) using 1
    · funext u; simp; ring
    · simp
  have hP0 : s.v x + 2 * s.ω * 0 * c + s.ω * 0 ^ 2 * m = s.v x := by ring
  have hPne : s.v x + 2 * s.ω * 0 * c + s.ω * 0 ^ 2 * m ≠ 0 := by rw [hP0]; exact hv.ne'
  have hK := (((hR.div hP hPne).const_sub 1).const_mul s.ω).add (hP.div_const N)
  convert hK using 1
  have hW : W = s.v x * (s.grad D U x ⬝ᵥ w) - s.κ D U x * c := s.Hg_dot D U x w
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  rw [hW]
  simp only [rankOneCoef, κ, N]
  field_simp
  ring

lemma contDiff_r : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : U → ℝ ↦ s.r D U x) := by
  unfold r
  exact (s.contDiff_sqNorm_resid D U).div_const _

lemma contDiff_κ : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : U → ℝ ↦ s.κ D U x) := by
  have hv := s.contDiff_v U
  unfold κ
  exact (contDiff_const.mul (contDiff_const.sub ((s.contDiff_r D U).div hv
    fun x ↦ (s.v_pos x).ne'))).add (hv.div_const _)

end Kappa

end Scales

/-- The directional derivative of a `C²` function is its derivative along the line. -/
lemma fderiv_eq_of_line {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (x e : ι → ℝ) {D : ℝ} (h : HasDerivAt (fun u : ℝ ↦ F (x + u • e)) D 0) :
    fderiv ℝ F x e = D := by
  have h1 := hasDerivAt_comp_line hF x e 0
  rw [zero_smul, add_zero] at h1
  exact h1.unique h

end BayesEIVR
