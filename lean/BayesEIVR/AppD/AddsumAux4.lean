import BayesEIVR.AppD.AddsumAux3

/-!
# The addition sum: the base-event reduction of the gain

Paper: Appendix D (`app:supermodels`), proof of Theorem `appD:thm:addsum`, items
`appD:it:base-fit`, `appD:it:base-gain`, `appD:it:base-quad`.

Definitions: the inactive Gram block `G_{AA}` on `Blk S₀ U` (`Truth.addGA`) with its eigenbasis
`(eᵢ, gᵢ)` (`Problem.addEv`, `Problem.addEg`), the normalized score `V_j` of a column
(`Scales.addV`), `t` (`Problem.addT`), `d̂` (`Problem.addDh`), the event `𝓕` (`Problem.addF`)
and the weights `q̂ᵢ = α²/{v(b̂)(α²gᵢ + d̂)}` (`Problem.addQ`).

Main result: `Problem.addBase`: on the base event, `𝓕` holds and, for every added set `A`,
`2(1 - ε₋)nγ_A ≤ ∑ᵢ q̂ᵢ(eᵢᵀV_A)²`. This combines the paper's items (b) and (c):
`nγ_A ≤ n∇_AᵀJ_U{(∇²J_U)⁻¹}_{AA}∇_AJ_U/{2(1 - ε₋)} ≤ V_AᵀQ̂_AV_A/{2(1 - ε₋)}`, written in the
eigenbasis of `G_{AA}` (`Q̂_A = ∑ᵢ q̂ᵢeᵢeᵢᵀ`); the inverse of the Hessian is not formed
(`AppD/AddsumAux3.lean`).
-/

open MeasureTheory Matrix Filter

namespace BayesEIVR

namespace Truth

variable {n p : ℕ} (θ : Truth n p) (s : Scales)

/-- The inactive Gram block `G_{AA}`, indexed by `Blk S₀ U` (`U = S₀ ∪ A`). -/
noncomputable def addGA (U : Finset (Fin p)) : Matrix (Blk θ.supp U) (Blk θ.supp U) ℝ :=
  fun i j ↦ θ.G s i.1.1 j.1.1

lemma addGA_herm (U : Finset (Fin p)) : (θ.addGA s U).IsHermitian :=
  isHermitian_of_transpose (by
    ext i j
    simp only [addGA, transpose_apply]
    exact congrFun (congrFun (θ.G_transpose s) _) _)

/-- `dᵀG_{AA}d = (0, d)ᵀG_U(0, d)`. -/
lemma addGA_quad {U : Finset (Fin p)} (hSU : θ.supp ⊆ U) (d : Blk θ.supp U → ℝ) :
    d ⬝ᵥ (θ.addGA s U *ᵥ d) = padD θ.supp d ⬝ᵥ (θ.Gblk s U U *ᵥ padD θ.supp d) := by
  rw [padD_dot hSU]
  congr 1
  funext j
  simp only [rD, addGA, mulVec]
  change (fun k : Blk θ.supp U ↦ θ.G s j.1.1 k.1.1) ⬝ᵥ d =
    (fun k : U ↦ θ.Gblk s U U j.1 k) ⬝ᵥ padD θ.supp d
  rw [dot_padD hSU]
  rfl

/-- `dᵀG_{AA}d = vᵀGv` with `v = extZero (0, d)`. -/
lemma addGA_quad' {U : Finset (Fin p)} (hSU : θ.supp ⊆ U) (d : Blk θ.supp U → ℝ) :
    d ⬝ᵥ (θ.addGA s U *ᵥ d) =
      extZero (padD θ.supp d) ⬝ᵥ (θ.G s *ᵥ extZero (padD θ.supp d)) := by
  rw [θ.addGA_quad s hSU, ← quad_restr (θ.G s) (U := U) (fun j hj ↦ extZero_of_not_mem _ hj),
    restr_extZero]
  rfl

/-- `g⁻‖d‖² ≤ dᵀG_{AA}d ≤ g⁺‖d‖²` for an added set `A`. -/
lemma addGA_bounds {sbar : ℕ} {A : Finset (Fin p)} (hA : A ∈ θ.addSets sbar)
    (d : Blk θ.supp (θ.supp ∪ A) → ℝ) :
    θ.gMinus s sbar * sqNorm d ≤ d ⬝ᵥ (θ.addGA s (θ.supp ∪ A) *ᵥ d) ∧
      d ⬝ᵥ (θ.addGA s (θ.supp ∪ A) *ᵥ d) ≤ θ.gPlus s sbar * sqNorm d := by
  classical
  obtain ⟨hAsub, -, hAs⟩ := mem_addSets.1 hA
  have hSU : θ.supp ⊆ θ.supp ∪ A := Finset.subset_union_left
  set v := extZero (padD θ.supp d)
  have hv : ∀ j ∈ θ.supp, v j = 0 := by
    intro j hj
    by_cases hjU : j ∈ θ.supp ∪ A
    · rw [show v j = padD θ.supp d ⟨j, hjU⟩ from extZero_coe _ ⟨j, hjU⟩]
      exact padD_mem d _ hj
    · exact extZero_of_not_mem _ hjU
  have hc : (Finset.univ.filter (v · ≠ 0)).card ≤ sbar := by
    refine le_trans (Finset.card_le_card fun j hj ↦ ?_) hAs
    have hj' := (Finset.mem_filter.1 hj).2
    by_contra hjA
    apply hj'
    by_cases hjU : j ∈ θ.supp ∪ A
    · rcases Finset.mem_union.1 hjU with h | h
      · exact hv j h
      · exact absurd h hjA
    · exact extZero_of_not_mem _ hjU
  have hsq : sqNorm v = sqNorm d := by
    rw [sqNorm_extZero, sqNorm_padD hSU]
  rw [θ.addGA_quad' s hSU, ← hsq]
  exact θ.gMinus_mul_le_quad s hv hc

end Truth

namespace Scales

variable (s : Scales) {n p : ℕ}

/-- The normalized score of the column `j` at `b`: `V_j = Z_jᵀ(αZ_{S₀}b - Y)/(n^{1/2}σ²)` (proof of
Theorem `appD:thm:addsum`). -/
noncomputable def addV (D : Data n p) (S0 : Finset (Fin p)) (b : S0 → ℝ) (j : Fin p) : ℝ :=
  (∑ k, D.Z k j * (s.α * ∑ l : S0, D.Z k l * b l - D.Y k)) / (√(n : ℝ) * s.σ ^ 2)

/-- `∇_AJ_U(b, 0_A) = αV_A/(n^{1/2}v(b))` (`appA:eq:rescorr`). -/
lemma rD_grad_pad (D : Data n p) (hn : 0 < n) {S0 U : Finset (Fin p)} (hSU : S0 ⊆ U)
    (b : S0 → ℝ) :
    rD S0 (s.grad D U (pad U b)) = fun j ↦ s.α / (√(n : ℝ) * s.v b) * s.addV D S0 b j.1.1 := by
  funext j
  simp only [rD]
  rw [s.grad_pad_not_mem D hn hSU b j.1 j.2, addV]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  have := s.σ_pos; have := s.v_pos b
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  conv_lhs => rw [← hsn]
  field_simp

/-- The cross block through `‖H_{S₀,U\S₀}‖_op`: `|(a, 0)ᵀH_U(0, d)| ≤ ‖H_{S₀,U\S₀}‖_op‖a‖‖d‖`. -/
lemma addCross_le (D : Data n p) {S0 U : Finset (Fin p)} (hSU : S0 ⊆ U) (a : S0 → ℝ)
    (d : Blk S0 U → ℝ) :
    |pad U a ⬝ᵥ (s.H D U *ᵥ padD S0 d)| ≤
      opNormRect (s.Hblk D S0 (U \ S0)) * √(sqNorm a) * √(sqNorm d) := by
  set y : (U \ S0 : Finset (Fin p)) → ℝ := restr (U \ S0) (extZero (padD S0 d))
  have hy : extZero y = extZero (padD S0 d) := by
    refine extZero_restr fun j hj ↦ ?_
    by_cases hjU : j ∈ U
    · have hjS : j ∈ S0 := by
        by_contra h; exact hj (Finset.mem_sdiff.2 ⟨hjU, h⟩)
      rw [show extZero (padD S0 d) j = padD S0 d ⟨j, hjU⟩ from extZero_coe _ ⟨j, hjU⟩]
      exact padD_mem d _ hjS
    · exact extZero_of_not_mem _ hjU
  have hyn : sqNorm y = sqNorm d := by
    rw [← sqNorm_extZero y, hy, sqNorm_extZero, sqNorm_padD hSU]
  have e : pad U a ⬝ᵥ (s.H D U *ᵥ padD S0 d) = a ⬝ᵥ (s.Hblk D S0 (U \ S0) *ᵥ y) := by
    rw [H_eq_Hblk, Hblk_eq_submatrix, dot_submatrix_mulVec, Hblk_eq_submatrix,
      dot_submatrix_mulVec, extZero_pad' hSU, hy]
  rw [e, ← hyn]
  exact abs_dot_le_opNormRect _ _ _

end Scales

/-- The eigenbasis bound: for a symmetric `M` with eigenpairs `(μᵢ, eᵢ)`, `K > 0` and
`α²μᵢ + d > 0`, `-g·x - (K/2)(α²xᵀMx + d‖x‖²) ≤ ∑ᵢ (eᵢ·g)²/{2K(α²μᵢ + d)}`. -/
lemma addEigBound {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (g x : ι → ℝ) {K a d : ℝ} (hK : 0 < K)
    (hpos : ∀ i, 0 < a * hM.eigenvalues i + d) :
    -(g ⬝ᵥ x) - K / 2 * (a * (x ⬝ᵥ (M *ᵥ x)) + d * sqNorm x) ≤
      ∑ i, (⇑(hM.eigenvectorBasis i) ⬝ᵥ g) ^ 2 / (2 * (K * (a * hM.eigenvalues i + d))) := by
  rw [addEig_quad hM x, addEig_sqNorm hM x, ← addParseval hM g x, Finset.mul_sum,
    Finset.mul_sum]
  have e : -(∑ i, (⇑(hM.eigenvectorBasis i) ⬝ᵥ g) * (⇑(hM.eigenvectorBasis i) ⬝ᵥ x)) -
      K / 2 * (∑ i, a * (hM.eigenvalues i * (⇑(hM.eigenvectorBasis i) ⬝ᵥ x) ^ 2) +
        ∑ i, d * (⇑(hM.eigenvectorBasis i) ⬝ᵥ x) ^ 2) =
      ∑ i, (-((⇑(hM.eigenvectorBasis i) ⬝ᵥ g) * (⇑(hM.eigenvectorBasis i) ⬝ᵥ x)) -
        K * (a * hM.eigenvalues i + d) / 2 * (⇑(hM.eigenvectorBasis i) ⬝ᵥ x) ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e]
  exact Finset.sum_le_sum fun i _ ↦ addCompleteSq (mul_pos hK (hpos i))

namespace Problem

variable (P : Problem) (s : Scales)

/-- `t = (1 + αω‖β⋆‖² + q⋆)/v(β⋆) + ε_res` (proof of Theorem `appD:thm:addsum`). -/
noncomputable def addT (κ B ε₀ r : ℝ) (n : ℕ) : ℝ :=
  (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) / s.v (s.betaStar (P.θ n))
    + P.epsRes s κ B ε₀ r n

/-- `d̂ = αω + ω{1 - r_{S₀}(b)/v(b)} - ωε_mom - ε_ϑ` at a coefficient vector `b` on `S₀` (item
`appD:it:base-quad`). -/
noncomputable def addDh (κ B ε₀ r CF : ℝ) (n : ℕ) (D : Data n (P.p n))
    (b : (P.θ n).supp → ℝ) : ℝ :=
  s.α * s.ω + s.ω * (1 - s.r D (P.θ n).supp b / s.v b) - s.ω * P.epsMom s κ B n
    - P.epsTheta s κ B ε₀ r CF n

/-- The event `𝓕 = {r_{S₀}(b)/v(b) ≤ t, v(b) ≥ v₀}` of the proof of Theorem `appD:thm:addsum`, at
a coefficient vector `b` on `S₀`. -/
def addF (κ B ε₀ r : ℝ) (n : ℕ) (D : Data n (P.p n)) (b : (P.θ n).supp → ℝ) : Prop :=
  s.r D (P.θ n).supp b / s.v b ≤ P.addT s κ B ε₀ r n ∧ P.vZero s κ B ε₀ r n ≤ s.v b

/-- The orthonormal eigenvectors `eᵢ` of `G_{AA}` (on `Blk S₀ (S₀ ∪ A)`). -/
noncomputable def addEv (n : ℕ) (A : Finset (Fin (P.p n)))
    (i : Blk (P.θ n).supp ((P.θ n).supp ∪ A)) :
    Blk (P.θ n).supp ((P.θ n).supp ∪ A) → ℝ :=
  ⇑(((P.θ n).addGA_herm s ((P.θ n).supp ∪ A)).eigenvectorBasis i)

/-- The eigenvalues `gᵢ` of `G_{AA}`. -/
noncomputable def addEg (n : ℕ) (A : Finset (Fin (P.p n)))
    (i : Blk (P.θ n).supp ((P.θ n).supp ∪ A)) : ℝ :=
  ((P.θ n).addGA_herm s ((P.θ n).supp ∪ A)).eigenvalues i

/-- The weights `q̂ᵢ = α²/{v(b)(α²gᵢ + d̂)}` of `Q̂_A = ∑ᵢ q̂ᵢeᵢeᵢᵀ` (item `appD:it:base-quad`). -/
noncomputable def addQ (κ B ε₀ r CF : ℝ) (n : ℕ) (D : Data n (P.p n)) (b : (P.θ n).supp → ℝ)
    (A : Finset (Fin (P.p n))) (i : Blk (P.θ n).supp ((P.θ n).supp ∪ A)) : ℝ :=
  s.α ^ 2 / (s.v b * (s.α ^ 2 * P.addEg s n A i + P.addDh s κ B ε₀ r CF n D b))

variable {P s}

/-- The eigenvalues of `G_{AA}` lie in `[g⁻, g⁺]`. -/
lemma addEg_bounds {n : ℕ} {A : Finset (Fin (P.p n))} (hA : A ∈ (P.θ n).addSets (P.sbar n))
    (i : Blk (P.θ n).supp ((P.θ n).supp ∪ A)) :
    P.gMinus s n ≤ P.addEg s n A i ∧ P.addEg s n A i ≤ P.gPlus s n := by
  set hM := (P.θ n).addGA_herm s ((P.θ n).supp ∪ A)
  have h1 := sqNorm_eigenvector hM i
  have h2 := (P.θ n).addGA_bounds s hA (⇑(hM.eigenvectorBasis i))
  rw [h1, mul_one, mul_one, eigenvalue_quad hM i] at h2
  exact h2

/-- `ω(1 - t) = ω{(1 - α)ω‖β⋆‖² - q⋆}/v(β⋆) - ωε_res`, so that `α²g⁻ + αω + ω(1 - t) - ωε_mom - ε_ϑ`
is `λ^G`. -/
lemma addT_lamG (κ B ε₀ r CF : ℝ) (n : ℕ) :
    s.α ^ 2 * P.gMinus s n + s.α * s.ω + s.ω * (1 - P.addT s κ B ε₀ r n) - s.ω * P.epsMom s κ B n
      - P.epsTheta s κ B ε₀ r CF n = P.lamG s κ B ε₀ r CF n := by
  unfold addT lamG
  have hv := s.v_pos (s.betaStar (P.θ n))
  have e : s.ω * (1 - (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) /
      s.v (s.betaStar (P.θ n))) =
      s.ω * ((1 - s.α) * s.ω * sqNorm (s.betaStar (P.θ n)) - s.qStar (P.θ n)) /
        s.v (s.betaStar (P.θ n)) := by
    field_simp
    unfold Scales.v
    ring
  have e2 : s.ω * (1 - ((1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) /
      s.v (s.betaStar (P.θ n)) + P.epsRes s κ B ε₀ r n)) =
      s.ω * (1 - (1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n)) + s.qStar (P.θ n)) /
        s.v (s.betaStar (P.θ n))) - s.ω * P.epsRes s κ B ε₀ r n := by ring
  rw [e2, e]
  ring

/-- On `𝓕`, the denominators are at least `λ^G`: `α²gᵢ + d̂ ≥ λ^G` (item `appD:it:base-quad`). -/
lemma addDen_ge {κ B ε₀ r CF : ℝ} {n : ℕ} {D : Data n (P.p n)} {b : (P.θ n).supp → ℝ}
    (hF : P.addF s κ B ε₀ r n D b) {A : Finset (Fin (P.p n))}
    (hA : A ∈ (P.θ n).addSets (P.sbar n)) (i : Blk (P.θ n).supp ((P.θ n).supp ∪ A)) :
    P.lamG s κ B ε₀ r CF n ≤ s.α ^ 2 * P.addEg s n A i + P.addDh s κ B ε₀ r CF n D b := by
  rw [← addT_lamG]
  have h1 := (addEg_bounds (s := s) hA i).1
  have h2 := hF.1
  have hω := s.ω_pos
  unfold addDh
  have := mul_le_mul_of_nonneg_left h1 (sq_nonneg s.α)
  nlinarith

end Problem

end BayesEIVR
