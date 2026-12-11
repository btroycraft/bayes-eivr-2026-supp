import BayesEIVR.AppD.AddsumAux8

/-!
# The addition sum: the two linear forms of the moment generating function

Paper: Appendix D (`app:supermodels`), proof of Theorem `appD:thm:addsum`, display
`appD:eq:mgf`: the coordinates `eᵢᵀV_{1,A}` and `eᵢᵀV_{2,A}` as linear forms in standard normal
coordinates with orthogonal coefficient rows.

* `addV1_form`: for the noise `embed(r, c)` (columns `A` of `E` equal to `c`),
  `ẽᵢᵀV₁ = ∑_{(k, a)} τ_zẽᵢ(a)R_k/(n^{1/2}σ) c_{ka}`, with `R` the residual vector; the rows are
  orthogonal with squared norms `τ_z²‖R‖²(ẽᵢ·ẽᵢ)/(nσ²)` (`addV1_orth`).
* `addV2_form`: `ẽᵢᵀV₂ = ∑ₖ W'ᵢₖ xₖ` in the noise coordinates, with
  `∑ₖ W'ᵢₖW'ᵢ'ₖ = (1 + α²τ_z²‖β⋆‖²) ẽᵢᵀGẽᵢ'` (`addV2_orth`).
-/

open MeasureTheory Matrix Filter

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ}

/-- A sum over `Fin p` of a function vanishing off `A` is the sum over `{l // ¬ l ∉ A}`. -/
lemma addSum_colA {A : Finset (Fin p)} (f : Fin p → ℝ) (hf : ∀ l, l ∉ A → f l = 0) :
    ∑ l, f l = ∑ a : {l : Fin p // ¬ l ∉ A}, f a := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l ↦ ¬ l ∉ A) f]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun l : {l // ¬¬ l ∉ A} ↦ f l)
    (fun l _ ↦ hf l (not_not.1 l.2)), add_zero]

/-- The linear form of `ẽᵀV₁` in the columns `A` of `E` (proof of Theorem `appD:thm:addsum`). -/
lemma addV1_form (_θ : Truth n p) {A : Finset (Fin p)} (e : Fin p → ℝ)
    (he : ∀ l, l ∉ A → e l = 0) (R : Fin n → ℝ)
    (r : (Fin n → ℝ) × (Fin n → {l : Fin p // l ∉ A} → ℝ))
    (c : Fin n → {l : Fin p // ¬ l ∉ A} → ℝ) :
    (e ⬝ᵥ fun l ↦ s.τz * ∑ k, (addColEmbed A (r, c)).2 k l * R k / (√(n : ℝ) * s.σ)) =
      ∑ q : Fin n × {l : Fin p // ¬ l ∉ A},
        s.τz * e q.2 * R q.1 / (√(n : ℝ) * s.σ) * c q.1 q.2 := by
  rw [dotProduct, addSum_colA _ (fun l hl ↦ by rw [he l hl, zero_mul]), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have : (addColEmbed A (r, c)).2 k a = c k a := by
    simp only [addColEmbed]
    rw [dif_neg a.2]
  rw [this]
  ring

/-- The rows of `addV1_form` are orthogonal: `∑_q WᵢW_{i'} = τ_z²‖R‖²(ẽᵢ·ẽᵢ')/(nσ²)`. -/
lemma addV1_orth {A : Finset (Fin p)} (e e' : Fin p → ℝ) (he : ∀ l, l ∉ A → e l = 0)
    (_he' : ∀ l, l ∉ A → e' l = 0) (R : Fin n → ℝ) :
    ∑ q : Fin n × {l : Fin p // ¬ l ∉ A},
      (s.τz * e q.2 * R q.1 / (√(n : ℝ) * s.σ)) * (s.τz * e' q.2 * R q.1 / (√(n : ℝ) * s.σ)) =
      s.τz ^ 2 * sqNorm R / (√(n : ℝ) * s.σ) ^ 2 * (e ⬝ᵥ e') := by
  have hR : ∀ a : {l : Fin p // ¬ l ∉ A}, ∑ k, (s.τz * e a * R k / (√(n : ℝ) * s.σ)) *
      (s.τz * e' a * R k / (√(n : ℝ) * s.σ)) =
      s.τz ^ 2 * sqNorm R / (√(n : ℝ) * s.σ) ^ 2 * (e a * e' a) := by
    intro a
    simp only [sqNorm, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have := s.σ_pos
    field_simp
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun a _ ↦ hR a, ← Finset.mul_sum, dotProduct,
    addSum_colA (fun l ↦ e l * e' l) (fun l hl ↦ by rw [he l hl, zero_mul])]

/-- The coefficients of `ẽᵀV₂` in the noise coordinates. -/
noncomputable def addW2 (θ : Truth n p) (e : Fin p → ℝ) : NIdx n p → ℝ
  | .inl k => -(∑ l, θ.X0 k l * e l) / (√(n : ℝ) * s.σ)
  | .inr q => s.α * s.τz * extZero (s.betaStar θ) q.2 * (∑ l, θ.X0 q.1 l * e l) /
      (√(n : ℝ) * s.σ)

/-- `ẽᵀV₂ = ∑ₖ W'ₖxₖ` in the noise coordinates. -/
lemma addV2_form (θ : Truth n p) (e : Fin p → ℝ) (ω : Noise n p) :
    (e ⬝ᵥ fun j ↦ s.addV2 θ ω j) = ∑ k, s.addW2 θ e k * noiseCoord k ω := by
  have hβ : ∀ k, ∑ l : θ.supp, ω.2 k l * s.betaStar θ l =
      ∑ l, extZero (s.betaStar θ) l * ω.2 k l := by
    intro k
    have : ∑ l, extZero (s.betaStar θ) l * ω.2 k l =
        extZero (s.betaStar θ) ⬝ᵥ (fun l ↦ ω.2 k l) := rfl
    rw [this, extZero_dotProduct, dotProduct_comm]
    rfl
  have hL : (e ⬝ᵥ fun j ↦ s.addV2 θ ω j) = ∑ k, (∑ l, θ.X0 k l * e l) *
      (s.α * s.τz * ∑ l, extZero (s.betaStar θ) l * ω.2 k l - ω.1 k) / (√(n : ℝ) * s.σ) := by
    rw [dotProduct]
    symm
    simp only [Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [addV2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hβ]
    ring
  rw [hL, Fintype.sum_sum_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [addW2, noiseCoord]
  have e1 : ∑ l, s.α * s.τz * extZero (s.betaStar θ) l * (∑ l', θ.X0 k l' * e l') /
      (√(n : ℝ) * s.σ) * ω.2 k l = s.α * s.τz * (∑ l', θ.X0 k l' * e l') / (√(n : ℝ) * s.σ) *
        ∑ l, extZero (s.betaStar θ) l * ω.2 k l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [e1]
  ring

/-- `ẽᵀGẽ' = ∑ₖ (X₀ẽ)ₖ(X₀ẽ')ₖ/(nσ²)`. -/
lemma addG_bilin (θ : Truth n p) (e e' : Fin p → ℝ) :
    e ⬝ᵥ (θ.G s *ᵥ e') = ∑ k, (∑ l, θ.X0 k l * e l) * (∑ l, θ.X0 k l * e' l) /
      (n * s.σ ^ 2) := by
  calc e ⬝ᵥ (θ.G s *ᵥ e') =
      ∑ l, ∑ l', ∑ k, θ.X0 k l * e l * (θ.X0 k l' * e' l') / (n * s.σ ^ 2) := by
        simp only [dotProduct, mulVec, Truth.G, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.transpose_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = ∑ l, ∑ k, ∑ l', θ.X0 k l * e l * (θ.X0 k l' * e' l') / (n * s.σ ^ 2) :=
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ l', θ.X0 k l * e l * (θ.X0 k l' * e' l') / (n * s.σ ^ 2) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_div]

/-- The rows of `addV2_form` are orthogonal:
`∑ₖ W'ₖ(ẽ)W'ₖ(ẽ') = (1 + αω‖β⋆‖²) ẽᵀGẽ'`. -/
lemma addV2_orth (θ : Truth n p) (e e' : Fin p → ℝ) (hn : 0 < n) :
    ∑ k, s.addW2 θ e k * s.addW2 θ e' k =
      (1 + s.α * s.ω * sqNorm (s.betaStar θ)) * (e ⬝ᵥ (θ.G s *ᵥ e')) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := s.σ_pos
  have hsn : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  rw [addG_bilin, Fintype.sum_sum_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [addW2]
  have hb : ∑ l, extZero (s.betaStar θ) l ^ 2 = sqNorm (s.betaStar θ) := by
    rw [← sqNorm_extZero]; rfl
  have e1 : ∑ l, s.α * s.τz * extZero (s.betaStar θ) l * (∑ l', θ.X0 k l' * e l') /
      (√(n : ℝ) * s.σ) * (s.α * s.τz * extZero (s.betaStar θ) l * (∑ l', θ.X0 k l' * e' l') /
        (√(n : ℝ) * s.σ)) = s.α ^ 2 * s.τz ^ 2 * (∑ l', θ.X0 k l' * e l') *
          (∑ l', θ.X0 k l' * e' l') / (√(n : ℝ) * s.σ) ^ 2 *
          ∑ l, extZero (s.betaStar θ) l ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [e1, hb, ← s.identities.2.1]
  rw [show (√(n : ℝ) * s.σ) ^ 2 = n * s.σ ^ 2 by rw [mul_pow, Real.sq_sqrt hn'.le]]
  field_simp
  simp only [Real.sq_sqrt hn'.le]
  ring

end Scales

end BayesEIVR
