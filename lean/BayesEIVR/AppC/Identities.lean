import BayesEIVR.AppC.Identification

/-!
# Identities at the pseudo-true coefficient

Paper: Appendix C, subsection "The pseudo-true fit and the score bias" (Lemma
`appC:lem:identities`) and subsection "Curvature lost to the coefficient-dependent variance"
(Lemma `appC:lem:varcurv`); Section 3, the energy `q⋆`, the score bias `L_j` and Condition E1.

Definitions: `q⋆` is `qStar`, `d⋆` is `dStar`, the score bias `L_j = √n G_{j,S₀}(αβ⋆ - β_{0,S₀})`
is `scoreBias` (defined for every `j`; the paper uses `j ∉ S₀`), the vector `(0_{S₀}, L_A)` on
`U = S₀ ∪ A` is `scoreVec`, and Condition E1 is `Problem.E1`.

Lemma `appC:lem:identities`: (a) `identities_a`, (b) `identities_b`, (c) `identities_c`,
(d) `identities_d`; the matrix identity of the proof for every `U ⊇ S₀` is `hess_pad_identity` and
the gradient is `grad_pad`. Lemma `appC:lem:varcurv`: `varcurv` (first claim) and `varcurv_star`
(second claim). The Hessian tensor of `E₀[J_U]` is identified with `popHess`
(`iteratedFDeriv_two_popJ_diag` on the diagonal, `iteratedFDeriv_two_popJ` as a bilinear form).

Conventions and departures.
- All results are at a fixed `n ≥ 1`, with D1 over `𝒰` and D2 in the form of `Scales.D2`, as in
  `identification`. The vector `(β⋆, 0_A) ∈ ℝ^U` is `pad U β⋆`. `E₀[r_U](b)` is written either as
  `s.E0 θ (fun D ↦ s.r D U b)` or as its closed form `popr` (equal by `E0_r_U`).
- Part (a) uses only `n ≥ 1`, and (b) only the stationarity of `β⋆` (`popGrad_betaStar`).
- Part (d) holds for every `A` with `S₀ ∪ A ∈ 𝒰`, including `A = ∅`, and `A ⊆ S₀ᶜ` is not needed:
  the blocks are indexed by the elements of `U` inside and outside `S₀`. They are stated entrywise
  (in terms of `G = Truth.G`), together with the full matrix identity.
- Loewner bounds `λ I ⪯ M ⪯ Λ I` are stated on quadratic forms `λ‖h‖² ≤ hᵀMh ≤ Λ‖h‖²`.
- In `appC:lem:varcurv` condition D3 is `Scales.D3` (its radius `r` only enters `h_D`); the first
  claim needs D1 only on `U` and `δ ≥ 0`.
-/

open Matrix Filter Topology

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- The Hessian tensor of `E₀[J_U]` on the diagonal is the quadratic form of `popHess`
(`appC:eq:hessian`).

Status: proved. -/
theorem iteratedFDeriv_two_popJ_diag (hn : 0 < n) (U : Finset (Fin p)) (b h : U → ℝ) :
    iteratedFDeriv ℝ 2 (s.popJ θ U) b ![h, h] = h ⬝ᵥ (s.popHess θ U b *ᵥ h) := by
  have hJ := s.contDiff_popJ θ hn U
  have hg : ∀ x : U → ℝ, iteratedFDeriv ℝ 1 (s.popJ θ U) x (fun _ ↦ h) =
      s.popGrad θ U x ⬝ᵥ h := by
    intro x
    have h1 := hasDerivAt_line_one hJ x h 0
    rw [zero_smul, add_zero] at h1
    exact h1.unique (s.hasDerivAt_E0_J_line_zero θ hn U x h)
  have h2 := hasDerivAt_line_two hJ b h 0
  rw [zero_smul, add_zero] at h2
  simp only [hg] at h2
  exact h2.unique (s.hasDerivAt_popGrad_line_zero θ hn U b h)

/-! ### Definitions -/

/-- The energy `q⋆ = (β_{0,S₀} - αβ⋆)ᵀ G_{S₀} (β_{0,S₀} - αβ⋆)` (Section 3). -/
noncomputable def qStar : ℝ :=
  (restr θ.supp θ.β0 - s.α • s.betaStar θ) ⬝ᵥ
    (θ.Gblk s θ.supp θ.supp *ᵥ (restr θ.supp θ.β0 - s.α • s.betaStar θ))

/-- The constant `d⋆ = αω + ω{(1 - α)ω‖β⋆‖² - q⋆}/v(β⋆) + v(β⋆)/(nσ²τ_β²)` of
`appC:lem:identities`(b). -/
noncomputable def dStar : ℝ :=
  s.α * s.ω + s.ω * ((1 - s.α) * s.ω * sqNorm (s.betaStar θ) - s.qStar θ) / s.v (s.betaStar θ)
    + s.v (s.betaStar θ) / (n * s.σ ^ 2 * s.τβ ^ 2)

/-- The score bias `L_j = √n G_{j,S₀}(αβ⋆ - β_{0,S₀})` of column `j` (Section 3; the paper uses it
for `j ∉ S₀`). -/
noncomputable def scoreBias (j : Fin p) : ℝ :=
  √(n : ℝ) * ∑ k : θ.supp, θ.G s j k * (s.α * s.betaStar θ k - θ.β0 k)

/-- The vector `L = (0_{S₀}, L_A)` on `U`, `A = U \ S₀`. -/
noncomputable def scoreVec (U : Finset (Fin p)) : U → ℝ :=
  fun j ↦ if (j : Fin p) ∈ θ.supp then 0 else s.scoreBias θ j

/-- The systematic residual `αβ⋆ - β₀` embedded in `ℝ^p`. -/
noncomputable def resStar : Fin p → ℝ := s.α • extZero (s.betaStar θ) - θ.β0

lemma scoreBias_eq (j : Fin p) : s.scoreBias θ j = √(n : ℝ) * (θ.G s *ᵥ s.resStar θ) j := by
  have h0 := θ.β0_zero_off (subset_refl θ.supp)
  rw [scoreBias, mulVec, dotProduct, ← sum_subtype_of_zero (U := θ.supp)]
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [resStar, extZero_coe]
  · intro j hj
    simp [resStar, extZero_of_not_mem _ hj, h0 j hj]

/-! ### Algebra of the population criterion for `U ⊇ S₀` -/

lemma Gblk_symm (U : Finset (Fin p)) (x y : U → ℝ) :
    x ⬝ᵥ (θ.Gblk s U U *ᵥ y) = y ⬝ᵥ (θ.Gblk s U U *ᵥ x) := by
  refine (dot_mulVec_symm' ?_ y x)
  rw [Truth.Gblk, transpose_submatrix, θ.G_transpose s]

lemma popH_eq (U : Finset (Fin p)) :
    s.popH θ U = s.α ^ 2 • θ.Gblk s U U + (s.α * s.ω) • (1 : Matrix U U ℝ) := by
  rw [popH, smul_add, smul_smul, s.identities.2.1]

lemma Gblk_mulVec_restr {U : Finset (Fin p)} (hU : θ.supp ⊆ U) :
    θ.Gblk s U U *ᵥ restr U θ.β0 = restr U (θ.G s *ᵥ θ.β0) := by
  funext i
  rw [Truth.Gblk, submatrix_mulVec, extZero_restr (θ.β0_zero_off hU)]
  rfl

lemma popg_eq_blk {U : Finset (Fin p)} (hU : θ.supp ⊆ U) :
    s.popg θ U = s.α • (θ.Gblk s U U *ᵥ restr U θ.β0) := by
  funext i
  rw [popg_apply, Gblk_mulVec_restr s θ hU]
  rfl

/-- `E₀[r_U](b) = 1 + (β₀ - αb)ᵀ G_U (β₀ - αb) + αω‖b‖²` for `U ⊇ S₀` (`appC:eq:residual`). -/
lemma popr_eq {U : Finset (Fin p)} (hU : θ.supp ⊆ U) (b : U → ℝ) :
    s.popr θ U b = 1 + (restr U θ.β0 - s.α • b) ⬝ᵥ
      (θ.Gblk s U U *ᵥ (restr U θ.β0 - s.α • b)) + s.α * s.ω * sqNorm b := by
  have hq : θ.β0 ⬝ᵥ (θ.G s *ᵥ θ.β0) =
      restr U θ.β0 ⬝ᵥ (θ.Gblk s U U *ᵥ restr U θ.β0) :=
    (quad_restr _ (θ.β0_zero_off hU)).symm
  rw [popr, hq, popg_eq_blk s θ hU, popH_eq]
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add]
  have e := Gblk_symm s θ U (restr U θ.β0) b
  rw [sqNorm_eq_dot, dotProduct_comm (θ.Gblk s U U *ᵥ restr U θ.β0) b]
  linear_combination s.α * e

/-- `E₀[r_U](b) = v(β₀) + ατ_x²‖b - β₀‖² + Q_U(b)` for `U ⊇ S₀` (`appC:eq:residual`). -/
lemma popr_eq_v (hn : 0 < n) {U : Finset (Fin p)} (hU : θ.supp ⊆ U) (b : U → ℝ) :
    s.popr θ U b = s.v θ.β0 + s.α * s.τx ^ 2 * sqNorm (b - restr U θ.β0) + θ.QU s U b := by
  have hb : ∀ j ∉ U, extZero b j = 0 := fun j hj ↦ extZero_of_not_mem b hj
  have h0 := θ.β0_zero_off hU
  have hd : ∀ j ∉ U, (extZero b - θ.β0) j = 0 := fun j hj ↦ by simp [hb j hj, h0 j hj]
  have hsq : sqNorm (extZero b - θ.β0) = sqNorm (b - restr U θ.β0) := by
    rw [← sqNorm_restr hd]
    congr 1; funext j; simp [restr, extZero_coe]
  have hQ : θ.Q s (extZero b) = θ.QU s U b := by
    rw [← θ.QU_restr s hU hb, restr_extZero]
  rw [← E0_r_U s θ hn, E0_r_eq s θ hn, hsq, hQ]

lemma extZero_pad {U : Finset (Fin p)} (hU : θ.supp ⊆ U) (b : θ.supp → ℝ) :
    extZero (pad U b) = extZero b := by
  funext j
  by_cases hj : j ∈ U
  · simp only [extZero, hj, dite_true, pad_apply]
  · have : j ∉ θ.supp := fun h ↦ hj (hU h)
    simp [extZero, hj, this]

lemma popr_pad (hn : 0 < n) {U : Finset (Fin p)} (hU : θ.supp ⊆ U) (b : θ.supp → ℝ) :
    s.popr θ U (pad U b) = s.popr θ θ.supp b := by
  rw [← E0_r_U s θ hn, ← E0_r_U s θ hn]
  simp only [Scales.r, s.resid_pad _ hU]

/-! ### Stationarity, `q⋆` and `d⋆` -/

/-- `E₀[r_{S₀}](β⋆) = 1 + αω‖β⋆‖² + q⋆`, with `E₀[r_{S₀}]` written as `popr`. -/
lemma popr_betaStar : s.popr θ θ.supp (s.betaStar θ) =
    1 + s.α * s.ω * sqNorm (s.betaStar θ) + s.qStar θ := by
  rw [popr_eq s θ (subset_refl _), qStar]; ring

lemma dStar_eq : s.dStar θ = s.α * s.ω
    + s.ω * (s.v (s.betaStar θ) - s.popr θ θ.supp (s.betaStar θ)) / s.v (s.betaStar θ)
    + s.v (s.betaStar θ) / (n * s.σ ^ 2 * s.τβ ^ 2) := by
  have e : (1 - s.α) * s.ω * sqNorm (s.betaStar θ) - s.qStar θ =
      s.v (s.betaStar θ) - s.popr θ θ.supp (s.betaStar θ) := by
    rw [popr_betaStar, Scales.v]; ring
  rw [dStar, e]

/-- Stationarity of `β⋆`: `∇E₀[J_{S₀}](β⋆) = 0`.

Status: proved. -/
theorem popGrad_betaStar (hn : 0 < n) : s.popGrad θ θ.supp (s.betaStar θ) = 0 := by
  have hdot : ∀ h, s.popGrad θ θ.supp (s.betaStar θ) ⬝ᵥ h = 0 := by
    intro h
    have hmin : IsLocalMin (fun t : ℝ ↦ s.popJ θ θ.supp (s.betaStar θ + t • h)) 0 :=
      Filter.Eventually.of_forall fun t ↦ by
        simpa using s.betaStar_min θ hn (s.betaStar θ + t • h)
    exact hmin.hasDerivAt_eq_zero (s.hasDerivAt_E0_J_line_zero θ hn θ.supp _ h)
  have := hdot (s.popGrad θ θ.supp (s.betaStar θ))
  rwa [← sqNorm_eq_dot, sqNorm_eq_zero_iff] at this

lemma extZero_resid_supp : extZero (restr θ.supp θ.β0 - s.α • s.betaStar θ) = -s.resStar θ := by
  have h0 := θ.β0_zero_off (subset_refl θ.supp)
  funext j
  by_cases hj : j ∈ θ.supp
  · simp [extZero, hj, restr, resStar]
  · simp [extZero, hj, resStar, h0 j hj]

lemma Gsupp_res (k : θ.supp) :
    (θ.Gblk s θ.supp θ.supp *ᵥ (restr θ.supp θ.β0 - s.α • s.betaStar θ)) k =
      -(θ.G s *ᵥ s.resStar θ) k := by
  rw [Truth.Gblk, submatrix_mulVec, extZero_resid_supp, mulVec_neg]; rfl

lemma G_resStar (i : Fin p) : (θ.G s *ᵥ s.resStar θ) i =
    s.α * (θ.G s *ᵥ extZero (s.betaStar θ)) i - (θ.G s *ᵥ θ.β0) i := by
  simp [resStar, mulVec_sub, mulVec_smul]

/-- `appC:lem:identities`(b): `αG_{S₀}(β_{0,S₀} - αβ⋆) = d⋆β⋆`; it uses only the stationarity
of `β⋆`.

Status: proved. -/
theorem identities_b (hn : 0 < n) :
    s.α • (θ.Gblk s θ.supp θ.supp *ᵥ (restr θ.supp θ.β0 - s.α • s.betaStar θ)) =
      s.dStar θ • s.betaStar θ := by
  have hg := s.popGrad_betaStar θ hn
  rw [dStar_eq]
  have hv := s.v_pos (s.betaStar θ)
  have hσ := s.σ_pos; have hτ := s.τβ_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  funext i
  have hi := congrFun hg i
  simp only [popGrad, popH_eq, popg_eq_blk s θ (subset_refl _), Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, add_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul,
    Pi.zero_apply] at hi ⊢
  field_simp at hi ⊢
  linear_combination (-1) * hi

/-! ### The gradient and the Hessian at `(β⋆, 0_A)` -/

lemma Gblk_mulVec_pad {U : Finset (Fin p)} (hU : θ.supp ⊆ U) (i : U) :
    (θ.Gblk s U U *ᵥ pad U (s.betaStar θ)) i = (θ.G s *ᵥ extZero (s.betaStar θ)) i := by
  rw [Truth.Gblk, submatrix_mulVec, extZero_pad θ hU]

lemma pad_betaStar_apply {U : Finset (Fin p)} (i : U) :
    pad U (s.betaStar θ) i =
      if h : (i : Fin p) ∈ θ.supp then s.betaStar θ ⟨i, h⟩ else 0 := by
  rw [pad_apply]; rfl

/-- `E₀[H_U](β⋆, 0_A) - E₀[g_U] = -(d⋆ - αω)(β⋆, 0_A) + α(0_{S₀}, L_A)/√n`. -/
lemma popw_pad (hn : 0 < n) {U : Finset (Fin p)} (hU : θ.supp ⊆ U) :
    s.popH θ U *ᵥ pad U (s.betaStar θ) - s.popg θ U =
      (-(s.dStar θ - s.α * s.ω)) • pad U (s.betaStar θ) + (s.α / √(n : ℝ)) • s.scoreVec θ U := by
  have hn' : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  funext i
  simp only [popH_eq, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Gblk_mulVec_pad s θ hU, popg_apply, scoreVec,
    pad_betaStar_apply]
  by_cases hi : (i : Fin p) ∈ θ.supp
  · have hbi := congrFun (s.identities_b θ hn) ⟨i, hi⟩
    simp only [Pi.smul_apply, smul_eq_mul, Gsupp_res, G_resStar] at hbi
    simp only [hi, dite_true, ite_true]
    linear_combination (-1) * hbi
  · simp only [hi, dite_false, ite_false, scoreBias_eq, G_resStar]
    field_simp
    ring

/-- The matrix identity of the proof of `appC:lem:identities`: for `U ⊇ S₀`, with
`b = (β⋆, 0_A)` and `L = (0_{S₀}, L_A)`,
`v(β⋆) ∇²E₀[J_U](b) = α²G_U + d⋆I + 2ωv⁻¹{ω + 2v/(nσ²τ_β²)} bbᵀ - 2αω(bLᵀ + Lbᵀ)/(√n v)`.

Status: proved. -/
theorem hess_pad_identity (hn : 0 < n) {U : Finset (Fin p)} (hU : θ.supp ⊆ U) :
    s.v (s.betaStar θ) • s.popHess θ U (pad U (s.betaStar θ)) =
      s.α ^ 2 • θ.Gblk s U U + s.dStar θ • (1 : Matrix U U ℝ)
        + (2 * s.ω / s.v (s.betaStar θ) * (s.ω + 2 * s.v (s.betaStar θ) /
            (n * s.σ ^ 2 * s.τβ ^ 2))) • vecMulVec (pad U (s.betaStar θ)) (pad U (s.betaStar θ))
        - (2 * s.α * s.ω / (√(n : ℝ) * s.v (s.betaStar θ))) •
            (vecMulVec (pad U (s.betaStar θ)) (s.scoreVec θ U)
              + vecMulVec (s.scoreVec θ U) (pad U (s.betaStar θ))) := by
  have hv := s.v_pos (s.betaStar θ)
  have hσ := s.σ_pos; have hτ := s.τβ_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  rw [popHess, popw_pad s θ hn hU, popr_pad s θ hn hU, s.v_pad hU, popH_eq, dStar_eq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The gradient at `(β⋆, 0_A)` for `U ⊇ S₀`: zero on `S₀`, and `αL_j/(√n v(β⋆))` for
`j ∈ A = U \ S₀`.

Status: proved. -/
theorem grad_pad (hn : 0 < n) {U : Finset (Fin p)} (hU : θ.supp ⊆ U) (i : U) :
    ((i : Fin p) ∈ θ.supp → s.popGrad θ U (pad U (s.betaStar θ)) i = 0) ∧
      ((i : Fin p) ∉ θ.supp → s.popGrad θ U (pad U (s.betaStar θ)) i =
        s.α / (√(n : ℝ) * s.v (s.betaStar θ)) * s.scoreBias θ i) := by
  have hv := s.v_pos (s.betaStar θ)
  have hσ := s.σ_pos; have hτ := s.τβ_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have e : s.popGrad θ U (pad U (s.betaStar θ)) i =
      (s.v (s.betaStar θ))⁻¹ * (s.ω * pad U (s.betaStar θ) i
        + (-(s.dStar θ - s.α * s.ω) * pad U (s.betaStar θ) i
          + s.α / √(n : ℝ) * s.scoreVec θ U i))
      - s.ω * s.popr θ θ.supp (s.betaStar θ) / s.v (s.betaStar θ) ^ 2 * pad U (s.betaStar θ) i
      + 1 / (n * s.σ ^ 2 * s.τβ ^ 2) * pad U (s.betaStar θ) i := by
    have := congrFun (popw_pad s θ hn hU) i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [popGrad, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_assoc,
      this, popr_pad s θ hn hU, s.v_pad hU]
  rw [e, dStar_eq, scoreVec, pad_betaStar_apply]
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · simp only [hi, dite_true, ite_true]
    field_simp
    ring
  · simp only [hi, dite_false, ite_false]
    field_simp
    ring

/-! ### The bilinear Hessian tensor -/

lemma popHess_transpose (U : Finset (Fin p)) (b : U → ℝ) :
    (s.popHess θ U b)ᵀ = s.popHess θ U b := by
  simp only [popHess, transpose_add, transpose_sub, transpose_smul, transpose_one,
    popH_transpose, transpose_vecMulVec]
  rw [add_comm (vecMulVec b _)]

/-- `D²E₀[J_U](b)[h, k] = hᵀ ∇²E₀[J_U](b) k`: the Hessian tensor is the bilinear form of
`popHess` (`appC:eq:hessian`).

Status: proved. -/
theorem iteratedFDeriv_two_popJ (hn : 0 < n) (U : Finset (Fin p)) (b h k : U → ℝ) :
    iteratedFDeriv ℝ 2 (s.popJ θ U) b ![h, k] = h ⬝ᵥ (s.popHess θ U b *ᵥ k) := by
  set L := fderiv ℝ (fderiv ℝ (s.popJ θ U)) b
  have e : ∀ x y, iteratedFDeriv ℝ 2 (s.popJ θ U) b ![x, y] = L x y := fun x y ↦ by
    rw [iteratedFDeriv_two_apply]; rfl
  have hsym : L h k = L k h := by
    rw [← e, ← e]
    have := iteratedFDeriv_symm (s.contDiff_popJ θ hn U) b ![k, h] (Equiv.swap 0 1)
    rw [← this]
    congr 1
    funext i; fin_cases i <;> rfl
  have hd : ∀ x, L x x = x ⬝ᵥ (s.popHess θ U b *ᵥ x) := fun x ↦
    (e x x).symm.trans (s.iteratedFDeriv_two_popJ_diag θ hn U b x)
  have hhk := hd (h + k)
  simp only [map_add, add_apply] at hhk
  rw [hd h, hd k, hsym] at hhk
  have hM := dot_mulVec_symm' (s.popHess_transpose θ U b) h k
  rw [e]
  simp only [mulVec_add, dotProduct_add, add_dotProduct] at hhk
  linarith

/-! ### Lemma `appC:lem:identities` -/

/-- `appC:lem:identities`(a): `E₀[r_{S₀}](β⋆) = 1 + αω‖β⋆‖² + q⋆
= v(β₀) + ατ_x²‖β⋆ - β_{0,S₀}‖² + Q_{S₀}(β⋆)`. Only `n ≥ 1` is used.

Status: proved. -/
theorem identities_a (hn : 0 < n) :
    s.E0 θ (fun D ↦ s.r D θ.supp (s.betaStar θ)) =
        1 + s.α * s.ω * sqNorm (s.betaStar θ) + s.qStar θ ∧
      s.E0 θ (fun D ↦ s.r D θ.supp (s.betaStar θ)) =
        s.v θ.β0 + s.α * s.τx ^ 2 * sqNorm (s.betaStar θ - restr θ.supp θ.β0)
          + θ.QU s θ.supp (s.betaStar θ) := by
  rw [E0_r_U s θ hn]
  exact ⟨s.popr_betaStar θ, s.popr_eq_v θ hn (subset_refl _) _⟩

lemma pad_self (b : θ.supp → ℝ) : pad θ.supp b = b := by
  funext j; rw [pad_apply, extZero_coe]

lemma scoreVec_supp : s.scoreVec θ θ.supp = 0 := by
  funext j; simp [scoreVec, j.2]

lemma pad_sub_restr {U : Finset (Fin p)} :
    pad U (s.betaStar θ) - restr U θ.β0 = pad U (s.betaStar θ - restr θ.supp θ.β0) := by
  have h0 := θ.β0_zero_off (subset_refl θ.supp)
  funext j
  simp only [Pi.sub_apply, pad_apply, extZero, restr]
  by_cases hj : (j : Fin p) ∈ θ.supp
  · simp [hj]
  · simp [hj, h0 _ hj]

/-- The two-sided Hessian bound at `(β⋆, 0_A)` for `U ∈ 𝒰`, from Theorem
`appC:thm:identification`.

Status: proved. -/
theorem hess_pad_bounds (hn : 0 < n) {sbar : ℕ} {B κ δ ε₀ r : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hr : s.RadiusCond B r) (hε : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r)
    {U : Finset (Fin p)} (hU : U ∈ θ.calU sbar) (h : U → ℝ) :
    s.lamD θ B κ δ r * sqNorm h ≤ h ⬝ᵥ (s.popHess θ U (pad U (s.betaStar θ)) *ᵥ h) ∧
      h ⬝ᵥ (s.popHess θ U (pad U (s.betaStar θ)) *ᵥ h) ≤ (s.lamPlus B κ - 1) * sqNorm h := by
  obtain ⟨⟨-, -, hdist, hDr⟩, ⟨-, hT⟩, -⟩ :=
    s.identification θ hn hB hκ hδ0 hδ hD1 hr hε hD2
  have hsub := (Truth.mem_calU.mp hU).1
  have hpad : √(sqNorm (pad U (s.betaStar θ) - restr U θ.β0)) ≤ r := by
    rw [pad_sub_restr s θ, sqNorm_pad hsub]
    linarith [hr.1]
  have := (hT U hU _ hpad).1 h
  rwa [s.iteratedFDeriv_two_popJ_diag θ hn] at this

/-- `appC:lem:identities`(c): `v(β⋆)∇²E₀[J_{S₀}](β⋆) = α²G_{S₀} + d⋆I
+ 2ωv(β⋆)⁻¹{ω + 2v(β⋆)/(nσ²τ_β²)}β⋆β⋆ᵀ` and `λ_D I ⪯ ∇²E₀[J_{S₀}](β⋆) ⪯ (λ_+ - 1)I`.

Status: proved. -/
theorem identities_c (hn : 0 < n) {sbar : ℕ} {B κ δ ε₀ r : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hr : s.RadiusCond B r) (hε : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r) :
    s.v (s.betaStar θ) • s.popHess θ θ.supp (s.betaStar θ) =
        s.α ^ 2 • θ.Gblk s θ.supp θ.supp + s.dStar θ • (1 : Matrix θ.supp θ.supp ℝ)
          + (2 * s.ω / s.v (s.betaStar θ) * (s.ω + 2 * s.v (s.betaStar θ) /
              (n * s.σ ^ 2 * s.τβ ^ 2))) • vecMulVec (s.betaStar θ) (s.betaStar θ) ∧
      ∀ h, s.lamD θ B κ δ r * sqNorm h ≤ h ⬝ᵥ (s.popHess θ θ.supp (s.betaStar θ) *ᵥ h) ∧
        h ⬝ᵥ (s.popHess θ θ.supp (s.betaStar θ) *ᵥ h) ≤ (s.lamPlus B κ - 1) * sqNorm h := by
  have hS : θ.supp ∈ θ.calU sbar := Truth.mem_calU.mpr ⟨subset_refl _, by simp⟩
  refine ⟨?_, fun h ↦ ?_⟩
  · have := s.hess_pad_identity θ hn (subset_refl θ.supp)
    rw [pad_self, scoreVec_supp] at this
    simpa using this
  · have := s.hess_pad_bounds θ hn hB hκ hδ0 hδ hD1 hr hε hD2 hS h
    rwa [pad_self] at this

/-- The `S₀S₀` entries of `∇²E₀[J_U](β⋆, 0_A)` are those of `∇²E₀[J_{S₀}](β⋆)`, for
`U ⊇ S₀`. -/
lemma hess_pad_supp (hn : 0 < n) {U : Finset (Fin p)} (hU : θ.supp ⊆ U) (i j : U)
    (hi : (i : Fin p) ∈ θ.supp) (hj : (j : Fin p) ∈ θ.supp) :
    s.popHess θ U (pad U (s.betaStar θ)) i j =
      s.popHess θ θ.supp (s.betaStar θ) ⟨i, hi⟩ ⟨j, hj⟩ := by
  have hv := s.v_pos (s.betaStar θ)
  have M := congrFun (congrFun (s.hess_pad_identity θ hn hU) i) j
  have M0 := congrFun (congrFun (s.hess_pad_identity θ hn (subset_refl θ.supp))
    ⟨i, hi⟩) ⟨j, hj⟩
  rw [pad_self, scoreVec_supp] at M0
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.zero_apply, smul_eq_mul, scoreVec, pad_betaStar_apply, hi, hj,
    dite_true, ite_true, Truth.Gblk, submatrix_apply] at M M0
  refine mul_left_cancel₀ hv.ne' ?_
  rw [M, M0]
  by_cases hij : i = j
  · subst hij; simp only [one_apply_eq]
  · have hij' : (⟨i, hi⟩ : θ.supp) ≠ ⟨j, hj⟩ := fun h ↦
      hij (Subtype.ext (congrArg (fun x : θ.supp ↦ (x : Fin p)) h))
    rw [one_apply_ne hij, one_apply_ne hij']

/-- `appC:lem:identities`(d). Let `U = S₀ ∪ A ∈ 𝒰` and `b = (β⋆, 0_A)` (`pad U β⋆`). Then
`∇_{S₀}E₀[J_U](b) = 0`, `∇_A E₀[J_U](b) = αL_A/(√n v(β⋆))`, the `S₀S₀` block of
`∇²E₀[J_U](b)` is `∇²E₀[J_{S₀}](β⋆)`, its `AS₀` block is
`α²G_{A,S₀}/v(β⋆) - 2αω L_A β⋆ᵀ/(√n v(β⋆)²)`, its `AA` block is `(α²G_{AA} + d⋆I)/v(β⋆)`
(all entrywise; `A = U \ S₀` is the set of indices of `U` outside `S₀`), the full Hessian
satisfies the matrix identity of the proof (`hess_pad_identity`, with `L = (0_{S₀}, L_A)`
as `scoreVec`), and `λ_D I ⪯ ∇²E₀[J_U](b) ⪯ (λ_+ - 1)I`. The paper assumes `A ⊆ S₀ᶜ` nonempty;
neither is needed.

Status: proved. -/
theorem identities_d (hn : 0 < n) {sbar : ℕ} {B κ δ ε₀ r : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hr : s.RadiusCond B r) (hε : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r)
    (A : Finset (Fin p)) (hUA : θ.supp ∪ A ∈ θ.calU sbar) :
    (∀ i : (θ.supp ∪ A : Finset (Fin p)), (i : Fin p) ∈ θ.supp →
      s.popGrad θ _ (pad _ (s.betaStar θ)) i = 0) ∧
    (∀ i : (θ.supp ∪ A : Finset (Fin p)), (i : Fin p) ∉ θ.supp →
      s.popGrad θ _ (pad _ (s.betaStar θ)) i =
        s.α / (√(n : ℝ) * s.v (s.betaStar θ)) * s.scoreBias θ i) ∧
    (∀ i j : (θ.supp ∪ A : Finset (Fin p)), ∀ (hi : (i : Fin p) ∈ θ.supp)
      (hj : (j : Fin p) ∈ θ.supp), s.popHess θ _ (pad _ (s.betaStar θ)) i j =
        s.popHess θ θ.supp (s.betaStar θ) ⟨i, hi⟩ ⟨j, hj⟩) ∧
    (∀ i j : (θ.supp ∪ A : Finset (Fin p)), ∀ (_ : (i : Fin p) ∉ θ.supp)
      (hj : (j : Fin p) ∈ θ.supp), s.popHess θ _ (pad _ (s.betaStar θ)) i j =
        s.α ^ 2 * θ.G s i j / s.v (s.betaStar θ) - 2 * s.α * s.ω * s.scoreBias θ i *
          s.betaStar θ ⟨j, hj⟩ / (√(n : ℝ) * s.v (s.betaStar θ) ^ 2)) ∧
    (∀ i j : (θ.supp ∪ A : Finset (Fin p)), (i : Fin p) ∉ θ.supp → (j : Fin p) ∉ θ.supp →
      s.popHess θ _ (pad _ (s.betaStar θ)) i j =
        (s.α ^ 2 * θ.G s i j + s.dStar θ * (1 : Matrix (θ.supp ∪ A : Finset (Fin p))
          (θ.supp ∪ A : Finset (Fin p)) ℝ) i j) / s.v (s.betaStar θ)) ∧
    (s.v (s.betaStar θ) • s.popHess θ _ (pad (θ.supp ∪ A) (s.betaStar θ)) =
      s.α ^ 2 • θ.Gblk s _ _ + s.dStar θ • (1 : Matrix (θ.supp ∪ A : Finset (Fin p))
          (θ.supp ∪ A : Finset (Fin p)) ℝ)
        + (2 * s.ω / s.v (s.betaStar θ) * (s.ω + 2 * s.v (s.betaStar θ) /
            (n * s.σ ^ 2 * s.τβ ^ 2))) • vecMulVec (pad _ (s.betaStar θ)) (pad _ (s.betaStar θ))
        - (2 * s.α * s.ω / (√(n : ℝ) * s.v (s.betaStar θ))) •
            (vecMulVec (pad _ (s.betaStar θ)) (s.scoreVec θ _)
              + vecMulVec (s.scoreVec θ _) (pad _ (s.betaStar θ)))) ∧
    (∀ h, s.lamD θ B κ δ r * sqNorm h ≤
        h ⬝ᵥ (s.popHess θ (θ.supp ∪ A) (pad _ (s.betaStar θ)) *ᵥ h) ∧
      h ⬝ᵥ (s.popHess θ (θ.supp ∪ A) (pad _ (s.betaStar θ)) *ᵥ h) ≤
        (s.lamPlus B κ - 1) * sqNorm h) := by
  have hU : θ.supp ⊆ θ.supp ∪ A := Finset.subset_union_left
  have hv := s.v_pos (s.betaStar θ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have hM : ∀ i j, s.v (s.betaStar θ) * s.popHess θ _ (pad (θ.supp ∪ A) (s.betaStar θ)) i j =
      _ := fun i j ↦ congrFun (congrFun (s.hess_pad_identity θ hn hU) i) j
  refine ⟨fun i hi ↦ (s.grad_pad θ hn hU i).1 hi, fun i hi ↦ (s.grad_pad θ hn hU i).2 hi,
    fun i j hi hj ↦ s.hess_pad_supp θ hn hU i j hi hj, fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_,
    s.hess_pad_identity θ hn hU, s.hess_pad_bounds θ hn hB hκ hδ0 hδ hD1 hr hε hD2 hUA⟩
  · have M := hM i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, scoreVec, pad_betaStar_apply, hi, hj, dite_true, dite_false, ite_true,
      ite_false, Truth.Gblk, submatrix_apply, one_apply_ne (fun h : i = j ↦ hi (h ▸ hj))] at M
    refine mul_left_cancel₀ hv.ne' ?_
    rw [M]
    field_simp
    ring
  · have M := hM i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, scoreVec, pad_betaStar_apply, hi, hj, dite_false, ite_false,
      Truth.Gblk, submatrix_apply] at M
    refine mul_left_cancel₀ hv.ne' ?_
    rw [M]
    field_simp
    ring

/-! ### Lemma `appC:lem:varcurv` -/

/-- The scalar bound of the proof of `appC:lem:varcurv`: under C1, D1 on `U ⊇ S₀`, `δ ≥ 0` and the
first inequality of D3, `ω{E₀[r_U](b)/v(b) - 1} ≤ (1 - ε₀)ατ_x² - α²δ` for `‖b - β₀‖ ≤ r₃`. -/
lemma varcurv_scalar (hn : 0 < n) {B κ δ ε₀ r₃ : ℝ} (hB : √(sqNorm θ.β0) ≤ B) (hδ0 : 0 ≤ δ)
    {U : Finset (Fin p)} (hU : θ.supp ⊆ U)
    (hD1 : ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hD3 : s.ω * ((√(θ.eD s δ) + s.α * √(κ + δ) * r₃) ^ 2 + s.α * s.τx ^ 2 * r₃ ^ 2
      + 2 * s.ω * B * r₃) + s.α ^ 2 * δ ≤ (1 - ε₀) * (s.α * s.τx ^ 2))
    {b : U → ℝ} (hb : √(sqNorm (b - restr U θ.β0)) ≤ r₃) :
    s.ω * (s.popr θ U b / s.v b - 1) ≤ (1 - ε₀) * (s.α * s.τx ^ 2) - s.α ^ 2 * δ := by
  have hω := s.ω_pos
  have hα := s.α_pos
  have hv1 := s.one_le_v b
  set e := b - restr U θ.β0 with he
  set d := √(sqNorm e)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hB
  have hdd : sqNorm e = d ^ 2 := (Real.sq_sqrt (sqNorm_nonneg e)).symm
  have hpr := s.popr_eq_v θ hn hU b
  have hQ := (θ.QU_le s hU hD1 hδ0 b).2
  have hQ1 := (θ.QU_le s hU hD1 hδ0 b).1
  have hQ2 : (√(θ.eD s δ) + s.α * √(κ + δ) * d) ^ 2 ≤
      (√(θ.eD s δ) + s.α * √(κ + δ) * r₃) ^ 2 := by
    have : s.α * √(κ + δ) * d ≤ s.α * √(κ + δ) * r₃ :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  -- `v(β₀) - v(b) ≤ 2ωB‖b - β₀‖`
  have hb0 : sqNorm (restr U θ.β0) = sqNorm θ.β0 := sqNorm_restr (θ.β0_zero_off hU)
  have hbe : b = restr U θ.β0 + e := by rw [he]; abel
  have hsq : sqNorm b = sqNorm (restr U θ.β0) + 2 * (restr U θ.β0 ⬝ᵥ e) + sqNorm e := by
    rw [hbe]; simpa using sqNorm_add_smul (restr U θ.β0) e 1
  have hcs : |restr U θ.β0 ⬝ᵥ e| ≤ B * d := by
    refine (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right ?_ hd0)
    rw [hb0]; exact hB
  have hvd : s.v θ.β0 - s.v b ≤ 2 * s.ω * B * d := by
    unfold Scales.v
    rw [hsq, hb0]
    nlinarith [neg_abs_le (restr U θ.β0 ⬝ᵥ e), sqNorm_nonneg e]
  set R := (√(θ.eD s δ) + s.α * √(κ + δ) * r₃) ^ 2 + s.α * s.τx ^ 2 * r₃ ^ 2
    + 2 * s.ω * B * r₃
  have hr3 : 0 ≤ r₃ := hd0.trans hb
  have hR0 : 0 ≤ R := by positivity
  have hd2 : d ^ 2 ≤ r₃ ^ 2 := pow_le_pow_left₀ hd0 hb 2
  have hdiff : s.popr θ U b - s.v b ≤ R := by
    have h1 : s.α * s.τx ^ 2 * d ^ 2 ≤ s.α * s.τx ^ 2 * r₃ ^ 2 :=
      mul_le_mul_of_nonneg_left hd2 (by positivity)
    have h2 : 2 * s.ω * B * d ≤ 2 * s.ω * B * r₃ :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    rw [hpr, hdd]
    nlinarith [mul_nonneg hδ0 (sqNorm_nonneg (restr U θ.β0 - s.α • b))]
  have hratio : s.popr θ U b / s.v b - 1 ≤ R := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hratio hω.le]

/-- `appC:lem:varcurv` (Variance-adjusted curvature), first claim, at a fixed `n ≥ 1`: under C1,
D1 on `U ∈ 𝒰` (with `δ ≥ 0`) and D3, for `‖b - β_{0,U}‖ ≤ r₃`,
`α²(G_U + τ_z²I) + ω{1 - E₀[r_U](b)/v(b)}I ⪰ ε₀ατ_x²I`.

Status: proved. -/
theorem varcurv (hn : 0 < n) {sbar : ℕ} {B κ δ ε₀ r r₃ : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    (hδ0 : 0 ≤ δ)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hD3 : s.D3 θ B κ ε₀ δ r r₃) {U : Finset (Fin p)} (hU : U ∈ θ.calU sbar) {b : U → ℝ}
    (hb : √(sqNorm (b - restr U θ.β0)) ≤ r₃) (h : U → ℝ) :
    ε₀ * (s.α * s.τx ^ 2) * sqNorm h ≤
      h ⬝ᵥ ((s.α ^ 2 • (θ.Gblk s U U + s.τz ^ 2 • (1 : Matrix U U ℝ))
        + (s.ω * (1 - s.E0 θ (fun D ↦ s.r D U b) / s.v b)) • (1 : Matrix U U ℝ)) *ᵥ h) := by
  have hsub := (Truth.mem_calU.mp hU).1
  have hsc := s.varcurv_scalar θ hn hB hδ0 hsub (hD1 U hU) hD3.1 hb
  have hA := (θ.AU_quad_bounds s (hD1 U hU) h).1
  rw [Truth.AU, dot_sub_smul_one] at hA
  rw [E0_r_U s θ hn]
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    ← sqNorm_eq_dot]
  have hid := s.identities.1
  have hh := sqNorm_nonneg h
  nlinarith [mul_le_mul_of_nonneg_right hsc hh]

/-- `appC:lem:varcurv`, second claim, at a fixed `n ≥ 1`: under C1, D1, D2 and D3 the bound holds
at `b = β⋆`, `U = S₀`, and
`α²(τ_x² - δ_D) + αω + ω{(1 - α)ω‖β⋆‖² - q⋆}/v(β⋆) ≥ ε₀ατ_x²`,
`(1 + αω‖β⋆‖² + q⋆)/v(β⋆) ≤ 1 + {(1 - ε₀)ατ_x² - α²δ_D}/ω`.

Status: proved. -/
theorem varcurv_star (hn : 0 < n) {sbar : ℕ} {B κ δ ε₀ r r₃ : ℝ} (hB : √(sqNorm θ.β0) ≤ B)
    (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hr : s.RadiusCond B r) (hε : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r) (hD3 : s.D3 θ B κ ε₀ δ r r₃) :
    (∀ h : θ.supp → ℝ, ε₀ * (s.α * s.τx ^ 2) * sqNorm h ≤
      h ⬝ᵥ ((s.α ^ 2 • (θ.Gblk s θ.supp θ.supp + s.τz ^ 2 • (1 : Matrix θ.supp θ.supp ℝ))
        + (s.ω * (1 - s.E0 θ (fun D ↦ s.r D θ.supp (s.betaStar θ)) / s.v (s.betaStar θ)))
          • (1 : Matrix θ.supp θ.supp ℝ)) *ᵥ h)) ∧
    ε₀ * (s.α * s.τx ^ 2) ≤ s.α ^ 2 * (s.τx ^ 2 - δ) + s.α * s.ω
      + s.ω * ((1 - s.α) * s.ω * sqNorm (s.betaStar θ) - s.qStar θ) / s.v (s.betaStar θ) ∧
    (1 + s.α * s.ω * sqNorm (s.betaStar θ) + s.qStar θ) / s.v (s.betaStar θ) ≤
      1 + ((1 - ε₀) * (s.α * s.τx ^ 2) - s.α ^ 2 * δ) / s.ω := by
  obtain ⟨⟨-, -, hdist, -⟩, -, -⟩ := s.identification θ hn hB hκ hδ0 hδ hD1 hr hε hD2
  have hS : θ.supp ∈ θ.calU sbar := Truth.mem_calU.mpr ⟨subset_refl _, by simp⟩
  have h0 : 0 ≤ s.hD θ B κ δ r := (Real.sqrt_nonneg _).trans hdist
  have hb : √(sqNorm (s.betaStar θ - restr θ.supp θ.β0)) ≤ r₃ := by linarith [hD3.2]
  have hsc := s.varcurv_scalar θ hn hB hδ0 (subset_refl _) (hD1 _ hS) hD3.1 hb
  rw [popr_betaStar] at hsc
  have hω := s.ω_pos
  have hv := s.v_pos (s.betaStar θ)
  refine ⟨s.varcurv θ hn hB hδ0 hD1 hD3 hS hb, ?_, ?_⟩
  · have e : s.ω * ((1 - s.α) * s.ω * sqNorm (s.betaStar θ) - s.qStar θ) / s.v (s.betaStar θ)
        = -(s.ω * ((1 + s.α * s.ω * sqNorm (s.betaStar θ) + s.qStar θ) / s.v (s.betaStar θ)
          - 1)) := by
      field_simp
      unfold Scales.v
      ring
    obtain ⟨h1, h2, -⟩ := s.identities
    rw [e]
    nlinarith
  · have : (1 + s.α * s.ω * sqNorm (s.betaStar θ) + s.qStar θ) / s.v (s.betaStar θ) - 1 ≤
        ((1 - ε₀) * (s.α * s.τx ^ 2) - s.α ^ 2 * δ) / s.ω := by
      rw [le_div_iff₀ hω]; linarith
    linarith

end Scales

/-! ### Condition E1 -/

namespace Problem

variable (P : Problem) (s : Scales)

/-- Condition E1 (Section 3), with a constant `C_F` fixed in advance: for all large `n`,
`L_j² ≤ C_F log{e(p - |S₀|)}` for every `j ∉ S₀`. -/
def E1 (CF : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ j ∉ (P.θ n).supp,
    s.scoreBias (P.θ n) j ^ 2 ≤ CF * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))

end Problem

end BayesEIVR
