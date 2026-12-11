import BayesEIVR.AppE.DecompAux2

/-!
# The Gaussian part of the true-model fit: the score identity

Paper: Appendix E, Lemma `appE:lem:decomp`(a) and the first paragraph of its proof:
`αZ_{S₀}β⋆ - Y = σ𝐞`, `H_{S₀}β⋆ - g_{S₀} = αZ_{S₀}ᵀ𝐞/(nσ)`, `n r_{S₀}(β⋆) = ‖𝐞‖²`,
`‖𝐞‖² = ‖e⋆‖² - 2n^{1/2}z_e + nq⋆`, and the identity
`v(β⋆) n^{1/2} ∇J_{S₀}(β⋆) = ξ^G + ℓ_e β⋆ + ατ_z r⋆^{1/2} δ_e 𝐚` (`decomp_a`).

Departure: the paper subtracts the mean `E₀[v(β⋆)∇J_{S₀}(β⋆)] = 0`; here the same cancellation is
done with the explicit stationarity `∇E₀[J_{S₀}](β⋆) = 0` (`popGrad_betaStar`), so no expectation
is computed. The identity is stated for `n ≥ 1` (for `n = 0` the factor `n^{1/2}` is `0`).

Status: proved.
-/

open MeasureTheory Matrix

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- `Y = X_{0,S₀}β_{0,S₀} + σε`. -/
lemma data_Y_supp (ω : Noise n p) (i : Fin n) :
    (s.data θ ω).Y i = ∑ j : θ.supp, θ.X0 i j * θ.β0 j + s.σ * ω.1 i := by
  simp only [data, mulVec, dotProduct]
  rw [sum_subtype_of_zero (U := θ.supp) (fun j ↦ θ.X0 i j * θ.β0 j)
    (fun j hj ↦ by simp [θ.β0_eq_zero_of_not_mem hj])]

/-- `Y - αZ_{S₀}β⋆ = -σ𝐞`. -/
lemma resid_betaStar (ω : Noise n p) :
    s.resid (s.data θ ω) θ.supp (s.betaStar θ) = -s.σ • s.ebold θ ω := by
  have hσ := s.σ_pos.ne'
  funext i
  simp only [resid, data_Y_supp, Pi.smul_apply, smul_eq_mul, ebold, Pi.sub_apply,
    eStar, decM]
  simp only [data]
  have e1 : ∑ j : θ.supp, (θ.X0 i j + s.τz * s.σ * ω.2 i j) * s.betaStar θ j =
      ∑ j : θ.supp, θ.X0 i j * s.betaStar θ j +
        s.τz * s.σ * ∑ j : θ.supp, ω.2 i j * s.betaStar θ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have e2 : ∑ j : θ.supp, θ.X0 i j * (θ.β0 j - s.α * s.betaStar θ j) =
      ∑ j : θ.supp, θ.X0 i j * θ.β0 j - s.α * ∑ j : θ.supp, θ.X0 i j * s.betaStar θ j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [e1, e2]
  field_simp
  ring

/-- `r_{S₀}(β⋆) = ‖𝐞‖²/n`. -/
lemma r_betaStar (ω : Noise n p) :
    s.r (s.data θ ω) θ.supp (s.betaStar θ) = sqNorm (s.ebold θ ω) / n := by
  have hσ := s.σ_pos.ne'
  rw [r, resid_betaStar, sqNorm_smul]
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  · field_simp

/-- `H_{S₀}β⋆ - g_{S₀} = αZ_{S₀}ᵀ𝐞/(nσ)`. -/
lemma HG_betaStar (ω : Noise n p) :
    s.H (s.data θ ω) θ.supp *ᵥ s.betaStar θ - s.g (s.data θ ω) θ.supp =
      (s.α / (n * s.σ)) • ((s.data θ ω).ZS θ.supp)ᵀ *ᵥ s.ebold θ ω := by
  have hσ := s.σ_pos.ne'
  set D := s.data θ ω
  have hR : s.α • (D.ZS θ.supp *ᵥ s.betaStar θ) = D.Y + s.σ • s.ebold θ ω := by
    have h := s.resid_betaStar θ ω
    rw [resid_eq] at h
    funext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hi ⊢
    linarith
  have hH : s.H D θ.supp *ᵥ s.betaStar θ =
      (s.α / (n * s.σ ^ 2)) • ((D.ZS θ.supp)ᵀ *ᵥ (s.α • (D.ZS θ.supp *ᵥ s.betaStar θ))) := by
    rw [H, smul_mulVec, ← mulVec_mulVec, mulVec_smul, smul_smul]
    congr 1; ring
  rw [hH, hR, g, mulVec_add, mulVec_smul]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  · field_simp
    ring

/-- `(Ẽᵀ𝐞) = ‖𝐞‖ 𝐚` (also when `𝐞 = 0`). -/
lemma Etil_ebold (ω : Noise n p) :
    (s.Etil θ ω)ᵀ *ᵥ s.ebold θ ω = √(sqNorm (s.ebold θ ω)) • s.abold θ ω := by
  rw [abold, smul_smul]
  by_cases h : √(sqNorm (s.ebold θ ω)) = 0
  · have h0 : s.ebold θ ω = 0 := by
      rw [Real.sqrt_eq_zero (sqNorm_nonneg _), sqNorm_eq_zero_iff] at h; exact h
    simp [h0]
  · rw [mul_inv_cancel₀ h, one_smul]

/-- `α(Z_{S₀}ᵀ𝐞)_k = α(X_{0,S₀}ᵀe⋆)_k - α(X_{0,S₀}ᵀ decM)_k + ατ_zσ‖𝐞‖𝐚_k
+ αωσ(1+αω‖β⋆‖²)⁻¹(‖e⋆‖² - e⋆ᵀdecM)β⋆_k`. -/
lemma ZSt_ebold (ω : Noise n p) (k : θ.supp) :
    s.α * (((s.data θ ω).ZS θ.supp)ᵀ *ᵥ s.ebold θ ω) k =
      s.α * decXt θ (s.eStar θ ω) k - s.α * decXt θ (s.decM θ) k
        + s.α * s.τz * s.σ * √(sqNorm (s.ebold θ ω)) * s.abold θ ω k
        + s.α * s.ω * s.σ / s.decVar θ *
          (sqNorm (s.eStar θ ω) - s.eStar θ ω ⬝ᵥ s.decM θ) * s.betaStar θ k := by
  have hc := (s.decVar_pos θ).ne'
  have hid := s.identities.2.1
  have hE := congrFun (s.Etil_ebold θ ω) k
  simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul, Etil] at hE
  have hsplit : ∀ i, ω.2 i k * s.ebold θ ω i =
      (ω.2 i k - s.α * s.τz / s.decVar θ * s.eStar θ ω i * s.betaStar θ k) * s.ebold θ ω i
        + s.α * s.τz / s.decVar θ * s.betaStar θ k * (s.eStar θ ω i * s.ebold θ ω i) := by
    intro i; ring
  have hEsum : ∑ i, ω.2 i k * s.ebold θ ω i =
      √(sqNorm (s.ebold θ ω)) * s.abold θ ω k + s.α * s.τz / s.decVar θ * s.betaStar θ k *
        (sqNorm (s.eStar θ ω) - s.eStar θ ω ⬝ᵥ s.decM θ) := by
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, hE, ← Finset.mul_sum]
    congr 2
    simp only [ebold, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sqNorm, dotProduct, sq]
  have hX : ∑ i, θ.X0 i k * s.ebold θ ω i =
      decXt θ (s.eStar θ ω) k - decXt θ (s.decM θ) k := by
    simp only [decXt, ebold, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  simp only [mulVec, dotProduct, transpose_apply, Data.ZS, data]
  have e : ∑ i, (θ.X0 i k + s.τz * s.σ * ω.2 i k) * s.ebold θ ω i =
      ∑ i, θ.X0 i k * s.ebold θ ω i + s.τz * s.σ * ∑ i, ω.2 i k * s.ebold θ ω i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [e, hX, hEsum]
  simp only [dotProduct]
  field_simp
  linear_combination (s.σ * s.betaStar θ k *
    (sqNorm (s.eStar θ ω) - ∑ x, s.eStar θ ω x * s.decM θ x)) * hid

/-- `X_{0,S₀}ᵀ decM = nσ G_{S₀}(β_{0,S₀} - αβ⋆)`. -/
lemma decXt_decM (hn : 0 < n) (k : θ.supp) :
    decXt θ (s.decM θ) k =
      n * s.σ * (θ.Gblk s θ.supp θ.supp *ᵥ (restr θ.supp θ.β0 - s.α • s.betaStar θ)) k := by
  have hσ := s.σ_pos.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have lhs : decXt θ (s.decM θ) k = ∑ i, ∑ j : θ.supp,
      θ.X0 i k * θ.X0 i j * (θ.β0 j - s.α * s.betaStar θ j) / s.σ := by
    simp only [decXt, decM]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have rhs : (θ.Gblk s θ.supp θ.supp *ᵥ (restr θ.supp θ.β0 - s.α • s.betaStar θ)) k =
      ∑ j : θ.supp, 1 / (n * s.σ ^ 2) * (∑ i, θ.X0 i k * θ.X0 i j) *
        (θ.β0 j - s.α * s.betaStar θ j) := by
    simp only [mulVec, dotProduct, Truth.Gblk, submatrix_apply, G_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, restr]
  rw [lhs, rhs, Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp

/-- `‖decM‖² = n q⋆`. -/
lemma sqNorm_decM (hn : 0 < n) : sqNorm (s.decM θ) = n * s.qStar θ := by
  have hσ := s.σ_pos.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set x := restr θ.supp θ.β0 - s.α • s.betaStar θ
  have hq : s.qStar θ = sqNorm (θ.X0 *ᵥ extZero x) / (n * s.σ ^ 2) := by
    rw [qStar, ← Truth.dot_G_eq, extZero_dotProduct]
    congr 1
    funext j
    rw [Truth.Gblk, submatrix_mulVec]
    rfl
  have hM : s.decM θ = (1 / s.σ) • (θ.X0 *ᵥ extZero x) := by
    funext i
    simp only [decM, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    rw [sum_mul_extZero]
    simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, restr]
    ring
  rw [hq, hM, sqNorm_smul]
  field_simp

lemma qStar_nonneg_of_pos (hn : 0 < n) : 0 ≤ s.qStar θ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := s.sqNorm_decM θ hn
  have : 0 ≤ (n : ℝ) * s.qStar θ := h ▸ sqNorm_nonneg _
  by_contra h
  push Not at h
  have := mul_neg_of_pos_of_neg hn' h
  linarith

lemma one_le_rStar (hn : 0 < n) : 1 ≤ s.rStar θ := by
  have := s.qStar_nonneg_of_pos θ hn
  have := s.one_le_decVar θ
  rw [rStar]; linarith

/-- `‖𝐞‖² = ‖e⋆‖² - 2n^{1/2}z_e + nq⋆`. -/
lemma sqNorm_ebold (hn : 0 < n) (ω : Noise n p) :
    sqNorm (s.ebold θ ω) = sqNorm (s.eStar θ ω) - 2 * √(n : ℝ) * s.zE θ ω + n * s.qStar θ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  rw [ebold, sqNorm_sub, ← s.sqNorm_decM θ hn, zE, dotProduct_comm]
  field_simp

/-- `‖𝐞‖² = n r⋆ + n^{1/2}(χ_e - 2z_e)`. -/
lemma sqNorm_ebold' (hn : 0 < n) (ω : Noise n p) :
    sqNorm (s.ebold θ ω) = n * s.rStar θ + √(n : ℝ) * (s.chiE θ ω - 2 * s.zE θ ω) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  rw [s.sqNorm_ebold θ hn, chiE, rStar, mul_sub, mul_div_cancel₀ _ hs]
  ring

/-- `‖𝐞‖ = (n r⋆)^{1/2}(1 + δ_e)`. -/
lemma sqrt_sqNorm_ebold (hn : 0 < n) (ω : Noise n p) :
    √(sqNorm (s.ebold θ ω)) = √(n : ℝ) * √(s.rStar θ) * (1 + s.deltaE θ ω) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < s.rStar θ := lt_of_lt_of_le one_pos (s.one_le_rStar θ hn)
  have hs : 0 < √(n * s.rStar θ) := Real.sqrt_pos.2 (by positivity)
  rw [deltaE, add_sub_cancel, ← Real.sqrt_mul hn'.le, mul_div_cancel₀ _ hs.ne']

/-- `E₀[H_{S₀}]β⋆ - E₀[g_{S₀}] = -αG_{S₀}(β_{0,S₀} - αβ⋆) + αωβ⋆`. -/
lemma PHG_betaStar :
    s.popH θ θ.supp *ᵥ s.betaStar θ - s.popg θ θ.supp =
      -s.α • (θ.Gblk s θ.supp θ.supp *ᵥ (restr θ.supp θ.β0 - s.α • s.betaStar θ))
        + (s.α * s.ω) • s.betaStar θ := by
  rw [popH_eq, popg_eq_blk s θ (subset_refl _)]
  simp only [add_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul]
  module

/-- The stationarity of `β⋆` in the form `v(β⋆)∇J_{S₀}(β⋆) = (H_{S₀}β⋆ - g_{S₀})
- (E₀[H_{S₀}]β⋆ - E₀[g_{S₀}]) + ω{E₀[r_{S₀}](β⋆) - r_{S₀}(β⋆)}β⋆/v(β⋆)`. -/
lemma v_grad_betaStar (hn : 0 < n) (D : Data n p) :
    s.v (s.betaStar θ) • s.grad D θ.supp (s.betaStar θ) =
      (s.H D θ.supp *ᵥ s.betaStar θ - s.g D θ.supp)
        - (s.popH θ θ.supp *ᵥ s.betaStar θ - s.popg θ θ.supp)
        + (s.ω * (s.popr θ θ.supp (s.betaStar θ) - s.r D θ.supp (s.betaStar θ)) /
            s.v (s.betaStar θ)) • s.betaStar θ := by
  have hv := (s.v_pos (s.betaStar θ)).ne'
  have hP := s.popGrad_betaStar θ hn
  funext k
  have hk := congrFun hP k
  simp only [popGrad, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at hk
  simp only [grad, κ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (norm := skip) s.v (s.betaStar θ) * hk
  field_simp
  ring

/-- Lemma `appE:lem:decomp`(a): for every noise value,
`v(β⋆) n^{1/2} ∇J_{S₀}(β⋆) = ξ^G + ℓ_e β⋆ + ατ_z r⋆^{1/2} δ_e 𝐚`.

Status: proved. -/
theorem decomp_a (hn : 0 < n) (ω : Noise n p) :
    (s.v (s.betaStar θ) * √(n : ℝ)) • s.grad (s.data θ ω) θ.supp (s.betaStar θ) =
      s.xiG θ ω + s.ellE θ ω • s.betaStar θ
        + (s.α * s.τz * √(s.rStar θ) * s.deltaE θ ω) • s.abold θ ω := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have htt : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt hn'.le).symm
  have hσ := s.σ_pos.ne'
  have hv := (s.v_pos (s.betaStar θ)).ne'
  have hc := (s.decVar_pos θ).ne'
  rw [mul_comm, ← smul_smul, s.v_grad_betaStar θ hn, PHG_betaStar, HG_betaStar,
    popr_betaStar, r_betaStar]
  funext k
  have hZ := s.ZSt_ebold θ ω k
  have hX := s.decXt_decM θ hn k
  have hE := s.sqrt_sqNorm_ebold θ hn ω
  have hE2 := s.sqNorm_ebold θ hn ω
  have hzd : s.eStar θ ω ⬝ᵥ s.decM θ = √(n : ℝ) * s.zE θ ω := by
    rw [zE, dotProduct_comm]; field_simp
  have hchi : sqNorm (s.eStar θ ω) = √(n : ℝ) * s.chiE θ ω + n * s.decVar θ := by
    rw [chiE]; field_simp; ring
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, xiG, ellE]
  rw [hzd, hX, hchi] at hZ
  rw [hE2, hchi]
  set t := √(n : ℝ)
  set A := ((s.data θ ω).ZS θ.supp)ᵀ *ᵥ s.ebold θ ω
  set GG := (θ.Gblk s θ.supp θ.supp *ᵥ (restr θ.supp θ.β0 - s.α • s.betaStar θ)) k
  have hA : s.α / (n * s.σ) * A k = (s.α * A k) / (n * s.σ) := by ring
  rw [hA, hZ, hE]
  rw [htt]
  have hcdef : s.decVar θ = 1 + s.α * s.ω * sqNorm (s.betaStar θ) := rfl
  field_simp
  linear_combination (-(t ^ 2 * s.σ * s.decVar θ * s.ω * s.betaStar θ k)) * hcdef

end Scales

end BayesEIVR
