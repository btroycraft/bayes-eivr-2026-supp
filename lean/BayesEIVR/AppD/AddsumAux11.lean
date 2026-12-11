import BayesEIVR.AppD.AddsumAux10

/-!
# The addition sum: the first stage of the moment generating function

Paper: Appendix D (`app:supermodels`), proof of Theorem `appD:thm:addsum`, display
`appD:eq:mgf`, first stage: conditionally on `(ε, E_{S₀})` (here on `(ε, E_{·,Aᶜ})`), the
coordinates `eᵢᵀV_{1,A}` are independent `N(0, τ_z²r_{S₀}(b̂))`, and on `𝓕`
`E[e^{θX_A} | ε, E_{S₀}] ≤ ∏ᵢ(1 - 2θaᵢ)^{-1/2}exp{θhᵢ(eᵢᵀ(V_{2,A} + L_A))²/(1 - 2θaᵢ)}`
(`addInner`).
-/

open MeasureTheory Matrix Filter

namespace BayesEIVR

namespace Problem

variable {P : Problem} {s : Scales} {κ B ε₀ r r₃ CF δ : ℝ} {n : ℕ}

/-- On `𝓕`, the conditional variance factors: `0 ≤ q̂ᵢ`, `q̂ᵢτ_z²r_{S₀}(b) ≤ aᵢ` and `q̂ᵢ ≤ hᵢ`. -/
lemma addInnerCoef (hP : P.PhiHyp s κ B ε₀ r r₃ CF δ n) (hfin : P.phiFinite s κ B ε₀ r CF n)
    {A : Finset (Fin (P.p n))} (hA : A ∈ (P.θ n).addSets (P.sbar n)) {D : Data n (P.p n)}
    {b : (P.θ n).supp → ℝ} (hF : P.addF s κ B ε₀ r n D b)
    (i : Blk (P.θ n).supp ((P.θ n).supp ∪ A)) :
    0 ≤ P.addQ s κ B ε₀ r CF n D b A i ∧
    P.addQ s κ B ε₀ r CF n D b A i * (s.τz ^ 2 * s.r D (P.θ n).supp b) ≤
      P.addA s κ B ε₀ r CF n A i ∧
    P.addQ s κ B ε₀ r CF n D b A i ≤ P.addH s κ B ε₀ r CF n A i := by
  have hlm := hP.lam_pos
  have hlG : 0 < P.lamG s κ B ε₀ r CF n := lt_of_lt_of_le hlm hfin.2
  obtain ⟨hg1, -⟩ := addEg_bounds (s := s) hA i
  have hD := (phi_orders_b P s κ B ε₀ r CF n hlG).1 _ hg1
  have hD0 : 0 < P.gainDen s κ B ε₀ r CF n (P.addEg s n A i) := lt_of_lt_of_le hlG hD
  have hden := addDen_ge' (CF := CF) hF (P.addEg s n A i)
  have hden0 : 0 < s.α ^ 2 * P.addEg s n A i + P.addDh s κ B ε₀ r CF n D b :=
    lt_of_lt_of_le hD0 hden
  obtain ⟨hv01, -, -⟩ := hP.vZero_bounds
  have hv0 : 0 < P.vZero s κ B ε₀ r n := by linarith
  have hvb := s.v_pos b
  have hα := s.α_pos; have hω := s.ω_pos
  have hrv := hF.1
  have hrv0 : 0 ≤ s.r D (P.θ n).supp b / s.v b := div_nonneg (s.r_nonneg D _ b) hvb.le
  have ht : 0 ≤ P.addT s κ B ε₀ r n := hrv0.trans hrv
  refine ⟨?_, ?_, ?_⟩
  · unfold addQ; positivity
  · unfold addQ addA
    have e : s.α ^ 2 / (s.v b * (s.α ^ 2 * P.addEg s n A i + P.addDh s κ B ε₀ r CF n D b)) *
        (s.τz ^ 2 * s.r D (P.θ n).supp b) = s.α * s.ω * (s.r D (P.θ n).supp b / s.v b) /
          (s.α ^ 2 * P.addEg s n A i + P.addDh s κ B ε₀ r CF n D b) := by
      rw [← s.identities.2.1]; field_simp
    rw [e]
    have h1 : s.r D (P.θ n).supp b / s.v b /
        (s.α ^ 2 * P.addEg s n A i + P.addDh s κ B ε₀ r CF n D b) ≤
        P.addT s κ B ε₀ r n / P.gainDen s κ B ε₀ r CF n (P.addEg s n A i) :=
      div_le_div₀ ht hrv hD0 hden
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ s.α * s.ω)
    calc s.α * s.ω * (s.r D (P.θ n).supp b / s.v b) /
          (s.α ^ 2 * P.addEg s n A i + P.addDh s κ B ε₀ r CF n D b)
        = s.α * s.ω * (s.r D (P.θ n).supp b / s.v b /
          (s.α ^ 2 * P.addEg s n A i + P.addDh s κ B ε₀ r CF n D b)) := by ring
      _ ≤ s.α * s.ω * (P.addT s κ B ε₀ r n / P.gainDen s κ B ε₀ r CF n (P.addEg s n A i)) := h2
      _ = _ := by ring
  · unfold addQ addH
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hv0 hD0)
      (mul_le_mul hF.2 hden hD0.le hvb.le)

set_option maxHeartbeats 4000000 in
-- the conditional Gaussian computation
/-- The first stage of `appD:eq:mgf` (proof of Theorem `appD:thm:addsum`): for fixed
`(ε, E_{·,Aᶜ}) = z`, integrating over the columns `E_{·,A}`,
`E[e^{uX_A}1_𝓕 | z] ≤ ∏ᵢ (1 - 2uaᵢ)^{-1/2}exp{uhᵢmᵢ²/(1 - 2uaᵢ)}`,
`mᵢ = eᵢᵀ(V_{2,A} + L_A)`, for `0 < u < 1/(2φ^G)`.

Status: proved. -/
theorem addInner (hP : P.PhiHyp s κ B ε₀ r r₃ CF δ n) (hfin : P.phiFinite s κ B ε₀ r CF n)
    {A : Finset (Fin (P.p n))} (hA : A ∈ (P.θ n).addSets (P.sbar n)) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1 / (2 * P.phiG s κ B ε₀ r CF n))
    (z : (Fin n → ℝ) × (Fin n → {l : Fin (P.p n) // l ∉ A} → ℝ)) :
    ∫⁻ c, (P.addFset s κ B ε₀ r n).indicator
        (fun ω ↦ ENNReal.ofReal (Real.exp (u * P.addX s κ B ε₀ r CF n A ω)))
        (addColEmbed A (z, c)) ∂addLawC n (P.p n) A ≤
      ∏ i, ENNReal.ofReal (Real.exp (u * P.addH s κ B ε₀ r CF n A i *
          (P.addEt s n A i ⬝ᵥ fun j ↦ s.addV2 (P.θ n) (addColEmbed A (z, 0)) j
            + s.scoreBias (P.θ n) j) ^ 2 / (1 - 2 * (u * P.addA s κ B ε₀ r CF n A i))) /
        √(1 - 2 * (u * P.addA s κ B ε₀ r CF n A i))) := by
  obtain ⟨hAsub, -, -⟩ := Truth.mem_addSets.1 hA
  have hAd : Disjoint A (P.θ n).supp :=
    Finset.disjoint_left.2 fun a ha haS ↦ (Finset.mem_compl.1 (hAsub ha)) haS
  have hcg : ∀ c : Fin n → {l : Fin (P.p n) // ¬ l ∉ A} → ℝ,
      (addColEmbed A (z, c)).1 = (addColEmbed A (z, 0)).1 ∧
      ∀ i (l : Fin (P.p n)), l ∉ A →
        (addColEmbed A (z, c)).2 i l = (addColEmbed A (z, 0)).2 i l := by
    intro c
    refine ⟨rfl, fun i l hl ↦ ?_⟩
    simp only [addColEmbed, dif_pos hl]
  set ω₀ := addColEmbed A (z, 0)
  by_cases hF0 : ω₀ ∈ P.addFset s κ B ε₀ r n
  swap
  · have hnot : ∀ c, addColEmbed A (z, c) ∉ P.addFset s κ B ε₀ r n := by
      intro c hc
      apply hF0
      obtain ⟨hb, hr, -, -⟩ := addCongr (s := s) hAd (hcg c).1 (hcg c).2
      change P.addF s κ B ε₀ r n _ _ at hc ⊢
      unfold addF at hc ⊢
      rw [← hb, ← hr]; exact hc
    simp only [Set.indicator_of_notMem (hnot _), lintegral_zero]
    exact bot_le
  have hFc : ∀ c, addColEmbed A (z, c) ∈ P.addFset s κ B ε₀ r n := by
    intro c
    obtain ⟨hb, hr, -, -⟩ := addCongr (s := s) hAd (hcg c).1 (hcg c).2
    change P.addF s κ B ε₀ r n _ _ at hF0 ⊢
    unfold addF at hF0 ⊢
    rw [hb, hr]; exact hF0
  set b0 := s.leakMin (P.θ n) (P.θ n).supp ω₀
  set R0 := s.addRes (P.θ n) ω₀ b0
  have hF0' : P.addF s κ B ε₀ r n (s.data (P.θ n) ω₀) b0 := hF0
  set q : Blk (P.θ n).supp ((P.θ n).supp ∪ A) → ℝ :=
    fun i ↦ P.addQ s κ B ε₀ r CF n (s.data (P.θ n) ω₀) b0 A i
  set m : Blk (P.θ n).supp ((P.θ n).supp ∪ A) → ℝ :=
    fun i ↦ P.addEt s n A i ⬝ᵥ fun j ↦ s.addV2 (P.θ n) ω₀ j + s.scoreBias (P.θ n) j
  set W : Blk (P.θ n).supp ((P.θ n).supp ∪ A) → Fin n × {l : Fin (P.p n) // ¬ l ∉ A} → ℝ :=
    fun i qq ↦ s.τz * P.addEt s n A i qq.2 * R0 qq.1 / (√(n : ℝ) * s.σ)
  have hX : ∀ c, u * P.addX s κ B ε₀ r CF n A (addColEmbed A (z, c)) =
      ∑ i, (u * q i) * (∑ qq, W i qq * c qq.1 qq.2 + m i) ^ 2 := by
    intro c
    obtain ⟨hb, hr, hR, hV2⟩ := addCongr (s := s) hAd (hcg c).1 (hcg c).2
    unfold addX addXb
    rw [hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hq : P.addQ s κ B ε₀ r CF n (s.data (P.θ n) (addColEmbed A (z, c))) b0 A i = q i := by
      simp only [q, addQ, addDh, hr b0]
    have hdot : (P.addEt s n A i ⬝ᵥ fun j ↦ s.addV1 (P.θ n) (addColEmbed A (z, c)) b0 j
        + s.addV2 (P.θ n) (addColEmbed A (z, c)) j + s.scoreBias (P.θ n) j) =
        ∑ qq, W i qq * c qq.1 qq.2 + m i := by
      have e1 : (fun j ↦ s.addV1 (P.θ n) (addColEmbed A (z, c)) b0 j
          + s.addV2 (P.θ n) (addColEmbed A (z, c)) j + s.scoreBias (P.θ n) j) =
          (fun l ↦ s.τz * ∑ k, (addColEmbed A (z, c)).2 k l * R0 k / (√(n : ℝ) * s.σ)) +
            (fun j ↦ s.addV2 (P.θ n) ω₀ j + s.scoreBias (P.θ n) j) := by
        funext j
        simp only [Pi.add_apply, Scales.addV1, hR b0, hV2 j]
        ring
      rw [e1, dotProduct_add, s.addV1_form (P.θ n) (P.addEt s n A i)
        (fun l hl ↦ addEt_off hAd i hl) R0 z c]
    rw [hq, hdot]
    ring
  have hint : ∫⁻ c, (P.addFset s κ B ε₀ r n).indicator
      (fun ω ↦ ENNReal.ofReal (Real.exp (u * P.addX s κ B ε₀ r CF n A ω)))
      (addColEmbed A (z, c)) ∂addLawC n (P.p n) A =
      ∫⁻ c, ENNReal.ofReal (Real.exp (∑ i, (u * q i) *
        (∑ qq, W i qq * c qq.1 qq.2 + m i) ^ 2)) ∂addLawC n (P.p n) A := by
    refine lintegral_congr fun c ↦ ?_
    rw [Set.indicator_of_mem (hFc c), hX c]
  rw [hint]
  -- the rows of `W`
  have hWorth : ∀ i i', i ≠ i' → ∑ qq, W i qq * W i' qq = 0 := by
    intro i i' hii
    have := s.addV1_orth (A := A) (P.addEt s n A i) (P.addEt s n A i')
      (fun l hl ↦ addEt_off hAd i hl) (fun l hl ↦ addEt_off hAd i' hl) R0
    rw [addEt_dot, addEv_orth, if_neg hii, mul_zero] at this
    exact this
  have hn : 0 < n := hP.hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := s.σ_pos
  have hres : sqNorm (s.resid (s.data (P.θ n) ω₀) (P.θ n).supp b0) = sqNorm R0 := by
    unfold sqNorm Scales.resid
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [R0, Scales.addRes]
    ring
  have hWsq : ∀ i, ∑ qq, W i qq ^ 2 = s.τz ^ 2 * s.r (s.data (P.θ n) ω₀) (P.θ n).supp b0 := by
    intro i
    have := s.addV1_orth (A := A) (P.addEt s n A i) (P.addEt s n A i)
      (fun l hl ↦ addEt_off hAd i hl) (fun l hl ↦ addEt_off hAd i hl) R0
    rw [addEt_dot, addEv_orth, if_pos rfl, mul_one] at this
    simp only [sq] at this ⊢
    rw [this, Scales.r, hres]
    rw [show (√(n : ℝ) * s.σ) * (√(n : ℝ) * s.σ) = n * s.σ * s.σ by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hn'.le]; ring]
    ring
  have hc : ∀ i, 2 * (u * q i) * ∑ qq, W i qq ^ 2 < 1 := by
    intro i
    obtain ⟨-, h2, -⟩ := addInnerCoef hP hfin hA hF0' i
    obtain ⟨-, -, -, -, -, hsplit, hle, hg0, h2u⟩ := addCoef hP hfin hA hu0 hu1 i
    obtain ⟨-, -, -, hh0, -, -, -, -, -⟩ := addCoef hP hfin hA hu0 hu1 i
    rw [hWsq i]
    have hβ := sqNorm_nonneg (s.betaStar (P.θ n))
    have hcg0 : 0 ≤ P.addH s κ B ε₀ r CF n A i *
        ((1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))) * P.addEg s n A i) := by
      have := s.α_pos; have := s.ω_pos; positivity
    have ha : P.addA s κ B ε₀ r CF n A i ≤ P.phiG s κ B ε₀ r CF n := by linarith
    have := mul_le_mul_of_nonneg_left h2 hu0.le
    nlinarith
  rw [show addLawC n (P.p n) A = Measure.pi fun _ : Fin n ↦
    Measure.pi fun _ : {l : Fin (P.p n) // ¬ l ∉ A} ↦ ProbabilityTheory.gaussianReal 0 1 from rfl]
  have hL : ∫⁻ c, ENNReal.ofReal (Real.exp (∑ i, (u * q i) *
      (∑ qq, W i qq * c qq.1 qq.2 + m i) ^ 2)) ∂(Measure.pi fun _ : Fin n ↦
        Measure.pi fun _ : {l : Fin (P.p n) // ¬ l ∉ A} ↦ ProbabilityTheory.gaussianReal 0 1) =
      ∏ i, ENNReal.ofReal (addGauss (u * q i) (∑ qq, W i qq ^ 2) (m i)) :=
    addLintegral_orth _ addStd_cols W hWorth (fun i ↦ u * q i) m hc
  rw [hL]
  refine Finset.prod_le_prod' fun i _ ↦ ENNReal.ofReal_le_ofReal ?_
  obtain ⟨hq0, h2, h3⟩ := addInnerCoef hP hfin hA hF0' i
  obtain ⟨-, -, ha0, -, -, hsplit, hle, hg0, h2u⟩ := addCoef hP hfin hA hu0 hu1 i
  have hr0 : 0 ≤ s.τz ^ 2 * s.r (s.data (P.θ n) ω₀) (P.θ n).supp b0 := by
    have := s.r_nonneg (s.data (P.θ n) ω₀) (P.θ n).supp b0; positivity
  rw [hWsq i]
  have hcg0 : 0 ≤ P.addH s κ B ε₀ r CF n A i *
      ((1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))) * P.addEg s n A i) := by
    have := s.α_pos; have := s.ω_pos
    have := (addCoef hP hfin hA hu0 hu1 i).2.2.2.1
    have := sqNorm_nonneg (s.betaStar (P.θ n))
    positivity
  have ha : 2 * (u * P.addA s κ B ε₀ r CF n A i) < 1 := by
    have : P.addA s κ B ε₀ r CF n A i ≤ P.phiG s κ B ε₀ r CF n := by linarith
    nlinarith
  have := addGauss_le (s := u * q i) (w := s.τz ^ 2 * s.r (s.data (P.θ n) ω₀) (P.θ n).supp b0)
    (m := m i) (a := u * P.addA s κ B ε₀ r CF n A i) (h := u * P.addH s κ B ε₀ r CF n A i)
    (mul_nonneg hu0.le hq0) hr0 (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hu0.le)
    ha (mul_le_mul_of_nonneg_left h3 hu0.le)
  exact this

end Problem

end BayesEIVR
