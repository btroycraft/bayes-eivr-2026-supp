import BayesEIVR.AppD.AddsumAux11

/-!
# The addition sum: the moment generating function

Paper: Appendix D (`app:supermodels`), proof of Theorem `appD:thm:addsum`, display
`appD:eq:mgf` with `w̄ = φ^G`, `h̄ = α²/(v₀λ^G)` (item (b) of the realized-gain bounds):
`E[e^{uX_A}1_𝓕] ≤ (1 - 2uφ^G)^{-|A|/2} ∏_{j ∈ A} exp{uα²L_j²/(v₀λ^G(1 - 2uφ^G))}`
(`Problem.addMGF`), for `0 < u < 1/(2φ^G)`.

The second stage integrates the first-stage bound (`addInner`) over `(ε, E_{·,Aᶜ})`: the
coordinates `eᵢᵀV_{2,A}` are independent `N(0, (1 + αω‖β⋆‖²)gᵢ)` (`addV2_form`, `addV2_orth`).
-/

open MeasureTheory Matrix Filter

namespace BayesEIVR

namespace Problem

variable {P : Problem} {s : Scales} {κ B ε₀ r r₃ CF δ : ℝ} {n : ℕ}

lemma measurable_addV2_noise (j : Fin (P.p n)) :
    Measurable fun ω : Noise n (P.p n) ↦ s.addV2 (P.θ n) ω j := by
  unfold Scales.addV2; fun_prop

set_option maxHeartbeats 4000000 in
-- the second stage of the moment generating function
/-- The moment generating function `appD:eq:mgf` (proof of Theorem `appD:thm:addsum`): for an
added set `A` and `0 < u < 1/(2φ^G)`, under the standing assumptions at `n` with `ε₋ ≤ ½` and
`λ^G ≥ λ₋`, `E[e^{uX_A}1_𝓕] ≤ ∏_{j ∈ A} y_j`, `y_j = exp{uα²L_j²/(v₀λ^G(1 - 2uφ^G))}
/(1 - 2uφ^G)^{1/2}` (`addY`).

Status: proved. -/
theorem addMGF (hP : P.PhiHyp s κ B ε₀ r r₃ CF δ n) (hfin : P.phiFinite s κ B ε₀ r CF n)
    {A : Finset (Fin (P.p n))} (hA : A ∈ (P.θ n).addSets (P.sbar n)) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1 / (2 * P.phiG s κ B ε₀ r CF n)) :
    ∫⁻ ω, (P.addFset s κ B ε₀ r n).indicator
        (fun ω ↦ ENNReal.ofReal (Real.exp (u * P.addX s κ B ε₀ r CF n A ω))) ω
        ∂noiseLaw n (P.p n) ≤
      ENNReal.ofReal (∏ j ∈ A, P.addY s κ B ε₀ r CF n u j) := by
  obtain ⟨hAsub, -, -⟩ := Truth.mem_addSets.1 hA
  have hAd : Disjoint A (P.θ n).supp :=
    Finset.disjoint_left.2 fun a ha haS ↦ (Finset.mem_compl.1 (hAsub ha)) haS
  have hn : 0 < n := hP.hn
  -- measurability
  have hFm : Measurable ((P.addFset s κ B ε₀ r n).indicator
      (fun ω ↦ ENNReal.ofReal (Real.exp (u * P.addX s κ B ε₀ r CF n A ω)))) :=
    (((measurable_addX (s := s) (κ := κ) (B := B) (ε₀ := ε₀) (r := r) (CF := CF)
      A).const_mul u).exp.ennreal_ofReal).indicator measurableSet_addFset
  rw [addLintegral_split A _ hFm]
  -- the first-stage bound
  set a : Blk (P.θ n).supp ((P.θ n).supp ∪ A) → ℝ := fun i ↦ P.addA s κ B ε₀ r CF n A i
  set h : Blk (P.θ n).supp ((P.θ n).supp ∪ A) → ℝ := fun i ↦ P.addH s κ B ε₀ r CF n A i
  set G : (Fin n → ℝ) × (Fin n → {l : Fin (P.p n) // l ∉ A} → ℝ) → ENNReal := fun z ↦
    ∏ i, ENNReal.ofReal (Real.exp (u * h i *
      (P.addEt s n A i ⬝ᵥ fun j ↦ s.addV2 (P.θ n) (addColEmbed A (z, 0)) j
        + s.scoreBias (P.θ n) j) ^ 2 / (1 - 2 * (u * a i))) / √(1 - 2 * (u * a i)))
  have hstage1 : ∀ z, ∫⁻ c, (P.addFset s κ B ε₀ r n).indicator
      (fun ω ↦ ENNReal.ofReal (Real.exp (u * P.addX s κ B ε₀ r CF n A ω)))
      (addColEmbed A (z, c)) ∂addLawC n (P.p n) A ≤ G z := fun z ↦ addInner hP hfin hA hu0 hu1 z
  have hGm : Measurable G := by
    have hE : Measurable fun z : (Fin n → ℝ) × (Fin n → {l : Fin (P.p n) // l ∉ A} → ℝ) ↦
        addColEmbed A (z, 0) := (measurable_addColEmbed A).comp (measurable_id.prodMk
          measurable_const)
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    have hdot : Measurable fun z : (Fin n → ℝ) × (Fin n → {l : Fin (P.p n) // l ∉ A} → ℝ) ↦
        P.addEt s n A i ⬝ᵥ fun j ↦ s.addV2 (P.θ n) (addColEmbed A (z, 0)) j
          + s.scoreBias (P.θ n) j := by
      simp only [dotProduct]
      exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
        (((measurable_addV2_noise j).comp hE).add measurable_const)
    exact (((measurable_const.mul (hdot.pow_const 2)).div_const _).exp.div_const _).ennreal_ofReal
  refine (lintegral_mono hstage1).trans ?_
  rw [addLintegral_rest A G hGm]
  -- the second stage
  set μ : Blk (P.θ n).supp ((P.θ n).supp ∪ A) → ℝ := fun i ↦
    P.addEt s n A i ⬝ᵥ fun j ↦ s.scoreBias (P.θ n) j
  set W : Blk (P.θ n).supp ((P.θ n).supp ∪ A) → NIdx n (P.p n) → ℝ := fun i ↦
    s.addW2 (P.θ n) (P.addEt s n A i)
  have hGω : ∀ ω : Noise n (P.p n), G (addColSplit A ω).1 =
      ∏ i, ENNReal.ofReal (Real.exp (u * h i *
        (∑ k, W i k * noiseCoord k ω + μ i) ^ 2 / (1 - 2 * (u * a i))) /
          √(1 - 2 * (u * a i))) := by
    intro ω
    have h1 : (addColEmbed A ((addColSplit A ω).1, 0)).1 = ω.1 := rfl
    have h2 : ∀ i (l : Fin (P.p n)), l ∉ A →
        (addColEmbed A ((addColSplit A ω).1, 0)).2 i l = ω.2 i l := by
      intro i l hl
      simp only [addColEmbed, addColSplit, dif_pos hl]
    obtain ⟨-, -, -, hV2⟩ := addCongr (s := s) hAd h1 h2
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have e : (P.addEt s n A i ⬝ᵥ fun j ↦
        s.addV2 (P.θ n) (addColEmbed A ((addColSplit A ω).1, 0)) j + s.scoreBias (P.θ n) j) =
        ∑ k, W i k * noiseCoord k ω + μ i := by
      have e1 : (fun j ↦ s.addV2 (P.θ n) (addColEmbed A ((addColSplit A ω).1, 0)) j
          + s.scoreBias (P.θ n) j) =
          (fun j ↦ s.addV2 (P.θ n) ω j) + fun j ↦ s.scoreBias (P.θ n) j := by
        funext j; simp only [Pi.add_apply, hV2 j]
      rw [e1, dotProduct_add, s.addV2_form]
    rw [e]
  simp_rw [hGω]
  -- the coefficients
  have hcoef := fun i ↦ addCoef hP hfin hA hu0 hu1 i
  set cβ := 1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))
  have hcβ : 0 < cβ := by
    have := s.α_pos; have := s.ω_pos; have := sqNorm_nonneg (s.betaStar (P.θ n)); positivity
  set φ := P.phiG s κ B ε₀ r CF n
  set d : Blk (P.θ n).supp ((P.θ n).supp ∪ A) → ℝ := fun i ↦ 1 - 2 * (u * a i)
  set sc : Blk (P.θ n).supp ((P.θ n).supp ∪ A) → ℝ := fun i ↦ u * h i / d i
  have hwbar : ∀ i, a i + h i * (cβ * P.addEg s n A i) ≤ φ := by
    intro i
    have e := (hcoef i).2.2.2.2.2.1
    simp only [a, h]
    rw [e]; exact (hcoef i).2.2.2.2.2.2.1
  have hφ : 0 < φ := (hP.phi_basic (εadd := fun _ ↦ 1) one_pos hfin).1
  have h2u : 2 * u * φ < 1 := by
    have := hu1; rw [lt_div_iff₀ (by positivity)] at this; linarith
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ (hcoef i).2.2.1
  have hh0 : ∀ i, 0 < h i := fun i ↦ (hcoef i).2.2.2.1
  have hhb : ∀ i, h i ≤ s.α ^ 2 / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n) :=
    fun i ↦ (hcoef i).2.2.2.2.1
  have hg0 : ∀ i, 0 ≤ P.addEg s n A i := fun i ↦ (hcoef i).2.2.2.2.2.2.2.1
  have hhw : ∀ i, 0 ≤ h i * (cβ * P.addEg s n A i) := fun i ↦
    mul_nonneg (hh0 i).le (mul_nonneg hcβ.le (hg0 i))
  have hdw : ∀ i, 0 < 1 - 2 * u * (a i + h i * (cβ * P.addEg s n A i)) := by
    intro i; have := hwbar i; nlinarith
  have hd : ∀ i, 0 < d i := by
    intro i; have := hdw i; have := hhw i; simp only [d]; nlinarith
  -- the pointwise factorization
  have hpt : ∀ ω : Noise n (P.p n), ∏ i, ENNReal.ofReal (Real.exp (u * h i *
      (∑ k, W i k * noiseCoord k ω + μ i) ^ 2 / (1 - 2 * (u * a i))) /
        √(1 - 2 * (u * a i))) =
      ENNReal.ofReal (∏ i, 1 / √(d i)) *
        ENNReal.ofReal (Real.exp (∑ i, sc i * (∑ k, W i k * noiseCoord k ω + μ i) ^ 2)) := by
    intro ω
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ by positivity), Real.exp_sum,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [sc, d]
    rw [show u * h i * (∑ k, W i k * noiseCoord k ω + μ i) ^ 2 / (1 - 2 * (u * a i)) =
      u * h i / (1 - 2 * (u * a i)) * (∑ k, W i k * noiseCoord k ω + μ i) ^ 2 by ring]
    ring
  simp_rw [hpt]
  have hmeas : Measurable fun ω : Noise n (P.p n) ↦
      ENNReal.ofReal (Real.exp (∑ i, sc i * (∑ k, W i k * noiseCoord k ω + μ i) ^ 2)) := by
    fun_prop
  rw [lintegral_const_mul _ hmeas]
  -- the Gaussian integral
  have hWo : ∀ i i', i ≠ i' → ∑ k, W i k * W i' k = 0 := by
    intro i i' hii
    simp only [W]
    rw [s.addV2_orth _ _ _ hn, addEt_G, if_neg hii, mul_zero]
  have hWs : ∀ i, ∑ k, W i k ^ 2 = cβ * P.addEg s n A i := by
    intro i
    simp only [W, sq]
    rw [s.addV2_orth _ _ _ hn, addEt_G, if_pos rfl]
  have hcond : ∀ i, 2 * sc i * ∑ k, W i k ^ 2 < 1 := by
    intro i
    rw [hWs]
    simp only [sc]
    rw [show 2 * (u * h i / d i) * (cβ * P.addEg s n A i) =
      2 * u * (h i * (cβ * P.addEg s n A i)) / d i by ring, div_lt_one (hd i)]
    have := hdw i
    simp only [d]
    nlinarith
  have hL : ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i, sc i *
      (∑ k, W i k * noiseCoord k ω + μ i) ^ 2)) ∂noiseLaw n (P.p n) =
      ∏ i, ENNReal.ofReal (addGauss (sc i) (∑ k, W i k ^ 2) (μ i)) :=
    addLintegral_orth _ addStd_noise W hWo sc μ hcond
  rw [hL]
  have hG0 : ∀ i, 0 ≤ addGauss (sc i) (∑ k, W i k ^ 2) (μ i) := by
    intro i; unfold addGauss; positivity
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hG0 i),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ by positivity),
    ← Finset.prod_mul_distrib]
  apply ENNReal.ofReal_le_ofReal
  -- the per-coordinate bound
  set hbar := s.α ^ 2 / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n)
  set c := u * hbar / (1 - 2 * u * φ)
  have h1φ : 0 < 1 - 2 * u * φ := by linarith
  have hterm : ∀ i, 1 / √(d i) * addGauss (sc i) (∑ k, W i k ^ 2) (μ i) ≤
      Real.exp (c * μ i ^ 2) / √(1 - 2 * u * φ) := by
    intro i
    have e1 : d i = 1 - 2 * u * a i := by simp only [d]; ring
    rw [hWs, show sc i = u * h i / d i from rfl, e1,
      addStage2_eq (by rw [← e1]; exact hd i) (hdw i)]
    have hμ2 := sq_nonneg (μ i)
    have hA1 : u * h i * μ i ^ 2 / (1 - 2 * u * (a i + h i * (cβ * P.addEg s n A i))) ≤
        c * μ i ^ 2 := by
      simp only [c]
      rw [div_mul_eq_mul_div]
      have h3 := hhb i
      have := hwbar i
      have hb0 : 0 ≤ hbar := (hh0 i).le.trans h3
      apply div_le_div₀ (mul_nonneg (mul_nonneg hu0.le hb0) hμ2)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hu0.le) hμ2) h1φ
        (by nlinarith)
    have hB1 : √(1 - 2 * u * φ) ≤ √(1 - 2 * u * (a i + h i * (cβ * P.addEg s n A i))) :=
      Real.sqrt_le_sqrt (by have := hwbar i; nlinarith)
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 hA1) (Real.sqrt_pos.2 h1φ) hB1
  calc ∏ i, 1 / √(d i) * addGauss (sc i) (∑ k, W i k ^ 2) (μ i)
      ≤ ∏ i, Real.exp (c * μ i ^ 2) / √(1 - 2 * u * φ) :=
        Finset.prod_le_prod₀ (fun i _ ↦ by have := hG0 i; have := hd i; positivity)
          fun i _ ↦ hterm i
    _ = ∏ j ∈ A, Real.exp (c * s.scoreBias (P.θ n) j ^ 2) / √(1 - 2 * u * φ) :=
        addProd_blk hAd μ (fun j ↦ s.scoreBias (P.θ n) j) (addSumL hAd _) c _
    _ = ∏ j ∈ A, P.addY s κ B ε₀ r CF n u j := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        unfold addY
        congr 2
        have hv0 : 0 < P.vZero s κ B ε₀ r n := by
          have : 1 ≤ P.vZero s κ B ε₀ r n := le_max_left _ _; linarith
        have hlG := (hcoef (Classical.choice ⟨(addBlkEquiv hAd).symm ⟨j, ‹j ∈ A›⟩⟩)).2.1
        simp only [c, hbar]
        field_simp
        rfl

end Problem

end BayesEIVR
