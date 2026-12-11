import BayesEIVR.AppD.AddsumAux4

/-!
# The addition sum: the base-event reduction of the gain (main lemma)

Paper: Appendix D (`app:supermodels`), proof of Theorem `appD:thm:addsum`, items
`appD:it:base-fit`, `appD:it:base-gain` and `appD:it:base-quad`, combined in `Problem.addBase`.
-/

open MeasureTheory Matrix Filter

namespace BayesEIVR

namespace Problem

variable {P : Problem} {s : Scales} {κ B ε₀ r r₃ CF δ : ℝ} {n : ℕ}

/-- The `AA` block on the base event: `(0, d)ᵀH_U(0, d) ≥ α²dᵀG_{AA}d + (αω - ωε_mom)‖d‖²`. -/
lemma addAA_le (hG : s.GeoHyp (P.θ n) (P.sbar n) B κ δ ε₀ r (Real.log n) (P.epsMom s κ B n))
    {ω : Noise n (P.p n)} (hω : ω ∈ s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n))
    {U : Finset (Fin (P.p n))} (hU : U ∈ (P.θ n).calU (P.sbar n))
    (d : Blk (P.θ n).supp U → ℝ) :
    s.α ^ 2 * (d ⬝ᵥ ((P.θ n).addGA s U *ᵥ d)) + (s.α * s.ω - s.ω * P.epsMom s κ B n) * sqNorm d ≤
      padD (P.θ n).supp d ⬝ᵥ (s.H (s.data (P.θ n) ω) U *ᵥ padD (P.θ n).supp d) := by
  have hSU : (P.θ n).supp ⊆ U := (Truth.mem_calU.1 hU).1
  set x := padD (P.θ n).supp d
  have hω0 := s.ω_pos
  have hdev : s.ω⁻¹ * opNormSym (s.H (s.data (P.θ n) ω) U - s.popH (P.θ n) U) ≤
      P.epsMom s κ B n :=
    ((hω U hU U (subset_refl U)).2.2.2).trans (hG.htol U hU)
  rw [inv_mul_le_iff₀ hω0] at hdev
  have h1 := abs_quad_le_opNormSym (s.H (s.data (P.θ n) ω) U - s.popH (P.θ n) U) x
  rw [sub_mulVec, dotProduct_sub] at h1
  have h2 : x ⬝ᵥ (s.popH (P.θ n) U *ᵥ x) =
      s.α ^ 2 * (d ⬝ᵥ ((P.θ n).addGA s U *ᵥ d)) + s.α * s.ω * sqNorm d := by
    rw [(P.θ n).addGA_quad s hSU d]
    simp only [Scales.popH, smul_mulVec, add_mulVec, one_mulVec, dotProduct_smul, dotProduct_add,
      smul_eq_mul]
    rw [← sqNorm_eq_dot, sqNorm_padD hSU, ← s.identities.2.1]
    ring
  have hx : sqNorm x = sqNorm d := sqNorm_padD hSU d
  rw [hx] at h1
  have h3 := mul_le_mul_of_nonneg_right hdev (sqNorm_nonneg d)
  have := (abs_le.1 h1).1
  nlinarith

set_option maxHeartbeats 4000000 in
-- the assembly of the base-event reduction
/-- The base-event reduction of the proof of Theorem `appD:thm:addsum` (items
`appD:it:base-fit`, `appD:it:base-gain`, `appD:it:base-quad`), at a fixed `n`. Under the standing
assumptions at `n` (`PhiHyp`), the geometry hypotheses at `x = log n` (`GeoHyp`), `ε_b ≤ r/4` and
`ε₋ ≤ ½`, `λ^G ≥ λ₋`, on the base event, with `b̂ = b̂_{S₀}`: the event `𝓕` holds, and for every
added set `A`, `2(1 - ε₋)nγ_A ≤ ∑ᵢ q̂ᵢ(eᵢᵀV_A)²`.

Status: proved. -/
theorem addBase (hP : P.PhiHyp s κ B ε₀ r r₃ CF δ n)
    (hG : s.GeoHyp (P.θ n) (P.sbar n) B κ δ ε₀ r (Real.log n) (P.epsMom s κ B n))
    (hεb : P.epsB s κ B ε₀ n ≤ r / 4) (hfin : P.phiFinite s κ B ε₀ r CF n)
    {ω : Noise n (P.p n)} (hω : ω ∈ s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n)) :
    P.addF s κ B ε₀ r n (s.data (P.θ n) ω) (s.bhat (s.data (P.θ n) ω) (P.θ n).supp) ∧
    ∀ A ∈ (P.θ n).addSets (P.sbar n),
      2 * (1 - P.epsMinus s κ B ε₀ CF n) * (n * s.gain (P.θ n) (s.data (P.θ n) ω) A) ≤
        ∑ i, P.addQ s κ B ε₀ r CF n (s.data (P.θ n) ω)
          (s.bhat (s.data (P.θ n) ω) (P.θ n).supp) A i *
          (P.addEv s n A i ⬝ᵥ fun j ↦
            s.addV (s.data (P.θ n) ω) (P.θ n).supp (s.bhat (s.data (P.θ n) ω) (P.θ n).supp) j.1.1)
            ^ 2 := by
  set θ := P.θ n
  set S0 := θ.supp
  set D := s.data θ ω
  set bh := s.bhat D S0
  have hn := hG.hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hf1, hf2, -, hf4, hf5⟩ := Scales.fit_fixed hG hω hεb
  have hE0r := (s.identities_a θ hn).1
  have hF : P.addF s κ B ε₀ r n D bh := by
    refine ⟨?_, hf5⟩
    unfold addT epsRes
    rw [hE0r] at hf4
    have := (abs_le.1 hf4).2
    have e : P.epsB s κ B ε₀ n = s.epsBx θ κ B ε₀ (Real.log n) := rfl
    rw [e]
    linarith
  refine ⟨hF, fun A hA ↦ ?_⟩
  obtain ⟨hAsub, hA1, hAs⟩ := Truth.mem_addSets.1 hA
  have hAd : Disjoint A S0 :=
    Finset.disjoint_left.2 fun a ha haS ↦ (Finset.mem_compl.1 (hAsub ha)) haS
  set U := S0 ∪ A
  have hSU : S0 ⊆ U := Finset.subset_union_left
  have hUS : U \ S0 = A := by
    rw [Finset.union_sdiff_left]; exact Finset.sdiff_eq_self_of_disjoint hAd
  have hU : U ∈ θ.calU (P.sbar n) := Truth.mem_calU.2 ⟨hSU, by rw [hUS]; exact hAs⟩
  have hS : S0 ∈ θ.calU (P.sbar n) := θ.supp_mem_calU _
  obtain ⟨hmS, -, -, hbSB, -⟩ := Scales.geometry_c hG hω S0 hS
  obtain ⟨hmU, -, hbU, -, -⟩ := Scales.geometry_c hG hω U hU
  have hr0 := hG.hr.1
  set x0 := pad U bh
  set bU := s.bhat D U
  have hx0 : √(sqNorm (x0 - restr U θ.β0)) ≤ r := by
    rw [Scales.pad_sub_restr' θ, sqNorm_pad hSU]; linarith
  -- the gradient at the padded fit
  set ℓ := Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))
  have hℓ : 1 ≤ ℓ := hP.hL
  have hCF := hP.hCF
  have hL : ∀ j ∉ S0, |s.scoreBias θ j| ≤ √(CF * ℓ) := fun j hj ↦ by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hP.hE1 j hj)
  have hg0 := Scales.addGrad_le hG hω hU (b := bh) (by linarith) hL
  have hem_def : s.lamMinus ε₀ B ^ 2 * P.epsMinus s κ B ε₀ CF n / s.M3 B κ =
      s.α * √(CF * P.sbar n * ℓ / n) +
      2 * √s.ω * P.epsMom s κ B n + s.lamPlus B κ * P.epsB s κ B ε₀ n := by
    have := hP.M3_pos; have := hP.lam_pos
    simp only [epsMinus, ℓ, s0]
    field_simp
  set lm := s.lamMinus ε₀ B
  set M3 := s.M3 B κ
  set em := P.epsMinus s κ B ε₀ CF n
  have hM3 : 0 < M3 := hP.M3_pos
  have hlm : 0 < lm := hP.lam_pos
  have hα := s.α_pos
  have hωp := s.ω_pos
  have hem0 : 0 ≤ em := hP.epsMinus_nonneg
  have hem1 : em ≤ 1 / 2 := hfin.1
  set G0 := lm ^ 2 * em / M3
  have hG0 : 0 ≤ G0 := by positivity
  have hgB : √(sqNorm (s.grad D U x0)) ≤ G0 := by
    rw [hem_def]
    refine hg0.trans ?_
    have hk : ((U \ S0).card : ℝ) ≤ P.sbar n := by rw [hUS]; exact_mod_cast hAs
    have h1 : √(((U \ S0).card : ℝ) / n) * √(CF * ℓ) ≤ √(CF * P.sbar n * ℓ / n) := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn']
      have : 0 ≤ CF * ℓ := by positivity
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left hf1 (s.lamPlus_pos (B := B) hP.hκ).le
    have h3 := mul_le_mul_of_nonneg_left h1 hα.le
    have e : P.epsB s κ B ε₀ n = s.epsBx θ κ B ε₀ (Real.log n) := rfl
    rw [e]
    nlinarith
  -- the segment from the padded fit to the fit of `U`
  have hHseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ z : U → ℝ,
      lm * sqNorm z ≤ z ⬝ᵥ (s.hess D U (bU + u • (x0 - bU)) *ᵥ z) :=
    fun u hu z ↦ ((Scales.addHess_ball hG hω hU (seg_mem_ball hbU.le hx0 hu)).1 z).1
  have hdist := s.nested_dist D hn hmU x0 hlm hHseg
  set l := bU - x0
  have hl : √(sqNorm l) ≤ lm * em / M3 := by
    refine hdist.trans ?_
    rw [div_le_iff₀ hlm]
    calc √(sqNorm (s.grad D U x0)) ≤ G0 := hgB
      _ = lm * em / M3 * lm := by simp only [G0]; ring
  have hlM : M3 * √(sqNorm l) ≤ lm * em := by
    have := mul_le_mul_of_nonneg_left hl hM3.le
    rwa [mul_div_cancel₀ _ hM3.ne'] at this
  -- the curvature at `x₀`
  obtain ⟨hH0, -⟩ := Scales.addHess_ball hG hω hU hx0
  set H0 := s.hess D U x0
  -- the Taylor bound along the segment
  have hTay : s.J D U x0 + s.grad D U x0 ⬝ᵥ l + (1 - em) * (l ⬝ᵥ (H0 *ᵥ l)) / 2 ≤
      s.J D U (x0 + l) := by
    refine s.J_taylor_lower D U hn x0 l fun t ht ↦ ?_
    have hOp : ∀ t' ∈ Set.Icc (0 : ℝ) 1, OpBound 3 (s.J D U) (x0 + t' • (t • l)) M3 := by
      intro t' ht'
      have htt : t' * t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg ht'.1 ht.1, mul_le_one₀ ht'.2 ht.1 ht.2⟩
      have := seg_mem_ball hx0 hbU.le htt
      rw [smul_smul]
      exact (Scales.addHess_ball hG hω hU this).2
    have hinc := s.hess_increment_le D U hn x0 (t • l) l l hOp
    have htl : √(sqNorm (t • l)) ≤ √(sqNorm l) := by
      rw [sqNorm_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2
    set q := √(sqNorm l)
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hq2 : sqNorm l = q ^ 2 := (Real.sq_sqrt (sqNorm_nonneg _)).symm
    have hH0l := (hH0 l).1
    rw [hq2] at hH0l
    have hb := (abs_le.1 hinc).1
    have k1 : M3 * (√(sqNorm (t • l)) * (q * q)) ≤ M3 * (q * (q * q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htl (by positivity)) hM3.le
    have k2 : M3 * (q * (q * q)) ≤ lm * em * (q * q) := by
      have := mul_le_mul_of_nonneg_right hlM (mul_nonneg hq0 hq0)
      linarith
    have k3 : lm * em * (q * q) ≤ em * (l ⬝ᵥ (H0 *ᵥ l)) := by
      have := mul_le_mul_of_nonneg_left hH0l hem0
      nlinarith
    linarith
  have hx0l : x0 + l = bU := by simp [l]
  rw [hx0l] at hTay
  have hgain : s.gain θ D A = s.J D U x0 - s.J D U bU := by
    unfold Scales.gain; rw [s.J_pad D hSU]
  -- the block bound
  set cH := s.α ^ 2 * P.ϑ s n + s.ω * P.epsMom s κ B n
  have hmom0 := hP.hmom0
  have hϑ0 := theta_nonneg P s n
  have hcH : 0 ≤ cH := by positivity
  have hcross : ∀ (a : S0 → ℝ) (d : Blk S0 U → ℝ),
      |pad U a ⬝ᵥ (s.H D U *ᵥ padD S0 d)| ≤ cH * √(sqNorm a) * √(sqNorm d) := by
    intro a d
    refine (s.addCross_le D hSU a d).trans ?_
    have he := (Scales.geometry_e hG hω U hU)
    have hop : opNormRect (s.Hblk D S0 (U \ S0)) ≤ cH := he.1.trans he.2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hop (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hθ : (cH + 2 * s.ω * (B + r) * G0) ^ 2 ≤ lm * P.epsTheta s κ B ε₀ r CF n := by
    apply le_of_eq
    have hl' : s.lamMinus ε₀ B ≠ 0 := hP.lam_pos.ne'
    simp only [lm, M3, em, G0, cH, epsTheta, ϑ]
    field_simp
  have hBr : 0 ≤ B + r := by have := hP.B_nonneg; linarith
  have hblk := s.addBlock D hn hSU bh (θ.addGA s U) hlm hcH hBr hG0
    (fun z ↦ (hH0 z).1) hcross (addAA_le hG hω hU) hbSB hgB hθ l
  -- the gradient vanishes on `S₀`
  have hgS : rS hSU (s.grad D U x0) = 0 := by
    funext i
    rw [rS, s.grad_pad_mem D hSU bh _ i.2, s.grad_eq_zero_of_isMinimizer D S0 hn hmS]
  have hgl : s.grad D U x0 ⬝ᵥ l = rD S0 (s.grad D U x0) ⬝ᵥ rD S0 l := by
    rw [dot_split hSU, hgS, zero_dotProduct, zero_add]
  -- the eigenbasis bound
  set vh := s.v bh
  have hv1 : 1 ≤ vh := s.one_le_v bh
  have hv0 : 0 < vh := by linarith
  set dh := P.addDh s κ B ε₀ r CF n D bh
  have hden : ∀ i, 0 < s.α ^ 2 * P.addEg s n A i + dh := fun i ↦
    lt_of_lt_of_le (lt_of_lt_of_le hlm hfin.2) (addDen_ge hF hA i)
  set K := (1 - em) / vh
  have hK : 0 < K := div_pos (by linarith) hv0
  have hdh : dh = s.α * s.ω + s.ω * (1 - s.r D S0 bh / s.v bh) - s.ω * P.epsMom s κ B n
      - P.epsTheta s κ B ε₀ r CF n := rfl
  have hEB := addEigBound ((P.θ n).addGA_herm s U) (rD S0 (s.grad D U x0)) (rD S0 l) hK
    (a := s.α ^ 2) (d := dh) hden
  -- assembling
  have hγ : s.gain θ D A ≤ -(rD S0 (s.grad D U x0) ⬝ᵥ rD S0 l) -
      K / 2 * (s.α ^ 2 * (rD S0 l ⬝ᵥ (θ.addGA s U *ᵥ rD S0 l)) + dh * sqNorm (rD S0 l)) := by
    rw [hgain]
    have e1 : K / 2 * (s.α ^ 2 * (rD S0 l ⬝ᵥ (θ.addGA s U *ᵥ rD S0 l)) + dh * sqNorm (rD S0 l)) =
        (1 - em) / 2 * ((s.α ^ 2 * (rD S0 l ⬝ᵥ (θ.addGA s U *ᵥ rD S0 l)) +
          dh * sqNorm (rD S0 l)) / vh) := by
      simp only [K]; field_simp
    rw [e1]
    have h2 := mul_le_mul_of_nonneg_left hblk (by linarith : (0 : ℝ) ≤ (1 - em) / 2)
    rw [← hdh] at h2
    linarith
  have hc : ∀ i, ⇑(((P.θ n).addGA_herm s U).eigenvectorBasis i) ⬝ᵥ rD S0 (s.grad D U x0) =
      s.α / (√(n : ℝ) * vh) *
        (⇑(((P.θ n).addGA_herm s U).eigenvectorBasis i) ⬝ᵥ fun j ↦ s.addV D S0 bh j.1.1) := by
    intro i
    rw [s.rD_grad_pad D hn hSU bh]
    have : (fun j : Blk S0 U ↦ s.α / (√(n : ℝ) * s.v bh) * s.addV D S0 bh j.1.1) =
        (s.α / (√(n : ℝ) * s.v bh)) • fun j ↦ s.addV D S0 bh j.1.1 := by
      funext j; rfl
    rw [this, dotProduct_smul, smul_eq_mul]
  have hfinal := hγ.trans hEB
  -- multiply by `2(1 - ε₋)n`
  have hsn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  have hsn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hterm : ∀ i, 2 * (1 - em) * n *
      ((⇑(((P.θ n).addGA_herm s U).eigenvectorBasis i) ⬝ᵥ rD S0 (s.grad D U x0)) ^ 2 /
        (2 * (K * (s.α ^ 2 * ((P.θ n).addGA_herm s U).eigenvalues i + dh)))) =
      P.addQ s κ B ε₀ r CF n D bh A i *
        (P.addEv s n A i ⬝ᵥ fun j ↦ s.addV D S0 bh j.1.1) ^ 2 := by
    intro i
    have hd := hden i
    have hem' : 0 < 1 - em := by linarith
    rw [hc i]
    simp only [addQ, K, addEv, addEg, dh, vh] at hd ⊢
    rw [mul_pow, div_pow, mul_pow, hsn]
    field_simp
    rfl
  have hmul := mul_le_mul_of_nonneg_left hfinal
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ 1 - em)) hn'.le)
  calc 2 * (1 - em) * (n * s.gain θ D A) = 2 * (1 - em) * n * s.gain θ D A := by ring
    _ ≤ _ := hmul
    _ = _ := Finset.mul_sum _ _ _
    _ = _ := Finset.sum_congr rfl fun i _ ↦ hterm i

end Problem

end BayesEIVR
