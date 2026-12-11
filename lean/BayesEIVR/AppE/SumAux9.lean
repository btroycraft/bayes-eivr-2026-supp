import BayesEIVR.AppE.SumAux8

/-!
# The omission part of the capped sum: the omission evidence `appE:eq:evidence`

Paper: Appendix E, proof of Proposition `appE:prop:sum` (main.tex 5515-5586). See
`AppE/SumAux8.lean` for the definitions and the departures. The Cauchy–Schwarz step in the
inner product of `‖·‖_O` is `|w_Oᵀx| ≤ (xᵀS_∅x)^{1/2}` with `S_∅ = {({∇²E₀[J_{S₀}](β⋆)}⁻¹)_{OO}}⁻¹`
(`osum_w_cs`), from `β⋆_OᵀS_∅β⋆_O = 2|O|Δ_O/n`.
-/

open MeasureTheory Matrix Filter Topology Set

namespace BayesEIVR

namespace Scales

variable {s : Scales} {n p : ℕ} {θ : Truth n p}

namespace OsumCtx

variable {sbar : ℕ} {B κ δ ε₀ r ε gmax : ℝ} {ω : Noise n p}
  (C : s.OsumCtx θ sbar B κ δ ε₀ r ε gmax ω)
include C

/-- `S_∅` is symmetric with `λ_D‖x‖² ≤ xᵀS_∅x ≤ (λ₊ - 1)‖x‖²`. -/
lemma S0_facts (O : Finset (Fin p)) :
    (s.omissionCurv₀ θ O)ᵀ = s.omissionCurv₀ θ O ∧
      ∀ x, 0 ≤ x ⬝ᵥ (s.omissionCurv₀ θ O *ᵥ x) ∧
        x ⬝ᵥ (s.omissionCurv₀ θ O *ᵥ x) ≤ s.lamPlus B κ * sqNorm x := by
  have g := C.geo
  have hH := s.popHess_transpose θ θ.supp (s.betaStar θ)
  have hb0 := (s.identities_c θ g.hn g.hB g.hκ g.hδ0 g.hδ g.hD1 g.hr g.hε g.hD2).2
  obtain ⟨-, ⟨hlam, -⟩, -⟩ := s.identification θ g.hn g.hB g.hκ g.hδ0 g.hδ g.hD1 g.hr g.hε g.hD2
  have hlD : 0 < s.lamD θ B κ δ r := lt_of_lt_of_le (by
    have := g.hε; have := s.α_pos; have := s.τx_pos; have := s.ω_pos; positivity) hlam
  refine ⟨omitCurv_transpose _ hH, fun x ↦ ?_⟩
  have h := omitCurv_bounds (fun j : θ.supp ↦ (j : Fin p) ∈ O) hH hlD (fun z ↦ (hb0 z).1)
    (fun z ↦ (hb0 z).2) x
  have : 0 ≤ s.lamD θ B κ δ r * sqNorm x := mul_nonneg hlD.le (sqNorm_nonneg x)
  refine ⟨this.trans h.1, ?_⟩
  have := mul_le_mul_of_nonneg_right (by linarith : s.lamPlus B κ - 1 ≤ s.lamPlus B κ)
    (sqNorm_nonneg x)
  unfold omissionCurv₀
  linarith [h.2.1, h.2.2]

/-- `β⋆_OᵀS_∅β⋆_O = 2|O|Δ_O/n`. -/
lemma beta_quad {O : Finset (Fin p)} (hO : O.Nonempty) :
    s.betaStarO θ O ⬝ᵥ (s.omissionCurv₀ θ O *ᵥ s.betaStarO θ O) =
      2 * O.card * s.DeltaO θ O / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast C.hn
  have hk : (0 : ℝ) < O.card := by exact_mod_cast hO.card_pos
  unfold DeltaO
  field_simp

/-- Cauchy–Schwarz in `‖·‖_O`: `|w_Oᵀx| ≤ (xᵀS_∅x)^{1/2}` when `Δ_O > 0`. -/
lemma w_cs {O : Finset (Fin p)} (hO : O.Nonempty) (hΔ : 0 < s.DeltaO θ O)
    (x : {j : θ.supp // (j : Fin p) ∈ O} → ℝ) :
    |s.osumW θ O ⬝ᵥ x| ≤ √(x ⬝ᵥ (s.omissionCurv₀ θ O *ᵥ x)) := by
  obtain ⟨hS, hq⟩ := C.S0_facts O
  have hn' : (0 : ℝ) < n := by exact_mod_cast C.hn
  have hk : (0 : ℝ) < O.card := by exact_mod_cast hO.card_pos
  set S0 := s.omissionCurv₀ θ O
  set β := s.betaStarO θ O
  set c := √(2 * O.card * s.DeltaO θ O / n)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hββ : β ⬝ᵥ (S0 *ᵥ β) = c ^ 2 := by
    rw [C.beta_quad hO, Real.sq_sqrt (by positivity)]
  have hwx : s.osumW θ O ⬝ᵥ x = c⁻¹ * (β ⬝ᵥ (S0 *ᵥ x)) := by
    simp only [osumW, smul_dotProduct, smul_eq_mul]
    rw [dot_mulVec_symm hS, dotProduct_comm]
  have hcs := psd_cauchy_schwarz hS (fun z ↦ (hq z).1) β x
  rw [hββ] at hcs
  rw [hwx, abs_mul, abs_of_pos (inv_pos.2 hc)]
  have h1 : |β ⬝ᵥ (S0 *ᵥ x)| ≤ c * √(x ⬝ᵥ (S0 *ᵥ x)) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hc.le, ← Real.sqrt_mul (sq_nonneg c)]
    exact Real.sqrt_le_sqrt hcs
  calc c⁻¹ * |β ⬝ᵥ (S0 *ᵥ x)| ≤ c⁻¹ * (c * √(x ⬝ᵥ (S0 *ᵥ x))) :=
        mul_le_mul_of_nonneg_left h1 (inv_pos.2 hc).le
    _ = _ := by field_simp

/-- `w_Oᵀ(n^{1/2}β⋆_O) = (2|O|Δ_O)^{1/2}`. -/
lemma w_beta {O : Finset (Fin p)} (hO : O.Nonempty) (hΔ : 0 < s.DeltaO θ O) :
    s.osumW θ O ⬝ᵥ (√(n : ℝ) • s.betaStarO θ O) = √(2 * O.card * s.DeltaO θ O) := by
  obtain ⟨hS, -⟩ := C.S0_facts O
  have hn' : (0 : ℝ) < n := by exact_mod_cast C.hn
  have hk : (0 : ℝ) < O.card := by exact_mod_cast hO.card_pos
  set c := √(2 * O.card * s.DeltaO θ O / n)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hββ : s.betaStarO θ O ⬝ᵥ (s.omissionCurv₀ θ O *ᵥ s.betaStarO θ O) = c ^ 2 := by
    rw [C.beta_quad hO, Real.sq_sqrt (by positivity)]
  simp only [osumW, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (s.omissionCurv₀ θ O *ᵥ _), hββ]
  have e : √(2 * O.card * s.DeltaO θ O) = √(n : ℝ) * c := by
    rw [← Real.sqrt_mul hn'.le]; congr 1; field_simp
  rw [e]; field_simp; rfl

set_option maxHeartbeats 4000000 in
-- one long chain of estimates
/-- The omission evidence `appE:eq:evidence` at a fixed `n`: for `S ∈ 𝒞` with `O = S₀ \ S ≠ ∅`,
`Θ_S ≤ ε_Θ < Θ_min`, `f_Θ ≥ 0`, `Δ_O > 0`, `‖𝐮 - 𝐮^G‖ ≤ ε^G`, `ε^{sh} ∈ (0, 1]`,
`λ₊ε_ψ ≤ ε^{sh}ε_add` and `ε^{om} ∈ [0, 1]`:
`D_O - (ε_add/2)nγ_A ≤ (1 - ε^{om})nΘ_S`, with `1 - ε^{tc} = (1 - ε^{om})f_Θf₁f₂(1 - ε^{sh})`. -/
theorem evidence {S : Finset (Fin p)} (hS : S.card ≤ sbar) (hO : (θ.supp \ S).Nonempty)
    {εΘ : ℝ} (hΘ : s.minJ (s.data θ ω) S - s.minJ (s.data θ ω) (osumU θ S) ≤ εΘ)
    (hεΘ : εΘ < s.osumTm B ε₀ r) (hfΘ : 0 ≤ s.osumFTh B κ ε₀ ε εΘ)
    (hΔ : 0 < s.DeltaO θ (θ.supp \ S))
    {εG : ℝ} (hG : √(sqNorm (s.uvec θ ω - s.uG θ ω)) ≤ εG)
    {εsh εadd εom : ℝ} (hsh : 0 < εsh) (hsh1 : εsh ≤ 1)
    (hpsi : s.lamPlus B κ * s.osumEpsPsi B κ ε₀ r (θ.crossCorr s sbar) ε gmax ≤ εsh * εadd)
    (hom0 : 0 ≤ εom) (hom1 : εom ≤ 1) :
    osumDO ((1 - εom) * s.osumFTh B κ ε₀ ε εΘ *
        s.osumF1 B κ ε₀ ε (s.epsBx θ κ B ε₀ (Real.log n)) gmax *
        s.osumF2 B κ ε₀ r (θ.crossCorr s sbar) * (1 - εsh)) εG (s.lamPlus B κ)
        (θ.supp \ S).card (s.DeltaO θ (θ.supp \ S)) (s.osumZeta θ (θ.supp \ S) ω) -
      εadd / 2 * (n * (s.minJ (s.data θ ω) θ.supp - s.minJ (s.data θ ω) (osumU θ S))) ≤
      (1 - εom) * (n * (s.minJ (s.data θ ω) S - s.minJ (s.data θ ω) (osumU θ S))) := by
  classical
  set D := s.data θ ω
  set U := osumU θ S
  set A := S \ θ.supp
  set O := θ.supp \ S
  have hSU : S ⊆ U := osum_subset_U S
  have hU : U ∈ θ.calU sbar := osum_U_mem hS
  have hA : A ⊆ θ.suppᶜ := osum_sdiff_compl S
  have hAs : A.card ≤ sbar := (Finset.card_le_card Finset.sdiff_subset).trans hS
  have hOS : O ⊆ θ.supp := Finset.sdiff_subset
  have hOU : O ⊆ U := hOS.trans Finset.subset_union_left
  have hAd : Disjoint θ.supp A := Finset.disjoint_left.2 fun a ha haA ↦
    (Finset.mem_compl.1 (hA haA)) ha
  have g := C.geo
  have hlm := C.lm_pos
  have hr := C.r_pos
  have hM3 := C.M3_nonneg
  have hω := s.ω_pos
  have hε := C.eps_nonneg
  have hB := C.B_nonneg
  have hn' : (0 : ℝ) < n := by exact_mod_cast C.hn
  have hlp : 0 < s.lamPlus B κ := hlm.trans_le C.lm_le_lp
  set lp := s.lamPlus B κ
  set lm := s.lamMinus ε₀ B
  set bU := s.bhat D U
  set b0 := s.bhat D θ.supp
  set Θ := s.minJ D S - s.minJ D U
  set γ := s.minJ D θ.supp - s.minJ D U
  -- Step 1: the gap
  have hΘm : Θ < ε₀ * s.DeltaM B r / 2 := lt_of_le_of_lt hΘ hεΘ
  obtain ⟨hgap1, hgap2⟩ := C.gap hS hΘm
  have hH := s.hess_transpose D U bU
  have hbUr : √(sqNorm (bU - restr U θ.β0)) ≤ r := by
    linarith [(C.bhat_spec hU).2.2.1]
  have hpos : ∀ x, lm * sqNorm x ≤ x ⬝ᵥ (s.hess D U bU *ᵥ x) := fun x ↦ (C.hessB hU hbUr x).1
  set Q := rD S bU ⬝ᵥ (omitCurv (fun j : U ↦ (j : Fin p) ∉ S) (s.hess D U bU) *ᵥ rD S bU)
  have hQ0 : 0 ≤ Q := by
    obtain ⟨z, -, hz⟩ := exists_quad_eq_omitCurv (fun j : U ↦ (j : Fin p) ∉ S) hH hlm hpos
      (rD S bU)
    have e : Q = z ⬝ᵥ (s.hess D U bU *ᵥ z) := hz.symm
    rw [e]; exact le_trans (mul_nonneg hlm.le (sqNorm_nonneg z)) (hpos z)
  have hΘ0 : 0 ≤ Θ := le_trans (mul_nonneg (by linarith) (sqNorm_nonneg _)) hgap1
  set fΘ := s.osumFTh B κ ε₀ ε εΘ
  have hfle : fΘ ≤ 1 - (20 * s.ω * ε + s.M3 B κ * √(2 * Θ / lm)) / lm := by
    unfold fΘ osumFTh
    have : √(2 * Θ / lm) ≤ √(2 * εΘ / lm) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hlm.le)
    have := mul_le_mul_of_nonneg_left this hM3
    have : (20 * s.ω * ε + s.M3 B κ * √(2 * Θ / lm)) / lm ≤
        (20 * s.ω * ε + s.M3 B κ * √(2 * εΘ / lm)) / lm :=
      div_le_div_of_nonneg_right (by linarith) hlm.le
    linarith
  have hfΘ1 : fΘ ≤ 1 := by
    unfold fΘ osumFTh
    have : 0 ≤ (20 * s.ω * ε + s.M3 B κ * √(2 * εΘ / lm)) / lm := by positivity
    linarith
  have hstep1 : 1 / 2 * fΘ * Q ≤ Θ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfle (by norm_num)) hQ0).trans
      hgap2
  -- Step 2: the predicate `∉ S` is `∈ O` on `U`
  have hPQ : ∀ j : U, (j : Fin p) ∉ S ↔ (j : Fin p) ∈ O := by
    intro j
    constructor
    · intro hj
      refine Finset.mem_sdiff.2 ⟨?_, hj⟩
      rcases Finset.mem_union.1 j.2 with h | h
      · exact h
      · exact absurd (Finset.mem_sdiff.1 h).1 hj
    · intro hj; exact (Finset.mem_sdiff.1 hj).2
  set dU : {j : U // (j : Fin p) ∈ O} → ℝ := fun j ↦ bU j.1
  have hQ : Q = dU ⬝ᵥ (omitCurv (fun j : U ↦ (j : Fin p) ∈ O) (s.hess D U bU) *ᵥ dU) :=
    osum_omitCurv_congr (fun j : U ↦ (j : Fin p) ∉ S) (fun j : U ↦ (j : Fin p) ∈ O) hPQ hH hlm
      hpos (rD S bU)
  -- Step 3: the Schur bound
  have hsch := C.schur hA hAs dU
  set f1 := s.osumF1 B κ ε₀ ε (s.epsBx θ κ B ε₀ (Real.log n)) gmax
  have hf1def : f1 = (1 + lp * (10 * s.ω * ε + s.M3 B κ * (s.epsBx θ κ B ε₀ (Real.log n) +
      √(2 * gmax / lm))) / lm ^ 2)⁻¹ := rfl
  have heb : 0 ≤ s.epsBx θ κ B ε₀ (Real.log n) :=
    (Real.sqrt_nonneg _).trans (fit_fixed g C.base C.epsb).1
  have hf1 : 0 < f1 := by rw [hf1def]; have := C.gmax0; positivity
  have hf11 : f1 ≤ 1 := by
    rw [hf1def]; refine inv_le_one_of_one_le₀ ?_; have := C.gmax0
    have : 0 ≤ lp * (10 * s.ω * ε + s.M3 B κ * (s.epsBx θ κ B ε₀ (Real.log n) +
      √(2 * gmax / lm))) / lm ^ 2 := by positivity
    linarith
  -- Step 4: the omission curvature with and without added variables
  set w : O → ℝ := fun j ↦ bU ⟨j.1, hOU j.2⟩
  have hcardc : θ.supp.card - O.card + A.card ≤ sbar := by
    have h1 := Finset.card_sdiff_add_card_inter θ.supp S
    rw [Finset.inter_comm] at h1
    have h2 := Finset.card_inter_add_card_sdiff S θ.supp
    have h3 : O.card = (θ.supp \ S).card := rfl
    have h4 : A.card = (S \ θ.supp).card := rfl
    omega
  obtain ⟨hom1', -, -, hom4', -⟩ := s.omission θ g.hn g.hB g.hκ g.hδ0 g.hδ g.hD1 g.hr g.hε
    g.hD2 hO hOS hAd hcardc
  set w0 : {j : θ.supp // (j : Fin p) ∈ O} → ℝ := fun j ↦ w ⟨j.1.1, j.2⟩
  set q0 := w0 ⬝ᵥ (s.omissionCurv₀ θ O *ᵥ w0)
  set qA := dU ⬝ᵥ (s.omissionCurv θ O A *ᵥ dU)
  have hq0 : 0 ≤ q0 := (C.S0_facts O).2 w0 |>.1
  obtain ⟨-, ⟨hlam, -⟩, -⟩ := s.identification θ g.hn g.hB g.hκ g.hδ0 g.hδ g.hD1 g.hr g.hε g.hD2
  have hlamD : lm ≤ s.lamD θ B κ δ r := by
    refine le_trans ?_ hlam
    unfold lm lamMinus
    have : 0 ≤ ε₀ * (s.α * s.τx ^ 2) := by have := g.hε; have := s.α_pos; positivity
    rw [show ε₀ * s.α * s.τx ^ 2 = ε₀ * (s.α * s.τx ^ 2) by ring]
    exact div_le_div_of_nonneg_left this (by positivity) (by nlinarith [sq_nonneg B])
  set f2 := s.osumF2 B κ ε₀ r (θ.crossCorr s sbar)
  have hxi := C.xi_le hA hAs
  have hxi0 : 0 ≤ s.xiA θ B r A := by
    unfold xiA
    have := opNormRect_nonneg (θ.Gblk s θ.supp A)
    have := s.α_pos
    positivity
  have hϑ0 : 0 ≤ θ.crossCorr s sbar := Real.iSup_nonneg fun _ ↦ opNormRect_nonneg _
  have hK0 : 0 ≤ lp * s.osumKxi B r ^ 2 * θ.crossCorr s sbar ^ 2 / lm ^ 3 :=
    div_nonneg (mul_nonneg (mul_nonneg hlp.le (sq_nonneg _)) (sq_nonneg _))
      (pow_nonneg hlm.le 3)
  have hf2 : 0 < f2 := by unfold f2 osumF2; exact inv_pos.2 (by linarith)
  have hf21 : f2 ≤ 1 := by
    unfold f2 osumF2; refine inv_le_one_of_one_le₀ ?_
    linarith
  have hlp1 : 1 ≤ lp := by
    unfold lp lamPlus
    have := s.matchedC1_nonneg B; have := g.hκ; have := s.α_pos; have := s.τx_pos
    have := s.σ_pos; have := s.τβ_pos
    have h5 : 0 ≤ κ * (s.α + 2 * s.ω * (B + 1) * (B + s.α * (B + 1))) ^ 2 :=
      mul_nonneg g.hκ (sq_nonneg _)
    have : 0 ≤ s.α * s.τx ^ 2 + 2 * s.ω ^ 2 * B ^ 2 + s.ω * s.τx ^ 2 * (B + s.α * (B + 1)) ^ 2 +
      1 / (s.σ ^ 2 * s.τβ ^ 2) := by positivity
    linarith
  have hlD0 : 0 < s.lamD θ B κ δ r := hlm.trans_le hlamD
  have hf2le : f2 ≤ (1 + (lp - 1) * s.xiA θ B r A ^ 2 / s.lamD θ B κ δ r ^ 3)⁻¹ := by
    unfold f2 osumF2
    have : 0 ≤ (lp - 1) * s.xiA θ B r A ^ 2 / s.lamD θ B κ δ r ^ 3 :=
      div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (pow_nonneg hlD0.le 3)
    refine inv_anti₀ (by linarith) ?_
    have k1 : s.xiA θ B r A ^ 2 ≤ (θ.crossCorr s sbar * s.osumKxi B r) ^ 2 :=
      pow_le_pow_left₀ hxi0 hxi 2
    have k2 : lm ^ 3 ≤ s.lamD θ B κ δ r ^ 3 := pow_le_pow_left₀ hlm.le hlamD 3
    have k3 : (lp - 1) * s.xiA θ B r A ^ 2 ≤ lp * (θ.crossCorr s sbar * s.osumKxi B r) ^ 2 :=
      mul_le_mul (by linarith) k1 (sq_nonneg _) hlp.le
    have k4 : (lp - 1) * s.xiA θ B r A ^ 2 / s.lamD θ B κ δ r ^ 3 ≤
        lp * (θ.crossCorr s sbar * s.osumKxi B r) ^ 2 / lm ^ 3 := by
      have hl3 : 0 < lm ^ 3 := by positivity
      calc (lp - 1) * s.xiA θ B r A ^ 2 / s.lamD θ B κ δ r ^ 3
          ≤ lp * (θ.crossCorr s sbar * s.osumKxi B r) ^ 2 / s.lamD θ B κ δ r ^ 3 :=
            div_le_div_of_nonneg_right k3 (pow_nonneg hlD0.le 3)
        _ ≤ lp * (θ.crossCorr s sbar * s.osumKxi B r) ^ 2 / lm ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) hl3 k2
    have e : lp * (θ.crossCorr s sbar * s.osumKxi B r) ^ 2 / lm ^ 3 =
        lp * s.osumKxi B r ^ 2 * θ.crossCorr s sbar ^ 2 / lm ^ 3 := by ring
    linarith
  have hqA : f2 * q0 ≤ qA :=
    (mul_le_mul_of_nonneg_right hf2le hq0).trans (hom4' w)
  have hQq : f1 * f2 * q0 ≤ Q := by
    rw [hQ]
    calc f1 * f2 * q0 = f1 * (f2 * q0) := by ring
      _ ≤ f1 * qA := mul_le_mul_of_nonneg_left hqA hf1.le
      _ ≤ _ := hsch
  -- Step 5: `nΘ ≥ ½f_Θf₁f₂ n q₀`
  have hnΘ : 1 / 2 * (fΘ * f1 * f2) * (n * q0) ≤ n * Θ := by
    have k1 : fΘ * (f1 * f2 * q0) ≤ fΘ * Q := mul_le_mul_of_nonneg_left hQq hfΘ
    have k2 : 1 / 2 * (fΘ * (f1 * f2 * q0)) ≤ Θ := by
      have : 1 / 2 * fΘ * Q = 1 / 2 * (fΘ * Q) := by ring
      linarith
    calc 1 / 2 * (fΘ * f1 * f2) * (n * q0) = n * (1 / 2 * (fΘ * (f1 * f2 * q0))) := by ring
      _ ≤ n * Θ := mul_le_mul_of_nonneg_left k2 hn'.le
  -- Step 6: the decomposition of `w_Oᵀh°`, `h° = n^{1/2}d̂`
  set W := s.osumW θ O
  set S0 := s.omissionCurv₀ θ O
  obtain ⟨-, hS0q⟩ := C.S0_facts O
  set h0 : {j : θ.supp // (j : Fin p) ∈ O} → ℝ := √(n : ℝ) • w0
  have hh0 : h0 ⬝ᵥ (S0 *ᵥ h0) = n * q0 := by
    simp only [h0, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, Real.mul_self_sqrt hn'.le]
  set δv := bU - pad U b0
  have hsub0 : θ.supp ⊆ θ.supp ∪ A := Finset.subset_union_left
  set xG : {j : θ.supp // (j : Fin p) ∈ O} → ℝ := fun j ↦ (s.uvec θ ω - s.uG θ ω) j.1
  set xδ : {j : θ.supp // (j : Fin p) ∈ O} → ℝ := fun j ↦ rS hsub0 δv j.1
  set uO : {j : θ.supp // (j : Fin p) ∈ O} → ℝ := fun j ↦ s.uG θ ω j.1
  have hdec : h0 = √(n : ℝ) • s.betaStarO θ O + uO + xG + √(n : ℝ) • xδ := by
    funext j
    have hp : pad U b0 ⟨j.1.1, hOU j.2⟩ = b0 j.1 := pad_mem b0 _ j.1.2
    simp only [h0, w0, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, xG, xδ, uO, Pi.sub_apply,
      rS, δv, betaStarO, uvec]
    rw [hp]
    ring
  have hζ : W ⬝ᵥ uO = s.osumZeta θ O ω := by
    unfold osumZeta osumWext
    rw [joinP_zero_dot]
  set Δ := s.DeltaO θ O
  set k := O.card
  have hWh : W ⬝ᵥ h0 = √(2 * k * Δ) + s.osumZeta θ O ω + W ⬝ᵥ xG + √(n : ℝ) * (W ⬝ᵥ xδ) := by
    rw [hdec, dotProduct_add, dotProduct_add, dotProduct_add, C.w_beta hO hΔ, dotProduct_smul,
      hζ, smul_eq_mul]
  have hWx : ∀ x, |W ⬝ᵥ x| ≤ √lp * √(sqNorm x) := by
    intro x
    refine (C.w_cs hO hΔ x).trans ?_
    rw [← Real.sqrt_mul hlp.le]
    exact Real.sqrt_le_sqrt (hS0q x).2
  have hxG : √(sqNorm xG) ≤ εG :=
    (Real.sqrt_le_sqrt (sqNorm_le_of_restrict (fun j : θ.supp ↦ (j : Fin p) ∈ O) _)).trans hG
  have hxδ : sqNorm xδ ≤ sqNorm (rS hsub0 δv) :=
    sqNorm_le_of_restrict (fun j : θ.supp ↦ (j : Fin p) ∈ O) _
  -- the shift rate: `‖δ_O‖² ≤ ε_ψγ_A`
  have hshift := C.shift hA hAs
  have hstep := C.step (A := A) hAs
  obtain ⟨hγ0, hγ⟩ := C.gamma hA hAs
  set N := √(sqNorm δv)
  set R := √(sqNorm (rS hsub0 δv))
  set T := s.osumThp (θ.crossCorr s sbar) ε + 20 * s.ω * ε
  set Kb := 2 * s.ω * (B + r) * lp + s.M3 B κ
  have hT0 : 0 ≤ T := by have := C.thp_nonneg; unfold T; positivity
  have hKb0 : 0 ≤ Kb := by unfold Kb; positivity
  have hN2 : N ^ 2 = sqNorm δv := Real.sq_sqrt (sqNorm_nonneg _)
  have hR2 : R ^ 2 = sqNorm (rS hsub0 δv) := Real.sq_sqrt (sqNorm_nonneg _)
  have hNγ : lm * N ^ 2 ≤ 2 * γ := by rw [hN2]; linarith
  have hNg : lm * N ^ 2 ≤ 2 * gmax := by linarith
  have hsh' : lm * R ≤ (T + Kb * N) * N := hshift
  have hR : R ^ 2 ≤ s.osumEpsPsi B κ ε₀ r (θ.crossCorr s sbar) ε gmax * γ := by
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    have k1 : (lm * R) ^ 2 ≤ ((T + Kb * N) * N) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hlm.le hR0) hsh' 2
    have k2 : (T + Kb * N) ^ 2 ≤ 2 * T ^ 2 + 2 * Kb ^ 2 * N ^ 2 := by
      have e : 2 * T ^ 2 + 2 * Kb ^ 2 * N ^ 2 - (T + Kb * N) ^ 2 = (T - Kb * N) ^ 2 := by ring
      linarith [sq_nonneg (T - Kb * N)]
    have k3 : 2 * T ^ 2 + 2 * Kb ^ 2 * N ^ 2 ≤ 2 * T ^ 2 + 2 * Kb ^ 2 * (2 * gmax / lm) := by
      have : N ^ 2 ≤ 2 * gmax / lm := by rw [le_div_iff₀ hlm]; linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * Kb ^ 2)
      linarith
    have k4 : N ^ 2 ≤ 2 * γ / lm := by rw [le_div_iff₀ hlm]; linarith
    have hX0 : 0 ≤ 2 * T ^ 2 + 2 * Kb ^ 2 * (2 * gmax / lm) := by
      have := C.gmax0; positivity
    have k5 : ((T + Kb * N) * N) ^ 2 ≤
        (2 * T ^ 2 + 2 * Kb ^ 2 * (2 * gmax / lm)) * (2 * γ / lm) := by
      rw [mul_pow]
      exact mul_le_mul (k2.trans k3) k4 (sq_nonneg _) hX0
    have k6 : lm ^ 2 * R ^ 2 ≤ (2 * T ^ 2 + 2 * Kb ^ 2 * (2 * gmax / lm)) * (2 * γ / lm) := by
      rw [← mul_pow]; exact k1.trans k5
    have e : s.osumEpsPsi B κ ε₀ r (θ.crossCorr s sbar) ε gmax * γ =
        (2 * T ^ 2 + 2 * Kb ^ 2 * (2 * gmax / lm)) * (2 * γ / lm) / lm ^ 2 := by
      unfold osumEpsPsi; simp only [T, Kb, lm, lp]; field_simp; ring
    rw [e, le_div_iff₀ (pow_pos hlm 2), mul_comm]
    exact k6
  set z := √lp * √(n : ℝ) * √(sqNorm xδ)
  have hz0 : 0 ≤ z := by positivity
  have hz2 : z ^ 2 ≤ εsh * εadd * (n * γ) := by
    have e : z ^ 2 = lp * n * sqNorm xδ := by
      simp only [z]; rw [mul_pow, mul_pow, Real.sq_sqrt hlp.le, Real.sq_sqrt hn'.le,
        Real.sq_sqrt (sqNorm_nonneg _)]
    rw [e]
    have k1 : sqNorm xδ ≤ s.osumEpsPsi B κ ε₀ r (θ.crossCorr s sbar) ε gmax * γ :=
      hxδ.trans (by rw [← hR2]; exact hR)
    have k2 : lp * n * sqNorm xδ ≤ lp * n * (s.osumEpsPsi B κ ε₀ r (θ.crossCorr s sbar) ε gmax *
        γ) := mul_le_mul_of_nonneg_left k1 (mul_nonneg hlp.le hn'.le)
    have k3 : lp * s.osumEpsPsi B κ ε₀ r (θ.crossCorr s sbar) ε gmax * (n * γ) ≤
        εsh * εadd * (n * γ) := mul_le_mul_of_nonneg_right hpsi (mul_nonneg hn'.le hγ0)
    have e2 : lp * n * (s.osumEpsPsi B κ ε₀ r (θ.crossCorr s sbar) ε gmax * γ) =
        lp * s.osumEpsPsi B κ ε₀ r (θ.crossCorr s sbar) ε gmax * (n * γ) := by ring
    exact (k2.trans_eq e2).trans k3
  obtain ⟨u, hu⟩ : ∃ u, u = √(2 * k * Δ) + s.osumZeta θ O ω - √lp * εG := ⟨_, rfl⟩
  have hWge : u - z ≤ W ⬝ᵥ h0 := by
    rw [hWh]
    have k1 := hWx xG
    have k2 := hWx xδ
    have k3 : √lp * √(sqNorm xG) ≤ √lp * εG := mul_le_mul_of_nonneg_left hxG (Real.sqrt_nonneg _)
    have k4 : |√(n : ℝ) * (W ⬝ᵥ xδ)| ≤ z := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h := mul_le_mul_of_nonneg_left k2 (Real.sqrt_nonneg (n : ℝ))
      have e : √(n : ℝ) * (√lp * √(sqNorm xδ)) = √lp * √(n : ℝ) * √(sqNorm xδ) := by ring
      show _ ≤ √lp * √(n : ℝ) * √(sqNorm xδ)
      exact h.trans_eq e
    have k5 := neg_abs_le (W ⬝ᵥ xG)
    have k6 := neg_abs_le (√(n : ℝ) * (W ⬝ᵥ xδ))
    rw [hu]
    linarith only [k1, k3, k4, k5, k6]
  -- Step 7: Young's inequality `appE:eq:evid-young`
  obtain ⟨X, hXd⟩ : ∃ X, X = h0 ⬝ᵥ (S0 *ᵥ h0) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hXd ▸ (hS0q h0).1
  have hWX : (W ⬝ᵥ h0) ^ 2 ≤ X := by
    rw [hXd]
    have := C.w_cs hO hΔ h0
    rw [← Real.sqrt_sq_eq_abs] at this
    exact (Real.sqrt_le_sqrt_iff (hS0q h0).1).1 this
  have hY : (1 - εsh) * max u 0 ^ 2 - z ^ 2 / εsh ≤ X := by
    rcases le_or_gt u z with huz | huz
    · have hm : max u 0 ≤ z := max_le huz hz0
      have h1 : max u 0 ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (le_max_right _ _) hm 2
      have h2 : (1 - εsh) * z ^ 2 ≤ z ^ 2 / εsh := by
        rw [le_div_iff₀ hsh]
        have : (1 - εsh) * εsh ≤ 1 := by nlinarith only [hsh, hsh1]
        have := mul_le_mul_of_nonneg_left this (sq_nonneg z)
        linarith only [this]
      have h3 : (1 - εsh) * max u 0 ^ 2 ≤ (1 - εsh) * z ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by linarith only [hsh1])
      linarith only [h2, h3, hX0]
    · have hu0 : 0 < u := lt_of_le_of_lt hz0 huz
      rw [max_eq_left hu0.le]
      have h1 : (u - z) ^ 2 ≤ X :=
        (pow_le_pow_left₀ (by linarith only [huz]) hWge 2).trans hWX
      have h2 : 2 * u * z ≤ εsh * u ^ 2 + z ^ 2 / εsh := by
        rw [← sub_nonneg]
        have : εsh * u ^ 2 + z ^ 2 / εsh - 2 * u * z = (εsh * u - z) ^ 2 / εsh := by
          field_simp; ring
        rw [this]; positivity
      have e : (u - z) ^ 2 = u ^ 2 - 2 * u * z + z ^ 2 := by ring
      have h4 : 0 ≤ z ^ 2 := sq_nonneg z
      linarith only [h1, h2, e, h4]
  -- Step 8: the conclusion
  obtain ⟨F, hFd⟩ : ∃ F, F = (1 - εom) * fΘ * f1 * f2 := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by
    rw [hFd]; have := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - εom) hfΘ)
      hf1.le) hf2.le; exact this
  have hF1 : F ≤ 1 := by
    rw [hFd]
    have k1 : (1 - εom) * fΘ ≤ 1 := by
      have := mul_le_mul (by linarith only [hom0] : 1 - εom ≤ 1) hfΘ1 hfΘ zero_le_one
      linarith only [this]
    have k2 : (1 - εom) * fΘ * f1 ≤ 1 := by
      have := mul_le_mul k1 hf11 hf1.le zero_le_one; linarith only [this]
    have := mul_le_mul k2 hf21 hf2.le zero_le_one; linarith only [this]
  have hfin1 : 1 / 2 * F * X ≤ (1 - εom) * (n * Θ) := by
    have k := mul_le_mul_of_nonneg_left hnΘ (by linarith only [hom1] : 0 ≤ 1 - εom)
    have e : 1 / 2 * F * X = (1 - εom) * (1 / 2 * (fΘ * f1 * f2) * (n * q0)) := by
      rw [hFd, hXd, hh0]; ring
    linarith only [k, e]
  have hfin2 : 1 / 2 * F * ((1 - εsh) * max u 0 ^ 2 - z ^ 2 / εsh) ≤ 1 / 2 * F * X :=
    mul_le_mul_of_nonneg_left hY (by linarith only [hF0])
  have hfin3 : 1 / 2 * F * (z ^ 2 / εsh) ≤ εadd / 2 * (n * γ) := by
    have hzz : 0 ≤ z ^ 2 / εsh := div_nonneg (sq_nonneg z) hsh.le
    have k1 : 1 / 2 * F * (z ^ 2 / εsh) ≤ 1 / 2 * (z ^ 2 / εsh) := by
      have := mul_le_mul_of_nonneg_right hF1 hzz
      linarith only [this]
    have k2 : z ^ 2 / εsh ≤ εadd * (n * γ) := by
      rw [div_le_iff₀ hsh]; linarith only [hz2]
    linarith only [k1, k2]
  have hDO : osumDO (F * (1 - εsh)) εG lp k Δ (s.osumZeta θ O ω) =
      1 / 2 * F * ((1 - εsh) * max u 0 ^ 2) := by
    unfold osumDO; rw [hu]; ring
  rw [← hFd, hDO]
  have e3 : 1 / 2 * F * ((1 - εsh) * max u 0 ^ 2 - z ^ 2 / εsh) =
      1 / 2 * F * ((1 - εsh) * max u 0 ^ 2) - 1 / 2 * F * (z ^ 2 / εsh) := by ring
  linarith only [hfin1, hfin2, hfin3, e3]


end OsumCtx

end Scales

end BayesEIVR
