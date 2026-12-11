import BayesEIVR.AppE.SumAux5

/-!
# The omission part of the capped sum: the score-bias envelope and the local log-odds

Paper: Appendix E, proof of Proposition `appE:prop:sum` (main.tex 5273-5682): the first bound of
`appE:eq:env-bounds` (`OsumCtx.env_L`) and the local log-odds bound `appE:eq:local-odds`
(`OsumCtx.local_odds`), proved from Theorem `appA:thm:omit` (`omit_core`), the odds identity
`appA:eq:odds` (`posterior_odds`) and Young's inequality `appE:eq:local-young`.

See `AppE/SumAux5.lean` for the constants and the departures.
-/

open MeasureTheory Matrix Filter Topology Set

namespace BayesEIVR

namespace Scales

variable {s : Scales} {n p : ℕ} {θ : Truth n p}

/-- `|U| = |S| + |S₀ \ S|` for `U = S₀ ∪ (S \ S₀)`. -/
lemma osum_card_U (S : Finset (Fin p)) :
    (osumU θ S).card = S.card + (θ.supp \ S).card := by
  have e : osumU θ S = S ∪ (θ.supp \ S) := by
    ext j
    simp only [osumU, Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [e, Finset.card_union_of_disjoint Finset.disjoint_sdiff]

/-- `log(nλ/(2π)) ≤ log n + log₊ λ` for `n, λ > 0`. -/
lemma osum_log_le {n lp : ℝ} (hn : 0 < n) (hlp : 0 < lp) :
    Real.log (n * lp / (2 * Real.pi)) ≤ Real.log n + max (Real.log lp) 0 := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hn.ne' hlp.ne']
  have : 0 < Real.log (2 * Real.pi) := Real.log_pos (by nlinarith [Real.pi_gt_three])
  have := le_max_left (Real.log lp) 0
  linarith

namespace OsumCtx

variable {sbar : ℕ} {B κ δ ε₀ r ε gmax : ℝ} {ω : Noise n p}
  (C : s.OsumCtx θ sbar B κ δ ε₀ r ε gmax ω)
include C

/-- The envelope `‖L̃_O‖ ≤ |O|^{1/2}a₁ + K_L‖d̂_S‖` of `appE:eq:env-bounds`. -/
theorem env_L {S : Finset (Fin p)} (hS : S.card ≤ sbar) (hO : (θ.supp \ S).Nonempty)
    {bS : S → ℝ} (hmin : s.IsMinimizer (s.data θ ω) S bS)
    (hcoer : ∀ z, s.lamMinus ε₀ B * sqNorm z ≤ z ⬝ᵥ (s.hess (s.data θ ω) S bS *ᵥ z))
    (hbS : √(sqNorm bS) ≤ B + r + r / 2)
    (hclose : √(sqNorm (bS - rS (osum_subset_U S) (s.bhat (s.data θ ω) (osumU θ S)))) ≤
      √(s.lamPlus B κ / s.lamMinus ε₀ B) * √(sqNorm (rD S (s.bhat (s.data θ ω) (osumU θ S))))) :
    √(sqNorm (s.Ltilde (s.data θ ω) S (osumU θ S) bS)) ≤
      √((θ.supp \ S).card : ℝ) * s.osumA1 B ε₀ r (θ.coherence s) (θ.crossCorr s sbar)
          (s.tol θ κ B (Real.log n) 0) ε gmax +
        s.osumKL B κ ε₀ r * √(sqNorm (rD S (s.bhat (s.data θ ω) (osumU θ S)))) := by
  classical
  set D := s.data θ ω
  set U := osumU θ S
  have hSU : S ⊆ U := osum_subset_U S
  have hU : U ∈ θ.calU sbar := osum_U_mem hS
  set M := s.hess D S bS
  set h := M⁻¹ *ᵥ bS
  have hlm := C.lm_pos
  have hr := C.r_pos
  have hB := C.B_nonneg
  have hω := s.ω_pos
  have hBh : 0 ≤ B + r + r / 2 := by linarith
  obtain ⟨-, -, -, hinv⟩ := coercive_inv hlm hcoer
  -- `‖h‖ ≤ B_h/λ₋`
  set nh := √(sqNorm h)
  have hnh : nh ≤ (B + r + r / 2) / s.lamMinus ε₀ B :=
    (hinv bS).trans (div_le_div_of_nonneg_right hbS hlm.le)
  -- `‖h_A‖`
  set hA : S → ℝ := fun i ↦ if (i : Fin p) ∈ θ.supp then 0 else h i
  set bA : S → ℝ := fun i ↦ if (i : Fin p) ∈ θ.supp then 0 else bS i
  set nA := √(sqNorm hA)
  set nb := √(sqNorm bA)
  have hA1 := C.env_hA hS hmin hcoer hbS
  set t := s.osumThp (θ.crossCorr s sbar) ε
  have ht0 := C.thp_nonneg
  have htle := C.thp_le
  have hι1 : 0 ≤ s.osumIota := by unfold osumIota; have := s.σ_pos; have := s.τβ_pos; positivity
  -- `‖b̂_{S,A}‖ ≤ (λ₊/λ₋)^{1/2}d + (2γ_max/λ₋)^{1/2}`
  set d := √(sqNorm (rD S (s.bhat D U)))
  set bU := s.bhat D U
  set b0 := s.bhat D θ.supp
  have hstep := C.step (A := S \ θ.supp) ((Finset.card_le_card Finset.sdiff_subset).trans hS)
  have hγ := (C.gamma (A := S \ θ.supp) (fun j hj ↦ Finset.mem_compl.2 (Finset.mem_sdiff.1 hj).2)
    ((Finset.card_le_card Finset.sdiff_subset).trans hS)).2
  have hδ : √(sqNorm (bU - pad U b0)) ≤ √(2 * gmax / s.lamMinus ε₀ B) := by
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hlm]; linarith
  have hbA : nb ≤ √(s.lamPlus B κ / s.lamMinus ε₀ B) * d + √(2 * gmax / s.lamMinus ε₀ B) := by
    have e : bA = (fun i : S ↦ if (i : Fin p) ∈ θ.supp then 0 else (bS - rS hSU bU) i) +
        (fun i : S ↦ if (i : Fin p) ∈ θ.supp then 0 else rS hSU (bU - pad U b0) i) := by
      funext i
      by_cases hi : (i : Fin p) ∈ θ.supp
      · simp [bA, hi]
      · simp only [bA, hi, ite_false, Pi.add_apply, Pi.sub_apply, rS]
        rw [pad_not_mem b0 (⟨i, hSU i.2⟩ : U) hi]; ring
    have h1 := (osum_sqNorm_mask_le (fun i : S ↦ (i : Fin p) ∈ θ.supp) (bS - rS hSU bU)).2
    have h2 := (osum_sqNorm_mask_le (fun i : S ↦ (i : Fin p) ∈ θ.supp)
      (rS hSU (bU - pad U b0))).2
    have h3 := sqNorm_rS_le hSU (bU - pad U b0)
    simp only [nb]
    rw [e]
    refine (sqrt_sqNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Real.sqrt_le_sqrt h1).trans hclose
    · exact (Real.sqrt_le_sqrt (h2.trans h3)).trans hδ
  -- `λ₋‖h_A‖ ≤ ‖b̂_{S,A}‖ + (ϑ' + ιB_h‖b̂_{S,A}‖)B_h/λ₋`
  have hnA : nA ≤ s.osumK1 B ε₀ r * nb + t * (B + r + r / 2) / s.lamMinus ε₀ B ^ 2 := by
    have k1 : (t + s.osumIota * (B + r + r / 2) * nb) * nh ≤
        (t + s.osumIota * (B + r + r / 2) * nb) * ((B + r + r / 2) / s.lamMinus ε₀ B) :=
      mul_le_mul_of_nonneg_left hnh (add_nonneg ht0 (by positivity))
    have k2 : s.lamMinus ε₀ B * nA ≤ nb + (t + s.osumIota * (B + r + r / 2) * nb) *
        ((B + r + r / 2) / s.lamMinus ε₀ B) := by linarith
    rw [← mul_le_mul_iff_of_pos_left hlm]
    calc s.lamMinus ε₀ B * nA ≤ _ := k2
      _ = s.lamMinus ε₀ B * (s.osumK1 B ε₀ r * nb + t * (B + r + r / 2) /
            s.lamMinus ε₀ B ^ 2) := by
          unfold osumK1; field_simp; ring
  -- the bilinear bound on `L̃`
  set c1 := s.α ^ 2 * √((θ.supp \ S).card : ℝ) * θ.coherence s +
    s.ω * s.tol θ κ B (Real.log n) 0
  have hϑ0 : 0 ≤ θ.coherence s := Real.iSup_nonneg fun _ ↦ Real.sqrt_nonneg _
  have he0 : 0 ≤ s.tol θ κ B (Real.log n) 0 := tol_zero_nonneg_of_mem C.base
  have hc1 : 0 ≤ c1 := by positivity
  have hdot : √(sqNorm (s.Ltilde D S U bS)) ≤ c1 * nh + t * nA := by
    refine sqrt_sqNorm_le_of_dot (by positivity) fun w ↦ ?_
    have e1 : s.Ltilde D S U bS = blkOS hSU (s.H D U) *ᵥ h := rD_mulVec_pad hSU _ _
    rw [e1, dotProduct_comm, dot_blkOS hSU, s.osum_H_dot]
    set X := extZero (padD S w)
    set Y := extZero (pad U h)
    have hXs : ∀ j ∉ θ.supp \ S, X j = 0 := by
      intro j hj
      by_cases hjU : j ∈ U
      · rw [show X j = padD S w ⟨j, hjU⟩ from extZero_coe _ ⟨j, hjU⟩]
        by_cases hjS : j ∈ S
        · exact padD_mem w ⟨j, hjU⟩ hjS
        · exfalso; refine hj (Finset.mem_sdiff.2 ⟨?_, hjS⟩)
          rcases Finset.mem_union.1 hjU with h' | h'
          · exact h'
          · exact absurd (Finset.mem_sdiff.1 h').1 hjS
      · exact extZero_of_not_mem _ hjU
    have hYe : Y = extZero h := extZero_pad' hSU h
    have hYs : ∀ j ∉ S, Y j = 0 := fun j hj ↦ by rw [hYe]; exact extZero_of_not_mem h hj
    have hb := C.env_bilin hS hXs hYs
    have hXn : √(sqNorm X) = √(sqNorm w) := by rw [sqNorm_extZero, sqNorm_padD hSU]
    have hYT : √(sqNorm (fun j ↦ if j ∈ θ.supp then Y j else 0)) ≤ nh := by
      refine (Real.sqrt_le_sqrt (osum_sqNorm_mask_le (fun j ↦ j ∈ θ.supp) Y).1).trans ?_
      rw [hYe, sqNorm_extZero]
    have hYA : (fun j ↦ if j ∈ θ.supp then 0 else Y j) = extZero hA := by
      funext j
      by_cases hjS : j ∈ S
      · rw [show extZero hA j = hA ⟨j, hjS⟩ from extZero_coe _ ⟨j, hjS⟩, hYe,
          show extZero h j = h ⟨j, hjS⟩ from extZero_coe _ ⟨j, hjS⟩]
      · rw [extZero_of_not_mem _ hjS, hYe, extZero_of_not_mem _ hjS]; simp
    rw [hYA, hXn, sqNorm_extZero] at hb
    refine hb.trans ?_
    have := mul_le_mul_of_nonneg_left hYT (mul_nonneg hc1 (Real.sqrt_nonneg (sqNorm w)))
    nlinarith [Real.sqrt_nonneg (sqNorm w)]
  -- assembling
  have hO1 : (1 : ℝ) ≤ √((θ.supp \ S).card : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hO.card_pos
  have hK10 : 0 ≤ s.osumK1 B ε₀ r := by unfold osumK1; positivity
  have hsq0 : 0 ≤ √(2 * gmax / s.lamMinus ε₀ B) := Real.sqrt_nonneg _
  have hKL : t * s.osumK1 B ε₀ r * √(s.lamPlus B κ / s.lamMinus ε₀ B) ≤ s.osumKL B κ ε₀ r := by
    unfold osumKL
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htle hK10) (Real.sqrt_nonneg _)
  have hc1' : c1 * nh ≤ √((θ.supp \ S).card : ℝ) * (s.α ^ 2 * θ.coherence s +
      s.ω * s.tol θ κ B (Real.log n) 0) * (B + r + r / 2) / s.lamMinus ε₀ B := by
    have k : c1 ≤ √((θ.supp \ S).card : ℝ) * (s.α ^ 2 * θ.coherence s +
        s.ω * s.tol θ κ B (Real.log n) 0) := by
      have := le_mul_of_one_le_left (by positivity : 0 ≤ s.ω * s.tol θ κ B (Real.log n) 0) hO1
      simp only [c1]; nlinarith
    calc c1 * nh ≤ c1 * ((B + r + r / 2) / s.lamMinus ε₀ B) := mul_le_mul_of_nonneg_left hnh hc1
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right k (by positivity)
  have htA : t * nA ≤ s.osumKL B κ ε₀ r * d + t * s.osumK1 B ε₀ r *
      √(2 * gmax / s.lamMinus ε₀ B) + t ^ 2 * (B + r + r / 2) / s.lamMinus ε₀ B ^ 2 := by
    have k1 := mul_le_mul_of_nonneg_left hnA ht0
    have k2 : t * (s.osumK1 B ε₀ r * nb) ≤ t * s.osumK1 B ε₀ r *
        (√(s.lamPlus B κ / s.lamMinus ε₀ B) * d + √(2 * gmax / s.lamMinus ε₀ B)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hbA (mul_nonneg ht0 hK10)
    have k3 : t * s.osumK1 B ε₀ r * √(s.lamPlus B κ / s.lamMinus ε₀ B) * d ≤
        s.osumKL B κ ε₀ r * d := mul_le_mul_of_nonneg_right hKL (Real.sqrt_nonneg _)
    have e : t * (s.osumK1 B ε₀ r * nb + t * (B + r + r / 2) / s.lamMinus ε₀ B ^ 2) =
        t * (s.osumK1 B ε₀ r * nb) + t ^ 2 * (B + r + r / 2) / s.lamMinus ε₀ B ^ 2 := by ring
    nlinarith
  have hfin : (s.α ^ 2 * θ.coherence s + s.ω * s.tol θ κ B (Real.log n) 0) *
        (B + r + r / 2) / s.lamMinus ε₀ B * √((θ.supp \ S).card : ℝ) +
      t * s.osumK1 B ε₀ r * √(2 * gmax / s.lamMinus ε₀ B) +
      t ^ 2 * (B + r + r / 2) / s.lamMinus ε₀ B ^ 2 ≤
      √((θ.supp \ S).card : ℝ) * s.osumA1 B ε₀ r (θ.coherence s) (θ.crossCorr s sbar)
        (s.tol θ κ B (Real.log n) 0) ε gmax := by
    have k1 := le_mul_of_one_le_left (mul_nonneg (mul_nonneg ht0 hK10) hsq0) hO1
    have k2 := le_mul_of_one_le_left
      (by positivity : 0 ≤ t ^ 2 * (B + r + r / 2) / s.lamMinus ε₀ B ^ 2) hO1
    have e3 : s.osumA1 B ε₀ r (θ.coherence s) (θ.crossCorr s sbar)
        (s.tol θ κ B (Real.log n) 0) ε gmax =
        (s.α ^ 2 * θ.coherence s + s.ω * s.tol θ κ B (Real.log n) 0) *
          (B + r + r / 2) / s.lamMinus ε₀ B +
        t * s.osumK1 B ε₀ r * √(2 * gmax / s.lamMinus ε₀ B) +
        t ^ 2 * (B + r + r / 2) / s.lamMinus ε₀ B ^ 2 := rfl
    rw [e3, mul_add, mul_add]
    have e4 := mul_comm ((s.α ^ 2 * θ.coherence s + s.ω * s.tol θ κ B (Real.log n) 0) *
          (B + r + r / 2) / s.lamMinus ε₀ B) (√((θ.supp \ S).card : ℝ))
    linarith
  have e2 : √((θ.supp \ S).card : ℝ) * (s.α ^ 2 * θ.coherence s +
      s.ω * s.tol θ κ B (Real.log n) 0) * (B + r + r / 2) / s.lamMinus ε₀ B =
      (s.α ^ 2 * θ.coherence s + s.ω * s.tol θ κ B (Real.log n) 0) *
        (B + r + r / 2) / s.lamMinus ε₀ B * √((θ.supp \ S).card : ℝ) := by ring
  linarith

set_option maxHeartbeats 1000000 in
-- a long chain of estimates
/-- The local log-odds bound `appE:eq:local-odds`: for `S ∈ 𝒞` with `O = S₀ \ S ≠ ∅`, under the
size conditions of Theorem `appA:thm:omit` and `8(c₃ + c₄K_L)s̄ ≤ ε^{om}λ₋n`,
`log{Π(S)/Π(S ∪ S₀)} ≤ |O|(W + ½log₊λ₊ + e^{om}) - (1 - ε^{om})nΘ_S + Υ^{om}`, for the posterior
restricted to any class containing `S` and `S ∪ S₀`. -/
theorem local_odds {S : Finset (Fin p)} (hS : S.card ≤ sbar) (hO : (θ.supp \ S).Nonempty)
    (hΘS : s.minJ (s.data θ ω) S - s.minJ (s.data θ ω) (osumU θ S) ≤ s.osumc1 B κ ε₀ r)
    (hSn : (S.card : ℝ) ≤ s.osumc2 B κ ε₀ r * n)
    (hnc : s.osumc7 B κ ε₀ r * (((osumU θ S).card : ℝ) + 2) *
      Real.log (s.osumc7 B κ ε₀ r * n) ≤ n)
    {εom : ℝ} (hεom : 0 < εom)
    (hquad : 8 * (s.osumc3 B κ ε₀ r + s.osumc4 B κ ε₀ r * s.osumKL B κ ε₀ r) * sbar ≤
      εom * s.lamMinus ε₀ B * n)
    (πn : ℝ) {𝒞 : Finset (Finset (Fin p))} (hS𝒞 : S ∈ 𝒞) (hU𝒞 : osumU θ S ∈ 𝒞) :
    Real.log (s.posterior (s.data θ ω) πn 𝒞 S / s.posterior (s.data θ ω) πn 𝒞 (osumU θ S)) ≤
      (θ.supp \ S).card * (s.Λ πn + Real.log n / 2 + max (Real.log (s.lamPlus B κ)) 0 / 2 +
        s.osumEom B κ ε₀ r n sbar (s.osumA1 B ε₀ r (θ.coherence s) (θ.crossCorr s sbar)
          (s.tol θ κ B (Real.log n) 0) ε gmax)
          (s.osumA2 (θ.coherence s) (θ.crossCorr s sbar) (s.tol θ κ B (Real.log n) 0) ε) εom) -
        (1 - εom) * (n * (s.minJ (s.data θ ω) S - s.minJ (s.data θ ω) (osumU θ S))) +
        s.osumUps B κ ε₀ r n εom := by
  set D := s.data θ ω
  set U := osumU θ S
  have hSU : S ⊆ U := osum_subset_U S
  have hU : U ∈ θ.calU sbar := osum_U_mem hS
  have hlm := C.lm_pos
  have hr := C.r_pos
  have hM3 := C.M3_nonneg
  have hB := C.B_nonneg
  have hlp : 0 < s.lamPlus B κ := hlm.trans_le C.lm_le_lp
  have hn' : (0 : ℝ) < n := by exact_mod_cast C.hn
  have hΘm : 0 < s.osumTm B ε₀ r := by
    unfold osumTm; have := C.geo.hε; have := s.DeltaM_pos (B := B) hr; positivity
  have hCy : 0 ≤ s.osumCy B κ := by
    unfold osumCy; have := C.geo.hκ; positivity
  have H := C.omitHyp hU
  have core := omit_core s hr hlm C.lm_le_lp hΘm hM3 C.hn hSU H hΘS hSn hnc
  obtain ⟨hgap, hempty, hne⟩ := core
  obtain ⟨-, hc3, hc4, hc5, hc6⟩ := om_consts_pos s hr hlm hlp hM3 (by linarith : 0 ≤ B + r) hCy
  -- the odds identity
  have hmS := (s.m_pos_and_le D S C.hn).1
  have hmU := (s.m_pos_and_le D U C.hn).1
  have hodds : Real.log (s.posterior D πn 𝒞 S / s.posterior D πn 𝒞 U) =
      (θ.supp \ S).card * s.Λ πn + Real.log (s.m D S / s.m D U) := by
    rw [s.posterior_odds D C.hn πn hS𝒞 hU𝒞, Real.log_mul (Real.exp_pos _).ne'
      (div_pos hmS hmU).ne', Real.log_exp, osum_card_U S]
    push_cast; ring
  have hcard : ((U.card - S.card : ℕ) : ℝ) = (θ.supp \ S).card := by
    rw [osum_card_U S, Nat.add_sub_cancel_left]
  have hlog := osum_log_le hn' hlp
  set Θ := s.minJ D S - s.minJ D U
  set k := ((θ.supp \ S).card : ℝ)
  have hk : 1 ≤ k := Nat.one_le_cast.mpr hO.card_pos
  set a1 := s.osumA1 B ε₀ r (θ.coherence s) (θ.crossCorr s sbar)
    (s.tol θ κ B (Real.log n) 0) ε gmax
  set a2 := s.osumA2 (θ.coherence s) (θ.crossCorr s sbar) (s.tol θ κ B (Real.log n) 0) ε
  set c3 := s.osumc3 B κ ε₀ r
  set c4 := s.osumc4 B κ ε₀ r
  set c5 := s.osumc5 B κ ε₀ r
  set c6 := s.osumc6 B κ ε₀ r
  set eom := s.osumEom B κ ε₀ r n sbar a1 a2 εom
  set Υ := s.osumUps B κ ε₀ r n εom
  have hc3' : 0 < c3 := hc3
  have hc4' : 0 < c4 := hc4
  have hc5' : 0 < c5 := hc5
  have hc6' : 0 < c6 := hc6
  have heom : 0 ≤ eom := by unfold eom osumEom; positivity
  have hΥ : Real.log 4 ≤ Υ := by
    unfold Υ osumUps
    have : 0 ≤ 2 * c6 ^ 2 / (s.lamMinus ε₀ B * εom * n) := by positivity
    linarith
  have hΘ0 : 0 ≤ Θ := le_trans (mul_nonneg (by linarith) (sqNorm_nonneg _)) hgap
  have hW : k * s.Λ πn + k / 2 * Real.log (n * s.lamPlus B κ / (2 * Real.pi)) ≤
      k * (s.Λ πn + Real.log n / 2 + max (Real.log (s.lamPlus B κ)) 0 / 2) := by
    have := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ k / 2)
    nlinarith
  rw [hodds]
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · -- `S = ∅`
    have h0 := hempty hS0
    rw [hcard] at h0
    have h2 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have : 0 ≤ εom * (n * Θ) := by positivity
    have : 0 ≤ k * eom := by positivity
    linarith
  · obtain ⟨bS, hmin, -, hcoer, hbS, hclose, hlogm, -⟩ := hne hSne
    rw [hcard] at hlogm
    have hH := C.env_H hS hO
    have hL := C.env_L hS hO hmin hcoer hbS hclose
    set d := √(sqNorm (rD S (s.bhat D U)))
    have hd0 : 0 ≤ d := Real.sqrt_nonneg _
    have hd2 : s.lamMinus ε₀ B * d ^ 2 ≤ 2 * Θ := by
      rw [Real.sq_sqrt (sqNorm_nonneg _)]; linarith
    have hsk : √k * √k = k := Real.mul_self_sqrt (by linarith)
    have hS' : (S.card : ℝ) ≤ sbar := by exact_mod_cast hS
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have ha1 : 0 ≤ a1 := by
      unfold a1 osumA1
      have := C.thp_nonneg
      have : 0 ≤ s.osumK1 B ε₀ r := by
        unfold osumK1 osumIota; have := s.σ_pos; have := s.τβ_pos; have := s.ω_pos; positivity
      have := tol_zero_nonneg_of_mem C.base
      have : 0 ≤ θ.coherence s := Real.iSup_nonneg fun _ ↦ Real.sqrt_nonneg _
      have := s.ω_pos
      positivity
    have ha2 : 0 ≤ a2 := by
      unfold a2 osumA2
      have := C.thp_nonneg
      have := tol_zero_nonneg_of_mem C.base
      have : 0 ≤ θ.coherence s := Real.iSup_nonneg fun _ ↦ Real.sqrt_nonneg _
      have := s.ω_pos
      positivity
    have hKL : 0 ≤ s.osumKL B κ ε₀ r := by
      unfold osumKL osumK1 osumIota
      have := s.σ_pos; have := s.τβ_pos; have := s.ω_pos; have := C.geo.hκ; positivity
    -- the terms of `appA:eq:omit`
    set e := εom * s.lamMinus ε₀ B * n with he
    have he0 : 0 < e := by positivity
    have T4 : c4 * S.card * √(sqNorm (s.Ltilde D S U bS)) * d ≤
        c4 * sbar * √k * a1 * d + c4 * s.osumKL B κ ε₀ r * sbar * d ^ 2 := by
      have := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ c4 * S.card * d)
      have := mul_le_mul_of_nonneg_right hS' (by positivity :
        0 ≤ c4 * (√k * a1 + s.osumKL B κ ε₀ r * d) * d)
      nlinarith
    have T5 : c5 * ((S.card : ℝ) ^ 2 / n) * opNormRect (blkOS hSU (s.H D U)) * d ≤
        c5 * ((sbar : ℝ) ^ 2 / n) * √k * a2 * d := by
      have h1 : (S.card : ℝ) ^ 2 / n ≤ (sbar : ℝ) ^ 2 / n :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hS0 hS' 2) hn'.le
      have h2 := opNormRect_nonneg (blkOS hSU (s.H D U))
      have h3 : (0 : ℝ) ≤ (sbar : ℝ) ^ 2 / n := by positivity
      calc _ ≤ c5 * ((sbar : ℝ) ^ 2 / n) * opNormRect (blkOS hSU (s.H D U)) * d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 hc5'.le) h2) hd0
        _ ≤ c5 * ((sbar : ℝ) ^ 2 / n) * (√k * a2) * d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH
              (mul_nonneg hc5'.le h3)) hd0
        _ = _ := by ring
    have T3 : c3 * S.card * sqNorm (rD S (s.bhat D U)) ≤ c3 * sbar * d ^ 2 := by
      rw [Real.sq_sqrt (sqNorm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS' hc3'.le) (sqNorm_nonneg _)
    -- Young's inequality on the three linear terms
    have Y1 := osum_young (X := c4 * sbar * √k * a1) (d := d) he0
    have Y2 := osum_young (X := c5 * ((sbar : ℝ) ^ 2 / n) * √k * a2) (d := d) he0
    have Y3 := osum_young (X := c6) (d := d) he0
    have hq1 : e / 8 * d ^ 2 ≤ εom / 4 * (n * Θ) := by
      have e1 : e / 8 * d ^ 2 = εom * n / 8 * (s.lamMinus ε₀ B * d ^ 2) := by rw [he]; ring
      rw [e1]
      calc εom * n / 8 * (s.lamMinus ε₀ B * d ^ 2) ≤ εom * n / 8 * (2 * Θ) :=
            mul_le_mul_of_nonneg_left hd2 (by positivity)
        _ = εom / 4 * (n * Θ) := by ring
    have hq2 : (c3 + c4 * s.osumKL B κ ε₀ r) * sbar * d ^ 2 ≤ εom / 4 * (n * Θ) := by
      have k1 : (c3 + c4 * s.osumKL B κ ε₀ r) * sbar * (s.lamMinus ε₀ B * d ^ 2) ≤
          (c3 + c4 * s.osumKL B κ ε₀ r) * sbar * (2 * Θ) :=
        mul_le_mul_of_nonneg_left hd2 (by positivity)
      have k2 : (c3 + c4 * s.osumKL B κ ε₀ r) * sbar * (2 * Θ) * 8 ≤
          εom * s.lamMinus ε₀ B * n * (2 * Θ) := by
        have := mul_le_mul_of_nonneg_right hquad (by positivity : 0 ≤ 2 * Θ)
        linarith
      have k3 : (c3 + c4 * s.osumKL B κ ε₀ r) * sbar * d ^ 2 * s.lamMinus ε₀ B ≤
          εom / 4 * (n * Θ) * s.lamMinus ε₀ B := by linarith
      exact le_of_mul_le_mul_right k3 hlm
    have hX1 : 2 * (c4 * sbar * √k * a1) ^ 2 / e =
        k * (2 / (s.lamMinus ε₀ B * εom) * (c4 ^ 2 * ((sbar : ℝ) ^ 2 * a1 ^ 2 / n))) := by
      rw [he, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; field_simp
    have hX2 : 2 * (c5 * ((sbar : ℝ) ^ 2 / n) * √k * a2) ^ 2 / e =
        k * (2 / (s.lamMinus ε₀ B * εom) * (c5 ^ 2 * ((sbar : ℝ) ^ 4 * a2 ^ 2 / (n : ℝ) ^ 3)))
        := by
      rw [he, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; field_simp
    have hX3 : 2 * c6 ^ 2 / e = 2 * c6 ^ 2 / (s.lamMinus ε₀ B * εom * n) := by
      rw [he]; ring_nf
    have heom' : k * eom = k * (2 / (s.lamMinus ε₀ B * εom) * (c4 ^ 2 * ((sbar : ℝ) ^ 2 *
        a1 ^ 2 / n))) + k * (2 / (s.lamMinus ε₀ B * εom) * (c5 ^ 2 * ((sbar : ℝ) ^ 4 *
        a2 ^ 2 / (n : ℝ) ^ 3))) := by
      unfold eom osumEom; ring
    have hΥ' : Υ = 2 * c6 ^ 2 / (s.lamMinus ε₀ B * εom * n) + Real.log 4 := rfl
    have hlogm' : Real.log (s.m D S / s.m D U) ≤
        k / 2 * Real.log (n * s.lamPlus B κ / (2 * Real.pi)) - n * Θ +
          c3 * S.card * sqNorm (rD S (s.bhat D U)) +
          c4 * S.card * √(sqNorm (s.Ltilde D S U bS)) * d +
          c5 * ((S.card : ℝ) ^ 2 / n) * opNormRect (blkOS hSU (s.H D U)) * d +
          c6 * d + Real.log 4 := hlogm
    linarith

end OsumCtx

end Scales

end BayesEIVR
