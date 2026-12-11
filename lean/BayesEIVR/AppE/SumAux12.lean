import BayesEIVR.AppE.SumAux11

/-!
# The omission part of the capped sum: the bound at a fixed `n`

Paper: Appendix E, proof of Proposition `appE:prop:sum` (main.tex 5655-5680), at a fixed `n` on
`𝓔_co ∩ 𝓔_G`: the three classes of capped competitors are bounded through `appE:eq:local-odds`,
`appE:eq:evidence` and `appE:eq:rankfree-sum`, and summed with `osum_sum_bound`
(`OsumCtx.display`). The posterior is the unrestricted one (`Finset.univ`).
-/

open MeasureTheory Matrix Filter Topology Set

namespace BayesEIVR

namespace Scales

variable {s : Scales} {n p : ℕ} {θ : Truth n p}

namespace OsumCtx

variable {sbar : ℕ} {B κ δ ε₀ r ε gmax : ℝ} {ω : Noise n p}
  (C : s.OsumCtx θ sbar B κ δ ε₀ r ε gmax ω)
include C

lemma post_pos (πn : ℝ) (S : Finset (Fin p)) :
    0 < s.posterior (s.data θ ω) πn Finset.univ S := by
  have hsum : 0 < ∑ T ∈ (Finset.univ : Finset (Finset (Fin p))), s.weight (s.data θ ω) πn T :=
    Finset.sum_pos (fun T _ ↦ s.weight_pos _ C.hn πn T) ⟨S, Finset.mem_univ _⟩
  simp only [posterior, Finset.mem_univ, if_true]
  exact div_pos (s.weight_pos _ C.hn πn S) hsum

/-- The realized gain is the difference of the minima. -/
lemma gain_eq {A : Finset (Fin p)} :
    s.gain θ (s.data θ ω) A =
      s.minJ (s.data θ ω) θ.supp - s.minJ (s.data θ ω) (θ.supp ∪ A) := by
  rw [Scales.gain, (s.isMinimizer_iff _ _ _).1 (s.bhat_isMinimizer C.hn _ _),
    (s.isMinimizer_iff _ _ _).1 (s.bhat_isMinimizer C.hn _ _)]

/-- The rank-free bound per support: if `Θ_S > ε_Θ`, then `Π(S)/Π(S₀) ≤ e^{M}`,
`M = |S₀|Λ - n(ε_Θ - γ_max) + s̄ log K₆ + (|S₀|/2)log(nλ₊/(2π)) + 2log 2`. -/
theorem odds_rankfree (πn : ℝ) {εΘ : ℝ} (hΛ : 0 ≤ s.Λ πn) (hs0 : 1 ≤ θ.supp.card)
    (hχ : 4 * (θ.supp.card : ℝ) ≤ n * s.lamPlus B κ * (r / 2) ^ 2)
    {S : Finset (Fin p)} (hS : S.card ≤ sbar)
    (hΘ : εΘ < s.minJ (s.data θ ω) S - s.minJ (s.data θ ω) (osumU θ S)) :
    s.posterior (s.data θ ω) πn Finset.univ S / s.posterior (s.data θ ω) πn Finset.univ θ.supp ≤
      Real.exp (θ.supp.card * s.Λ πn - n * (εΘ - gmax) + sbar * Real.log (s.osumK6 B κ) +
        θ.supp.card / 2 * Real.log (n * s.lamPlus B κ / (2 * Real.pi)) + 2 * Real.log 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast C.hn
  have hK6 : 0 ≤ Real.log (s.osumK6 B κ) := Real.log_nonneg (le_max_right _ _)
  have hlog := C.rankfree hs0 hχ S πn (Finset.mem_univ S) (Finset.mem_univ θ.supp)
  rw [← Real.exp_log (div_pos (C.post_pos πn S) (C.post_pos πn θ.supp))]
  refine Real.exp_le_exp.2 (hlog.trans ?_)
  have hγ := (C.gamma (A := S \ θ.supp) (osum_sdiff_compl S)
    ((Finset.card_le_card Finset.sdiff_subset).trans hS)).2
  have k1 : ((θ.supp.card : ℝ) - S.card) * s.Λ πn ≤ θ.supp.card * s.Λ πn := by
    have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith
  have k2 : (S.card : ℝ) * Real.log (s.osumK6 B κ) ≤ sbar * Real.log (s.osumK6 B κ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hK6
  have k3 : n * (εΘ - gmax) ≤ n * (s.minJ (s.data θ ω) S - s.minJ (s.data θ ω) θ.supp) := by
    refine mul_le_mul_of_nonneg_left ?_ hn'.le
    have e : osumU θ S = θ.supp ∪ (S \ θ.supp) := rfl
    rw [e] at hΘ
    linarith
  linarith

set_option maxHeartbeats 1000000 in
-- the combination of the local odds and the evidence
/-- The local bound per support: if `O = S₀ \ S ≠ ∅` and `Θ_S ≤ ε_Θ`, then
`Π(S)/Π(S₀) ≤ e^{Υ}e^{|O|(1 + η)W - D_O}T'(S \ S₀)`, `T'(∅) = 1` and
`T'(A) = e^{(ε_add/2)nγ_A}Π(S₀ ∪ A)/Π(S₀)`. -/
theorem odds_local (πn : ℝ) {εΘ εom εsh εadd εG η : ℝ}
    (hεΘ1 : εΘ ≤ s.osumc1 B κ ε₀ r) (hεΘm : εΘ < s.osumTm B ε₀ r)
    (hfΘ : 0 ≤ s.osumFTh B κ ε₀ ε εΘ)
    (hSn : (sbar : ℝ) ≤ s.osumc2 B κ ε₀ r * n)
    (hnc : s.osumc7 B κ ε₀ r * (((θ.supp.card : ℝ) + sbar) + 2) *
      Real.log (s.osumc7 B κ ε₀ r * n) ≤ n)
    (hεom0 : 0 < εom) (hεom1 : εom ≤ 1)
    (hquad : 8 * (s.osumc3 B κ ε₀ r + s.osumc4 B κ ε₀ r * s.osumKL B κ ε₀ r) * sbar ≤
      εom * s.lamMinus ε₀ B * n)
    (hsh : 0 < εsh) (hsh1 : εsh ≤ 1)
    (hpsi : s.lamPlus B κ * s.osumEpsPsi B κ ε₀ r (θ.crossCorr s sbar) ε gmax ≤ εsh * εadd)
    (hηW : max (Real.log (s.lamPlus B κ)) 0 / 2 +
      s.osumEom B κ ε₀ r n sbar (s.osumA1 B ε₀ r (θ.coherence s) (θ.crossCorr s sbar)
          (s.tol θ κ B (Real.log n) 0) ε gmax)
        (s.osumA2 (θ.coherence s) (θ.crossCorr s sbar) (s.tol θ κ B (Real.log n) 0) ε) εom ≤
      η * (s.Λ πn + Real.log n / 2))
    (hG : √(sqNorm (s.uvec θ ω - s.uG θ ω)) ≤ εG)
    {S : Finset (Fin p)} (hS : S.card ≤ sbar) (hO : (θ.supp \ S).Nonempty)
    (hΔ : 0 < s.DeltaO θ (θ.supp \ S))
    (hΘ : s.minJ (s.data θ ω) S - s.minJ (s.data θ ω) (osumU θ S) ≤ εΘ) :
    s.posterior (s.data θ ω) πn Finset.univ S / s.posterior (s.data θ ω) πn Finset.univ θ.supp ≤
      Real.exp (s.osumUps B κ ε₀ r n εom) *
        Real.exp ((θ.supp \ S).card * (1 + η) * (s.Λ πn + Real.log n / 2) -
          osumDO ((1 - εom) * s.osumFTh B κ ε₀ ε εΘ *
            s.osumF1 B κ ε₀ ε (s.epsBx θ κ B ε₀ (Real.log n)) gmax *
            s.osumF2 B κ ε₀ r (θ.crossCorr s sbar) * (1 - εsh)) εG (s.lamPlus B κ)
            (θ.supp \ S).card (s.DeltaO θ (θ.supp \ S))
            (s.osumWext θ (θ.supp \ S) ⬝ᵥ s.uG θ ω)) *
        (if S \ θ.supp = ∅ then 1 else
          Real.exp (εadd / 2 * (n * s.gain θ (s.data θ ω) (S \ θ.supp))) *
            (s.posterior (s.data θ ω) πn Finset.univ (θ.supp ∪ (S \ θ.supp)) /
              s.posterior (s.data θ ω) πn Finset.univ θ.supp)) := by
  have hpost : ∀ T, 0 < s.posterior (s.data θ ω) πn Finset.univ T := C.post_pos πn
  have hU : (osumU θ S).card ≤ θ.supp.card + sbar := by
    rw [osum_card_U]
    have : (θ.supp \ S).card ≤ θ.supp.card := Finset.card_le_card Finset.sdiff_subset
    omega
  have hc7 : 0 ≤ s.osumc7 B κ ε₀ r * Real.log (s.osumc7 B κ ε₀ r * n) := by
    have h3 : 3 ≤ s.osumc7 B κ ε₀ r := three_le_omitC7 s
    have : (1 : ℝ) ≤ n := by exact_mod_cast C.hn
    exact mul_nonneg (by linarith) (Real.log_nonneg (by nlinarith))
  have hnc' : s.osumc7 B κ ε₀ r * (((osumU θ S).card : ℝ) + 2) *
      Real.log (s.osumc7 B κ ε₀ r * n) ≤ n := by
    refine le_trans ?_ hnc
    have : ((osumU θ S).card : ℝ) ≤ θ.supp.card + sbar := by exact_mod_cast hU
    nlinarith
  have hSn' : (S.card : ℝ) ≤ s.osumc2 B κ ε₀ r * n := le_trans (by exact_mod_cast hS) hSn
  have hlo := C.local_odds hS hO (hΘ.trans hεΘ1) hSn' hnc' hεom0 hquad πn
    (Finset.mem_univ S) (Finset.mem_univ _)
  have hev := C.evidence hS hO hΘ hεΘm hfΘ hΔ hG hsh hsh1 hpsi hεom0.le hεom1
  have hk : (0 : ℝ) ≤ (θ.supp \ S).card := Nat.cast_nonneg _
  have k := mul_le_mul_of_nonneg_left hηW hk
  have hlocal : Real.log (s.posterior (s.data θ ω) πn Finset.univ S /
      s.posterior (s.data θ ω) πn Finset.univ (osumU θ S)) ≤
      s.osumUps B κ ε₀ r n εom +
        ((θ.supp \ S).card * (1 + η) * (s.Λ πn + Real.log n / 2) -
          osumDO ((1 - εom) * s.osumFTh B κ ε₀ ε εΘ *
            s.osumF1 B κ ε₀ ε (s.epsBx θ κ B ε₀ (Real.log n)) gmax *
            s.osumF2 B κ ε₀ r (θ.crossCorr s sbar) * (1 - εsh)) εG (s.lamPlus B κ)
            (θ.supp \ S).card (s.DeltaO θ (θ.supp \ S))
            (s.osumWext θ (θ.supp \ S) ⬝ᵥ s.uG θ ω)) +
        εadd / 2 * (n * (s.minJ (s.data θ ω) θ.supp - s.minJ (s.data θ ω) (osumU θ S))) := by
    have e : s.osumZeta θ (θ.supp \ S) ω = s.osumWext θ (θ.supp \ S) ⬝ᵥ s.uG θ ω := rfl
    rw [e] at hev
    linarith
  have hle1 : s.posterior (s.data θ ω) πn Finset.univ S /
      s.posterior (s.data θ ω) πn Finset.univ (osumU θ S) ≤
      Real.exp (s.osumUps B κ ε₀ r n εom) *
        Real.exp ((θ.supp \ S).card * (1 + η) * (s.Λ πn + Real.log n / 2) -
          osumDO ((1 - εom) * s.osumFTh B κ ε₀ ε εΘ *
            s.osumF1 B κ ε₀ ε (s.epsBx θ κ B ε₀ (Real.log n)) gmax *
            s.osumF2 B κ ε₀ r (θ.crossCorr s sbar) * (1 - εsh)) εG (s.lamPlus B κ)
            (θ.supp \ S).card (s.DeltaO θ (θ.supp \ S))
            (s.osumWext θ (θ.supp \ S) ⬝ᵥ s.uG θ ω)) *
        Real.exp (εadd / 2 * (n * (s.minJ (s.data θ ω) θ.supp -
          s.minJ (s.data θ ω) (osumU θ S)))) := by
    rw [← Real.exp_log (div_pos (hpost S) (hpost _)), ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 hlocal
  have hSU : s.posterior (s.data θ ω) πn Finset.univ S /
      s.posterior (s.data θ ω) πn Finset.univ θ.supp =
      s.posterior (s.data θ ω) πn Finset.univ S /
        s.posterior (s.data θ ω) πn Finset.univ (osumU θ S) *
      (s.posterior (s.data θ ω) πn Finset.univ (osumU θ S) /
        s.posterior (s.data θ ω) πn Finset.univ θ.supp) :=
    (div_mul_div_cancel₀ (hpost (osumU θ S)).ne').symm
  rw [hSU]
  by_cases hA : S \ θ.supp = ∅
  · rw [if_pos hA]
    have hU0 : osumU θ S = θ.supp := by
      show θ.supp ∪ (S \ θ.supp) = θ.supp; rw [hA, Finset.union_empty]
    rw [hU0] at hle1 ⊢
    rw [div_self (hpost _).ne', mul_one]
    rw [sub_self, mul_zero, mul_zero, Real.exp_zero, mul_one] at hle1
    exact hle1.trans_eq (mul_one _).symm
  · rw [if_neg hA]
    have hγe : s.gain θ (s.data θ ω) (S \ θ.supp) =
        s.minJ (s.data θ ω) θ.supp - s.minJ (s.data θ ω) (osumU θ S) := C.gain_eq
    rw [hγe]
    have := mul_le_mul_of_nonneg_right hle1 (div_pos (hpost (osumU θ S)) (hpost θ.supp)).le
    calc _ ≤ _ := this
      _ = _ := by ring

/-- The summed odds at a fixed `n` (the bound before `appE:eq:om-Rbar`): under the numerical
conditions of the proof at this `n`,
`∑_{S ∈ 𝒞 \ {S₀}} Π(S)/Π(S₀) ≤ R^{add} + e^{Υ^{om}}R^{om}(1 + R^{add}) +
2^{|S₀|}(p - |S₀| + 1)^{s̄}e^{M}`. -/
theorem display (πn : ℝ)
    {εΘ εom εsh εadd εG η : ℝ} (hΛ : 0 ≤ s.Λ πn)
    (hs0 : 1 ≤ θ.supp.card)
    (hχ : 4 * (θ.supp.card : ℝ) ≤ n * s.lamPlus B κ * (r / 2) ^ 2)
    (hεΘ1 : εΘ ≤ s.osumc1 B κ ε₀ r) (hεΘm : εΘ < s.osumTm B ε₀ r)
    (hfΘ : 0 ≤ s.osumFTh B κ ε₀ ε εΘ)
    (hSn : (sbar : ℝ) ≤ s.osumc2 B κ ε₀ r * n)
    (hnc : s.osumc7 B κ ε₀ r * (((θ.supp.card : ℝ) + sbar) + 2) *
      Real.log (s.osumc7 B κ ε₀ r * n) ≤ n)
    (hεom0 : 0 < εom) (hεom1 : εom ≤ 1)
    (hquad : 8 * (s.osumc3 B κ ε₀ r + s.osumc4 B κ ε₀ r * s.osumKL B κ ε₀ r) * sbar ≤
      εom * s.lamMinus ε₀ B * n)
    (hsh : 0 < εsh) (hsh1 : εsh ≤ 1)
    (hpsi : s.lamPlus B κ * s.osumEpsPsi B κ ε₀ r (θ.crossCorr s sbar) ε gmax ≤ εsh * εadd)
    (hεadd : 0 ≤ εadd)
    (hηW : max (Real.log (s.lamPlus B κ)) 0 / 2 +
      s.osumEom B κ ε₀ r n sbar (s.osumA1 B ε₀ r (θ.coherence s) (θ.crossCorr s sbar)
          (s.tol θ κ B (Real.log n) 0) ε gmax)
        (s.osumA2 (θ.coherence s) (θ.crossCorr s sbar) (s.tol θ κ B (Real.log n) 0) ε) εom ≤
      η * (s.Λ πn + Real.log n / 2))
    (hG : √(sqNorm (s.uvec θ ω - s.uG θ ω)) ≤ εG)
    (hΔ : ∀ O ∈ osumOs θ, 0 < s.DeltaO θ O) :
    ∑ S ∈ (capClass p sbar).erase θ.supp,
        s.posterior (s.data θ ω) πn Finset.univ S /
          s.posterior (s.data θ ω) πn Finset.univ θ.supp ≤
      ∑ A ∈ θ.addSets sbar, Real.exp (εadd / 2 * (n * s.gain θ (s.data θ ω) A)) *
          (s.posterior (s.data θ ω) πn Finset.univ (θ.supp ∪ A) /
            s.posterior (s.data θ ω) πn Finset.univ θ.supp) +
        Real.exp (s.osumUps B κ ε₀ r n εom) *
          (∑ O ∈ osumOs θ, Real.exp (O.card * (1 + η) * (s.Λ πn + Real.log n / 2) -
            osumDO ((1 - εom) * s.osumFTh B κ ε₀ ε εΘ *
              s.osumF1 B κ ε₀ ε (s.epsBx θ κ B ε₀ (Real.log n)) gmax *
              s.osumF2 B κ ε₀ r (θ.crossCorr s sbar) * (1 - εsh)) εG (s.lamPlus B κ)
              O.card (s.DeltaO θ O) (s.osumWext θ O ⬝ᵥ s.uG θ ω))) *
          (1 + ∑ A ∈ θ.addSets sbar, Real.exp (εadd / 2 * (n * s.gain θ (s.data θ ω) A)) *
            (s.posterior (s.data θ ω) πn Finset.univ (θ.supp ∪ A) /
              s.posterior (s.data θ ω) πn Finset.univ θ.supp)) +
        2 ^ θ.supp.card * (((p : ℝ) - θ.supp.card) + 1) ^ sbar *
          Real.exp (θ.supp.card * s.Λ πn - n * (εΘ - gmax) + sbar * Real.log (s.osumK6 B κ) +
            θ.supp.card / 2 * Real.log (n * s.lamPlus B κ / (2 * Real.pi)) + 2 * Real.log 2) := by
  have hpost : ∀ T, 0 < s.posterior (s.data θ ω) πn Finset.univ T := C.post_pos πn
  refine osum_sum_bound θ sbar _ _ _ _ _ (fun O ↦ (Real.exp_pos _).le)
    (fun A ↦ mul_nonneg (Real.exp_pos _).le (div_pos (hpost _) (hpost _)).le) ?_ ?_
  · -- the pure supermodels
    intro S hS hne hsub
    have hA : θ.supp ∪ (S \ θ.supp) = S := Finset.union_sdiff_of_subset hsub
    have hγ : 0 ≤ s.gain θ (s.data θ ω) (S \ θ.supp) := by
      rw [C.gain_eq]
      exact (C.gamma (osum_sdiff_compl S)
        ((Finset.card_le_card Finset.sdiff_subset).trans (Finset.mem_filter.1 hS).2)).1
    simp only [hA]
    have h1 : 1 ≤ Real.exp (εadd / 2 * (n * s.gain θ (s.data θ ω) (S \ θ.supp))) :=
      Real.one_le_exp (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; positivity)
    have h0 := (div_pos (hpost S) (hpost θ.supp)).le
    nlinarith
  · intro S hS hO
    have hcard : S.card ≤ sbar := (Finset.mem_filter.1 hS).2
    by_cases hΘ : s.minJ (s.data θ ω) S - s.minJ (s.data θ ω) (osumU θ S) ≤ εΘ
    · have := C.odds_local πn hεΘ1 hεΘm hfΘ hSn hnc hεom0 hεom1 hquad hsh hsh1 hpsi hηW hG
        hcard hO (hΔ _ (mem_osumOs.2 ⟨Finset.sdiff_subset, hO⟩)) hΘ
      have := (Real.exp_pos (θ.supp.card * s.Λ πn - n * (εΘ - gmax) +
        sbar * Real.log (s.osumK6 B κ) +
        θ.supp.card / 2 * Real.log (n * s.lamPlus B κ / (2 * Real.pi)) + 2 * Real.log 2)).le
      linarith
    · have h1 := C.odds_rankfree πn hΛ hs0 hχ hcard (not_le.1 hΘ)
      have h2 : 0 ≤ Real.exp (s.osumUps B κ ε₀ r n εom) *
          Real.exp ((θ.supp \ S).card * (1 + η) * (s.Λ πn + Real.log n / 2) -
            osumDO ((1 - εom) * s.osumFTh B κ ε₀ ε εΘ *
              s.osumF1 B κ ε₀ ε (s.epsBx θ κ B ε₀ (Real.log n)) gmax *
              s.osumF2 B κ ε₀ r (θ.crossCorr s sbar) * (1 - εsh)) εG (s.lamPlus B κ)
              (θ.supp \ S).card (s.DeltaO θ (θ.supp \ S))
              (s.osumWext θ (θ.supp \ S) ⬝ᵥ s.uG θ ω)) *
          (if S \ θ.supp = ∅ then 1 else
            Real.exp (εadd / 2 * (n * s.gain θ (s.data θ ω) (S \ θ.supp))) *
              (s.posterior (s.data θ ω) πn Finset.univ (θ.supp ∪ (S \ θ.supp)) /
                s.posterior (s.data θ ω) πn Finset.univ θ.supp)) := by
        refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ?_
        split_ifs
        · norm_num
        · exact mul_nonneg (Real.exp_pos _).le (div_pos (hpost _) (hpost _)).le
      linarith

end OsumCtx

end Scales

end BayesEIVR
