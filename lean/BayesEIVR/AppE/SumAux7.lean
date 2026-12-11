import BayesEIVR.AppE.SumAux6

/-!
# The omission part of the capped sum: the rank-free bound

Paper: Appendix E, proof of Proposition `appE:prop:sum` (main.tex 5273-5682), the first claim of
the rank-free part: for every `S ∈ 𝒞`,
`log{Π(S)/Π(S₀)} ≤ (|S₀| - |S|)Λ - n(min J_S - min J_{S₀}) + (|S₀|/2)log(nλ₊/(2π)) + C₆|S| + O(1)`,
from the comparison identity of Lemma `appA:lem:compare`, the split bound of Lemma
`appA:lem:split` for `m_S` and a lower bound on `m_{S₀}`.

Departures.
- The lower bound on `m_{S₀}` is the Gaussian-ball bound of the case `S = ∅` of Theorem
  `appA:thm:omit` (`OmitHyp.mU_ge_empty` at radius `r/2`, which needs `nλ₊r²/4 ≥ 4|S₀|`), in place
  of Lemma `appA:lem:jensen`; it gives
  `-log(e^{n min J_{S₀}}m_{S₀}) ≤ (|S₀|/2)log(nλ₊/(2π)) + log 2`
  without the paper's term `M₄|S₀|²/(4nλ₋²)`.
- The constant is `K₆ = max{(2π(e^{C_y} - 1)/ω)^{1/2}, (2πσ²τ_β²)^{1/2}, 1}` (`osumK6`), so that
  `e^{n min J_S}m_S ≤ 2K₆^{|S|}` (the paper's `C₆ = log K₆`, with `3` in place of `2`).
-/

open MeasureTheory Matrix Filter Topology Set

namespace BayesEIVR

namespace Scales

variable (s : Scales)

/-- `K₆ = max{(2π(e^{C_y} - 1)/ω)^{1/2}, (2πσ²τ_β²)^{1/2}, 1}`. -/
noncomputable def osumK6 (B κ : ℝ) : ℝ :=
  max (max (√(2 * Real.pi * ((Real.exp (s.osumCy B κ) - 1) / s.ω)))
    (√(2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2))) 1

variable {s} {n p : ℕ} {θ : Truth n p}

lemma osum_ballVol_le (d : ℕ) : ballVol d ≤ √(2 * Real.pi) ^ d := by
  refine (ballVol_le_two_pi_rpow d).trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  ring_nf

namespace OsumCtx

variable {sbar : ℕ} {B κ δ ε₀ r ε gmax : ℝ} {ω : Noise n p}
  (C : s.OsumCtx θ sbar B κ δ ε₀ r ε gmax ω)
include C

/-- `e^{n min J_S}m_S ≤ 2K₆^{|S|}` for every support `S` (Lemma `appA:lem:split`). -/
lemma exp_m_le (S : Finset (Fin p)) :
    Real.exp (n * s.minJ (s.data θ ω) S) * s.m (s.data θ ω) S ≤
      2 * s.osumK6 B κ ^ S.card := by
  set D := s.data θ ω
  have hn' : (0 : ℝ) < n := by exact_mod_cast C.hn
  have hω := s.ω_pos
  have hm0 : 0 ≤ s.minJ D S := le_ciInf fun b ↦ s.J_nonneg D S b
  have hY := C.reg.1
  have hmC : s.minJ D S ≤ s.osumCy B κ / 2 := by
    have hbdd : BddBelow (Set.range (s.J D S)) := ⟨0, by rintro _ ⟨b, rfl⟩; exact s.J_nonneg D S b⟩
    have h1 : s.minJ D S ≤ s.J D S 0 := ciInf_le hbdd 0
    rw [s.J_zero D S] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by have := s.σ_pos; positivity)]
    unfold osumCy
    nlinarith
  have hvR : 1 ≤ Real.exp (2 * s.minJ D S) := Real.one_le_exp (by linarith)
  have hsp := s.split_bound D S C.hn hvR
  rw [div_self (Real.exp_pos _).ne', Real.sqrt_one, one_pow, one_mul] at hsp
  have hK1 : 1 ≤ s.osumK6 B κ := le_max_right _ _
  have hK0 : 0 ≤ s.osumK6 B κ := by linarith
  have h1 : ballVol S.card * √((Real.exp (2 * s.minJ D S) - 1) / s.ω) ^ S.card ≤
      s.osumK6 B κ ^ S.card := by
    refine (mul_le_mul_of_nonneg_right (osum_ballVol_le S.card) (by positivity)).trans ?_
    rw [← mul_pow, ← Real.sqrt_mul (by positivity)]
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ _
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _))
    refine Real.sqrt_le_sqrt ?_
    have : Real.exp (2 * s.minJ D S) ≤ Real.exp (s.osumCy B κ) := Real.exp_le_exp.2 (by linarith)
    have : 0 ≤ (Real.exp (2 * s.minJ D S) - 1) / s.ω := div_nonneg (by linarith) hω.le
    gcongr
  have h2 : √(2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2) ^ S.card *
      chiSqTail S.card ((Real.exp (2 * s.minJ D S) - 1) / (s.ω * s.σ ^ 2 * s.τβ ^ 2)) ≤
      s.osumK6 B κ ^ S.card := by
    refine (mul_le_of_le_one_right (by positivity) (chiSqTail_le_one _ _)).trans ?_
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans (le_max_left _ _)) _
  linarith

/-- The rank-free bound of the proof of `appE:prop:sum`: for every support `S` (with the
posterior restricted to any class containing `S` and `S₀`),
`log{Π(S)/Π(S₀)} ≤ (|S₀| - |S|)Λ - n(min J_S - min J_{S₀}) + |S| log K₆
  + (|S₀|/2)log(nλ₊/(2π)) + 2 log 2`, when `|S₀| ≥ 1` and `4|S₀| ≤ nλ₊r²/4`. -/
theorem rankfree (hs0 : 1 ≤ θ.supp.card)
    (hχ : 4 * (θ.supp.card : ℝ) ≤ n * s.lamPlus B κ * (r / 2) ^ 2) (S : Finset (Fin p))
    (πn : ℝ) {𝒞 : Finset (Finset (Fin p))} (hS𝒞 : S ∈ 𝒞) (h0𝒞 : θ.supp ∈ 𝒞) :
    Real.log (s.posterior (s.data θ ω) πn 𝒞 S / s.posterior (s.data θ ω) πn 𝒞 θ.supp) ≤
      ((θ.supp.card : ℝ) - S.card) * s.Λ πn -
        n * (s.minJ (s.data θ ω) S - s.minJ (s.data θ ω) θ.supp) +
        S.card * Real.log (s.osumK6 B κ) +
        θ.supp.card / 2 * Real.log (n * s.lamPlus B κ / (2 * Real.pi)) + 2 * Real.log 2 := by
  set D := s.data θ ω
  have hn' : (0 : ℝ) < n := by exact_mod_cast C.hn
  have hlm := C.lm_pos
  have hlp : 0 < s.lamPlus B κ := hlm.trans_le C.lm_le_lp
  have hr := C.r_pos
  rw [s.compare D C.hn πn hS𝒞 h0𝒞]
  -- the upper bound on `m_S`
  have hK1 : 1 ≤ s.osumK6 B κ := le_max_right _ _
  have hup := C.exp_m_le S
  have hmS := (s.m_pos_and_le D S C.hn).1
  have hlogS : Real.log (Real.exp (n * s.minJ D S) * s.m D S) ≤
      Real.log 2 + S.card * Real.log (s.osumK6 B κ) := by
    rw [← Real.log_pow, ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) hup
  -- the lower bound on `m_{S₀}`
  have H := C.omitHyp (θ.supp_mem_calU sbar)
  have hlow := H.mU_ge_empty C.hn hr hlp hs0 (ρ := r / 2) (by positivity) le_rfl hχ
  have hm0 := (s.m_pos_and_le D θ.supp C.hn).1
  have hlog0 : -(θ.supp.card / 2 * Real.log (n * s.lamPlus B κ / (2 * Real.pi))) - Real.log 2 ≤
      Real.log (Real.exp (n * s.minJ D θ.supp) * s.m D θ.supp) := by
    have hpos : 0 < √(2 * Real.pi / (n * s.lamPlus B κ)) ^ θ.supp.card / 2 := by positivity
    have h1 : √(2 * Real.pi / (n * s.lamPlus B κ)) ^ θ.supp.card / 2 ≤
        Real.exp (n * s.minJ D θ.supp) * s.m D θ.supp := by
      have := mul_le_mul_of_nonneg_left hlow (Real.exp_pos (n * s.minJ D θ.supp)).le
      rw [show Real.exp (n * s.minJ D θ.supp) * (Real.exp (-(n * s.minJ D θ.supp)) *
          √(2 * Real.pi / (n * s.lamPlus B κ)) ^ θ.supp.card / 2) =
          √(2 * Real.pi / (n * s.lamPlus B κ)) ^ θ.supp.card / 2 by
        rw [mul_div_assoc', ← mul_assoc, ← Real.exp_add]; simp] at this
      exact this
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_div (by positivity) (by norm_num), log_sqrt_pow C.hn hlp] at h2
    linarith
  linarith

end OsumCtx

end Scales

end BayesEIVR
