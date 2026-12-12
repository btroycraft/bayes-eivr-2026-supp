import BayesEIVR.AppE.SumAux18

/-!
# The omission part of the capped sum

Paper: Appendix E, subsection `appE:sec:sum`, Proposition `appE:prop:sum` (The omission part of
the capped sum), main.tex 5273-5682.

The proof is spread over `AppE/SumAux1.lean` … `AppE/SumAux18.lean`:
generic tools (`SumAux1`), the fixed-`n` context `OsumCtx` and block bounds (`SumAux2`), the gap
`appE:eq:gap`, the shift and Schur bounds (a), (b) and (O1)-(O3) (`SumAux3`, `SumAux4`), the
envelopes `appE:eq:env-bounds` and the local log-odds `appE:eq:local-odds` (`SumAux5`, `SumAux6`),
the rank-free bound (`SumAux7`), the omission evidence `appE:eq:evidence` (`SumAux8`, `SumAux9`),
the event `𝓔_𝒫`, the truncated first moment `appE:eq:om-fm` and Markov's inequality (`SumAux10`),
the summation (`SumAux11`, `SumAux12`), and the orders of the sequences (`SumAux13`-`SumAux18`).

Departures from the paper.
* **Statement.** The posterior is the unrestricted one (`posterior` with the class
  `Finset.univ`). The sequences `a_n = e^{-W^{1/2}/2}` and
  `b_n = e^{-W^{1/2}/2} + 2^{|S₀|}{e(p - |S₀|)}^{s̄}e^{M}` (`osumRF`) depend only on the problem
  and the fixed constants. The probability bound has the explicit constant `183`. The grouping is a
  labeling `g n : Finset (Fin (p n)) → ι` (as in `GroupedAt`).
* **Levels.** `𝓔_G` and `𝓔_𝒫` use the level `x = log log n` (the paper's `min{log n, W^{1/2}}`).
* **Constants.** The gap bound uses the Hessian-difference bound of `appB:thm:geometry`(b)
  (factor `1 - (20ωε + M₃(2ε_Θ/λ₋)^{1/2})/λ₋`); the shift bound uses the averaged Hessian; the
  envelopes, `ε_ψ`, `f₁`, `f₂`, `K₆` are explicit (see the module docstrings of the helpers).
  `m_{S₀}` is bounded below by the Gaussian-ball bound of Theorem `appA:thm:omit` (no `M₄` term).
* **Truncated first moment.** It is computed with the Gaussian density, with the constant `2`
  in place of `2 + at`.
* **The omission fraction** `ε^{om} = min{½, (X/V)^{1/2} + (s̄/n)^{1/2} + V^{-1/2}}` merges the
  paper's two envelope terms; `η_W` has `2Υ^{om}` in place of `4Υ^{om}`.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set Asymptotics

namespace BayesEIVR

namespace Problem

set_option maxHeartbeats 4000000 in
-- the assembly
/-- Proposition `appE:prop:sum` (The omission part of the capped sum). Assume the standing
assumptions (A1, A2, C1, the calibration condition, E1), B1, B2 and E3. There are deterministic
sequences `a_n → 0` and `b_n → 0`, depending only on the problem and the fixed constants, such that
for every grouping `g` with `max_k log|𝒫_k| = o(W)` that satisfies the grouped omission rate
`appE:eq:grouped` with a fixed `ε ∈ (0, 1]` for all large `n`, and every deterministic
`ε_add ∈ (0, ½]` with `(ϑ² + ρ)/ε_add → 0` (the second half of B4), there is an event contained in
the control event `𝓔_co` whose complement has probability at most
`183(1/log n + e^{-W^{1/2}/2})` for all large `n`, and on which
`∑_{S ∈ 𝒞 \ {S₀}} Π(S)/Π(S₀) ≤ (1 + a_n)∑_{1 ≤ |A| ≤ s̄} e^{(ε_add/2)nγ_A}Π(S₀ ∪ A)/Π(S₀) + b_n`.

Status: proved. -/
theorem omission_sum (s : Scales) (B κ ε₀ r r₃ CF : ℝ) :
    ∀ (P : Problem) (δD : ℕ → ℝ), P.A1 → P.A2 → P.C1 B → P.Calibration s B κ ε₀ r r₃ δD →
      P.E1 s CF → P.B1 s → P.B2 s → P.E3 s →
      ∃ a b : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
        ∀ (ι : Type) [DecidableEq ι] (g : ∀ n, Finset (Fin (P.p n)) → ι) (ε : ℝ)
          (εadd : ℕ → ℝ), 0 < ε → ε ≤ 1 → Slack εadd →
          Tendsto (fun n ↦ (P.ϑ s n ^ 2 + P.ρ n) / εadd n) atTop (𝓝 0) →
          (fun n ↦ (P.θ n).maxLogGroups (g n)) =o[atTop] P.W s →
          (∀ᶠ n in atTop, s.GroupedAt (P.θ n) (P.W s n) ε (g n)) →
          ∃ E : ∀ n, Set (Noise n (P.p n)),
            (∀ n, E n ⊆ s.controlEvent (P.θ n) (P.sbar n) κ B r) ∧
            ∀ᶠ n in atTop,
              noiseLaw n (P.p n) (E n)ᶜ ≤
                ENNReal.ofReal (183 * (1 / Real.log n + Real.exp (-√(P.W s n) / 2))) ∧
              ∀ ω ∈ E n,
                ∑ S ∈ (capClass (P.p n) (P.sbar n)).erase (P.θ n).supp,
                    s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ S /
                      s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ (P.θ n).supp ≤
                  (1 + a n) * ∑ A ∈ (P.θ n).addSets (P.sbar n),
                      Real.exp (εadd n / 2 * (n * s.gain (P.θ n) (s.data (P.θ n) ω) A)) *
                        (s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ ((P.θ n).supp ∪ A) /
                          s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ (P.θ n).supp) +
                    b n := by
  intro P δD hA1 hA2 hC1 hcal hE1 hB1 hB2 hE3
  have hcal' := hcal
  obtain ⟨hε₀, -, hr, -, hD1, hD23⟩ := hcal
  have hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r := hD23.mono fun _ h ↦ h.1
  obtain ⟨hWt, hWev⟩ := osum_W_facts hA1 hB1
  have ha : Tendsto (fun n ↦ Real.exp (-√(P.W s n) / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ -√(P.W s n) / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp hWt)).atBot_div_const two_pos
    exact Real.tendsto_exp_atBot.comp h1
  refine ⟨fun n ↦ Real.exp (-√(P.W s n) / 2),
    fun n ↦ Real.exp (-√(P.W s n) / 2) + P.osumRF s B κ ε₀ r CF n, ha,
    by simpa using ha.add (osum_RF_tendsto (CF := CF) (r := r) hA1 hA2 hB1 hε₀ hD1.1), ?_⟩
  intro ι _ g ε εadd hε hε1 hslack hB4 hmax hgroup
  -- the event
  set E : ∀ n, Set (Noise n (P.p n)) := fun n ↦
    (s.controlEvent (P.θ n) (P.sbar n) κ B r ∩ s.eventG (P.θ n) (osumXl n)) ∩
      {ω | s.uG (P.θ n) ω ∈ s.osumEP (P.θ n) (g n) (osumXl n) ∧
        s.osumRom (P.θ n) (P.osumCtc s B κ ε₀ r CF εadd n) (P.osumEpsG s B κ ε₀ r n)
          (s.lamPlus B κ) (P.W s n) (P.osumEta s B κ ε₀ r CF n) (s.uG (P.θ n) ω) ≤
          Real.exp (-(P.osumEta s B κ ε₀ r CF n * P.W s n / 2))} with hEdef
  refine ⟨E, fun n ↦ Set.inter_subset_left.trans Set.inter_subset_left, ?_⟩
  filter_upwards [osum_eventual (CF := CF) hA1 hA2 hC1 hcal' hB1 hB2 hE3 g hε hε1 hslack hB4
      hmax hgroup, control_a hA1 hA2 hC1 hcal' hE1, control_b hA1 hA2 hC1 hcal' hE1,
    eventually_geoHyp hA1 hA2 hC1 hD1 hr hε₀ hD2, decomp_c hA1 hA2 hC1 hD1 hr hε₀ hD2,
    hA1.1] with n hev hca hcb hgeo hdec hA
  obtain ⟨⟨hΛ, hs0, hχ⟩, ⟨hεΘ1, hεΘm, hfΘ⟩, ⟨hSn, hnc⟩, ⟨hεom0, hεom1, hquad⟩,
    ⟨hsh0, hsh1, hpsi⟩, ⟨hx0, hxn, hεG0⟩, ⟨hc0, hc1⟩, hpos, hmarg,
    ⟨hW0, hη0, hηW2, hηW⟩, ⟨heb, hg0, hn2⟩⟩ := hev
  have hn : 0 < n := by omega
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hex : Real.exp (-osumXl n) = 1 / Real.log n := by
    unfold osumXl; rw [Real.exp_neg, Real.exp_log hlog, one_div]
  have hηWge : √(P.W s n) ≤ P.osumEta s B κ ε₀ r CF n * P.W s n := by
    have : 0 ≤ P.osumUpsN s B κ ε₀ r CF n := by
      unfold osumUpsN Scales.osumUps
      have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
      have := s.lamMinus_pos hε₀ B
      positivity
    linarith
  refine ⟨?_, ?_⟩
  · -- the probability
    have hsub : (E n)ᶜ ⊆ ((s.controlEvent (P.θ n) (P.sbar n) κ B r)ᶜ ∪
        (s.eventG (P.θ n) (osumXl n))ᶜ) ∪
        ({ω | s.uG (P.θ n) ω ∉ s.osumEP (P.θ n) (g n) (osumXl n)} ∪
          {ω | s.uG (P.θ n) ω ∈ s.osumEP (P.θ n) (g n) (osumXl n) ∧
            Real.exp (-(P.osumEta s B κ ε₀ r CF n * P.W s n / 2)) <
              s.osumRom (P.θ n) (P.osumCtc s B κ ε₀ r CF εadd n) (P.osumEpsG s B κ ε₀ r n)
                (s.lamPlus B κ) (P.W s n) (P.osumEta s B κ ε₀ r CF n) (s.uG (P.θ n) ω)}) := by
      intro ω hω
      simp only [hEdef, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_setOf_eq, not_and,
        not_le, Set.mem_union] at hω ⊢
      by_cases h1 : ω ∈ s.controlEvent (P.θ n) (P.sbar n) κ B r
      · by_cases h2 : ω ∈ s.eventG (P.θ n) (osumXl n)
        · right
          by_cases h3 : s.uG (P.θ n) ω ∈ s.osumEP (P.θ n) (g n) (osumXl n)
          · exact Or.inr ⟨h3, hω ⟨h1, h2⟩ h3⟩
          · exact Or.inl h3
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    have hp1 := hca
    have hp2 := s.eventG_compl_le (P.θ n) hn hx0
    have hp3 := s.osum_EP_prob (θ := P.θ n) hn (g n) hx0 hpos
    have hp4 := s.osum_markov (θ := P.θ n) hn (g n) hx0.le hc0 hc1 hεG0
      (s.lamPlus_pos (B := B) hD1.1).le hW0 hη0 hpos hmarg
    have hm : Real.exp (-(P.osumEta s B κ ε₀ r CF n * P.W s n / 2)) ≤
        Real.exp (-√(P.W s n) / 2) := Real.exp_le_exp.2 (by linarith)
    refine (measure_mono hsub).trans ?_
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add (measure_union_le _ _) (measure_union_le _ _)).trans ?_
    refine (add_le_add (add_le_add hp1 hp2) (add_le_add hp3 hp4)).trans ?_
    rw [hex, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have := Real.exp_pos (-√(P.W s n) / 2)
    have h1 : 0 < 1 / Real.log n := by positivity
    have e : (177 : ℝ) / Real.log n = 177 * (1 / Real.log n) := by ring
    rw [e]
    linarith
  · intro ω hω
    obtain ⟨⟨hco, hG⟩, hEP, hRom⟩ := hω
    obtain ⟨hbase, -, hreg, hgain⟩ := hcb ω hco
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have C : s.OsumCtx (P.θ n) (P.sbar n) B κ (δD n) ε₀ r (P.epsMom s κ B n)
        (P.osumGmax s B κ ε₀ r CF n) ω := by
      refine ⟨hgeo, hbase, hreg, heb, hg0, fun A hA h1 h2 ↦ ?_⟩
      have := (hgain A hA h1 h2).2.2
      unfold osumGmax
      rw [← mul_le_mul_iff_of_pos_left hn']
      linarith
    have hdisp := C.display (P.πn n) hΛ hs0 hχ hεΘ1 hεΘm hfΘ hSn hnc hεom0 hεom1 hquad hsh0 hsh1
      hpsi (hslack n).1.le hηW (hdec _ hx0 hxn ω ⟨hbase, hG⟩)
      (fun O hO ↦ (hpos O hO).1)
    -- `e^{Υ}R^{om} ≤ e^{-W^{1/2}/2}`
    have hR0 : 0 ≤ s.osumRom (P.θ n) (P.osumCtc s B κ ε₀ r CF εadd n) (P.osumEpsG s B κ ε₀ r n)
        (s.lamPlus B κ) (P.W s n) (P.osumEta s B κ ε₀ r CF n) (s.uG (P.θ n) ω) :=
      Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hUps : Real.exp (P.osumUpsN s B κ ε₀ r CF n) *
        s.osumRom (P.θ n) (P.osumCtc s B κ ε₀ r CF εadd n) (P.osumEpsG s B κ ε₀ r n)
          (s.lamPlus B κ) (P.W s n) (P.osumEta s B κ ε₀ r CF n) (s.uG (P.θ n) ω) ≤
        Real.exp (-√(P.W s n) / 2) := by
      refine (mul_le_mul_of_nonneg_left hRom (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    -- the rank-free count
    obtain ⟨h1, hss, hsp, -⟩ := hA
    have hps : (1 : ℝ) ≤ (P.p n : ℝ) - P.s0 n := by
      have : P.s0 n + 1 ≤ P.p n := by omega
      have : ((P.s0 n + 1 : ℕ) : ℝ) ≤ P.p n := by exact_mod_cast this
      push_cast at this; linarith
    have hcount : 2 ^ (P.θ n).supp.card * (((P.p n : ℝ) - (P.θ n).supp.card) + 1) ^ P.sbar n *
        Real.exp ((P.θ n).supp.card * s.Λ (P.πn n) -
          n * (P.osumEpsTh s n - P.osumGmax s B κ ε₀ r CF n) +
          P.sbar n * Real.log (s.osumK6 B κ) +
          (P.θ n).supp.card / 2 * Real.log (n * s.lamPlus B κ / (2 * Real.pi)) +
          2 * Real.log 2) ≤ P.osumRF s B κ ε₀ r CF n := by
      set M := (P.θ n).supp.card * s.Λ (P.πn n) -
          n * (P.osumEpsTh s n - P.osumGmax s B κ ε₀ r CF n) +
          P.sbar n * Real.log (s.osumK6 B κ) +
          (P.θ n).supp.card / 2 * Real.log (n * s.lamPlus B κ / (2 * Real.pi)) + 2 * Real.log 2
      have hRF : P.osumRF s B κ ε₀ r CF n = Real.exp (P.s0 n * Real.log 2) *
          Real.exp (P.sbar n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) * Real.exp M := by
        unfold osumRF; rw [← Real.exp_add, ← Real.exp_add]; rfl
      rw [hRF]
      have hs0e : (P.s0 n : ℝ) = (P.θ n).supp.card := rfl
      have e1 : (2 : ℝ) ^ (P.θ n).supp.card = Real.exp (P.s0 n * Real.log 2) := by
        rw [← Real.log_rpow (by norm_num), Real.exp_log (by positivity), Real.rpow_natCast]; rfl
      have e2 : (((P.p n : ℝ) - (P.θ n).supp.card) + 1) ^ P.sbar n ≤
          Real.exp (P.sbar n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n))) := by
        rw [← Real.log_rpow (by positivity), Real.exp_log (by positivity), Real.rpow_natCast]
        refine pow_le_pow_left₀ (by rw [← hs0e]; linarith) ?_ _
        have h2 : (1 : ℝ) + 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        rw [← hs0e]
        have := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ (P.p n : ℝ) - P.s0 n)
        linarith
      rw [e1]
      have := mul_le_mul_of_nonneg_left e2 (Real.exp_pos (P.s0 n * Real.log 2)).le
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    set Radd := ∑ A ∈ (P.θ n).addSets (P.sbar n),
        Real.exp (εadd n / 2 * (n * s.gain (P.θ n) (s.data (P.θ n) ω) A)) *
          (s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ ((P.θ n).supp ∪ A) /
            s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ (P.θ n).supp) with hRadd_def
    have hRadd : 0 ≤ Radd := Finset.sum_nonneg fun A _ ↦ mul_nonneg (Real.exp_pos _).le
        (div_pos (C.post_pos _ _) (C.post_pos _ _)).le
    have hdisp' : ∑ S ∈ (capClass (P.p n) (P.sbar n)).erase (P.θ n).supp,
        s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ S /
          s.posterior (s.data (P.θ n) ω) (P.πn n) Finset.univ (P.θ n).supp ≤
        Radd + Real.exp (P.osumUpsN s B κ ε₀ r CF n) *
          s.osumRom (P.θ n) (P.osumCtc s B κ ε₀ r CF εadd n) (P.osumEpsG s B κ ε₀ r n)
            (s.lamPlus B κ) (P.W s n) (P.osumEta s B κ ε₀ r CF n) (s.uG (P.θ n) ω) *
          (1 + Radd) +
        2 ^ (P.θ n).supp.card * (((P.p n : ℝ) - (P.θ n).supp.card) + 1) ^ P.sbar n *
          Real.exp ((P.θ n).supp.card * s.Λ (P.πn n) -
            n * (P.osumEpsTh s n - P.osumGmax s B κ ε₀ r CF n) +
            P.sbar n * Real.log (s.osumK6 B κ) +
            (P.θ n).supp.card / 2 * Real.log (n * s.lamPlus B κ / (2 * Real.pi)) +
            2 * Real.log 2) := hdisp
    have k := mul_le_mul_of_nonneg_right hUps (by linarith : (0 : ℝ) ≤ 1 + Radd)
    have e3 : Real.exp (-√(P.W s n) / 2) * (1 + Radd) = Real.exp (-√(P.W s n) / 2) +
      Real.exp (-√(P.W s n) / 2) * Radd := by ring
    have e4 : (1 + Real.exp (-√(P.W s n) / 2)) * Radd = Radd +
      Real.exp (-√(P.W s n) / 2) * Radd := by ring
    rw [e4]
    linarith
