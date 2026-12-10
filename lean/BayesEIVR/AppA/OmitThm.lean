import BayesEIVR.AppA.OmitAux9

/-!
# The omission comparison

Paper: Appendix A, Definition `appA:def:O` (Hypotheses for the omission comparison) and Theorem
`appA:thm:omit` (Omission comparison), displays `appA:eq:omit0`, `appA:eq:leakom` and
`appA:eq:omit`.

For supports `S ⊆ U` with omitted block `O = U \ S` (the type `Blk S U`), `b̂_U = ((b̂_U)_S, d̂_S)`
with `d̂_S = rD S b̂_U`, and the omission gap `Θ_S = min J_S - min J_U`, the theorem bounds
`log(m_S/m_U)`. Definition `appA:def:O` is `Scales.OmitHyp` (file `OmitAux3`); the omission score
bias `L̃_O = H_{OS}{∇²J_S(b̂_S)}⁻¹b̂_S` of `appA:eq:leakom` is `Scales.Ltilde D S U b̂_S`; `H_{OS}`
is `blkOS h (s.H D U)` and `‖H_{OS}‖_op` is its `opNormRect`.

The proof follows the paper: the marginal-density representation and its numerator and
denominator (`OmitAux8`), the profile path (`OmitAux3`), the conditional measures on the path
(`OmitAux4`), the exact score identity `appA:eq:exact` (`OmitAux2`), the variance bounds and the
three scalars (`OmitAux5`), the score bias along the path (`OmitAux6`), the mean functional and
the count of terms (`OmitAux7`), and the path integral (`OmitAux9`).

Departures from the paper.
* The statement has the explicit hypothesis `0 < n` (in Lean `log 0 = 0`, so the hypothesis
  `n ≥ c₇(|U| + 2) log(c₇n)` does not exclude `n = 0`), and it allows `S = U` (the paper has
  `S ⊊ U`); for `S = U` all claims are trivial.
* `b⋆(d)` is a minimizer of `J_U(·, d)` over the ball `K`, not the global minimizer, and the
  path identity `appA:eq:path` is proved as an inequality by a one-sided comparison (`touch_le`)
  in place of the implicit function theorem.
* The denominator of the marginal representation is bounded by Taylor's formula in `d` at fixed
  `b` and pairing `u` with `-u`, without the Hessian of `log f_K`.
* The flux term is bounded by translating the ball (no divergence theorem), so `T_∂` carries
  `e^{-nλ₋r₀²/32}`; the off-`K` tail is `Toff` of the nested bound; the chi-square tails are
  replaced by `nλ₊r₀² ≥ 16|U|`.
* The constants are explicit and differ from the paper's:
  `r₀ = min{1, r/8, λ₋/(3(M₃ + 1))}` (`omR0`), `c₁ = min{Θ_min/2, λ₋²r₀²/(32λ₊)}` (`omitC1`),
  `c₂ = min{1, λ₋/(2v_r(C₁₀ + 1))}` (`omitC2`), `c₃, …, c₆` are `omitC3, …, omitC6` (`OmitAux7`;
  `c₄ = C₁₁ = C₇C₈ + C₁₀`), and
  `c₇ = max{3, C₂, 1/η, 16/(λ₊r₀²)}` with `η = min{Θ_min/2, λ₋r₀²/32, 1}` (`omitC7`). Distances
  along the path are bounded with `λ₊/λ₋` in place of `C₁ = (1 + λ₊/λ₋)^{1/2}`.
* The main theorem is named `omit_comparison` (`omit` is a reserved word of Lean). In it the
  constants are evaluated at `|M₃|`, `|B̄|`, `|C_y|`; the hypotheses force `M₃, B̄, C_y ≥ 0`
  whenever `S ≠ U`.
-/

open MeasureTheory Set Matrix

namespace BayesEIVR

namespace Scales

/-! ### The constants -/

/-- `r₀ = min{1, r/8, λ₋/(3(M₃ + 1))}`. -/
noncomputable def omR0 (r lm M3 : ℝ) : ℝ := min (min 1 (r / 8)) (lm / (3 * (M3 + 1)))

/-- The constant `c₁` of Theorem `appA:thm:omit`. -/
noncomputable def omitC1 (r lm lp M3 Θ : ℝ) : ℝ :=
  min (Θ / 2) (lm ^ 2 * omR0 r lm M3 ^ 2 / (32 * lp))

/-- The constant `c₂` of Theorem `appA:thm:omit`. -/
noncomputable def omitC2 (s : Scales) (r lm lp M3 Bbar Cy : ℝ) : ℝ :=
  min 1 (lm / (2 * omVr s r Bbar * (omC10 s r lm lp M3 Bbar Cy + 1)))

/-- The tail exponent `η = min{Θ_min/2, λ₋r₀²/32, 1}`. -/
noncomputable def omEta (r lm M3 Θ : ℝ) : ℝ :=
  min (min (Θ / 2) (lm * omR0 r lm M3 ^ 2 / 32)) 1

/-- The constant `C₂ = max{1, λ₊, λ₊(e^{C_y+2} - 1)/ω, λ₊σ²τ_β²}` of the tail bound
(`C₃` of the paper). -/
noncomputable def omTailC2 (s : Scales) (lp Cy : ℝ) : ℝ :=
  max (max 1 lp) (max (lp * ((Real.exp (Cy + 2) - 1) / s.ω)) (lp * (s.σ ^ 2 * s.τβ ^ 2)))

/-- The constant `c₇` of Theorem `appA:thm:omit`. -/
noncomputable def omitC7 (s : Scales) (r lm lp M3 Cy Θ : ℝ) : ℝ :=
  max (max (max 3 (omTailC2 s lp Cy)) (1 / omEta r lm M3 Θ)) (16 / (lp * omR0 r lm M3 ^ 2))

section Consts

variable {r lm lp M3 Bbar Cy Θ : ℝ}

lemma omR0_props (hr : 0 < r) (hlm : 0 < lm) (hM3 : 0 ≤ M3) :
    0 < omR0 r lm M3 ∧ omR0 r lm M3 ≤ 1 ∧ omR0 r lm M3 ≤ r / 8 ∧
      M3 * omR0 r lm M3 ≤ lm / 3 := by
  have h3 : (0 : ℝ) < 3 * (M3 + 1) := by positivity
  refine ⟨lt_min (lt_min one_pos (by positivity)) (by positivity),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  have h1 : omR0 r lm M3 ≤ lm / (3 * (M3 + 1)) := min_le_right _ _
  calc M3 * omR0 r lm M3 ≤ M3 * (lm / (3 * (M3 + 1))) := mul_le_mul_of_nonneg_left h1 hM3
    _ ≤ lm / 3 := by
      rw [mul_div_assoc', div_le_div_iff₀ h3 (by norm_num)]
      nlinarith

lemma omEta_pos (hr : 0 < r) (hlm : 0 < lm) (hM3 : 0 ≤ M3) (hΘ : 0 < Θ) :
    0 < omEta r lm M3 Θ := by
  have := (omR0_props hr hlm hM3).1
  exact lt_min (lt_min (by positivity) (by positivity)) one_pos

lemma omitC1_pos (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp) (hM3 : 0 ≤ M3) (hΘ : 0 < Θ) :
    0 < omitC1 r lm lp M3 Θ := by
  have := (omR0_props hr hlm hM3).1
  exact lt_min (by positivity) (by positivity)

/-- Positivity of the constants `C₁₀`, `c₃`, …, `c₆` of Theorem `appA:thm:omit`. -/
lemma om_consts_pos (s : Scales) (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp) (hM3 : 0 ≤ M3)
    (hB : 0 ≤ Bbar) (hCy : 0 ≤ Cy) :
    0 < omC10 s r lm lp M3 Bbar Cy ∧ 0 < omitC3 s r lm lp M3 Bbar Cy ∧
      0 < omitC4 s r lm lp M3 Bbar Cy ∧ 0 < omitC5 s r lm lp M3 Bbar Cy ∧
      0 < omitC6 s r lm lp M3 Bbar Cy := by
  have hω := s.ω_pos
  have hσ := s.σ_pos
  have hτ := s.τβ_pos
  have hBr : 0 < omBr r Bbar := by unfold omBr; positivity
  have hVr : 0 < omVr s r Bbar := by unfold omVr; positivity
  have hρ : 0 ≤ omRho r lp Cy := by unfold omRho; positivity
  have h7 : 0 ≤ omC7 s := omC7_nonneg s
  have h16 : 0 ≤ omC16 s r lp Bbar Cy := by unfold omC16; positivity
  have h17 : 0 ≤ omC17 s r lp Bbar Cy := by unfold omC17; positivity
  have hq : 0 < omCq s r lp Bbar Cy := by unfold omCq; positivity
  have h4 : 0 < omC4 lm M3 := by unfold omC4; positivity
  have h5 : 0 < omC5 lm M3 := by unfold omC5; positivity
  have h8 : 0 < omC8 s r lm M3 Bbar := by unfold omC8; positivity
  have h9 : 0 < omC9 s r lm M3 Bbar := by unfold omC9; positivity
  have h10 : 0 < omC10 s r lm lp M3 Bbar Cy := by unfold omC10; positivity
  have h11 : 0 < omC11 s r lm lp M3 Bbar Cy := by unfold omC11; positivity
  have h12 : 0 ≤ omC12 s r lp Bbar Cy := by unfold omC12; positivity
  have h13 : 0 ≤ omC13 s r Bbar := by unfold omC13; positivity
  have h14 : 0 ≤ omC14 s r lm lp Bbar Cy := by unfold omC14; positivity
  have h15 : 0 ≤ omC15 s r lm lp Bbar := by unfold omC15; positivity
  have hyy : 0 < omCyy s r lm Bbar := by unfold omCyy; positivity
  have hLz : 0 ≤ omLz r lm lp M3 Bbar := by unfold omLz; positivity
  have h6 : 0 ≤ omC6 s r lm lp M3 Bbar := by unfold omC6; positivity
  refine ⟨h10, ?_, ?_, ?_, ?_⟩
  · unfold omitC3; positivity
  · unfold omitC4; exact h11
  · unfold omitC5; positivity
  · unfold omitC6; positivity

lemma omitC2_props (s : Scales) (hr : 0 < r) (hlm : 0 < lm) (hlp : 0 < lp) (hM3 : 0 ≤ M3)
    (hB : 0 ≤ Bbar) (hCy : 0 ≤ Cy) :
    0 < omitC2 s r lm lp M3 Bbar Cy ∧ omitC2 s r lm lp M3 Bbar Cy ≤ 1 ∧
      omC10 s r lm lp M3 Bbar Cy * omitC2 s r lm lp M3 Bbar Cy
        ≤ lm / (2 * omVr s r Bbar) := by
  have hω := s.ω_pos
  have h10 := (om_consts_pos s hr hlm hlp hM3 hB hCy).1
  have hBr : 0 ≤ omBr r Bbar := by unfold omBr; positivity
  have hVr : 0 < omVr s r Bbar := by unfold omVr; positivity
  refine ⟨lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  have h1 : omitC2 s r lm lp M3 Bbar Cy
      ≤ lm / (2 * omVr s r Bbar * (omC10 s r lm lp M3 Bbar Cy + 1)) := min_le_right _ _
  calc omC10 s r lm lp M3 Bbar Cy * omitC2 s r lm lp M3 Bbar Cy
      ≤ omC10 s r lm lp M3 Bbar Cy
        * (lm / (2 * omVr s r Bbar * (omC10 s r lm lp M3 Bbar Cy + 1))) :=
        mul_le_mul_of_nonneg_left h1 h10.le
    _ ≤ lm / (2 * omVr s r Bbar) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hlm hVr, mul_pos (mul_pos hlm hVr) h10]

lemma three_le_omitC7 (s : Scales) : 3 ≤ omitC7 s r lm lp M3 Cy Θ :=
  (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- The tail quantities are small under `n ≥ c₇(|U| + 2) log(c₇n)` (the claims
`χ² ≤ ½` and `T_∂, T_K ≤ 1` after `appA:eq:tailso` in the proof of `appA:thm:omit`, in the form
used here): `nλ₊r₀² ≥ 16|U|`, `T_∂ ≤ 1`, and the off-`K` tail is at most half the Gaussian
lower bound. -/
lemma omit_tails (s : Scales) (hr : 0 < r) (hlm : 0 < lm) (hlmlp : lm ≤ lp) (hM3 : 0 ≤ M3)
    (hΘ : 0 < Θ) (hCy : 0 ≤ Cy) {n k kU : ℕ} (hn : 0 < n) (hkn : k ≤ n) (hkU : k ≤ kU)
    (hnc : omitC7 s r lm lp M3 Cy Θ * ((kU : ℝ) + 2)
      * Real.log (omitC7 s r lm lp M3 Cy Θ * n) ≤ n) :
    16 * (kU : ℝ) ≤ n * lp * omR0 r lm M3 ^ 2 ∧
    NestedHyp.Tbd n k (lm / 4) lp (omR0 r lm M3) ≤ 1 ∧
    2 * Toff s n k lm Cy (Θ / 2) (omR0 r lm M3) ≤ √(2 * Real.pi / (n * lp)) ^ k := by
  have hlp : 0 < lp := lt_of_lt_of_le hlm hlmlp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hω := s.ω_pos
  obtain ⟨hr0, hr01, -, -⟩ := omR0_props hr hlm hM3
  have hη0 := omEta_pos hr hlm hM3 hΘ
  set r0 := omR0 r lm M3 with hr0def
  set η := omEta r lm M3 Θ with hηdef
  set C₂ := omTailC2 s lp Cy with hC₂
  set c₇ := omitC7 s r lm lp M3 Cy Θ with hc₇
  have hc₇a : 3 ≤ c₇ := three_le_omitC7 s
  have hc₇b : C₂ ≤ c₇ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hc₇c : 1 / η ≤ c₇ := (le_max_right _ _).trans (le_max_left _ _)
  have hc₇d : 16 / (lp * r0 ^ 2) ≤ c₇ := le_max_right _ _
  have hC₂1 : 1 ≤ C₂ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₂lp : lp ≤ C₂ := (le_max_right _ _).trans (le_max_left _ _)
  have hC₂R : lp * ((Real.exp (Cy + 2) - 1) / s.ω) ≤ C₂ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC₂σ : lp * (s.σ ^ 2 * s.τβ ^ 2) ≤ C₂ := (le_max_right _ _).trans (le_max_right _ _)
  have hη1 : η ≤ Θ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ lm * r0 ^ 2 / 32 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ 1 := min_le_right _ _
  -- `log(c₇ n) ≥ 1`
  set x := c₇ * n with hx
  have hx3 : 3 ≤ x := by rw [hx]; nlinarith
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hx3
  have hkU0 : (0 : ℝ) ≤ (kU : ℝ) + 2 := by positivity
  have hL0 : 0 ≤ ((kU : ℝ) + 2) * Real.log x := by positivity
  have hnc' : c₇ * (((kU : ℝ) + 2) * Real.log x) ≤ n := by rw [← mul_assoc]; exact hnc
  have hc₇0 : 0 < c₇ := by linarith
  have hnU : c₇ * ((kU : ℝ) + 2) ≤ n := by
    have h1 : c₇ * ((kU : ℝ) + 2) ≤ c₇ * (((kU : ℝ) + 2) * Real.log x) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hkU0 hlog1) hc₇0.le
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 16 / (lp * r0 ^ 2) * (kU : ℝ) ≤ n := by
      have h2 : 16 / (lp * r0 ^ 2) * (kU : ℝ) ≤ c₇ * ((kU : ℝ) + 2) :=
        mul_le_mul hc₇d (by linarith) (by positivity) hc₇0.le
      linarith
    have h3 : (0 : ℝ) < lp * r0 ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ h3] at h1
    linarith
  all_goals
    have hηc₇ : 1 ≤ η * c₇ := by
      have := mul_le_mul_of_nonneg_left hc₇c hη0.le
      rwa [mul_one_div_cancel hη0.ne'] at this
    have hηn : ((k : ℝ) + 2) * Real.log x ≤ n * η := by
      have hkk : ((k : ℝ) + 2) * Real.log x ≤ ((kU : ℝ) + 2) * Real.log x := by
        have : (k : ℝ) ≤ kU := by exact_mod_cast hkU
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h3 : ((kU : ℝ) + 2) * Real.log x ≤ η * c₇ * (((kU : ℝ) + 2) * Real.log x) :=
        le_mul_of_one_le_left hL0 hηc₇
      have h4 := mul_le_mul_of_nonneg_left hnc' hη0.le
      calc _ ≤ ((kU : ℝ) + 2) * Real.log x := hkk
        _ ≤ η * c₇ * (((kU : ℝ) + 2) * Real.log x) := h3
        _ = η * (c₇ * (((kU : ℝ) + 2) * Real.log x)) := by ring
        _ ≤ η * n := h4
        _ = _ := by ring
    have hsmall := tail_small hn hc₇a hC₂1 hc₇b hηn
  · exact Tbd_le_one hn hlp hr0 hr01 hkn le_rfl hC₂1 hC₂lp
      (by linarith : η ≤ lm / 4 * r0 ^ 2 / 8) hsmall
  · have h1 : η ≤ min (Θ / 2) (lm * r0 ^ 2 / 8) - 0 := by
      rw [sub_zero]
      exact le_min hη1 (hη2.trans (by nlinarith [sq_nonneg r0]))
    have := Toff_le s hn hlp hCy hC₂1 (γ := 0) (k := k) hC₂R hC₂σ h1 (by linarith) hsmall
    simpa using this

end Consts

variable {s : Scales} {n p : ℕ} {D : Data n p} {S U : Finset (Fin p)}
  {c : U → ℝ} {r lm lp M3 Bbar Cy Θ : ℝ} {bhU : U → ℝ}

/-! ### Preliminaries -/

/-- For `S = ∅`, `m_∅ = e^{-nJ_∅}` (the convention of `appA:lem:fiber`). -/
lemma m_of_isEmpty (s : Scales) (D : Data n p) (S : Finset (Fin p)) [IsEmpty S] (b : S → ℝ) :
    s.m D S = Real.exp (-(n * s.J D S b)) := by
  unfold m
  rw [volume_pi, Measure.pi_of_empty _ b, integral_dirac]

lemma minJ_of_isEmpty (s : Scales) (D : Data n p) (S : Finset (Fin p)) [IsEmpty S]
    (b : S → ℝ) : s.minJ D S = s.J D S b :=
  ((s.isMinimizer_iff D S b).mp fun b' ↦ by rw [Subsingleton.elim b' b]).symm

lemma log_sqrt_pow (hn : 0 < n) {lp : ℝ} (hlp : 0 < lp) (k : ℕ) :
    Real.log (√(2 * Real.pi / (n * lp)) ^ k)
      = -((k : ℝ) / 2 * Real.log (n * lp / (2 * Real.pi))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  rw [Real.log_pow, Real.log_sqrt (by positivity),
    show 2 * Real.pi / (n * lp) = (n * lp / (2 * Real.pi))⁻¹ by field_simp, Real.log_inv]
  ring

/-- The omission score bias: `‖L̃_O‖ ≤ ‖H_{OS}‖_op ‖b̂_S‖/λ₋` (the last claim of
`appA:thm:omit`). -/
lemma norm_Ltilde_le (s : Scales) (D : Data n p) (h : S ⊆ U) {bS : S → ℝ} {lm : ℝ}
    (hlm : 0 < lm) (hH : ∀ z : S → ℝ, lm * sqNorm z ≤ z ⬝ᵥ (s.hess D S bS *ᵥ z)) :
    √(sqNorm (s.Ltilde D S U bS))
      ≤ opNormRect (blkOS h (s.H D U)) * √(sqNorm bS) / lm := by
  have hy := sqrt_sqNorm_inv_mulVec_le (s.hess_transpose D S bS) hlm hH bS
  have hop := opNormRect_nonneg (blkOS h (s.H D U))
  have e : s.Ltilde D S U bS = blkOS h (s.H D U) *ᵥ ((s.hess D S bS)⁻¹ *ᵥ bS) := by
    unfold Ltilde; rw [rD_mulVec_pad h]
  rw [e]
  refine (sqrt_sqNorm_le_of_dot (by positivity) fun w ↦ ?_).trans
    (le_of_eq (mul_div_assoc _ _ _).symm)
  rw [dotProduct_comm]
  refine (abs_dot_le_opNormRect _ w _).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hy hop
  nlinarith [Real.sqrt_nonneg (sqNorm w), mul_le_mul_of_nonneg_right h1
    (Real.sqrt_nonneg (sqNorm w))]

/-- The conclusion of Theorem `appA:thm:omit` for the pair `S ⊆ U`, with constants
`c₃, …, c₆`: the lower bound on the omission gap, the bound `appA:eq:omit0` for `S = ∅`, and,
for `S ≠ ∅`, the claims on `b̂_S`, the bound `appA:eq:omit` and the bound on `‖L̃_O‖`. -/
def OmitConcl (s : Scales) (D : Data n p) {S U : Finset (Fin p)} (h : S ⊆ U) (bhU : U → ℝ)
    (r lm lp Bbar c₃ c₄ c₅ c₆ : ℝ) : Prop :=
  lm / 2 * sqNorm (rD S bhU) ≤ s.minJ D S - s.minJ D U ∧
  (S = ∅ → Real.log (s.m D S / s.m D U)
    ≤ ((U.card - S.card : ℕ) : ℝ) / 2 * Real.log (n * lp / (2 * Real.pi))
      - n * (s.minJ D S - s.minJ D U) + Real.log 2) ∧
  (S.Nonempty → ∃ bS : S → ℝ, s.IsMinimizer D S bS ∧
    (∀ b : S → ℝ, s.IsMinimizer D S b → b = bS) ∧
    (∀ z : S → ℝ, lm * sqNorm z ≤ z ⬝ᵥ (s.hess D S bS *ᵥ z)) ∧
    √(sqNorm bS) ≤ Bbar + r / 2 ∧
    √(sqNorm (bS - rS h bhU)) ≤ √(lp / lm) * √(sqNorm (rD S bhU)) ∧
    Real.log (s.m D S / s.m D U)
      ≤ ((U.card - S.card : ℕ) : ℝ) / 2 * Real.log (n * lp / (2 * Real.pi))
        - n * (s.minJ D S - s.minJ D U)
        + c₃ * S.card * sqNorm (rD S bhU)
        + c₄ * S.card * √(sqNorm (s.Ltilde D S U bS)) * √(sqNorm (rD S bhU))
        + c₅ * ((S.card : ℝ) ^ 2 / n) * opNormRect (blkOS h (s.H D U))
          * √(sqNorm (rD S bhU))
        + c₆ * √(sqNorm (rD S bhU)) + Real.log 4 ∧
    √(sqNorm (s.Ltilde D S U bS)) ≤ opNormRect (blkOS h (s.H D U)) * (Bbar + r / 2) / lm)

/-- Theorem `appA:thm:omit` in the trivial case `S = U` (not in the paper, which has `S ⊊ U`):
then `d̂_S` is empty, `b̂_S = b̂_U` and `m_S = m_U`. -/
lemma omit_eq (s : Scales) {r lm lp M3 Bbar Cy Θ : ℝ} (hr : 0 < r) (hlm : 0 < lm) {n p : ℕ}
    (hn : 0 < n) {D : Data n p} {U : Finset (Fin p)} {c bhU : U → ℝ}
    (H : s.OmitHyp D U c r lm lp M3 Bbar Cy Θ bhU) (c₃ c₄ c₅ c₆ : ℝ) :
    OmitConcl s D (Finset.Subset.refl U) bhU r lm lp Bbar c₃ c₄ c₅ c₆ := by
  have hB := H.Bbar_nonneg
  have hm := (s.m_pos_and_le D U hn).1
  have hd0 : sqNorm (rD U bhU) = 0 := by
    have : IsEmpty (Blk U U) := ⟨fun j ↦ j.2 j.1.2⟩
    simp [sqNorm]
  have hlog : Real.log (s.m D U / s.m D U) = 0 := by rw [div_self hm.ne', Real.log_one]
  have hrS : rS (Finset.Subset.refl U) bhU = bhU := rfl
  refine ⟨by rw [hd0, sub_self, mul_zero], fun _ ↦ ?_, fun _ ↦ ⟨bhU, H.o1_min, H.o1_unique,
    fun z ↦ (H.o2_hess _ (H.bhU_mem hr) z).1, by linarith [H.o1_norm], ?_, ?_, ?_⟩⟩
  · rw [hlog, Nat.sub_self, sub_self, mul_zero]
    simp only [Nat.cast_zero, zero_div, zero_mul, sub_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  · rw [hrS, sub_self, hd0]
    simp [sqNorm]
  · rw [hlog, Nat.sub_self, sub_self, mul_zero, hd0, Real.sqrt_zero]
    simp only [Nat.cast_zero, zero_div, zero_mul, mul_zero, sub_zero, zero_add, add_zero]
    exact Real.log_nonneg (by norm_num)
  · have hL : s.Ltilde D U U bhU = 0 := by
      have : IsEmpty (Blk U U) := ⟨fun j ↦ j.2 j.1.2⟩
      exact Subsingleton.elim _ _
    rw [hL, sqrt_sqNorm_zero]
    have := opNormRect_nonneg (blkOS (Finset.Subset.refl U) (s.H D U))
    positivity

set_option maxHeartbeats 1000000 in
-- the proof is one long chain of estimates and exceeds the default limit
/-- Theorem `appA:thm:omit` (Omission comparison), displays `appA:eq:omit0` and `appA:eq:omit`,
with the explicit constants `c₁ = omitC1`, `c₂ = omitC2`, `c₃, …, c₆ = omitC3, …, omitC6`,
`c₇ = omitC7`, for `M₃ ≥ 0`; see `omit_comparison` for the statement with existential constants and
`OmitConcl` for the conclusion.

Status: proved. -/
theorem omit_core (s : Scales) {r lm lp M3 Bbar Cy Θ : ℝ} (hr : 0 < r) (hlm : 0 < lm)
    (hlmlp : lm ≤ lp) (hΘ : 0 < Θ) (hM3 : 0 ≤ M3) {n p : ℕ} (hn : 0 < n) {D : Data n p}
    {S U : Finset (Fin p)} {c bhU : U → ℝ} (h : S ⊆ U)
    (H : s.OmitHyp D U c r lm lp M3 Bbar Cy Θ bhU)
    (hΘS : s.minJ D S - s.minJ D U ≤ omitC1 r lm lp M3 Θ)
    (hSn : (S.card : ℝ) ≤ omitC2 s r lm lp M3 Bbar Cy * n)
    (hnc : omitC7 s r lm lp M3 Cy Θ * ((U.card : ℝ) + 2)
      * Real.log (omitC7 s r lm lp M3 Cy Θ * n) ≤ n) :
    OmitConcl s D h bhU r lm lp Bbar (omitC3 s r lm lp M3 Bbar Cy)
      (omitC4 s r lm lp M3 Bbar Cy) (omitC5 s r lm lp M3 Bbar Cy)
      (omitC6 s r lm lp M3 Bbar Cy) := by
  rcases h.eq_or_ssubset with hEq | hSU
  · subst hEq
    exact omit_eq s hr hlm hn H _ _ _ _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlp : 0 < lp := lt_of_lt_of_le hlm hlmlp
  have hpi := Real.pi_pos
  have hB := H.Bbar_nonneg
  have hCy := H.Cy_nonneg hn
  have hkk : S.card < U.card := Finset.card_lt_card hSU
  have hkU : S.card ≤ U.card := hkk.le
  obtain ⟨hr0, hr01, hr08, hε⟩ := omR0_props hr hlm hM3
  obtain ⟨hc₂0, hc₂1, hc₂α⟩ := omitC2_props s hr hlm hlp hM3 hB hCy
  obtain ⟨hC10, hc₃, hc₄, hc₅, hc₆⟩ := om_consts_pos s hr hlm hlp hM3 hB hCy
  set r0 := omR0 r lm M3 with hr0def
  have hSn' : S.card ≤ n := by
    have : (S.card : ℝ) ≤ n := hSn.trans (by nlinarith)
    exact_mod_cast this
  obtain ⟨hχU, hT, hToff⟩ := omit_tails s hr hlm hlmlp hM3 hΘ hCy hn hSn' hkU hnc
  rw [← hr0def] at hχU hT hToff
  have hχS : 16 * (S.card : ℝ) ≤ n * lp * r0 ^ 2 := by
    have : (S.card : ℝ) ≤ U.card := by exact_mod_cast hkU
    linarith
  have hχO : 4 * ((U.card - S.card : ℕ) : ℝ) ≤ n * lp * r0 ^ 2 := by
    have h1 : ((U.card - S.card : ℕ) : ℝ) ≤ U.card := by exact_mod_cast Nat.sub_le _ _
    have h2 : (0 : ℝ) ≤ U.card := by positivity
    linarith
  have hα : omC10 s r lm lp M3 Bbar Cy * S.card ≤ lm / (2 * omVr s r Bbar) * n := by
    have h1 := mul_le_mul_of_nonneg_left hSn hC10.le
    have h2 := mul_le_mul_of_nonneg_right hc₂α hn'.le
    calc _ ≤ omC10 s r lm lp M3 Bbar Cy * (omitC2 s r lm lp M3 Bbar Cy * n) := h1
      _ = omC10 s r lm lp M3 Bbar Cy * omitC2 s r lm lp M3 Bbar Cy * n := by ring
      _ ≤ _ := h2
  -- the gap and the fit of `S`
  have hc₁a : omitC1 r lm lp M3 Θ ≤ Θ / 2 := min_le_left _ _
  have hc₁b : omitC1 r lm lp M3 Θ ≤ lm ^ 2 * r0 ^ 2 / (32 * lp) := min_le_right _ _
  have hΘlt : s.minJ D S - s.minJ D U < Θ := by linarith
  obtain ⟨bS, hbS⟩ := s.exists_minimizer D S hn
  obtain ⟨hpin, hgap⟩ := H.gap hn hr h hΘlt hbS
  set dh := rD S bhU with hdh
  set δ := √(sqNorm dh) with hδdef
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ2 : δ ^ 2 = sqNorm dh := Real.sq_sqrt (sqNorm_nonneg _)
  have hgap1 : lm / 2 * sqNorm dh ≤ s.minJ D S - s.minJ D U := by
    nlinarith [sqNorm_nonneg (bS - rS h bhU)]
  have hδsm : lp / lm * sqNorm dh ≤ (r0 / 4) ^ 2 := by
    have h1 : sqNorm dh ≤ 2 / lm * (lm ^ 2 * r0 ^ 2 / (32 * lp)) := by
      have h2 : lm / 2 * sqNorm dh ≤ lm ^ 2 * r0 ^ 2 / (32 * lp) := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / lm)
      calc sqNorm dh = 2 / lm * (lm / 2 * sqNorm dh) := by field_simp
        _ ≤ _ := h3
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ lp / lm)
    refine h4.trans (le_of_eq ?_)
    field_simp
    ring
  have h1le : 1 ≤ lp / lm := by rw [le_div_iff₀ hlm]; linarith
  have hδr0 : δ ≤ r0 / 4 := by
    refine (sqNorm_le_sq_iff (by linarith)).mp ?_
    nlinarith [sqNorm_nonneg dh]
  obtain ⟨huniq, hhess, hx1⟩ := H.bS_props hn hr hlm h hΘlt (by linarith) hbS
  have hbS2 : sqNorm (bS - rS h bhU) ≤ lp / lm * sqNorm dh := by
    have := sqNorm_pad_sub_self h bS bhU
    linarith [sqNorm_nonneg (rD S bhU)]
  have hbSd : √(sqNorm (bS - rS h bhU)) ≤ √(lp / lm) * δ := by
    rw [hδdef, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hbS2
  have hbSn : √(sqNorm (bS - rS h bhU)) ≤ r0 / 4 :=
    (sqNorm_le_sq_iff (by linarith)).mp (hbS2.trans hδsm)
  have hbSB : √(sqNorm bS) ≤ Bbar + r / 2 := by
    have h1 := sqrt_sqNorm_le_add_sub bS (rS h bhU)
    have h2 : √(sqNorm (rS h bhU)) ≤ Bbar :=
      (Real.sqrt_le_sqrt (sqNorm_rS_le h bhU)).trans H.o1_norm
    linarith
  have hLt : √(sqNorm (s.Ltilde D S U bS))
      ≤ opNormRect (blkOS h (s.H D U)) * (Bbar + r / 2) / lm := by
    refine (norm_Ltilde_le s D h hlm hhess).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbSB (opNormRect_nonneg _)) hlm.le
  have hmS := (s.m_pos_and_le D S hn).1
  have hmU := (s.m_pos_and_le D U hn).1
  have hq0 : 0 < √(2 * Real.pi / (n * lp)) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨hgap1, fun hS0 ↦ ?_, fun hSne ↦ ⟨bS, hbS, huniq, hhess, hbSB, hbSd, ?_, hLt⟩⟩
  · -- `S = ∅`
    subst hS0
    have hU1 : 1 ≤ U.card := by
      have := hkk
      simp only [Finset.card_empty] at this
      omega
    have hχ' : 4 * (U.card : ℝ) ≤ n * lp * r0 ^ 2 := by
      have : (0 : ℝ) ≤ U.card := by positivity
      linarith
    have hlow := H.mU_ge_empty hn hr hlp hU1 hr0 (by linarith) hχ'
    have hmE : s.m D ∅ = Real.exp (-(n * s.minJ D ∅)) := by
      rw [s.minJ_of_isEmpty D ∅ bS]; exact s.m_of_isEmpty D ∅ bS
    have hlow0 : 0 < Real.exp (-(n * s.minJ D U)) * √(2 * Real.pi / (n * lp)) ^ U.card / 2 := by
      positivity
    rw [Real.log_div hmS.ne' hmU.ne', hmE, Real.log_exp]
    have h1 := Real.log_le_log hlow0 hlow
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (Real.exp_pos _).ne'
      (by positivity), Real.log_exp, log_sqrt_pow hn hlp] at h1
    simp only [Finset.card_empty, Nat.sub_zero]
    linarith
  · -- `S ≠ ∅`
    have hS1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have hnum := H.mS_le hn hr h hr0 hr08 hlm hlp hS1 (hΘS.trans hc₁a) hΘ hδr0 hbS hbSn hχS
      hToff
    have hden := H.mU_ge hn hr h hr0 hr08 hlp hkk hχO
    have hpath := H.path_bound hn hr h hr0 hr08 hlm hlmlp hM3 hr01 hS1 hSn' hε hχS hT hα hδsm
      hbS hx1
    have hF0 := omFK_pos (s := s) (D := D) (bhU := bhU) hn h hr0 (0 : Blk S U → ℝ)
    have hFd := omFK_pos (s := s) (D := D) (bhU := bhU) hn h hr0 dh
    set F0 := omFK s D h bhU r0 0 with hF0def
    set Fd := omFK s D h bhU r0 dh with hFddef
    set q := √(2 * Real.pi / (n * lp)) ^ (U.card - S.card) with hq
    have hqpos : 0 < q := pow_pos hq0 _
    have h1 : Real.log (s.m D S) ≤ Real.log 2 + Real.log F0 := by
      rw [← Real.log_mul (by norm_num) hF0.ne']
      exact Real.log_le_log hmS hnum
    have h2 : Real.log Fd + (Real.log q - Real.log 2) ≤ Real.log (s.m D U) := by
      rw [← Real.log_div hqpos.ne' (by norm_num), ← Real.log_mul hFd.ne' (by positivity)]
      exact Real.log_le_log (by positivity) hden
    have h3 : Real.log q = -(((U.card - S.card : ℕ) : ℝ) / 2
        * Real.log (n * lp / (2 * Real.pi))) := log_sqrt_pow hn hlp _
    have h4 : Real.log (4 : ℝ) = Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [Real.log_div hmS.ne' hmU.ne']
    have e : omitC3 s r lm lp M3 Bbar Cy * S.card * sqNorm dh
          + omitC4 s r lm lp M3 Bbar Cy * S.card * √(sqNorm (s.Ltilde D S U bS)) * δ
          + omitC5 s r lm lp M3 Bbar Cy * ((S.card : ℝ) ^ 2 / n)
            * opNormRect (blkOS h (s.H D U)) * δ
          + omitC6 s r lm lp M3 Bbar Cy * δ
        = (omitC3 s r lm lp M3 Bbar Cy * S.card * δ
          + omitC4 s r lm lp M3 Bbar Cy * S.card * √(sqNorm (s.Ltilde D S U bS))
          + omitC5 s r lm lp M3 Bbar Cy * ((S.card : ℝ) ^ 2 / n)
            * opNormRect (blkOS h (s.H D U))
          + omitC6 s r lm lp M3 Bbar Cy) * δ := by
      rw [← hδ2]; ring
    linarith

/-- Theorem `appA:thm:omit` (Omission comparison), displays `appA:eq:omit0`, `appA:eq:leakom`
and `appA:eq:omit`. For all constants of Definition `appA:def:O` there are `c₁ > 0`,
`c₂ ∈ (0, 1]`, `c₃, …, c₆ > 0` and `c₇ ≥ 1`, depending only on those constants, on `ω` and on
`σ²τ_β²`, such that for every `n ≥ 1`, all data, every pair of supports `S ⊆ U` and every `b̂_U`
satisfying (O1)-(O3): if `Θ_S = min J_S - min J_U ≤ c₁`, `|S| ≤ c₂n` and
`n ≥ c₇(|U| + 2) log(c₇n)`, then, with `d̂_S = (b̂_U)_O`, `O = U \ S`:

* `Θ_S ≥ (λ₋/2)‖d̂_S‖²`;
* if `S = ∅`, `log(m_∅/m_U) ≤ (|O|/2) log(nλ₊/(2π)) - nΘ_S + log 2` (`appA:eq:omit0`);
* if `S ≠ ∅`, `J_S` has a unique global minimizer `b̂_S`, with `∇²J_S(b̂_S) ⪰ λ₋I`,
  `‖b̂_S‖ ≤ B̄ + r/2` and `‖b̂_S - (b̂_U)_S‖ ≤ (λ₊/λ₋)^{1/2}‖d̂_S‖`, and with
  `L̃_O = H_{OS}{∇²J_S(b̂_S)}⁻¹b̂_S` (`appA:eq:leakom`, `Ltilde`),

  `log(m_S/m_U) ≤ (|O|/2) log(nλ₊/(2π)) - nΘ_S + c₃|S|‖d̂_S‖² + c₄|S|‖L̃_O‖‖d̂_S‖
      + c₅(|S|²/n)‖H_{OS}‖_op‖d̂_S‖ + c₆‖d̂_S‖ + log 4` (`appA:eq:omit`),

  and `‖L̃_O‖ ≤ ‖H_{OS}‖_op(B̄ + r/2)/λ₋`.

The constants are quantified before `n`, the data, the supports and `b̂_U`; they are the explicit
`omitC1`, …, `omitC7` at `|M₃|`, `|B̄|`, `|C_y|` (the hypotheses force `M₃, B̄, C_y ≥ 0` when
`S ≠ U`). Here `rD S b̂_U` is `d̂_S`, `rS h b̂_U` is `(b̂_U)_S`, `blkOS h (s.H D U)` is `H_{OS}` and
`opNormRect` its operator norm. See the module docstring for the departures.

Status: proved. -/
theorem omit_comparison (s : Scales) (r lm lp M3 Bbar Cy Θ : ℝ) (hr : 0 < r) (hlm : 0 < lm)
    (hlmlp : lm ≤ lp) (hΘ : 0 < Θ) :
    ∃ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ c₂ ≤ 1 ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧
      0 < c₆ ∧ 1 ≤ c₇ ∧
      ∀ (n p : ℕ) (D : Data n p) (S U : Finset (Fin p)) (c bhU : U → ℝ) (h : S ⊆ U),
        0 < n → s.OmitHyp D U c r lm lp M3 Bbar Cy Θ bhU →
        s.minJ D S - s.minJ D U ≤ c₁ → (S.card : ℝ) ≤ c₂ * n →
        c₇ * ((U.card : ℝ) + 2) * Real.log (c₇ * n) ≤ n →
        lm / 2 * sqNorm (rD S bhU) ≤ s.minJ D S - s.minJ D U ∧
        (S = ∅ → Real.log (s.m D S / s.m D U)
          ≤ ((U.card - S.card : ℕ) : ℝ) / 2 * Real.log (n * lp / (2 * Real.pi))
            - n * (s.minJ D S - s.minJ D U) + Real.log 2) ∧
        (S.Nonempty → ∃ bS : S → ℝ, s.IsMinimizer D S bS ∧
          (∀ b : S → ℝ, s.IsMinimizer D S b → b = bS) ∧
          (∀ z : S → ℝ, lm * sqNorm z ≤ z ⬝ᵥ (s.hess D S bS *ᵥ z)) ∧
          √(sqNorm bS) ≤ Bbar + r / 2 ∧
          √(sqNorm (bS - rS h bhU)) ≤ √(lp / lm) * √(sqNorm (rD S bhU)) ∧
          Real.log (s.m D S / s.m D U)
            ≤ ((U.card - S.card : ℕ) : ℝ) / 2 * Real.log (n * lp / (2 * Real.pi))
              - n * (s.minJ D S - s.minJ D U)
              + c₃ * S.card * sqNorm (rD S bhU)
              + c₄ * S.card * √(sqNorm (s.Ltilde D S U bS)) * √(sqNorm (rD S bhU))
              + c₅ * ((S.card : ℝ) ^ 2 / n) * opNormRect (blkOS h (s.H D U))
                * √(sqNorm (rD S bhU))
              + c₆ * √(sqNorm (rD S bhU)) + Real.log 4 ∧
          √(sqNorm (s.Ltilde D S U bS))
            ≤ opNormRect (blkOS h (s.H D U)) * (Bbar + r / 2) / lm) := by
  have hlp : 0 < lp := lt_of_lt_of_le hlm hlmlp
  obtain ⟨-, hc₃, hc₄, hc₅, hc₆⟩ :=
    om_consts_pos s hr hlm hlp (abs_nonneg M3) (abs_nonneg Bbar) (abs_nonneg Cy)
  obtain ⟨hc₂0, hc₂1, -⟩ :=
    omitC2_props s hr hlm hlp (abs_nonneg M3) (abs_nonneg Bbar) (abs_nonneg Cy)
  have hc₇ : 3 ≤ omitC7 s r lm lp (abs M3) (abs Cy) Θ := three_le_omitC7 s
  refine ⟨omitC1 r lm lp |M3| Θ, omitC2 s r lm lp |M3| |Bbar| |Cy|,
    omitC3 s r lm lp |M3| |Bbar| |Cy|, omitC4 s r lm lp |M3| |Bbar| |Cy|,
    omitC5 s r lm lp |M3| |Bbar| |Cy|, omitC6 s r lm lp |M3| |Bbar| |Cy|,
    omitC7 s r lm lp |M3| |Cy| Θ, omitC1_pos hr hlm hlp (abs_nonneg M3) hΘ, hc₂0, hc₂1, hc₃,
    hc₄, hc₅, hc₆, by linarith, ?_⟩
  intro n p D S U c bhU h hn H hΘS hSn hnc
  rcases h.eq_or_ssubset with hEq | hSU
  · subst hEq
    exact omit_eq s hr hlm hn H _ _ _ _
  -- `M₃ ≥ 0`, `B̄ ≥ 0` and `C_y ≥ 0` follow from the hypotheses
  have hB := H.Bbar_nonneg
  have hCy := H.Cy_nonneg hn
  have hM3 : 0 ≤ M3 := by
    have h4 := H.o2_d3 _ (H.bhU_mem hr) (fun _ _ ↦ 1)
    obtain ⟨j, hj⟩ : U.Nonempty := by
      rw [← Finset.card_pos]
      exact lt_of_le_of_lt (Nat.zero_le _) (Finset.card_lt_card hSU)
    have hpos : 0 < ∏ a : Fin 3, √(sqNorm ((fun (_ : Fin 3) (_ : U) ↦ (1 : ℝ)) a)) := by
      refine Finset.prod_pos fun a _ ↦ Real.sqrt_pos.mpr ?_
      have : (0 : ℝ) < (1 : ℝ) ^ 2 := by norm_num
      exact Finset.sum_pos (fun i _ ↦ this) ⟨⟨j, hj⟩, Finset.mem_univ _⟩
    by_contra hneg
    rw [not_le] at hneg
    have := (abs_nonneg _).trans h4
    nlinarith [mul_neg_of_neg_of_pos hneg hpos]
  rw [abs_of_nonneg hM3] at hΘS
  rw [abs_of_nonneg hM3, abs_of_nonneg hB, abs_of_nonneg hCy] at hSn
  rw [abs_of_nonneg hM3, abs_of_nonneg hCy] at hnc
  rw [abs_of_nonneg hM3, abs_of_nonneg hB, abs_of_nonneg hCy]
  exact omit_core s hr hlm hlmlp hΘ hM3 hn h H hΘS hSn hnc

end Scales

end BayesEIVR
