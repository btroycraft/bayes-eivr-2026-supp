import BayesEIVR.AppD.SuperAux3

/-!
# Supermodel odds without the comparison loss

Paper: Appendix D (`app:supermodels`), subsection "Pure supermodels without the comparison
loss": the realized score bias `L̃_j = H_{jS₀}{∇²J_{S₀}(b̂_{S₀})}⁻¹b̂_{S₀}` (`Scales.LtildeJ`),
Theorem `appD:thm:super` with displays `appD:eq:super`, `appD:eq:loss` and `appD:eq:shared`.

Results: the explicit constants `superC1`, `superC2`, `superC3`, `superC4` (the paper's
`c₁, c₂, c₃, c₄`; `c₂ = nestedC2` and `c₃ = nestedC3` are the constants of Theorem
`appA:thm:nested`), the theorem at a fixed `n` on the regularity event (`super_fixed`), and the
theorem for the problem sequence (`Problem.super`, existential constants quantified before `ε`,
`n`, the data and `A`).

Departures from the paper.
* The constant `M₄` of Theorem `appA:thm:nested` is `(32/3) M4reg`: clause (v) of the event bounds
  the diagonal fourth derivatives, and the operator norm follows by the polarization bound in
  place of Banach's theorem (file `SuperAux1`).
* The paper's `c₁` is `max{c₂ + 2, C₂, 4C₃, (2c₂)^{1/2}, (2(C₂ + C₃²)/C₁)^{1/2}}`; here it carries
  the additional entry `4/(λ₋r²)`, so that `n ≥ c₁|U|/ε²` gives the Jensen radius bound
  `2(|S₀|/(nλ₋))^{1/2} ≤ r/2` (the paper's "for all large `n`"). With this entry the
  fixed-`n` theorem needs no threshold in `n`; the problem version needs one only for
  `|S₀| ≥ 1` (A1). `C₂` (`supLossC`) and `C₃` (`supSharedC`) are explicit; `C₂` is larger than
  necessary for the paper's grouping because `|U|/(2√n) ≤ ¼ + |U|²/(4n)` is used.
* `c₄ = ½ log₊(1/λ₋) + ½ log(16/15) + ½ log₊[(1 + ω(B + r)²)/(½ε₀ατ_x²)]`, as in the paper, with
  `log₊ x = max{0, log x}`.
* The posterior is the restricted posterior of any finite class `𝒞` containing `S₀` and `U`
  (the odds identity `appA:eq:odds` does not depend on `𝒞`).
* `Problem.super` assumes A1, C1 and Condition `cond:calibration` only: A2 and E1 serve the
  probability of the regularity event (Proposition `appB:prop:event`), which here is a
  hypothesis. A1 is used for `|S₀| ≥ 1`, C1 for `B ≥ 0`, the calibration condition for
  `κ ≥ 0`, `r > 0`, `ε₀ > 0`.
-/

open Matrix Filter

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ}

/-- The realized score bias `L̃_j = H_{jS₀}{∇²J_{S₀}(b̂)}⁻¹b̂` of an added column `j` (Appendix D,
before Theorem `appD:thm:super`), with `H_{jl} = α² Z_jᵀZ_l/(nσ²)`:
`L̃_j = (α²/(nσ²)) ∑ₖ Z_{kj} ∑_{l ∈ S₀} Z_{kl} w_l`, `w = {∇²J_{S₀}(b̂)}⁻¹b̂`. -/
noncomputable def LtildeJ (D : Data n p) (S0 : Finset (Fin p)) (bh : S0 → ℝ) (j : Fin p) : ℝ :=
  s.α ^ 2 / (n * s.σ ^ 2) * ∑ k, D.Z k j * ∑ l : S0, D.Z k l * ((s.hess D S0 bh)⁻¹ *ᵥ bh) l

/-- The realized score bias of the nested theorem (`appA:eq:leak`) is `(L̃_j)_{j ∈ A}`:
`‖L̃_A‖² = ∑_{j ∈ A} L̃_j²` for `S ∪ A`, `A` disjoint from `S`. -/
lemma sqNorm_Ltilde_eq (D : Data n p) {S A : Finset (Fin p)} (hA : Disjoint A S) (bh : S → ℝ) :
    sqNorm (s.Ltilde D S (S ∪ A) bh) = ∑ j ∈ A, s.LtildeJ D S bh j ^ 2 := by
  have hsub : S ⊆ S ∪ A := Finset.subset_union_left
  unfold sqNorm
  refine Finset.sum_bij (fun x _ ↦ (x.1 : Fin p)) ?_ ?_ ?_ ?_
  · intro x _
    have h1 := x.1.2
    have h2 := x.2
    rcases Finset.mem_union.1 h1 with h | h
    · exact absurd h h2
    · exact h
  · intro x _ y _ h
    exact Subtype.ext (Subtype.ext h)
  · intro j hj
    exact ⟨⟨⟨j, Finset.mem_union_right _ hj⟩, Finset.disjoint_left.1 hA hj⟩,
      Finset.mem_univ _, rfl⟩
  · intro x _
    simp only [Ltilde, rD]
    rw [s.H_mulVec_pad D hsub]
    rfl

/-- The constant `C₁ = nestedC1` of Theorem `appA:thm:nested` (the gain threshold `C₁ε²` that
separates the two cases of the proof of Theorem `appD:thm:super`). -/
noncomputable def superGainC (B κ ε₀ r : ℝ) : ℝ :=
  nestedC1 r (s.lamMinus ε₀ B) (s.lamPlus B κ) (s.M3 B κ) (ε₀ * s.DeltaM B r / 2)

/-- The constant `c₂` of Theorem `appD:thm:super`: the constant `nestedC2` of Theorem
`appA:thm:nested` with `λ₋, λ₊, M₃`, `M₄ = (32/3) M4reg`, `B̄ = B + r`, `C_y = 2 + (τ_x² + κ)B²`. -/
noncomputable def superC2 (B κ ε₀ r : ℝ) : ℝ :=
  nestedC2 s (s.lamMinus ε₀ B) (s.lamPlus B κ) (s.M3 B κ) (32 / 3 * s.M4reg B κ r) (B + r)
    (2 + (s.τx ^ 2 + κ) * B ^ 2)

/-- The constant `c₃` of Theorem `appD:thm:super`: the constant `nestedC3` of Theorem
`appA:thm:nested` with `Θ_min = ½ε₀Δᵐ`. -/
noncomputable def superC3 (B κ ε₀ r : ℝ) : ℝ :=
  nestedC3 s r (s.lamMinus ε₀ B) (s.lamPlus B κ) (s.M3 B κ) (2 + (s.τx ^ 2 + κ) * B ^ 2)
    (ε₀ * s.DeltaM B r / 2)

/-- `c₂ = nestedC2` (Theorem `appD:thm:super`). -/
lemma superC2_eq (B κ ε₀ r : ℝ) : s.superC2 B κ ε₀ r = nestedC2 s (s.lamMinus ε₀ B)
    (s.lamPlus B κ) (s.M3 B κ) (32 / 3 * s.M4reg B κ r) (B + r) (2 + (s.τx ^ 2 + κ) * B ^ 2) :=
  rfl

/-- `c₃ = nestedC3` (Theorem `appD:thm:super`). -/
lemma superC3_eq (B κ ε₀ r : ℝ) : s.superC3 B κ ε₀ r = nestedC3 s r (s.lamMinus ε₀ B)
    (s.lamPlus B κ) (s.M3 B κ) (2 + (s.τx ^ 2 + κ) * B ^ 2) (ε₀ * s.DeltaM B r / 2) :=
  rfl

/-- The constant `c₁` of Theorem `appD:thm:super`:
`max{c₂ + 2, C₂, 4C₃, (2c₂)^{1/2}, (2(C₂ + C₃²)/C₁)^{1/2}, 4/(λ₋r²)}`. -/
noncomputable def superC1 (B κ ε₀ r : ℝ) : ℝ :=
  max (max (max (s.superC2 B κ ε₀ r + 2) (s.supLossC B κ r ε₀))
      (max (4 * s.supSharedC B r ε₀) √(2 * s.superC2 B κ ε₀ r)))
    (max √(2 * (s.supLossC B κ r ε₀ + s.supSharedC B r ε₀ ^ 2) / s.superGainC B κ ε₀ r)
      (4 / (s.lamMinus ε₀ B * r ^ 2)))

/-- The constant `c₄` of Theorem `appD:thm:super`:
`½ log₊(1/λ₋) + ½ log(16/15) + ½ log₊[(1 + ω(B + r)²)/(½ε₀ατ_x²)]`. -/
noncomputable def superC4 (B ε₀ r : ℝ) : ℝ :=
  max 0 (Real.log (1 / s.lamMinus ε₀ B)) / 2 + Real.log (16 / 15) / 2
    + max 0 (Real.log ((1 + s.ω * (B + r) ^ 2) / (ε₀ * s.α * s.τx ^ 2 / 2))) / 2

lemma M4reg_nonneg' {B κ r : ℝ} (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hr : 0 ≤ r) : 0 ≤ s.M4reg B κ r := by
  have := s.ω_pos; have := s.σ_pos; have := s.τβ_pos; have := s.α_pos; have := s.τx_pos
  have := s.τz_pos; have := s.lamPlus_pos (B := B) hκ
  unfold M4reg; positivity

set_option maxHeartbeats 1000000 in
-- several nonlinear steps
/-- The consequences of the size condition `n ≥ c₁|U|/ε²` used in the proof of Theorem
`appD:thm:super` (`u = |U|`, `k = |S₀| ≤ u`, `C₁` the gain threshold, `C₂, C₃` the constants of
`appD:eq:loss`, `appD:eq:shared`). -/
lemma superSizeArith {c₁ c₂ C₁ C₂ C₃ u k N ε lm r : ℝ} (h2 : c₂ + 2 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hS : 4 * C₃ ≤ c₁) (hG : √(2 * (C₂ + C₃ ^ 2) / C₁) ≤ c₁)
    (hR : 4 / (lm * r ^ 2) ≤ c₁) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hlm : 0 < lm)
    (hr : 0 < r) (hu : 1 ≤ u) (hk : k ≤ u) (hk0 : 0 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hN : c₁ * u / ε ^ 2 ≤ N) :
    0 < N ∧ 1 ≤ ε * N ∧ c₂ * (k ^ 2 / N ^ 2) ≤ ε ^ 2 / 2 ∧ 16 * k ≤ N * lm * r ^ 2 ∧
      4 * C₃ * k ≤ ε * N ∧ (C₂ + C₃ ^ 2) * u ^ 2 / (ε * N) ≤ ε / 2 * (N * (C₁ * ε ^ 2)) ∧
      k ≤ N := by
  have hc₁ : 3 ≤ c₁ := by linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have hN' : c₁ * u ≤ N * ε ^ 2 := by rwa [div_le_iff₀ hε2] at hN
  have hεε : ε ^ 2 ≤ ε / 2 := by nlinarith
  have hε4 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hNpos : 0 < N := by
    have : 0 < c₁ * u := by positivity
    nlinarith
  -- `N ≥ 4c₁u`
  have h4 : 4 * (c₁ * u) ≤ N := by nlinarith
  have hku : k ≤ N := by nlinarith
  -- `u/N ≤ ε²/c₁`
  have ht : u / N ≤ ε ^ 2 / c₁ := by
    rw [div_le_div_iff₀ hNpos (by linarith)]; linarith
  have ht0 : 0 ≤ u / N := by positivity
  have hkt : k / N ≤ u / N := div_le_div_of_nonneg_right hk hNpos.le
  have hk0' : 0 ≤ k / N := by positivity
  refine ⟨hNpos, ?_, ?_, ?_, ?_, ?_, hku⟩
  · -- `εN ≥ 1`
    have : 1 ≤ N * ε ^ 2 := by nlinarith
    nlinarith
  · -- `c₂ k²/N² ≤ ε²/2`
    have hc2 : 2 * c₂ ≤ c₁ ^ 2 := by
      nlinarith
    have e : k ^ 2 / N ^ 2 = (k / N) ^ 2 := by rw [div_pow]
    rw [e]
    have h1 : (k / N) ^ 2 ≤ (ε ^ 2 / c₁) ^ 2 := pow_le_pow_left₀ hk0' (hkt.trans ht) 2
    have h2' : c₂ * (ε ^ 2 / c₁) ^ 2 ≤ ε ^ 4 / 2 := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 0 ≤ (ε ^ 2) ^ 2 := by positivity
      nlinarith
    have h3 : ε ^ 4 / 2 ≤ ε ^ 2 / 2 := by nlinarith
    nlinarith
  · -- `16k ≤ Nλ₋r²`
    have hR' : 4 ≤ c₁ * (lm * r ^ 2) := by rwa [div_le_iff₀ (by positivity)] at hR
    have hlr : 0 < lm * r ^ 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_right h4 hlr.le
    have h6 := mul_le_mul_of_nonneg_left hR' (by linarith : (0 : ℝ) ≤ 4 * u)
    have h7 := mul_le_mul_of_nonneg_right hk hlr.le
    have h8 : 16 * u ≤ N * (lm * r ^ 2) := by linarith only [h5, h6]
    linarith only [h8, hk]
  · -- `4C₃k ≤ εN`
    have hε1' : ε ≤ 1 := by linarith
    have h0 := mul_le_mul_of_nonneg_left hε1' (by positivity : (0 : ℝ) ≤ ε * N)
    have h1 : c₁ * u ≤ ε * N := by linarith only [hN', h0]
    have h2 := mul_le_mul_of_nonneg_right hS (by linarith : (0 : ℝ) ≤ u)
    have h3 := mul_le_mul_of_nonneg_left hk (by linarith : (0 : ℝ) ≤ 4 * C₃)
    linarith only [h1, h2, h3]
  · -- `(C₂ + C₃²)u²/(εN) ≤ (ε/2) N C₁ε²`
    have hG2 : 2 * (C₂ + C₃ ^ 2) / C₁ ≤ c₁ ^ 2 := by
      have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (C₂ + C₃ ^ 2) / C₁)
      have h0 := Real.sqrt_nonneg (2 * (C₂ + C₃ ^ 2) / C₁)
      nlinarith
    have hG3 : C₂ + C₃ ^ 2 ≤ c₁ ^ 2 * C₁ / 2 := by
      rw [div_le_iff₀ hC₁] at hG2; linarith
    have e : (C₂ + C₃ ^ 2) * u ^ 2 / (ε * N) = (C₂ + C₃ ^ 2) * (u / N) ^ 2 * N / ε := by
      field_simp
    rw [e, div_le_iff₀ hε0]
    have h1 : (u / N) ^ 2 ≤ (ε ^ 2 / c₁) ^ 2 := pow_le_pow_left₀ ht0 ht 2
    have h2' : (C₂ + C₃ ^ 2) * (u / N) ^ 2 ≤ c₁ ^ 2 * C₁ / 2 * (ε ^ 2 / c₁) ^ 2 :=
      mul_le_mul hG3 h1 (by positivity) (by positivity)
    have e2 : c₁ ^ 2 * C₁ / 2 * (ε ^ 2 / c₁) ^ 2 = C₁ * ε ^ 4 / 2 := by
      field_simp
    rw [e2] at h2'
    have := mul_le_mul_of_nonneg_right h2' hNpos.le
    nlinarith

/-- The large-gain constant part: `C₂(k² + u²)/N + C₃²k²/(εN) ≤ (C₂ + C₃²)u²/(εN)` for
`0 ≤ k ≤ u`, `0 < ε ≤ ½`. -/
lemma superLargeArith {C₂ C₃ k u N ε : ℝ} (hk : 0 ≤ k) (hku : k ≤ u) (hN : 0 < N) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) (hC₂ : 0 ≤ C₂) :
    C₂ * ((k ^ 2 + u ^ 2) / N) + C₃ ^ 2 * k ^ 2 / (ε * N) ≤ (C₂ + C₃ ^ 2) * u ^ 2 / (ε * N) := by
  have hk2 : k ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hk hku 2
  have hεN : 0 < ε * N := by positivity
  have e1 : (C₂ + C₃ ^ 2) * u ^ 2 / (ε * N) = C₂ * u ^ 2 / (ε * N) + C₃ ^ 2 * u ^ 2 / (ε * N) := by
    ring
  rw [e1]
  have h1 : C₂ * ((k ^ 2 + u ^ 2) / N) ≤ C₂ * u ^ 2 / (ε * N) := by
    rw [mul_div_assoc', div_le_div_iff₀ hN hεN]
    have : C₂ * (k ^ 2 + u ^ 2) ≤ C₂ * (2 * u ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₂
    have h2 : 2 * ε ≤ 1 := by linarith
    have h3 : C₂ * (2 * u ^ 2) * ε ≤ C₂ * u ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ C₂ * u ^ 2)
      linarith
    have h4 := mul_le_mul_of_nonneg_right this hε0.le
    nlinarith
  have h2 : C₃ ^ 2 * k ^ 2 / (ε * N) ≤ C₃ ^ 2 * u ^ 2 / (ε * N) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 (sq_nonneg _)) hεN.le
  linarith

set_option maxHeartbeats 4000000 in
-- the two cases of the proof are long chains of estimates
/-- Theorem `appD:thm:super` (Supermodel odds without the comparison loss), at a fixed `n`, with
the explicit constants `c₁ = superC1`, `c₂ = superC2`, `c₃ = superC3`, `c₄ = superC4` (which depend
only on the scales, `B`, `κ`, `ε₀` and `r`). On the regularity event (`RegEvent`), for every
`ε ∈ (0, ½]` and every `A` disjoint from `S₀ ≠ ∅` with `1 ≤ |A| ≤ s̄` and `U = S₀ ∪ A` such that
`n ≥ c₁|U|/ε²` and `nε² ≥ c₃(|U| + 2) log(c₃n)`, display `appD:eq:super` holds:
`log{Π(U)/Π(S₀)} ≤ -|A|(Λ + ½ log n - ½ log(2π) - c₄) + (1 + ε)nγ_A
  + (c₂/ε)(|S₀|²/n) ∑_{j∈A} L̃_j² + c₁{1 + |S₀|³/(εn²)}`, `γ_A = min J_{S₀} - min J_U`,
for the posterior restricted to any class `𝒞 ∋ S₀, U`.

Status: proved. -/
theorem super_fixed {θ : Truth n p} {sbar : ℕ} {B κ ε₀ r : ℝ} {D : Data n p}
    (hR : s.RegEvent θ sbar B κ ε₀ r D) (hS0ne : θ.supp.Nonempty) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hr : 0 < r) (hε₀ : 0 < ε₀) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {A : Finset (Fin p)}
    (hA : Disjoint A θ.supp) (hA1 : 1 ≤ A.card) (hAs : A.card ≤ sbar)
    (hsize : s.superC1 B κ ε₀ r * (θ.supp ∪ A).card / ε ^ 2 ≤ n)
    (hnε : s.superC3 B κ ε₀ r * (((θ.supp ∪ A).card : ℝ) + 2)
      * Real.log (s.superC3 B κ ε₀ r * n) ≤ n * ε ^ 2)
    (πn : ℝ) {𝒞 : Finset (Finset (Fin p))} (h0 : θ.supp ∈ 𝒞) (hU𝒞 : θ.supp ∪ A ∈ 𝒞) :
    Real.log (s.posterior D πn 𝒞 (θ.supp ∪ A) / s.posterior D πn 𝒞 θ.supp) ≤
      -(A.card : ℝ) * (s.Λ πn + Real.log n / 2 - Real.log (2 * Real.pi) / 2 - s.superC4 B ε₀ r)
        + (1 + ε) * (n * (s.minJ D θ.supp - s.minJ D (θ.supp ∪ A)))
        + s.superC2 B κ ε₀ r / ε * ((θ.supp.card : ℝ) ^ 2 / n)
          * ∑ j ∈ A, s.LtildeJ D θ.supp (s.bhat D θ.supp) j ^ 2
        + s.superC1 B κ ε₀ r * (1 + (θ.supp.card : ℝ) ^ 3 / (ε * n ^ 2)) := by
  set S0 := θ.supp with hS0def
  set U := S0 ∪ A with hUdef
  have hsub : S0 ⊆ U := Finset.subset_union_left
  have hcardU : U.card = S0.card + A.card := Finset.card_union_of_disjoint hA.symm
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hS0 : S0 ∈ θ.calU sbar := Truth.mem_calU.2 ⟨subset_rfl, by
    rw [Finset.sdiff_self, Finset.card_empty]; exact Nat.zero_le _⟩
  have hU : U ∈ θ.calU sbar := by
    refine Truth.mem_calU.2 ⟨hsub, ?_⟩
    rw [hUdef, Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hA]
    exact hAs
  have hω := s.ω_pos; have hα := s.α_pos; have hτx := s.τx_pos
  have hlm := s.lamMinus_pos hε₀ B
  have hM4 := s.M4reg_nonneg' hB hκ hr.le
  have hM4' : 0 ≤ 32 / 3 * s.M4reg B κ r := by positivity
  have hM3 := s.M3_nonneg (B := B) hκ
  have hΘ : 0 < ε₀ * s.DeltaM B r / 2 := by have := s.DeltaM_pos (B := B) hr; positivity
  have e6 : 4 / (s.lamMinus ε₀ B * r ^ 2) ≤ s.superC1 B κ ε₀ r :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hu : (1 : ℝ) ≤ U.card := by
    rw [hcardU]; push_cast; have : (1 : ℝ) ≤ A.card := by exact_mod_cast hA1
    linarith [(Nat.cast_nonneg S0.card : (0 : ℝ) ≤ S0.card)]
  have hn' : (0 : ℝ) < n := by
    have h1 : 0 < s.superC1 B κ ε₀ r := lt_of_lt_of_le (by positivity) e6
    exact lt_of_lt_of_le (by positivity) hsize
  have hn : 0 < n := by exact_mod_cast hn'
  -- `λ₋ ≤ λ₊`
  have hlmlp : s.lamMinus ε₀ B ≤ s.lamPlus B κ := by
    obtain ⟨⟨-, -, hd0, -, -⟩, -⟩ := hR.2 S0 hS0
    have h := s.supHess_bounds hn hR hS0 (b := s.bhat D S0) (by linarith) (fun _ ↦ 1)
    have hpos : 0 < sqNorm (fun _ : S0 ↦ (1 : ℝ)) := by
      have : Nonempty S0 := ⟨⟨hS0ne.choose, hS0ne.choose_spec⟩⟩
      refine sqNorm_pos fun h0 ↦ ?_
      have := congrFun h0 (Classical.arbitrary S0)
      simp at this
    nlinarith [h.1, h.2]
  obtain ⟨hC1pos, hc2, hc3⟩ := nested_consts s (M4 := 32 / 3 * s.M4reg B κ r) (Bbar := B + r)
    (Cy := 2 + (s.τx ^ 2 + κ) * B ^ 2) hr hlm hlmlp hΘ hM3
  have hc2' : 1 ≤ s.superC2 B κ ε₀ r := hc2
  have hC2 := s.supLossC_pos (B := B) (κ := κ) (r := r) hε₀
  have hC3 := s.supSharedC_nonneg (B := B) (r := r) hε₀
  -- the entries of `c₁`
  have e1 : s.superC2 B κ ε₀ r + 2 ≤ s.superC1 B κ ε₀ r :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have e2 : s.supLossC B κ r ε₀ ≤ s.superC1 B κ ε₀ r :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have e3 : 4 * s.supSharedC B r ε₀ ≤ s.superC1 B κ ε₀ r :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have e5 : √(2 * (s.supLossC B κ r ε₀ + s.supSharedC B r ε₀ ^ 2) / s.superGainC B κ ε₀ r)
      ≤ s.superC1 B κ ε₀ r := (le_max_left _ _).trans (le_max_right _ _)
  have hku : (S0.card : ℝ) ≤ U.card := by exact_mod_cast Finset.card_le_card hsub
  obtain ⟨hNpos, hεN, hc2k, h16, h4C3, hbig, hkN⟩ := superSizeArith e1 hc2 e3 e5 e6 hC1pos
    hC2.le hC3 hlm hr hu hku (Nat.cast_nonneg _) hε0 hε1 hsize
  -- the `c₄` bounds
  have hc4a : max 0 (Real.log (1 / s.lamMinus ε₀ B)) / 2 + Real.log (16 / 15) / 2
      ≤ s.superC4 B ε₀ r := by
    unfold superC4
    have := le_max_left 0 (Real.log ((1 + s.ω * (B + r) ^ 2) / (ε₀ * s.α * s.τx ^ 2 / 2)))
    linarith
  have hc4b : Real.log ((1 + s.ω * (B + r) ^ 2) / (ε₀ * s.α * s.τx ^ 2 / 2)) / 2
      ≤ s.superC4 B ε₀ r := by
    unfold superC4
    have h1 := le_max_right 0 (Real.log ((1 + s.ω * (B + r) ^ 2) / (ε₀ * s.α * s.τx ^ 2 / 2)))
    have h2 := le_max_left 0 (Real.log (1 / s.lamMinus ε₀ B))
    have h3 : 0 < Real.log (16 / 15) := Real.log_pos (by norm_num)
    linarith
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  -- nonnegative terms
  have hL0 : 0 ≤ s.superC2 B κ ε₀ r / ε * ((S0.card : ℝ) ^ 2 / n)
      * ∑ j ∈ A, s.LtildeJ D S0 (s.bhat D S0) j ^ 2 := by
    have : 0 ≤ ∑ j ∈ A, s.LtildeJ D S0 (s.bhat D S0) j ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have : 0 ≤ s.superC2 B κ ε₀ r := by linarith only [hc2']
    positivity
  have hk30 : 0 ≤ s.superC1 B κ ε₀ r * ((S0.card : ℝ) ^ 3 / (ε * n ^ 2)) := by
    have : 0 ≤ s.superC1 B κ ε₀ r := by linarith only [hc2', e1]
    positivity
  set γ := s.minJ D S0 - s.minJ D U with hγdef
  have hγ0 : 0 ≤ γ := NestedHyp.gamma_nonneg hsub
  by_cases hγ : γ ≤ s.superGainC B κ ε₀ r * ε ^ 2
  · -- small gain: the nested comparison
    have H := s.supNestedHyp hn hR hU hS0 hr hM4
    have hSS : S0 ⊂ U := by
      refine (Finset.ssubset_iff_of_subset hsub).2 ⟨hAne.choose,
        Finset.mem_union_right _ hAne.choose_spec, Finset.disjoint_left.1 hA hAne.choose_spec⟩
    have hk'n : S0.card ≤ n := by exact_mod_cast hkN
    have hmin0 := (hR.2 S0 hS0).1.1
    obtain ⟨hnest, hlow⟩ := nested_core s hr hlm hlmlp hΘ hM3 hM4' hε0 hε1 hSS hS0ne hk'n hmin0
      H hγ hnε
    have hAc : ((U.card - S0.card : ℕ) : ℝ) = A.card := by
      rw [hcardU, Nat.add_sub_cancel_left]
    rw [hAc, s.sqNorm_Ltilde_eq D hA] at hnest
    -- the determinant
    have hT := omitCurv_transpose (Dpred S0 U) (s.hess_transpose D U (pad U (s.bhat D S0)))
    have hdet := pow_le_det hT hlm.le hlow
    have hcardD : Fintype.card {j : U // Dpred S0 U j} = A.card := by
      have := card_Blk (S' := S0) (S := U) hsub
      rw [hcardU, Nat.add_sub_cancel_left] at this
      exact this
    rw [hcardD] at hdet
    have hlogdet : (A.card : ℝ) * Real.log (s.lamMinus ε₀ B)
        ≤ Real.log (omitCurv (Dpred S0 U) (s.hess D U (pad U (s.bhat D S0)))).det := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hdet
    have hlog1 : Real.log (1 / s.lamMinus ε₀ B) = -Real.log (s.lamMinus ε₀ B) := by
      rw [one_div, Real.log_inv]
    have hdet2 : -Real.log (omitCurv (Dpred S0 U) (s.hess D U (pad U (s.bhat D S0)))).det / 2
        ≤ A.card / 2 * max 0 (Real.log (1 / s.lamMinus ε₀ B)) := by
      have := mul_le_mul_of_nonneg_left (le_max_right 0 (Real.log (1 / s.lamMinus ε₀ B)))
        (by positivity : (0 : ℝ) ≤ A.card / 2)
      have h5 : (A.card : ℝ) / 2 * Real.log (1 / s.lamMinus ε₀ B)
          = -((A.card : ℝ) * Real.log (s.lamMinus ε₀ B)) / 2 := by rw [hlog1]; ring
      linarith only [this, h5, hlogdet]
    -- the odds identity
    have hodds := s.posterior_odds D hn πn hU𝒞 h0
    have hmU := (s.m_pos_and_le D U hn).1
    have hm0 := (s.m_pos_and_le D S0 hn).1
    rw [hodds, Real.log_mul (Real.exp_pos _).ne' (div_pos hmU hm0).ne', Real.log_exp]
    have hcd : ((U.card : ℝ) - S0.card) = A.card := by rw [hcardU]; push_cast; ring
    rw [hcd]
    have hlogn : Real.log (n / (2 * Real.pi)) = Real.log n - Real.log (2 * Real.pi) :=
      Real.log_div hn'.ne' (by positivity)
    rw [hlogn] at hnest
    -- the `c₂` terms
    have hcA : s.superC2 B κ ε₀ r / ε * ((S0.card : ℝ) ^ 2 / n ^ 2 * (n * γ))
        ≤ ε / 2 * (n * γ) := by
      have hnγ : 0 ≤ n * γ := by positivity
      have e : s.superC2 B κ ε₀ r / ε * ((S0.card : ℝ) ^ 2 / n ^ 2 * (n * γ))
          = (s.superC2 B κ ε₀ r * ((S0.card : ℝ) ^ 2 / n ^ 2)) / ε * (n * γ) := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hnγ
      rw [div_le_iff₀ hε0]; linarith only [hc2k]
    have hcB : s.superC2 B κ ε₀ r / ε * (1 / n) ≤ s.superC2 B κ ε₀ r := by
      have e : s.superC2 B κ ε₀ r / ε * (1 / n) = s.superC2 B κ ε₀ r / (ε * n) := by
        field_simp
      rw [e]; exact div_le_self (by linarith only [hc2']) hεN
    have hcC : s.superC2 B κ ε₀ r / ε * ((S0.card : ℝ) ^ 3 / n ^ 2)
        ≤ s.superC1 B κ ε₀ r * ((S0.card : ℝ) ^ 3 / (ε * n ^ 2)) := by
      have e : s.superC2 B κ ε₀ r / ε * ((S0.card : ℝ) ^ 3 / n ^ 2)
          = s.superC2 B κ ε₀ r * ((S0.card : ℝ) ^ 3 / (ε * n ^ 2)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith only [e1]) (by positivity)
    have hnest' : Real.log (s.m D U / s.m D S0) ≤
        -(A.card : ℝ) / 2 * (Real.log n - Real.log (2 * Real.pi))
        - Real.log (omitCurv (Dpred S0 U) (s.hess D U (pad U (s.bhat D S0)))).det / 2
        + A.card / 2 * Real.log (16 / 15) + (1 + ε / 2) * (n * γ)
        + s.superC2 B κ ε₀ r / ε * ((S0.card : ℝ) ^ 2
            * (∑ j ∈ A, s.LtildeJ D S0 (s.bhat D S0) j ^ 2) / n
          + (S0.card : ℝ) ^ 2 / n ^ 2 * (n * γ) + 1 / n + (S0.card : ℝ) ^ 3 / n ^ 2) + 2 := hnest
    have hsplit : s.superC2 B κ ε₀ r / ε * ((S0.card : ℝ) ^ 2
            * (∑ j ∈ A, s.LtildeJ D S0 (s.bhat D S0) j ^ 2) / n
          + (S0.card : ℝ) ^ 2 / n ^ 2 * (n * γ) + 1 / n + (S0.card : ℝ) ^ 3 / n ^ 2)
        = s.superC2 B κ ε₀ r / ε * ((S0.card : ℝ) ^ 2 / n)
            * ∑ j ∈ A, s.LtildeJ D S0 (s.bhat D S0) j ^ 2
          + s.superC2 B κ ε₀ r / ε * ((S0.card : ℝ) ^ 2 / n ^ 2 * (n * γ))
          + s.superC2 B κ ε₀ r / ε * (1 / n)
          + s.superC2 B κ ε₀ r / ε * ((S0.card : ℝ) ^ 3 / n ^ 2) := by ring
    rw [hsplit] at hnest'
    have hW : -(A.card : ℝ) * (s.Λ πn + Real.log n / 2 - Real.log (2 * Real.pi) / 2
        - s.superC4 B ε₀ r) = -(s.Λ πn * A.card) - A.card / 2 * Real.log n
          + A.card / 2 * Real.log (2 * Real.pi) + A.card * s.superC4 B ε₀ r := by ring
    rw [hW]
    have hc4' := mul_le_mul_of_nonneg_left hc4a hA0
    have e7 : (1 + ε) * (n * γ) = (1 + ε / 2) * (n * γ) + ε / 2 * (n * γ) := by ring
    have e8 : s.superC1 B κ ε₀ r * (1 + (S0.card : ℝ) ^ 3 / (ε * n ^ 2))
        = s.superC1 B κ ε₀ r + s.superC1 B κ ε₀ r * ((S0.card : ℝ) ^ 3 / (ε * n ^ 2)) := by ring
    rw [e7, e8]
    have e9 : -(A.card : ℝ) / 2 * (Real.log n - Real.log (2 * Real.pi))
        = -(A.card / 2 * Real.log n) + A.card / 2 * Real.log (2 * Real.pi) := by ring
    rw [e9] at hnest'
    have e10 : (A.card : ℝ) * (max 0 (Real.log (1 / s.lamMinus ε₀ B)) / 2
        + Real.log (16 / 15) / 2) = A.card / 2 * max 0 (Real.log (1 / s.lamMinus ε₀ B))
          + A.card / 2 * Real.log (16 / 15) := by ring
    rw [e10] at hc4'
    linarith only [hnest', hdet2, hcA, hcB, hcC, hc4', e1]
  · -- large gain: comparison with the Laplace values
    replace hγ := not_le.mp hγ
    have hlarge := s.supLarge hn hR hA hS0ne hU hS0 hr hε₀ hM4 hε0 h16 h4C3 πn h0 hU𝒞
    have harith := superLargeArith (C₂ := s.supLossC B κ r ε₀) (C₃ := s.supSharedC B r ε₀)
      (Nat.cast_nonneg S0.card) hku hn' hε0 hε1 hC2.le
    have hγbig : ε / 2 * (n * (s.superGainC B κ ε₀ r * ε ^ 2)) ≤ ε / 2 * (n * γ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγ.le hn'.le) (by positivity)
    have hc4' := mul_le_mul_of_nonneg_left hc4b hA0
    have hW : -(A.card : ℝ) * (s.Λ πn + Real.log n / 2 - Real.log (2 * Real.pi) / 2
        - s.superC4 B ε₀ r) = -(A.card : ℝ) * s.Λ πn - A.card / 2 * Real.log n
          + A.card / 2 * Real.log (2 * Real.pi) + A.card * s.superC4 B ε₀ r := by ring
    rw [hW]
    have e7 : (1 + ε) * (n * γ) = (1 + ε / 2) * (n * γ) + ε / 2 * (n * γ) := by ring
    have e8 : s.superC1 B κ ε₀ r * (1 + (S0.card : ℝ) ^ 3 / (ε * n ^ 2))
        = s.superC1 B κ ε₀ r + s.superC1 B κ ε₀ r * ((S0.card : ℝ) ^ 3 / (ε * n ^ 2)) := by ring
    rw [e7, e8]
    have e9 : s.supLossC B κ r ε₀ * (1 + ((S0.card : ℝ) ^ 2 + U.card ^ 2) / n)
        = s.supLossC B κ r ε₀ + s.supLossC B κ r ε₀ * (((S0.card : ℝ) ^ 2 + U.card ^ 2) / n) := by
      ring
    rw [e9] at hlarge
    have e10 : (A.card : ℝ) / 2 * Real.log ((1 + s.ω * (B + r) ^ 2) / (ε₀ * s.α * s.τx ^ 2 / 2))
        = A.card * (Real.log ((1 + s.ω * (B + r) ^ 2) / (ε₀ * s.α * s.τx ^ 2 / 2)) / 2) := by ring
    rw [e10] at hlarge
    linarith only [hlarge, harith, hbig, hγbig, hc4', hL0, hk30, e2]

/-- `λ₋ ≤ λ₊` for `0 < ε₀ < 1` and `κ ≥ 0`. -/
lemma lamMinus_le_lamPlus' {B κ ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1) (hκ : 0 ≤ κ) :
    s.lamMinus ε₀ B ≤ s.lamPlus B κ := by
  have hω := s.ω_pos; have hα := s.α_pos; have hτx := s.τx_pos
  have hσ := s.σ_pos; have hτ := s.τβ_pos
  have hm := s.matchedC1_nonneg B
  have h1 : s.lamMinus ε₀ B ≤ s.α * s.τx ^ 2 := by
    unfold lamMinus
    rw [div_le_iff₀ (by positivity)]
    have h2 : 0 ≤ s.ω * B ^ 2 := by positivity
    have h3 : 0 < s.α * s.τx ^ 2 := by positivity
    nlinarith
  unfold lamPlus
  have : 0 ≤ 2 * s.ω ^ 2 * B ^ 2 + s.matchedC1 B
      + κ * (s.α + 2 * s.ω * (B + 1) * (B + s.α * (B + 1))) ^ 2
      + s.ω * s.τx ^ 2 * (B + s.α * (B + 1)) ^ 2 + 1 / (s.σ ^ 2 * s.τβ ^ 2) + 1 := by positivity
  linarith

end Scales

namespace Problem

variable {P : Problem} {s : Scales}

/-- Theorem `appD:thm:super` (Supermodel odds without the comparison loss), for the problem
sequence. Assume A1, C1 and Condition `cond:calibration`. There are constants
`c₁, c₂, c₃ ≥ 1` and `c₄ > 0`, depending only on the scales, `B`, `κ`, `ε₀` and `r` (`c₂` and `c₃`
are the constants `nestedC2`, `nestedC3` of Theorem `appA:thm:nested`; explicitly `c₁ = superC1`,
`c₂ = superC2`, `c₃ = superC3`, `c₄ = superC4`), such that for all large `n`, on the regularity
event, for every `ε ∈ (0, ½]` and every `A ⊆ S₀ᶜ` with `1 ≤ |A| ≤ s̄` and `U = S₀ ∪ A` such that
`n ≥ c₁|U|/ε²` and `nε² ≥ c₃(|U| + 2) log(c₃n)`, display `appD:eq:super` holds:
`log{Π(U)/Π(S₀)} ≤ -|A|(W - ½ log(2π) - c₄) + (1 + ε)nγ_A + (c₂/ε)(|S₀|²/n) ∑_{j∈A} L̃_j²
  + c₁{1 + |S₀|³/(εn²)}`,
for the posterior restricted to any class `𝒞 ∋ S₀, U`. The threshold in `n` does not depend on
`ε`, `A` or the data (it is the threshold of A1 for `|S₀| ≥ 1`).

Status: proved. -/
theorem super (hA1 : P.A1) {B κ ε₀ r r₃ : ℝ} {δD : ℕ → ℝ} (hC1 : P.C1 B)
    (hcal : P.Calibration s B κ ε₀ r r₃ δD) :
    ∃ c₁ c₂ c₃ c₄ : ℝ, 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ ∧ 0 < c₄ ∧
      c₁ = s.superC1 B κ ε₀ r ∧ c₂ = s.superC2 B κ ε₀ r ∧ c₃ = s.superC3 B κ ε₀ r ∧
      c₄ = s.superC4 B ε₀ r ∧
      ∀ᶠ n in atTop, ∀ D : Data n (P.p n), s.RegEvent (P.θ n) (P.sbar n) B κ ε₀ r D →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∀ A : Finset (Fin (P.p n)), Disjoint A (P.θ n).supp → 1 ≤ A.card → A.card ≤ P.sbar n →
        c₁ * ((P.θ n).supp ∪ A).card / ε ^ 2 ≤ n →
        c₃ * ((((P.θ n).supp ∪ A).card : ℝ) + 2) * Real.log (c₃ * n) ≤ n * ε ^ 2 →
        ∀ 𝒞 : Finset (Finset (Fin (P.p n))), (P.θ n).supp ∈ 𝒞 → (P.θ n).supp ∪ A ∈ 𝒞 →
        Real.log (s.posterior D (P.πn n) 𝒞 ((P.θ n).supp ∪ A)
            / s.posterior D (P.πn n) 𝒞 (P.θ n).supp) ≤
          -(A.card : ℝ) * (P.W s n - Real.log (2 * Real.pi) / 2 - c₄)
            + (1 + ε) * (n * (s.minJ D (P.θ n).supp - s.minJ D ((P.θ n).supp ∪ A)))
            + c₂ / ε * ((P.s0 n : ℝ) ^ 2 / n)
              * ∑ j ∈ A, s.LtildeJ D (P.θ n).supp (s.bhat D (P.θ n).supp) j ^ 2
            + c₁ * (1 + (P.s0 n : ℝ) ^ 3 / (ε * n ^ 2)) := by
  obtain ⟨hε₀, hε₁, ⟨hr, -⟩, -, ⟨hκ, -⟩, -⟩ := hcal
  have hB : 0 ≤ B := by
    obtain ⟨n, hn⟩ := hC1.exists
    exact (Real.sqrt_nonneg _).trans hn
  have hlm := s.lamMinus_pos hε₀ B
  have hlmlp := s.lamMinus_le_lamPlus' (B := B) hε₀ hε₁ hκ
  have hM3 := s.M3_nonneg (B := B) hκ
  have hΘ : 0 < ε₀ * s.DeltaM B r / 2 := by have := s.DeltaM_pos (B := B) hr; positivity
  obtain ⟨-, hc2, hc3⟩ := Scales.nested_consts s (M4 := 32 / 3 * s.M4reg B κ r) (Bbar := B + r)
    (Cy := 2 + (s.τx ^ 2 + κ) * B ^ 2) hr hlm hlmlp hΘ hM3
  have hc2' : 1 ≤ s.superC2 B κ ε₀ r := hc2
  have hc3' : 1 ≤ s.superC3 B κ ε₀ r := hc3
  have hc1 : 1 ≤ s.superC1 B κ ε₀ r := by
    have : s.superC2 B κ ε₀ r + 2 ≤ s.superC1 B κ ε₀ r :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    linarith
  have hc4 : 0 < s.superC4 B ε₀ r := by
    unfold Scales.superC4
    have h1 := le_max_left 0 (Real.log (1 / s.lamMinus ε₀ B))
    have h2 := le_max_left 0 (Real.log ((1 + s.ω * (B + r) ^ 2) / (ε₀ * s.α * s.τx ^ 2 / 2)))
    have h3 : 0 < Real.log (16 / 15) := Real.log_pos (by norm_num)
    linarith
  refine ⟨_, _, _, _, hc1, hc2', hc3', hc4, rfl, rfl, rfl, rfl, ?_⟩
  filter_upwards [hA1.1] with n hn D hR ε hε0 hε1 A hA hA1' hAs hsize hnε 𝒞 h0 hU𝒞
  have hS0ne : (P.θ n).supp.Nonempty := Finset.card_pos.mp (by unfold s0 at hn; omega)
  have := s.super_fixed hR hS0ne hB hκ hr hε₀ hε0 hε1 hA hA1' hAs hsize hnε (P.πn n) h0 hU𝒞
  unfold W s0
  convert this using 2

end Problem

end BayesEIVR
