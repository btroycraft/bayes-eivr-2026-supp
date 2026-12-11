import BayesEIVR.AppE.SumAux10

/-!
# The omission part of the capped sum: the bound per support and the summation

Paper: Appendix E, proof of Proposition `appE:prop:sum` (main.tex 5655-5680): the odds of each
capped competitor against `S₀` are bounded according to its class (pure supermodels, local
supports `Θ_S ≤ ε_Θ` with `|O| ≥ 1`, rank-free supports `Θ_S > ε_Θ` with `|O| ≥ 1`), and the
summation over supports uses that `S ↦ (S₀ \ S, S \ S₀)` is injective.

The summation is the combinatorial lemma `osum_sum_bound`: with nonnegative weights,
`∑_{S ∈ 𝒞 \ {S₀}} odds(S) ≤ R^{add} + e^{Υ}R^{om}(1 + R^{add}) + 2^{|S₀|}(p - |S₀| + 1)^{s̄}e^{M}`.

Departure. The number of rank-free supports is bounded by `2^{|S₀|}(p - |S₀| + 1)^{s̄}`
(`osum_card_small_le`), in place of the paper's count.
-/

open MeasureTheory Matrix Filter Topology Set

namespace BayesEIVR

/-- Sums over supports through the injective map `S ↦ (S₀ \ S, S \ S₀)`. -/
lemma osum_sum_pairs {p : ℕ} (S0 : Finset (Fin p)) (𝒮 𝒪 𝒜 : Finset (Finset (Fin p)))
    (H : Finset (Fin p) → Finset (Fin p) → ℝ) (hH : ∀ O A, 0 ≤ H O A)
    (hmem : ∀ S ∈ 𝒮, S0 \ S ∈ 𝒪 ∧ S \ S0 ∈ 𝒜) :
    ∑ S ∈ 𝒮, H (S0 \ S) (S \ S0) ≤ ∑ O ∈ 𝒪, ∑ A ∈ 𝒜, H O A := by
  classical
  set π : Finset (Fin p) → Finset (Fin p) × Finset (Fin p) := fun S ↦ (S0 \ S, S \ S0)
  have hinj : Set.InjOn π 𝒮 := by
    intro S _ T _ h
    simp only [π, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    ext j
    by_cases hj : j ∈ S0
    · have k1 : j ∈ S0 \ S ↔ j ∈ S0 \ T := by rw [h1]
      simp only [Finset.mem_sdiff, hj, true_and] at k1
      tauto
    · have k2 : j ∈ S \ S0 ↔ j ∈ T \ S0 := by rw [h2]
      simp only [Finset.mem_sdiff, hj, not_false_eq_true, and_true] at k2
      exact k2
  rw [← Finset.sum_product', show (∑ S ∈ 𝒮, H (S0 \ S) (S \ S0)) =
    ∑ q ∈ 𝒮.image π, H q.1 q.2 from (Finset.sum_image (f := fun q ↦ H q.1 q.2) hinj).symm]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ ↦ hH q.1 q.2
  intro q hq
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hq
  exact Finset.mem_product.2 (hmem S hS)

/-- The summation of the proof of Proposition `appE:prop:sum`, as a combinatorial lemma: if
`odds(S) ≤ T(S \ S₀)` for the pure supermodels and
`odds(S) ≤ e^{Υ}X(S₀ \ S)T'(S \ S₀) + e^{M}` (`T'(∅) = 1`) for the supports with omissions, then
the sum over `𝒞 \ {S₀}` is at most `R^{add} + e^{Υ}R^{om}(1 + R^{add}) +
2^{|S₀|}(p - |S₀| + 1)^{s̄}e^{M}`. -/
theorem osum_sum_bound {n p : ℕ} (θ : Truth n p) (sbar : ℕ) (odds X T : Finset (Fin p) → ℝ)
    (Υ M : ℝ) (hX : ∀ O, 0 ≤ X O) (hT : ∀ A, 0 ≤ T A)
    (h1 : ∀ S ∈ capClass p sbar, S ≠ θ.supp → θ.supp ⊆ S → odds S ≤ T (S \ θ.supp))
    (h2 : ∀ S ∈ capClass p sbar, (θ.supp \ S).Nonempty →
      odds S ≤ Real.exp Υ * X (θ.supp \ S) * (if S \ θ.supp = ∅ then 1 else T (S \ θ.supp)) +
        Real.exp M) :
    ∑ S ∈ (capClass p sbar).erase θ.supp, odds S ≤
      ∑ A ∈ θ.addSets sbar, T A +
        Real.exp Υ * (∑ O ∈ Scales.osumOs θ, X O) * (1 + ∑ A ∈ θ.addSets sbar, T A) +
        2 ^ θ.supp.card * (((p : ℝ) - θ.supp.card) + 1) ^ sbar * Real.exp M := by
  classical
  set small := θ.suppᶜ.powerset.filter fun A ↦ A.card ≤ sbar
  set T' : Finset (Fin p) → ℝ := fun A ↦ if A = ∅ then 1 else T A
  have hT' : ∀ A, 0 ≤ T' A := fun A ↦ by simp only [T']; split_ifs <;> [norm_num; exact hT A]
  set H : Finset (Fin p) → Finset (Fin p) → ℝ := fun O A ↦
    if O = ∅ then (if A = ∅ then 0 else T A) else
      Real.exp Υ * X O * T' A + Real.exp M
  have hH : ∀ O A, 0 ≤ H O A := by
    intro O A; simp only [H]
    split_ifs
    · exact le_rfl
    · exact hT A
    · exact add_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hX O)) (hT' A))
        (Real.exp_pos _).le
  -- the bound per support
  have hS : ∀ S ∈ (capClass p sbar).erase θ.supp, odds S ≤ H (θ.supp \ S) (S \ θ.supp) := by
    intro S hS
    obtain ⟨hne, hS𝒞⟩ := Finset.mem_erase.1 hS
    by_cases hO : θ.supp \ S = ∅
    · have hsub : θ.supp ⊆ S := Finset.sdiff_eq_empty_iff_subset.1 hO
      have hA : S \ θ.supp ≠ ∅ := by
        intro hA
        exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 hA) hsub)
      simp only [H, hO, ite_true, hA, ite_false]
      exact h1 S hS𝒞 hne hsub
    · simp only [H, hO, ite_false]
      exact h2 S hS𝒞 (Finset.nonempty_iff_ne_empty.2 hO)
  refine (Finset.sum_le_sum hS).trans ?_
  have hmem : ∀ S ∈ (capClass p sbar).erase θ.supp,
      θ.supp \ S ∈ θ.supp.powerset ∧ S \ θ.supp ∈ small := by
    intro S hS
    obtain ⟨-, hS𝒞⟩ := Finset.mem_erase.1 hS
    have hcard : S.card ≤ sbar := (Finset.mem_filter.1 hS𝒞).2
    refine ⟨Finset.mem_powerset.2 Finset.sdiff_subset, Finset.mem_filter.2 ⟨?_, ?_⟩⟩
    · exact Finset.mem_powerset.2 fun j hj ↦ Finset.mem_compl.2 (Finset.mem_sdiff.1 hj).2
    · exact (Finset.card_le_card Finset.sdiff_subset).trans hcard
  have hpow : θ.supp.powerset = insert ∅ (Scales.osumOs θ) := by
    ext O
    simp only [Finset.mem_powerset, Finset.mem_insert, Scales.mem_osumOs]
    constructor
    · intro h
      rcases O.eq_empty_or_nonempty with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ⟨h, h0⟩
    · rintro (h | ⟨h, -⟩)
      · rw [h]; exact Finset.empty_subset _
      · exact h
  have hnotO : (∅ : Finset (Fin p)) ∉ Scales.osumOs θ := fun h ↦ by
    simpa using (Scales.mem_osumOs.1 h).2
  refine (osum_sum_pairs θ.supp _ _ _ H hH hmem).trans ?_
  rw [hpow, Finset.sum_insert hnotO]
  · -- the three parts
    have hsmall : small = insert ∅ (θ.addSets sbar) := by
      ext A
      simp only [small, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert,
        Truth.mem_addSets]
      constructor
      · rintro ⟨h1, h2⟩
        rcases A.eq_empty_or_nonempty with h0 | h0
        · exact Or.inl h0
        · exact Or.inr ⟨h1, Finset.card_pos.2 h0, h2⟩
      · rintro (h | ⟨h1, -, h2⟩)
        · rw [h]; simp
        · exact ⟨h1, h2⟩
    have hnot : (∅ : Finset (Fin p)) ∉ θ.addSets sbar := fun h ↦ by
      have := (Truth.mem_addSets.1 h).2.1; simp at this
    have e1 : ∑ A ∈ small, H ∅ A = ∑ A ∈ θ.addSets sbar, T A := by
      rw [hsmall, Finset.sum_insert hnot]
      simp only [H, ite_true, zero_add]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have : A ≠ ∅ := fun h ↦ hnot (h ▸ hA)
      simp [this]
    have e2 : ∀ O ∈ Scales.osumOs θ, ∑ A ∈ small, H O A =
        Real.exp Υ * X O * (1 + ∑ A ∈ θ.addSets sbar, T A) + small.card * Real.exp M := by
      intro O hO
      have hO0 : O ≠ ∅ := fun h ↦ by
        rw [h] at hO; simpa using (Scales.mem_osumOs.1 hO).2
      simp only [H, hO0, ite_false]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsmall,
        Finset.sum_insert hnot]
      simp only [T', ite_true]
      congr 2
      congr 1
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have : A ≠ ∅ := fun h ↦ hnot (h ▸ hA)
      simp [this]
    rw [e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    -- the count
    have hc1 : ((Scales.osumOs θ).card : ℝ) ≤ 2 ^ θ.supp.card := by
      have : (Scales.osumOs θ).card ≤ θ.supp.powerset.card :=
        Finset.card_le_card fun O hO ↦ Finset.mem_powerset.2 (Scales.mem_osumOs.1 hO).1
      rw [Finset.card_powerset] at this
      exact_mod_cast this
    have hc2 : (small.card : ℝ) ≤ ((p : ℝ) - θ.supp.card + 1) ^ sbar := by
      have hcc : (θ.suppᶜ.card : ℝ) = p - θ.supp.card := by
        rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by
          simpa using Finset.card_le_univ θ.supp)]
      have := osum_card_small_le θ.suppᶜ sbar
      rw [hcc] at this; exact this
    have hM := (Real.exp_pos M).le
    have hRadd : 0 ≤ ∑ A ∈ θ.addSets sbar, T A := Finset.sum_nonneg fun A _ ↦ hT A
    have : (Scales.osumOs θ).card * (small.card * Real.exp M) ≤
        2 ^ θ.supp.card * (((p : ℝ) - θ.supp.card) + 1) ^ sbar * Real.exp M := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity))
        hM
    have e3 : ∑ O ∈ Scales.osumOs θ, Real.exp Υ * X O * (1 + ∑ A ∈ θ.addSets sbar, T A) =
        Real.exp Υ * (∑ O ∈ Scales.osumOs θ, X O) * (1 + ∑ A ∈ θ.addSets sbar, T A) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    linarith

end BayesEIVR
