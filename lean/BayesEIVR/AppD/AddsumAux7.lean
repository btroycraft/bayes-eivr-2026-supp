import BayesEIVR.AppD.AddsumAux6

/-!
# The addition sum: the quadratic form `X_A` and the realized-gain bound

Paper: Appendix D (`app:supermodels`), proof of Theorem `appD:thm:addsum`, the quadratic form
`X_A = (V_{1,A} + V_{2,A} + L_A)ᵀQ̂_A(V_{1,A} + V_{2,A} + L_A)` and item `appD:it:gain-rep`
(display `appD:eq:rep`).

* `Problem.addEt`: the eigenvector `eᵢ` of `G_{AA}` as a vector on `Fin p` (zero off `A`);
  `addEv_dot`, `addEt_dot`, `addEt_off`, `addEt_G`.
* `Problem.addXb` (`X_A` at a coefficient vector `b` on `S₀`), `Problem.addX` (at the measurable
  fit `leakMin`), `Problem.addFset` (the event `𝓕` at `leakMin`).
* `Problem.addGainRep`: on the base event and the column event,
  `2(1 - ε₋)nγ_A ≤ (1 + ε)X_A + (1 + ε⁻¹)q̄ · 2α²|A|ε_b²{nϑ² + τ_z²(τ_x² + κ)c²}`.
-/

open MeasureTheory Matrix Filter

namespace BayesEIVR

namespace Problem

variable (P : Problem) (s : Scales)

/-- The eigenvector `eᵢ` of `G_{AA}` extended by zero to `Fin p`. -/
noncomputable def addEt (n : ℕ) (A : Finset (Fin (P.p n)))
    (i : Blk (P.θ n).supp ((P.θ n).supp ∪ A)) : Fin (P.p n) → ℝ :=
  extZero (padD (P.θ n).supp (P.addEv s n A i))

/-- `X_A` at a coefficient vector `b` on `S₀`:
`∑ᵢ q̂ᵢ{eᵢᵀ(V_{1,A} + V_{2,A} + L_A)}²` (proof of Theorem `appD:thm:addsum`). -/
noncomputable def addXb (κ B ε₀ r CF : ℝ) (n : ℕ) (ω : Noise n (P.p n))
    (b : (P.θ n).supp → ℝ) (A : Finset (Fin (P.p n))) : ℝ :=
  ∑ i, P.addQ s κ B ε₀ r CF n (s.data (P.θ n) ω) b A i *
    (P.addEt s n A i ⬝ᵥ fun j ↦ s.addV1 (P.θ n) ω b j + s.addV2 (P.θ n) ω j
      + s.scoreBias (P.θ n) j) ^ 2

/-- `X_A` at the measurable fit `leakMin` of the true support. -/
noncomputable def addX (κ B ε₀ r CF : ℝ) (n : ℕ) (A : Finset (Fin (P.p n)))
    (ω : Noise n (P.p n)) : ℝ :=
  P.addXb s κ B ε₀ r CF n ω (s.leakMin (P.θ n) (P.θ n).supp ω) A

/-- The event `𝓕` at the measurable fit `leakMin`. -/
def addFset (κ B ε₀ r : ℝ) (n : ℕ) : Set (Noise n (P.p n)) :=
  {ω | P.addF s κ B ε₀ r n (s.data (P.θ n) ω) (s.leakMin (P.θ n) (P.θ n).supp ω)}

variable {P s}

section Et

variable {n : ℕ} {A : Finset (Fin (P.p n))}

lemma addEv_dot (i : Blk (P.θ n).supp ((P.θ n).supp ∪ A)) (f : Fin (P.p n) → ℝ) :
    (P.addEv s n A i ⬝ᵥ fun j ↦ f j.1.1) = P.addEt s n A i ⬝ᵥ f := by
  have hSU : (P.θ n).supp ⊆ (P.θ n).supp ∪ A := Finset.subset_union_left
  rw [addEt, extZero_dotProduct, padD_dot hSU]
  rfl

lemma addEt_dot (i i' : Blk (P.θ n).supp ((P.θ n).supp ∪ A)) :
    P.addEt s n A i ⬝ᵥ P.addEt s n A i' = P.addEv s n A i ⬝ᵥ P.addEv s n A i' := by
  have hSU : (P.θ n).supp ⊆ (P.θ n).supp ∪ A := Finset.subset_union_left
  rw [addEt, addEt, extZero_dotProduct, restr_extZero, padD_dot hSU, rD_padD]

lemma addEv_orth (i i' : Blk (P.θ n).supp ((P.θ n).supp ∪ A)) :
    P.addEv s n A i ⬝ᵥ P.addEv s n A i' = if i = i' then 1 else 0 := by
  have h := ((P.θ n).addGA_herm s ((P.θ n).supp ∪ A)).eigenvectorBasis.orthonormal
  rw [orthonormal_iff_ite] at h
  have := h i i'
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
  rw [addEv, addEv, dotProduct_comm]
  exact this

lemma addEt_off (_hA : Disjoint A (P.θ n).supp) (i : Blk (P.θ n).supp ((P.θ n).supp ∪ A))
    {l : Fin (P.p n)} (hl : l ∉ A) : P.addEt s n A i l = 0 := by
  by_cases hlU : l ∈ (P.θ n).supp ∪ A
  · rw [addEt, show extZero (padD (P.θ n).supp (P.addEv s n A i)) l =
      padD (P.θ n).supp (P.addEv s n A i) ⟨l, hlU⟩ from extZero_coe _ ⟨l, hlU⟩]
    refine padD_mem _ _ ?_
    rcases Finset.mem_union.1 hlU with h | h
    · exact h
    · exact absurd h hl
  · exact extZero_of_not_mem _ hlU

/-- `dᵀG_{AA}d' = (0, d)ᵀG_U(0, d')`. -/
lemma addGA_bilin {U : Finset (Fin (P.p n))} (hSU : (P.θ n).supp ⊆ U)
    (d d' : Blk (P.θ n).supp U → ℝ) :
    d ⬝ᵥ ((P.θ n).addGA s U *ᵥ d') =
      padD (P.θ n).supp d ⬝ᵥ ((P.θ n).Gblk s U U *ᵥ padD (P.θ n).supp d') := by
  rw [padD_dot hSU]
  congr 1
  funext j
  simp only [rD, Truth.addGA, mulVec]
  change (fun k : Blk (P.θ n).supp U ↦ (P.θ n).G s j.1.1 k.1.1) ⬝ᵥ d' =
    (fun k : U ↦ (P.θ n).Gblk s U U j.1 k) ⬝ᵥ padD (P.θ n).supp d'
  rw [dot_padD hSU]
  rfl

/-- `ẽᵢᵀGẽᵢ' = eᵢᵀG_{AA}eᵢ' = gᵢ' δᵢᵢ'`. -/
lemma addEt_G (i i' : Blk (P.θ n).supp ((P.θ n).supp ∪ A)) :
    P.addEt s n A i ⬝ᵥ ((P.θ n).G s *ᵥ P.addEt s n A i') =
      if i = i' then P.addEg s n A i else 0 := by
  have hSU : (P.θ n).supp ⊆ (P.θ n).supp ∪ A := Finset.subset_union_left
  set hM := (P.θ n).addGA_herm s ((P.θ n).supp ∪ A)
  rw [addEt, addEt, ← Scales.dot_submatrix_mulVec]
  change padD (P.θ n).supp (P.addEv s n A i) ⬝ᵥ ((P.θ n).Gblk s _ _ *ᵥ
    padD (P.θ n).supp (P.addEv s n A i')) = _
  rw [← addGA_bilin hSU, addEv, addEv, hM.mulVec_eigenvectorBasis i', dotProduct_smul,
    smul_eq_mul]
  have := addEv_orth (P := P) (s := s) (n := n) (A := A) i i'
  rw [addEv, addEv] at this
  rw [this]
  split_ifs with h
  · subst h; rw [mul_one]; rfl
  · rw [mul_zero]

end Et

/-- The constant `c = |S₀|^{1/2} + (2 log{2n(p - |S₀|)})^{1/2}` of the column event. -/
noncomputable def addCc (P : Problem) (n : ℕ) : ℝ :=
  √(P.s0 n : ℝ) + √(2 * Real.log (2 * n * ((P.p n : ℝ) - P.s0 n)))

variable {κ B ε₀ r r₃ CF δ : ℝ} {n : ℕ}

set_option maxHeartbeats 1000000 in
-- the assembly of the realized-gain bound
/-- The realized-gain bound of the proof of Theorem `appD:thm:addsum` (item `appD:it:gain-rep`,
display `appD:eq:rep`, before division by `2(1 - ε₋)`), at a fixed `n`: on the base event and the
column event, for every added set `A` and `ε > 0`,
`2(1 - ε₋)nγ_A ≤ (1 + ε)X_A + (1 + ε⁻¹)q̄ · 2α²|A|ε_b²{nϑ² + τ_z²(τ_x² + κ)c²}`,
`q̄ = α²/(v₀λ^G)`.

Status: proved. -/
theorem addGainRep (hP : P.PhiHyp s κ B ε₀ r r₃ CF δ n)
    (hG : s.GeoHyp (P.θ n) (P.sbar n) B κ δ ε₀ r (Real.log n) (P.epsMom s κ B n))
    (hεb : P.epsB s κ B ε₀ n ≤ r / 4) (hfin : P.phiFinite s κ B ε₀ r CF n)
    {ω : Noise n (P.p n)} (hω : ω ∈ s.baseEvent (P.θ n) (P.sbar n) κ B (Real.log n))
    (hc : ω ∈ (P.θ n).addColEv) {εa : ℝ} (hεa : 0 < εa)
    {A : Finset (Fin (P.p n))} (hA : A ∈ (P.θ n).addSets (P.sbar n)) :
    2 * (1 - P.epsMinus s κ B ε₀ CF n) * (n * s.gain (P.θ n) (s.data (P.θ n) ω) A) ≤
      (1 + εa) * P.addXb s κ B ε₀ r CF n ω (s.bhat (s.data (P.θ n) ω) (P.θ n).supp) A +
      (1 + εa⁻¹) * (s.α ^ 2 / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n)) *
        (2 * s.α ^ 2 * A.card * P.epsB s κ B ε₀ n ^ 2 *
          (n * P.ϑ s n ^ 2 + s.τz ^ 2 * (s.τx ^ 2 + κ) * P.addCc n ^ 2)) := by
  set θ := P.θ n
  set D := s.data θ ω
  set bh := s.bhat D θ.supp
  have hn := hG.hn
  obtain ⟨hF, hsum⟩ := addBase hP hG hεb hfin hω
  have h1 := hsum A hA
  obtain ⟨hAsub, hA1, hAs⟩ := Truth.mem_addSets.1 hA
  have hAd : Disjoint A θ.supp :=
    Finset.disjoint_left.2 fun a ha haS ↦ (Finset.mem_compl.1 (hAsub ha)) haS
  set U := θ.supp ∪ A
  set hM := θ.addGA_herm s U
  -- the weights
  have hlm := hP.lam_pos
  have hlG : 0 < P.lamG s κ B ε₀ r CF n := lt_of_lt_of_le hlm hfin.2
  obtain ⟨hv01, -, -⟩ := hP.vZero_bounds
  have hv0 : 0 < P.vZero s κ B ε₀ r n := by linarith
  have hvh : P.vZero s κ B ε₀ r n ≤ s.v bh := hF.2
  have hα := s.α_pos
  have hq0 : ∀ i, 0 ≤ P.addQ s κ B ε₀ r CF n D bh A i := by
    intro i
    have hd := lt_of_lt_of_le hlG (addDen_ge (CF := CF) hF hA i)
    unfold addQ
    exact div_nonneg (sq_nonneg _) (mul_pos (s.v_pos bh) hd).le
  have hqbar : ∀ i, P.addQ s κ B ε₀ r CF n D bh A i ≤
      s.α ^ 2 / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n) := by
    intro i
    have hd := addDen_ge (CF := CF) hF hA i
    unfold addQ
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hv0 hlG)
      (mul_le_mul hvh hd hlG.le (s.v_pos bh).le)
  -- the decomposition
  set W : Fin (P.p n) → ℝ := fun j ↦ s.addV1 θ ω bh j + s.addV2 θ ω j + s.scoreBias θ j
  set V3 : Fin (P.p n) → ℝ := fun j ↦ s.addV3 θ ω bh j
  have hV : (fun j ↦ s.addV D θ.supp bh j) = W + V3 := by
    funext j
    simp only [W, V3, Pi.add_apply]
    exact s.addV_decomp hn θ ω bh j
  have hterm : ∀ i, P.addQ s κ B ε₀ r CF n D bh A i *
      (P.addEv s n A i ⬝ᵥ fun j ↦ s.addV D θ.supp bh j.1.1) ^ 2 ≤
      (1 + εa) * (P.addQ s κ B ε₀ r CF n D bh A i * (P.addEt s n A i ⬝ᵥ W) ^ 2) +
      (1 + εa⁻¹) * (s.α ^ 2 / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n)) *
        (P.addEv s n A i ⬝ᵥ fun j ↦ V3 j.1.1) ^ 2 := by
    intro i
    rw [addEv_dot i (fun j ↦ s.addV D θ.supp bh j), hV, dotProduct_add,
      addEv_dot i V3]
    set a := P.addEt s n A i ⬝ᵥ W
    set b := P.addEt s n A i ⬝ᵥ V3
    have hy : (a + b) ^ 2 ≤ (1 + εa) * a ^ 2 + (1 + εa⁻¹) * b ^ 2 := by
      have hε' : 0 < εa⁻¹ := inv_pos.2 hεa
      have : 2 * a * b ≤ εa * a ^ 2 + εa⁻¹ * b ^ 2 := by
        have h2 : 0 ≤ (εa * a - b) ^ 2 := sq_nonneg _
        have h3 : εa * (εa * a ^ 2 + εa⁻¹ * b ^ 2 - 2 * a * b) = (εa * a - b) ^ 2 := by
          field_simp; ring
        have h4 : 0 ≤ εa * (εa * a ^ 2 + εa⁻¹ * b ^ 2 - 2 * a * b) := by rw [h3]; exact h2
        have := (mul_nonneg_iff_of_pos_left hεa).1 h4
        linarith
      nlinarith
    have hq := hq0 i
    have hqb := hqbar i
    calc P.addQ s κ B ε₀ r CF n D bh A i * (a + b) ^ 2
        ≤ P.addQ s κ B ε₀ r CF n D bh A i * ((1 + εa) * a ^ 2 + (1 + εa⁻¹) * b ^ 2) :=
          mul_le_mul_of_nonneg_left hy hq
      _ = (1 + εa) * (P.addQ s κ B ε₀ r CF n D bh A i * a ^ 2) +
          (1 + εa⁻¹) * (P.addQ s κ B ε₀ r CF n D bh A i * b ^ 2) := by ring
      _ ≤ (1 + εa) * (P.addQ s κ B ε₀ r CF n D bh A i * a ^ 2) +
          (1 + εa⁻¹) * (s.α ^ 2 / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n) * b ^ 2) := by
          gcongr
      _ = _ := by ring
  -- the remainder
  have hsq : ∑ i, (P.addEv s n A i ⬝ᵥ fun j ↦ V3 j.1.1) ^ 2 =
      sqNorm (fun j : Blk θ.supp U ↦ V3 j.1.1) := (addEig_sqNorm hM _).symm
  have hsbar : 1 ≤ P.sbar n := hP.hs0.trans hP.hsbar
  have hV3 := s.addV3_sq_le hn θ hc bh A (κ := κ) (ϑ := P.ϑ s n)
    (fun j hj ↦ s.leak_hG hsbar (fun U hU v hv ↦ (hP.hD1 U hU v hv).2) hj)
    (fun j hj x ↦ s.leak_hϑ hsbar hj x) (theta_nonneg P s n) hP.hκ
  obtain ⟨hf1, -⟩ := Scales.fit_fixed hG hω hεb
  have hb2 : sqNorm (bh - s.betaStar θ) ≤ P.epsB s κ B ε₀ n ^ 2 := by
    have := Scales.sqNorm_le_of_sqrt_le' hf1
    exact this
  have hK0 : 0 ≤ n * P.ϑ s n ^ 2 + s.τz ^ 2 * (s.τx ^ 2 + κ) * P.addCc n ^ 2 := by
    have := hP.hκ; positivity
  have hV3' : sqNorm (fun j : Blk θ.supp U ↦ V3 j.1.1) ≤
      2 * s.α ^ 2 * A.card * P.epsB s κ B ε₀ n ^ 2 *
        (n * P.ϑ s n ^ 2 + s.τz ^ 2 * (s.τx ^ 2 + κ) * P.addCc n ^ 2) := by
    refine hV3.trans ?_
    unfold addCc s0
    gcongr
  -- summing
  have hsum2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsq] at hsum2
  have hcoef : 0 ≤ (1 + εa⁻¹) * (s.α ^ 2 / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n)) := by
    have := inv_pos.2 hεa; positivity
  have h5 := mul_le_mul_of_nonneg_left hV3' hcoef
  have hX : P.addXb s κ B ε₀ r CF n ω bh A =
      ∑ i, P.addQ s κ B ε₀ r CF n D bh A i * (P.addEt s n A i ⬝ᵥ W) ^ 2 := rfl
  rw [hX]
  linarith

end Problem

end BayesEIVR
