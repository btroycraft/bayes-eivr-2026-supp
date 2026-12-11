import BayesEIVR.AppD.AddsumAux9

/-!
# The addition sum: coefficients of the moment generating function

Paper: Appendix D (`app:supermodels`), proof of Theorem `appD:thm:addsum`, display
`appD:eq:mgf` and item (b) of the realized-gain bounds.

Definitions, for the eigenvalue `gᵢ` of `G_{AA}` with `D(gᵢ)` the denominator of the ratio in
`φ^G`: `aᵢ = αωt/D(gᵢ)` (`Problem.addA`), `hᵢ = α²/{v₀D(gᵢ)}` (`Problem.addH`), and the
per-column factor `y_j = exp{uα²L_j²/(v₀λ^G(1 - 2uφ^G))}/(1 - 2uφ^G)^{1/2}` (`Problem.addY`), whose
average over `j ∉ S₀` is `e^{ψ(u)}`.

* `addCoef`: `D(gᵢ) ≥ λ^G > 0`, `aᵢ ≥ 0`, `0 < hᵢ ≤ α²/(v₀λ^G)`,
  `aᵢ + hᵢ(1 + αω‖β⋆‖²)gᵢ` is the ratio in `φ^G` at `gᵢ` and is at most `φ^G`, `gᵢ ≥ 0`, and
  `2uφ^G < 1`.
* `addStage2_eq`: `(1 - 2ua)^{-1/2} addGauss(uh/(1 - 2ua), w', μ)
  = exp{uhμ²/(1 - 2u(a + hw'))}/(1 - 2u(a + hw'))^{1/2}`.
* `addProd_blk`: `∏ᵢ exp{cμᵢ²}/d^{1/2} = ∏_{j ∈ A} exp{cL_j²}/d^{1/2}` when `∑ᵢ μᵢ² = ∑_{j∈A} L_j²`
  and there are `|A|` coordinates.
-/

open MeasureTheory Matrix Filter

namespace BayesEIVR

namespace Problem

variable (P : Problem) (s : Scales)

/-- `aᵢ = αωt/D(gᵢ)` (proof of Theorem `appD:thm:addsum`, `appD:eq:mgf`). -/
noncomputable def addA (κ B ε₀ r CF : ℝ) (n : ℕ) (A : Finset (Fin (P.p n)))
    (i : Blk (P.θ n).supp ((P.θ n).supp ∪ A)) : ℝ :=
  s.α * s.ω * P.addT s κ B ε₀ r n / P.gainDen s κ B ε₀ r CF n (P.addEg s n A i)

/-- `hᵢ = α²/{v₀D(gᵢ)}` (proof of Theorem `appD:thm:addsum`, `appD:eq:mgf`). -/
noncomputable def addH (κ B ε₀ r CF : ℝ) (n : ℕ) (A : Finset (Fin (P.p n)))
    (i : Blk (P.θ n).supp ((P.θ n).supp ∪ A)) : ℝ :=
  s.α ^ 2 / (P.vZero s κ B ε₀ r n * P.gainDen s κ B ε₀ r CF n (P.addEg s n A i))

/-- The per-column factor `y_j = exp{uα²L_j²/(v₀λ^G(1 - 2uφ^G))}/(1 - 2uφ^G)^{1/2}`; its average
over `j ∉ S₀` is `exp ψ(u)` (`addY_avg`). -/
noncomputable def addY (κ B ε₀ r CF : ℝ) (n : ℕ) (u : ℝ) (j : Fin (P.p n)) : ℝ :=
  Real.exp (u * s.α ^ 2 * s.scoreBias (P.θ n) j ^ 2 /
      (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n * (1 - 2 * u * P.phiG s κ B ε₀ r CF n))) /
    √(1 - 2 * u * P.phiG s κ B ε₀ r CF n)

variable {P s}

variable {κ B ε₀ r r₃ CF δ : ℝ} {n : ℕ}

/-- The facts on the coefficients `aᵢ`, `hᵢ` used in the proof of `appD:eq:mgf`. -/
lemma addCoef (hP : P.PhiHyp s κ B ε₀ r r₃ CF δ n) (hfin : P.phiFinite s κ B ε₀ r CF n)
    {A : Finset (Fin (P.p n))} (hA : A ∈ (P.θ n).addSets (P.sbar n)) {u : ℝ} (_hu0 : 0 < u)
    (hu1 : u < 1 / (2 * P.phiG s κ B ε₀ r CF n)) (i : Blk (P.θ n).supp ((P.θ n).supp ∪ A)) :
    P.lamG s κ B ε₀ r CF n ≤ P.gainDen s κ B ε₀ r CF n (P.addEg s n A i) ∧
    0 < P.lamG s κ B ε₀ r CF n ∧
    0 ≤ P.addA s κ B ε₀ r CF n A i ∧ 0 < P.addH s κ B ε₀ r CF n A i ∧
    P.addH s κ B ε₀ r CF n A i ≤
      s.α ^ 2 / (P.vZero s κ B ε₀ r n * P.lamG s κ B ε₀ r CF n) ∧
    P.addA s κ B ε₀ r CF n A i + P.addH s κ B ε₀ r CF n A i *
      ((1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))) * P.addEg s n A i) =
        P.gainRatio s κ B ε₀ r CF n (P.addEg s n A i) ∧
    P.gainRatio s κ B ε₀ r CF n (P.addEg s n A i) ≤ P.phiG s κ B ε₀ r CF n ∧
    0 ≤ P.addEg s n A i ∧ 2 * u * P.phiG s κ B ε₀ r CF n < 1 := by
  have hlm := hP.lam_pos
  have hlG : 0 < P.lamG s κ B ε₀ r CF n := lt_of_lt_of_le hlm hfin.2
  obtain ⟨hg1, hg2⟩ := addEg_bounds (s := s) hA i
  obtain ⟨hb1, -, hb3⟩ := phi_orders_b P s κ B ε₀ r CF n hlG
  have hD := hb1 _ hg1
  have hD0 : 0 < P.gainDen s κ B ε₀ r CF n (P.addEg s n A i) := lt_of_lt_of_le hlG hD
  obtain ⟨hv01, -, -⟩ := hP.vZero_bounds
  have hv0 : 0 < P.vZero s κ B ε₀ r n := by linarith
  have hα := s.α_pos; have hω := s.ω_pos
  have ht : 0 ≤ P.addT s κ B ε₀ r n := by
    unfold addT; have := hP.resRatio_bounds.1; have := hP.epsRes_nonneg; linarith
  have hφ := (hP.phi_basic (εadd := fun _ ↦ 1) one_pos hfin).1
  have hg0 : 0 ≤ P.addEg s n A i := ((P.θ n).gMinus_nonneg s _).trans hg1
  refine ⟨hD, hlG, by unfold addA; positivity, by unfold addH; positivity, ?_, ?_, ?_, hg0, ?_⟩
  · unfold addH
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hv0 hlG)
      (mul_le_mul_of_nonneg_left hD hv0.le)
  · unfold addA addH
    have := addRatio_split (P := P) (s := s) (κ := κ) (B := B) (ε₀ := ε₀) (r := r) (CF := CF)
      (P.addEg s n A i) hD0.ne'
    rw [← this]
  · exact hb3.2 ⟨_, ⟨hg1, hg2⟩, rfl⟩
  · rw [lt_div_iff₀ (by positivity)] at hu1; linarith

/-- The second-stage identity: with `s' = uh/(1 - 2ua)` and `w̄ = a + hw'`,
`(1 - 2ua)^{-1/2} addGauss(s', w', μ) = exp{uhμ²/(1 - 2uw̄)}/(1 - 2uw̄)^{1/2}`. -/
lemma addStage2_eq {u a h w μ : ℝ} (h1 : 0 < 1 - 2 * u * a) (h2 : 0 < 1 - 2 * u * (a + h * w)) :
    1 / √(1 - 2 * u * a) * addGauss (u * h / (1 - 2 * u * a)) w μ =
      Real.exp (u * h * μ ^ 2 / (1 - 2 * u * (a + h * w))) / √(1 - 2 * u * (a + h * w)) := by
  have e1 : 1 - 2 * (u * h / (1 - 2 * u * a)) * w =
      (1 - 2 * u * (a + h * w)) / (1 - 2 * u * a) := by
    field_simp; ring
  unfold addGauss
  rw [e1]
  have e2 : u * h / (1 - 2 * u * a) * μ ^ 2 / ((1 - 2 * u * (a + h * w)) / (1 - 2 * u * a)) =
      u * h * μ ^ 2 / (1 - 2 * u * (a + h * w)) := by
    have hd1 : (1 - 2 * u * a) ≠ 0 := h1.ne'
    have hd2 : (1 - 2 * u * (a + h * w)) ≠ 0 := h2.ne'
    have key : ∀ D1 D2 X : ℝ, D1 ≠ 0 → D2 ≠ 0 → X / D1 * μ ^ 2 / (D2 / D1) = X * μ ^ 2 / D2 := by
      intro D1 D2 X h h'; field_simp
    exact key _ _ _ hd1 hd2
  rw [e2, Real.sqrt_div' _ h1.le]
  have h3 : 0 < √(1 - 2 * u * a) := Real.sqrt_pos.2 h1
  have h4 : 0 < √(1 - 2 * u * (a + h * w)) := Real.sqrt_pos.2 h2
  field_simp

/-- The bijection `Blk S₀ (S₀ ∪ A) ≃ A` for `A` disjoint from `S₀`. -/
def addBlkEquiv {p : ℕ} {S0 A : Finset (Fin p)} (hA : Disjoint A S0) : Blk S0 (S0 ∪ A) ≃ A where
  toFun j := ⟨j.1.1, (Finset.mem_union.1 j.1.2).resolve_left j.2⟩
  invFun a := ⟨⟨a.1, Finset.mem_union_right _ a.2⟩, Finset.disjoint_left.1 hA a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `∏ᵢ exp{cμᵢ²}/d = ∏_{j ∈ A} exp{cL_j²}/d` over the `|A|` coordinates of `Blk S₀ (S₀ ∪ A)`, when
`∑ᵢ μᵢ² = ∑_{j ∈ A} L_j²`. -/
lemma addProd_blk {p : ℕ} {S0 A : Finset (Fin p)} (hA : Disjoint A S0) (μ : Blk S0 (S0 ∪ A) → ℝ)
    (L : Fin p → ℝ) (hμ : ∑ i, μ i ^ 2 = ∑ j ∈ A, L j ^ 2) (c d : ℝ) :
    ∏ i, Real.exp (c * μ i ^ 2) / d = ∏ j ∈ A, Real.exp (c * L j ^ 2) / d := by
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, ← Real.exp_sum, ← Real.exp_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, hμ, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_congr (addBlkEquiv hA), Fintype.card_coe]

/-- `∑ᵢ (eᵢᵀL_A)² = ∑_{j ∈ A} L_j²` for the orthonormal eigenbasis `eᵢ` of `G_{AA}`. -/
lemma addSumL {A : Finset (Fin (P.p n))} (hA : Disjoint A (P.θ n).supp) (L : Fin (P.p n) → ℝ) :
    ∑ i, (P.addEt s n A i ⬝ᵥ L) ^ 2 = ∑ j ∈ A, L j ^ 2 := by
  have h := addEig_sqNorm ((P.θ n).addGA_herm s ((P.θ n).supp ∪ A))
    (fun j : Blk (P.θ n).supp ((P.θ n).supp ∪ A) ↦ L j.1.1)
  have e : ∀ i, P.addEt s n A i ⬝ᵥ L = P.addEv s n A i ⬝ᵥ fun j ↦ L j.1.1 :=
    fun i ↦ (addEv_dot i L).symm
  simp_rw [e]
  simp only [addEv]
  rw [← h, sqNorm, ← Finset.sum_coe_sort A (fun j ↦ L j ^ 2)]
  exact Equiv.sum_comp (addBlkEquiv hA) (fun a : A ↦ L a ^ 2)

end Problem

end BayesEIVR
