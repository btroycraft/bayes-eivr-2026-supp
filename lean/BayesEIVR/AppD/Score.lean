import BayesEIVR.AppB.Event

/-!
# The score bias of added sets

Paper: Appendix D (`app:supermodels`), subsection "The score bias and the gain exponent", Lemma
`appD:lem:score` (Score bias of added sets).

For `j ∉ S₀` the paper puts `K_j = G_{S₀,j}(G_{jj} + τ_z²)⁻¹G_{j,S₀}`, a rank-one matrix on `S₀`.
Here `K_j` is `Scales.scoreK` (defined for every `j`), its quadratic form is
`xᵀK_jx = (G_{j,S₀}x)²/(G_{jj} + τ_z²)` (`scoreK_quad`), and `λ₁(K_j)` is the Rayleigh supremum
`lamMax (scoreK j)` of `Linalg.lean`, proved equal to `‖G_{S₀,j}‖²/(G_{jj} + τ_z²)`
(`lamMax_scoreK`). The deterministic quantity
`(1-α)²β_{0,S₀}ᵀK_jβ_{0,S₀} + α²λ₁(K_j)h_D²` of parts (b) and (c) is `Scales.scoreCert`.

Results: (a) `score_a` (fixed `n`) and `Problem.score_a` (under E1, for all large `n`); (b)
`score_b`; (c) `Problem.score_c`.

Conventions and departures.
- `∇E₀[J_U]` is the explicit gradient `popGrad` of `appC:eq:gradient`, proved in
  `AppC/Criterion.lean` to be the derivative of `E₀[J_U]` along lines. `(β⋆, 0_A)` is
  `pad U β⋆`, `U = S₀ ∪ A`.
- Part (a) at a fixed `n` needs only `n ≥ 1` (stationarity of the chosen minimizer `β⋆`); the
  paper's hypotheses C1, D1 and D2 serve the uniqueness of `β⋆`. The set `A` is any finite set
  disjoint from `S₀`: neither `A ≠ ∅` nor `|A| ≤ s̄` is needed for the identities and the first
  inequality. The squared norm is the explicit `sqNorm`, and `‖(L_j)_{j∈A}‖²` is `∑_{j∈A} L_j²`.
- Part (b) is at a fixed `n ≥ 1` with `s̄ ≥ 1` (so that `S₀ ∪ {j} ∈ 𝒰` and D1 bounds `G_{jj}`);
  A1 gives both for all large `n`.
- In part (c) the hypothesis is the displayed bound for every `j ∉ S₀` at all large `n` (the
  maximum over `j ∉ S₀` written as a universal statement), and D2 is assumed at all large `n`.
-/

open Matrix Filter Topology

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- The column `G_{S₀,j}` of the Gram matrix, as a vector on `S₀` (Lemma `appD:lem:score`). -/
noncomputable def Gcol (j : Fin p) : θ.supp → ℝ := fun k ↦ θ.G s j k

/-- The rank-one matrix `K_j = G_{S₀,j}(G_{jj} + τ_z²)⁻¹G_{j,S₀}` of Lemma `appD:lem:score`. -/
noncomputable def scoreK (j : Fin p) : Matrix θ.supp θ.supp ℝ :=
  (θ.G s j j + s.τz ^ 2)⁻¹ • vecMulVec (s.Gcol θ j) (s.Gcol θ j)

/-- The deterministic certificate `(1-α)²β_{0,S₀}ᵀK_jβ_{0,S₀} + α²λ₁(K_j)h_D²` of Lemma
`appD:lem:score`(b), (c); `λ₁` is the Rayleigh supremum `lamMax`. -/
noncomputable def scoreCert (B κ δ r : ℝ) (j : Fin p) : ℝ :=
  (1 - s.α) ^ 2 * (restr θ.supp θ.β0 ⬝ᵥ (s.scoreK θ j *ᵥ restr θ.supp θ.β0))
    + s.α ^ 2 * lamMax (s.scoreK θ j) * s.hD θ B κ δ r ^ 2

lemma G_diag_nonneg (j : Fin p) : 0 ≤ θ.G s j j := by
  have h := θ.dot_G_nonneg s (Pi.single j 1)
  simpa using h

lemma G_diag_add_pos (j : Fin p) : 0 < θ.G s j j + s.τz ^ 2 := by
  have := s.G_diag_nonneg θ j
  have := s.τz_pos
  positivity

/-- `xᵀK_jx = (G_{j,S₀}x)²/(G_{jj} + τ_z²)` for the matrix `K_j` of Lemma `appD:lem:score`. -/
lemma scoreK_quad (j : Fin p) (x : θ.supp → ℝ) :
    x ⬝ᵥ (s.scoreK θ j *ᵥ x) = (s.Gcol θ j ⬝ᵥ x) ^ 2 / (θ.G s j j + s.τz ^ 2) := by
  rw [scoreK, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have : x ⬝ᵥ (vecMulVec (s.Gcol θ j) (s.Gcol θ j) *ᵥ x) = (s.Gcol θ j ⬝ᵥ x) ^ 2 := by
    simp only [dotProduct, mulVec, vecMulVec_apply, sq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [this]; field_simp

/-- `λ₁(K_j) = ‖G_{S₀,j}‖²/(G_{jj} + τ_z²)`: the largest eigenvalue of the rank-one matrix `K_j`
of Lemma `appD:lem:score`.

Status: proved. -/
theorem lamMax_scoreK (j : Fin p) :
    lamMax (s.scoreK θ j) = sqNorm (s.Gcol θ j) / (θ.G s j j + s.τz ^ 2) := by
  have hd := s.G_diag_add_pos θ j
  by_cases hg : s.Gcol θ j = 0
  · have h0 : ∀ x : {x : θ.supp → ℝ // x ≠ 0},
        x.1 ⬝ᵥ (s.scoreK θ j *ᵥ x.1) / sqNorm x.1 = 0 := fun x ↦ by
      rw [scoreK_quad, hg]; simp
    rw [lamMax, hg]
    simp only [h0]
    simp [sqNorm]
  · have : Nonempty θ.supp := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      exact hg (funext fun k ↦ (hne.false k).elim)
    apply le_antisymm
    · refine lamMax_le fun x ↦ ?_
      rw [scoreK_quad, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd]
      exact dot_sq_le _ _
    · have hpos := sqNorm_pos hg
      have h := quad_le_lamMax_mul (s.scoreK θ j) (s.Gcol θ j)
      rw [scoreK_quad, ← sqNorm_eq_dot] at h
      have e : sqNorm (s.Gcol θ j) / (θ.G s j j + s.τz ^ 2) * sqNorm (s.Gcol θ j) =
          sqNorm (s.Gcol θ j) ^ 2 / (θ.G s j j + s.τz ^ 2) := by ring
      rw [← e] at h
      exact le_of_mul_le_mul_right h hpos

/-! ### Lemma `appD:lem:score` -/

lemma scoreBias_eq_Gcol (j : Fin p) : s.scoreBias θ j =
    -(√(n : ℝ) * (s.Gcol θ j ⬝ᵥ (restr θ.supp θ.β0 - s.α • s.betaStar θ))) := by
  simp only [scoreBias, Gcol, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, restr]
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Lemma `appD:lem:score`(a) (Score bias of added sets), at a fixed `n ≥ 1`. Let `A` be disjoint
from `S₀` and `U = S₀ ∪ A`. Then `∇_{S₀}E₀[J_U](β⋆, 0_A) = 0`,
`∇_A E₀[J_U](β⋆, 0_A) = α(L_j)_{j∈A}/(n^{1/2}v(β⋆))` (Lemma `appC:lem:identities`(d)),
`‖∇E₀[J_U](β⋆, 0_A)‖² ≤ α²‖(L_j)_{j∈A}‖²/n`, and if `L_j² ≤ C_F ℓ` for every `j ∉ S₀` (E1 with
`ℓ = log{e(p - |S₀|)}`) then `α²‖(L_j)_{j∈A}‖²/n ≤ α²C_F|A|ℓ/n`.

Status: proved. -/
theorem score_a (hn : 0 < n) (A : Finset (Fin p)) (hA : Disjoint A θ.supp) :
    (∀ i : (θ.supp ∪ A : Finset (Fin p)), (i : Fin p) ∈ θ.supp →
      s.popGrad θ _ (pad _ (s.betaStar θ)) i = 0) ∧
    (∀ i : (θ.supp ∪ A : Finset (Fin p)), (i : Fin p) ∉ θ.supp →
      s.popGrad θ _ (pad _ (s.betaStar θ)) i =
        s.α * s.scoreBias θ i / (√(n : ℝ) * s.v (s.betaStar θ))) ∧
    sqNorm (s.popGrad θ (θ.supp ∪ A) (pad _ (s.betaStar θ))) ≤
      s.α ^ 2 * (∑ j ∈ A, s.scoreBias θ j ^ 2) / n ∧
    ∀ CF ℓ : ℝ, (∀ j ∉ θ.supp, s.scoreBias θ j ^ 2 ≤ CF * ℓ) →
      s.α ^ 2 * (∑ j ∈ A, s.scoreBias θ j ^ 2) / n ≤ s.α ^ 2 * CF * A.card * ℓ / n := by
  have hU : θ.supp ⊆ θ.supp ∪ A := Finset.subset_union_left
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have hv := s.one_le_v (s.betaStar θ)
  have hg1 : ∀ i : (θ.supp ∪ A : Finset (Fin p)), (i : Fin p) ∈ θ.supp →
      s.popGrad θ _ (pad _ (s.betaStar θ)) i = 0 := fun i hi ↦ (s.grad_pad θ hn hU i).1 hi
  have hg2 : ∀ i : (θ.supp ∪ A : Finset (Fin p)), (i : Fin p) ∉ θ.supp →
      s.popGrad θ _ (pad _ (s.betaStar θ)) i =
        s.α * s.scoreBias θ i / (√(n : ℝ) * s.v (s.betaStar θ)) := fun i hi ↦ by
    rw [(s.grad_pad θ hn hU i).2 hi]; ring
  refine ⟨hg1, hg2, ?_, fun CF ℓ hE ↦ ?_⟩
  · classical
    set F : Fin p → ℝ := fun j ↦ if j ∈ θ.supp then 0
      else (s.α * s.scoreBias θ j / (√(n : ℝ) * s.v (s.betaStar θ))) ^ 2 with hF
    have e1 : sqNorm (s.popGrad θ (θ.supp ∪ A) (pad _ (s.betaStar θ))) =
        ∑ i : (θ.supp ∪ A : Finset (Fin p)), F i := by
      unfold sqNorm
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : (i : Fin p) ∈ θ.supp
      · rw [hg1 i hi, hF]; simp [hi]
      · rw [hg2 i hi, hF]; simp [hi]
    have e2 : ∑ i : (θ.supp ∪ A : Finset (Fin p)), F i = ∑ j ∈ θ.supp ∪ A, F j :=
      Finset.sum_coe_sort (θ.supp ∪ A) F
    have e3 : ∑ j ∈ θ.supp ∪ A, F j = ∑ j ∈ A, F j := by
      rw [Finset.sum_union hA.symm, Finset.sum_eq_zero (fun j hj ↦ by simp [hF, hj]), zero_add]
    have e4 : ∀ j ∈ A, F j ≤ s.α ^ 2 * s.scoreBias θ j ^ 2 / n := fun j hj ↦ by
      have hj' : j ∉ θ.supp := Finset.disjoint_left.mp hA hj
      simp only [hF, hj', ite_false]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn'.le]
      refine div_le_div_of_nonneg_left (by positivity) hn' ?_
      have : (1 : ℝ) ≤ s.v (s.betaStar θ) ^ 2 := one_le_pow₀ hv
      nlinarith
    rw [e1, e2, e3, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_le_sum e4
  · have hsum : ∑ j ∈ A, s.scoreBias θ j ^ 2 ≤ A.card * (CF * ℓ) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun j hj ↦ hE j (Finset.disjoint_left.mp hA hj)
    rw [div_le_div_iff_of_pos_right hn']
    have hα : 0 ≤ s.α ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hsum hα]

/-- Lemma `appD:lem:score`(b), at a fixed `n ≥ 1` with `s̄ ≥ 1`. Assume C1, D1 and D2 (with the
radius condition and `ε₀ > 0`). For `j ∉ S₀`,
`L_j² ≤ (τ_x² + κ + τ_z²) n (β_{0,S₀} - αβ⋆)ᵀK_j(β_{0,S₀} - αβ⋆)
≤ 2(τ_x² + κ + τ_z²) n {(1-α)²β_{0,S₀}ᵀK_jβ_{0,S₀} + α²λ₁(K_j)h_D²}`.

Status: proved. -/
theorem score_b (hn : 0 < n) {sbar : ℕ} (hsbar : 1 ≤ sbar) {B κ δ ε₀ r : ℝ}
    (hB : √(sqNorm θ.β0) ≤ B) (hκ : 0 ≤ κ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ s.τx ^ 2)
    (hD1 : ∀ U ∈ θ.calU sbar, ∀ v : Fin p → ℝ, (∀ j ∉ U, v j = 0) →
      (s.τx ^ 2 - δ) * sqNorm v ≤ v ⬝ᵥ (θ.G s *ᵥ v) ∧
        v ⬝ᵥ (θ.G s *ᵥ v) ≤ (s.τx ^ 2 + κ) * sqNorm v)
    (hr : s.RadiusCond B r) (hε : 0 < ε₀) (hD2 : s.D2 θ B κ ε₀ δ r)
    {j : Fin p} (hj : j ∉ θ.supp) :
    s.scoreBias θ j ^ 2 ≤ (s.τx ^ 2 + κ + s.τz ^ 2) * n *
        ((restr θ.supp θ.β0 - s.α • s.betaStar θ) ⬝ᵥ
          (s.scoreK θ j *ᵥ (restr θ.supp θ.β0 - s.α • s.betaStar θ))) ∧
      (s.τx ^ 2 + κ + s.τz ^ 2) * n *
        ((restr θ.supp θ.β0 - s.α • s.betaStar θ) ⬝ᵥ
          (s.scoreK θ j *ᵥ (restr θ.supp θ.β0 - s.α • s.betaStar θ))) ≤
        2 * (s.τx ^ 2 + κ + s.τz ^ 2) * n * s.scoreCert θ B κ δ r j := by
  classical
  obtain ⟨⟨-, -, hdist, -⟩, -, -⟩ := s.identification θ hn hB hκ hδ0 hδ hD1 hr hε hD2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd := s.G_diag_add_pos θ j
  have hz : 0 < s.τz ^ 2 := pow_pos s.τz_pos 2
  have hτ : 0 < s.τx ^ 2 := pow_pos s.τx_pos 2
  -- `G_jj ≤ τ_x² + κ` from D1 on `S₀ ∪ {j}`
  have hU : θ.supp ∪ {j} ∈ θ.calU sbar := by
    refine Truth.mem_calU.mpr ⟨Finset.subset_union_left, ?_⟩
    have : (θ.supp ∪ {j}) \ θ.supp = {j} := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact (h2 h1).elim
        · exact h1
      · rintro rfl; exact ⟨Or.inr rfl, hj⟩
    rw [this, Finset.card_singleton]; exact hsbar
  have hGjj : θ.G s j j ≤ s.τx ^ 2 + κ := by
    have h := (hD1 _ hU (Pi.single j 1) (fun k hk ↦ by
      have : k ≠ j := fun e ↦ hk (by simp [e])
      simp [this])).2
    have e : sqNorm (Pi.single j (1 : ℝ) : Fin p → ℝ) = 1 := by
      simp [sqNorm, Pi.single_apply]
    rw [e] at h
    simpa using h
  set x := restr θ.supp θ.β0 - s.α • s.betaStar θ with hx
  set g := s.Gcol θ j with hgdef
  have hq := s.scoreK_quad θ j
  have hL : s.scoreBias θ j ^ 2 = n * (g ⬝ᵥ x) ^ 2 := by
    rw [s.scoreBias_eq_Gcol θ j, neg_sq, mul_pow, Real.sq_sqrt hn'.le]
  have hgx0 : 0 ≤ (g ⬝ᵥ x) ^ 2 := sq_nonneg _
  refine ⟨?_, ?_⟩
  · rw [hL, hq x]
    have e : (s.τx ^ 2 + κ + s.τz ^ 2) * n * ((g ⬝ᵥ x) ^ 2 / (θ.G s j j + s.τz ^ 2)) =
        n * (g ⬝ᵥ x) ^ 2 * ((s.τx ^ 2 + κ + s.τz ^ 2) / (θ.G s j j + s.τz ^ 2)) := by ring
    rw [e]
    have h1 : 1 ≤ (s.τx ^ 2 + κ + s.τz ^ 2) / (θ.G s j j + s.τz ^ 2) := by
      rw [le_div_iff₀ hd]; linarith
    have h2 : 0 ≤ n * (g ⬝ᵥ x) ^ 2 := by positivity
    nlinarith
  · set d := s.betaStar θ - restr θ.supp θ.β0 with hddef
    have hxs : x = (1 - s.α) • restr θ.supp θ.β0 + (-s.α) • d := by
      funext k
      simp only [hx, hddef, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hgxs : g ⬝ᵥ x = (1 - s.α) * (g ⬝ᵥ restr θ.supp θ.β0) - s.α * (g ⬝ᵥ d) := by
      rw [hxs, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hd2 : sqNorm d ≤ s.hD θ B κ δ r ^ 2 := Scales.sqNorm_le_of_sqrt_le' hdist
    have hcs : (g ⬝ᵥ d) ^ 2 ≤ sqNorm g * s.hD θ B κ δ r ^ 2 :=
      (dot_sq_le g d).trans (mul_le_mul_of_nonneg_left hd2 (sqNorm_nonneg _))
    have hsq : (g ⬝ᵥ x) ^ 2 ≤ 2 * ((1 - s.α) ^ 2 * (g ⬝ᵥ restr θ.supp θ.β0) ^ 2
        + s.α ^ 2 * (sqNorm g * s.hD θ B κ δ r ^ 2)) := by
      rw [hgxs]
      have hα2 : 0 ≤ s.α ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg ((1 - s.α) * (g ⬝ᵥ restr θ.supp θ.β0) + s.α * (g ⬝ᵥ d)),
        mul_le_mul_of_nonneg_left hcs hα2]
    have hcert : s.scoreCert θ B κ δ r j = ((1 - s.α) ^ 2 * (g ⬝ᵥ restr θ.supp θ.β0) ^ 2
        + s.α ^ 2 * (sqNorm g * s.hD θ B κ δ r ^ 2)) / (θ.G s j j + s.τz ^ 2) := by
      rw [scoreCert, hq, s.lamMax_scoreK θ j]; ring
    rw [hq x, hcert]
    have hc : 0 ≤ (s.τx ^ 2 + κ + s.τz ^ 2) * n := by positivity
    have e : 2 * (s.τx ^ 2 + κ + s.τz ^ 2) * n * (((1 - s.α) ^ 2 *
        (g ⬝ᵥ restr θ.supp θ.β0) ^ 2 + s.α ^ 2 * (sqNorm g * s.hD θ B κ δ r ^ 2)) /
          (θ.G s j j + s.τz ^ 2)) = (s.τx ^ 2 + κ + s.τz ^ 2) * n *
        (2 * ((1 - s.α) ^ 2 * (g ⬝ᵥ restr θ.supp θ.β0) ^ 2
          + s.α ^ 2 * (sqNorm g * s.hD θ B κ δ r ^ 2)) / (θ.G s j j + s.τz ^ 2)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq hd.le) hc

end Scales

namespace Problem

variable {P : Problem} {s : Scales}

/-- Lemma `appD:lem:score`(a) for a sequence of problems. Under A1 and E1, for all large `n` and
every `A ⊆ S₀ᶜ` with `1 ≤ |A| ≤ s̄`, with `U = S₀ ∪ A`: `∇_{S₀}E₀[J_U](β⋆, 0_A) = 0`,
`∇_A E₀[J_U](β⋆, 0_A) = α(L_j)_{j∈A}/(n^{1/2}v(β⋆))` and
`‖∇E₀[J_U](β⋆, 0_A)‖² ≤ α²‖(L_j)_{j∈A}‖²/n ≤ α²C_F|A| log{e(p - |S₀|)}/n`.

Status: proved. -/
theorem score_a (hA1 : P.A1) {CF : ℝ} (hE1 : P.E1 s CF) :
    ∀ᶠ n in atTop, ∀ A : Finset (Fin (P.p n)), Disjoint A (P.θ n).supp → 1 ≤ A.card →
      A.card ≤ P.sbar n →
      (∀ i : ((P.θ n).supp ∪ A : Finset (Fin (P.p n))), (i : Fin (P.p n)) ∈ (P.θ n).supp →
        s.popGrad (P.θ n) _ (pad _ (s.betaStar (P.θ n))) i = 0) ∧
      (∀ i : ((P.θ n).supp ∪ A : Finset (Fin (P.p n))), (i : Fin (P.p n)) ∉ (P.θ n).supp →
        s.popGrad (P.θ n) _ (pad _ (s.betaStar (P.θ n))) i =
          s.α * s.scoreBias (P.θ n) i / (√(n : ℝ) * s.v (s.betaStar (P.θ n)))) ∧
      sqNorm (s.popGrad (P.θ n) ((P.θ n).supp ∪ A) (pad _ (s.betaStar (P.θ n)))) ≤
        s.α ^ 2 * (∑ j ∈ A, s.scoreBias (P.θ n) j ^ 2) / n ∧
      s.α ^ 2 * (∑ j ∈ A, s.scoreBias (P.θ n) j ^ 2) / n ≤
        s.α ^ 2 * CF * A.card * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) / n := by
  filter_upwards [hA1.1, hE1] with n hn hE A hA _ _
  have hn0 : 0 < n := by unfold s0 at hn; omega
  obtain ⟨h1, h2, h3, h4⟩ := s.score_a (P.θ n) hn0 A hA
  exact ⟨h1, h2, h3, h4 CF _ hE⟩

/-- Lemma `appD:lem:score`(c). Assume A1, C1, D1 and D2 (at all large `n`, with the radius
condition and `ε₀ > 0`). If, for a constant `C_F` fixed in advance and all large `n`,
`n{(1-α)²β_{0,S₀}ᵀK_jβ_{0,S₀} + α²λ₁(K_j)h_D²} ≤ C_F log{e(p - |S₀|)}/{2(τ_x² + κ + τ_z²)}` for
every `j ∉ S₀`, then E1 holds with this `C_F`.

Status: proved. -/
theorem score_c (hA1 : P.A1) {B κ r ε₀ CF : ℝ} {δD : ℕ → ℝ} (hC1 : P.C1 B)
    (hD1 : P.D1 s κ δD) (hr : s.RadiusCond B r) (hε : 0 < ε₀)
    (hD2 : ∀ᶠ n in atTop, s.D2 (P.θ n) B κ ε₀ (δD n) r)
    (h : ∀ᶠ n in atTop, ∀ j ∉ (P.θ n).supp, n * s.scoreCert (P.θ n) B κ (δD n) r j ≤
      CF * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) / (2 * (s.τx ^ 2 + κ + s.τz ^ 2))) :
    P.E1 s CF := by
  have hκ := hD1.1
  filter_upwards [hA1.1, hC1, hD1.2, hD2, h] with n hA hB hD hD2n hn j hj
  obtain ⟨h1, h2, -, h4⟩ := hA
  obtain ⟨hδ0, hδ, hD1n⟩ := hD
  have hn0 : 0 < n := by unfold s0 at h1 h4; omega
  have hc : 0 < 2 * (s.τx ^ 2 + κ + s.τz ^ 2) := by
    have := pow_pos s.τx_pos 2; have := pow_pos s.τz_pos 2; positivity
  obtain ⟨b1, b2⟩ := s.score_b (P.θ n) hn0 (h1.trans h2) hB hκ hδ0 hδ.le hD1n hr hε hD2n hj
  have h3 := hn j hj
  rw [le_div_iff₀ hc] at h3
  calc s.scoreBias (P.θ n) j ^ 2 ≤ _ := b1
    _ ≤ _ := b2
    _ = n * s.scoreCert (P.θ n) B κ (δD n) r j * (2 * (s.τx ^ 2 + κ + s.τz ^ 2)) := by ring
    _ ≤ _ := h3

end Problem

end BayesEIVR
