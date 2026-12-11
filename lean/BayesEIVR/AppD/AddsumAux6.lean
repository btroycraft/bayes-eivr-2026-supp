import BayesEIVR.AppD.AddsumAux5

/-!
# The addition sum: the decomposition of the added score

Paper: Appendix D (`app:supermodels`), proof of Theorem `appD:thm:addsum`, the decomposition
`V_A = V_{1,A} + V_{2,A} + L_A + V_{3,A}` of the added score, the realized-gain bound
`appD:eq:rep` (item `appD:it:gain-rep`).

* `addRes`, `addV1`, `addV2`, `addV3` and the identity `addV_decomp` (at any coefficient vector
  `b` on `S₀` in place of `b̂_{S₀}`).
* `addColEv`: the event on which `‖E_{S₀}ᵀX_{0,j}‖ ≤ ‖X_{0,j}‖{|S₀|^{1/2} + (2t)^{1/2}}` for every
  `j ∉ S₀`, `t = log{2n(p - |S₀|)}`; `P(addColEvᶜ) ≤ 1/(2n)` (`addColEv_prob`). It replaces the
  paper's event `𝓔_M(x)` on the operator norms `‖M_A‖_op` (see `AppD/Addsum.lean`).
* `addV3_sq_le`: `‖V_{3,A}‖² ≤ 2α²|A|‖b - β⋆‖²{nϑ² + τ_z²(τ_x² + κ)(|S₀|^{1/2} + (2t)^{1/2})²}`.
* `addGainRep`: on the base event and `addColEv`,
  `2(1 - ε₋)nγ_A ≤ (1 + ε)X_A + (1 + ε⁻¹)q̄ · 2α²|A|ε_b²{…}`, `q̄ = α²/(v₀λ^G)`.
-/

open MeasureTheory Matrix Filter

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ}

/-- The residual vector `αZ_{S₀}b - Y` of the fit `b` of the true support. -/
noncomputable def addRes (θ : Truth n p) (ω : Noise n p) (b : θ.supp → ℝ) : Fin n → ℝ :=
  fun k ↦ s.α * ∑ l : θ.supp, (s.data θ ω).Z k l * b l - (s.data θ ω).Y k

/-- `V_{1,j} = τ_zE_jᵀ(αZ_{S₀}b - Y)/(n^{1/2}σ)`, conditionally centred Gaussian given
`(ε, E_{S₀})`. -/
noncomputable def addV1 (θ : Truth n p) (ω : Noise n p) (b : θ.supp → ℝ) (j : Fin p) : ℝ :=
  s.τz * ∑ k, ω.2 k j * s.addRes θ ω b k / (√(n : ℝ) * s.σ)

/-- `V_{2,j} = X_{0,j}ᵀe⋆/(n^{1/2}σ)`, `e⋆ = ατ_zE_{S₀}β⋆ - ε`. -/
noncomputable def addV2 (θ : Truth n p) (ω : Noise n p) (j : Fin p) : ℝ :=
  ∑ k, θ.X0 k j * (s.α * s.τz * ∑ l : θ.supp, ω.2 k l * s.betaStar θ l - ω.1 k) /
    (√(n : ℝ) * s.σ)

/-- `V_{3,j} = α(n^{1/2}G_{j,S₀} + τ_zM_j)(b - β⋆)`, `M_j = X_{0,j}ᵀE_{S₀}/(n^{1/2}σ)`. -/
noncomputable def addV3 (θ : Truth n p) (ω : Noise n p) (b : θ.supp → ℝ) (j : Fin p) : ℝ :=
  s.α * √(n : ℝ) * ∑ l : θ.supp, θ.G s j l * (b l - s.betaStar θ l)
    + s.α * s.τz * ∑ k, θ.X0 k j * (∑ l : θ.supp, ω.2 k l * (b l - s.betaStar θ l)) /
      (√(n : ℝ) * s.σ)

/-- `nσ² ∑_l G_{jl}c_l = ∑_k X_{0,kj} ∑_l X_{0,kl}c_l`. -/
lemma addG_sum (θ : Truth n p) (hn : 0 < n) (j : Fin p) (c : θ.supp → ℝ) :
    (n : ℝ) * s.σ ^ 2 * ∑ l : θ.supp, θ.G s j l * c l =
      ∑ k, θ.X0 k j * ∑ l : θ.supp, θ.X0 k l * c l := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hσ := s.σ_pos.ne'
  simp only [Truth.G, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  field_simp

/-- The decomposition of the added score (proof of Theorem `appD:thm:addsum`):
`V_j = V_{1,j} + V_{2,j} + L_j + V_{3,j}` identically, at any `b`.

Status: proved. -/
lemma addV_decomp (hn : 0 < n) (θ : Truth n p) (ω : Noise n p) (b : θ.supp → ℝ) (j : Fin p) :
    s.addV (s.data θ ω) θ.supp b j =
      s.addV1 θ ω b j + s.addV2 θ ω j + s.scoreBias θ j + s.addV3 θ ω b j := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := s.σ_pos
  have hsn : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hY : ∀ k, (s.data θ ω).Y k = ∑ l : θ.supp, θ.X0 k l * θ.β0 l + s.σ * ω.1 k := by
    intro k
    simp only [data, mulVec, dotProduct]
    congr 1
    rw [Finset.sum_coe_sort θ.supp (fun l ↦ θ.X0 k l * θ.β0 l)]
    exact (Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ by
      rw [θ.β0_eq_zero_of_not_mem hl, mul_zero]).symm
  have hZ : ∀ k, ∑ l : θ.supp, (s.data θ ω).Z k l * b l =
      ∑ l : θ.supp, θ.X0 k l * b l + s.τz * s.σ * ∑ l : θ.supp, ω.2 k l * b l := by
    intro k; simp only [data, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hL := s.addG_sum θ hn j (fun l ↦ s.α * s.betaStar θ l - θ.β0 l)
  have h3 := s.addG_sum θ hn j (fun l ↦ b l - s.betaStar θ l)
  have hLdef : s.scoreBias θ j =
      √(n : ℝ) * ∑ l : θ.supp, θ.G s j l * (s.α * s.betaStar θ l - θ.β0 l) := rfl
  have hc : (0 : ℝ) < √(n : ℝ) * s.σ ^ 2 := by positivity
  apply mul_right_cancel₀ hc.ne'
  have e1 : s.addV (s.data θ ω) θ.supp b j * (√(n : ℝ) * s.σ ^ 2) =
      ∑ k, (θ.X0 k j + s.τz * s.σ * ω.2 k j) *
        (s.α * (∑ l : θ.supp, θ.X0 k l * b l + s.τz * s.σ * ∑ l : θ.supp, ω.2 k l * b l)
          - (∑ l : θ.supp, θ.X0 k l * θ.β0 l + s.σ * ω.1 k)) := by
    rw [addV, div_mul_cancel₀ _ hc.ne']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hZ, hY]; rfl
  have hs1 : ∀ k, ∑ l : θ.supp, θ.X0 k l * (s.α * s.betaStar θ l - θ.β0 l) =
      s.α * ∑ l : θ.supp, θ.X0 k l * s.betaStar θ l - ∑ l : θ.supp, θ.X0 k l * θ.β0 l := by
    intro k; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hs2 : ∀ k, ∑ l : θ.supp, θ.X0 k l * (b l - s.betaStar θ l) =
      ∑ l : θ.supp, θ.X0 k l * b l - ∑ l : θ.supp, θ.X0 k l * s.betaStar θ l := by
    intro k; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hs3 : ∀ k, ∑ l : θ.supp, ω.2 k l * (b l - s.betaStar θ l) =
      ∑ l : θ.supp, ω.2 k l * b l - ∑ l : θ.supp, ω.2 k l * s.betaStar θ l := by
    intro k; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have eL : (√(n : ℝ) * ∑ l : θ.supp, θ.G s j l * (s.α * s.betaStar θ l - θ.β0 l)) *
      (√(n : ℝ) * s.σ ^ 2) = ∑ k, θ.X0 k j *
        (s.α * ∑ l : θ.supp, θ.X0 k l * s.betaStar θ l - ∑ l : θ.supp, θ.X0 k l * θ.β0 l) := by
    have : (√(n : ℝ) * ∑ l : θ.supp, θ.G s j l * (s.α * s.betaStar θ l - θ.β0 l)) *
        (√(n : ℝ) * s.σ ^ 2) = (√(n : ℝ) * √(n : ℝ)) * s.σ ^ 2 *
          ∑ l : θ.supp, θ.G s j l * (s.α * s.betaStar θ l - θ.β0 l) := by ring
    rw [this, hsn, hL]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hs1]
  have e3 : (s.α * √(n : ℝ) * ∑ l : θ.supp, θ.G s j l * (b l - s.betaStar θ l)) *
      (√(n : ℝ) * s.σ ^ 2) = ∑ k, s.α * θ.X0 k j *
        (∑ l : θ.supp, θ.X0 k l * b l - ∑ l : θ.supp, θ.X0 k l * s.betaStar θ l) := by
    have : (s.α * √(n : ℝ) * ∑ l : θ.supp, θ.G s j l * (b l - s.betaStar θ l)) *
        (√(n : ℝ) * s.σ ^ 2) = s.α * ((√(n : ℝ) * √(n : ℝ)) * s.σ ^ 2 *
          ∑ l : θ.supp, θ.G s j l * (b l - s.betaStar θ l)) := by ring
    rw [this, hsn, h3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hs2]; ring
  have e2 : (s.addV1 θ ω b j + s.addV2 θ ω j + s.scoreBias θ j + s.addV3 θ ω b j) *
      (√(n : ℝ) * s.σ ^ 2) =
      ∑ k, (s.τz * s.σ * ω.2 k j * (s.α * (∑ l : θ.supp, θ.X0 k l * b l
          + s.τz * s.σ * ∑ l : θ.supp, ω.2 k l * b l)
            - (∑ l : θ.supp, θ.X0 k l * θ.β0 l + s.σ * ω.1 k))
        + s.σ * θ.X0 k j * (s.α * s.τz * ∑ l : θ.supp, ω.2 k l * s.betaStar θ l - ω.1 k)
        + θ.X0 k j * (s.α * ∑ l : θ.supp, θ.X0 k l * s.betaStar θ l
            - ∑ l : θ.supp, θ.X0 k l * θ.β0 l)
        + s.α * θ.X0 k j * (∑ l : θ.supp, θ.X0 k l * b l
            - ∑ l : θ.supp, θ.X0 k l * s.betaStar θ l)
        + s.α * s.τz * s.σ * θ.X0 k j *
          (∑ l : θ.supp, ω.2 k l * b l - ∑ l : θ.supp, ω.2 k l * s.betaStar θ l)) := by
    have eV1 : s.addV1 θ ω b j * (√(n : ℝ) * s.σ ^ 2) = ∑ k, s.τz * s.σ * ω.2 k j *
        (s.α * (∑ l : θ.supp, θ.X0 k l * b l + s.τz * s.σ * ∑ l : θ.supp, ω.2 k l * b l)
          - (∑ l : θ.supp, θ.X0 k l * θ.β0 l + s.σ * ω.1 k)) := by
      rw [addV1, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [addRes]
      rw [hZ, hY]
      field_simp
    have eV2 : s.addV2 θ ω j * (√(n : ℝ) * s.σ ^ 2) = ∑ k, s.σ * θ.X0 k j *
        (s.α * s.τz * ∑ l : θ.supp, ω.2 k l * s.betaStar θ l - ω.1 k) := by
      rw [addV2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp
    have eV3 : (s.α * s.τz * ∑ k, θ.X0 k j * (∑ l : θ.supp, ω.2 k l * (b l - s.betaStar θ l)) /
        (√(n : ℝ) * s.σ)) * (√(n : ℝ) * s.σ ^ 2) = ∑ k, s.α * s.τz * s.σ * θ.X0 k j *
          (∑ l : θ.supp, ω.2 k l * b l - ∑ l : θ.supp, ω.2 k l * s.betaStar θ l) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hs3]
      field_simp
    rw [hLdef, addV3, add_mul, add_mul, add_mul, add_mul, eL, e3, eV1, eV2, eV3,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [e1, e2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The column event: `‖E_{S₀}ᵀX_{0,j}‖ ≤ ‖X_{0,j}‖{|S₀|^{1/2} + (2t)^{1/2}}` for every `j ∉ S₀`,
`t = log{2n(p - |S₀|)}`. -/
def _root_.BayesEIVR.Truth.addColEv (θ : Truth n p) : Set (Noise n p) :=
  {ω | ∀ j ∉ θ.supp, √(sqNorm (fun l : θ.supp ↦ ∑ k, ω.2 k l * θ.X0 k j)) ≤
    √(sqNorm (fun i ↦ θ.X0 i j)) *
      (√(θ.supp.card : ℝ) + √(2 * Real.log (2 * n * ((p : ℝ) - θ.supp.card))))}

/-- `P(addColEvᶜ) ≤ 1/(2n)` for `n ≥ 1` and `1 ≤ |S₀| < p` (union bound over `j ∉ S₀` of the
chi-square tail `leak_B2` at `t = log{2n(p - |S₀|)}`). The bound is on the outer measure.

Status: proved. -/
theorem addColEv_prob (hn : 0 < n) (θ : Truth n p) (hS0 : 0 < θ.supp.card)
    (hp : θ.supp.card < p) :
    noiseLaw n p (θ.addColEv)ᶜ ≤ ENNReal.ofReal (1 / (2 * n)) := by
  set N : ℝ := (p : ℝ) - θ.supp.card with hNdef
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN1 : 1 ≤ N := by
    have : (θ.supp.card : ℝ) + 1 ≤ p := by exact_mod_cast hp
    linarith
  set t := Real.log (2 * n * N)
  have ht : 0 < t := Real.log_pos (by nlinarith)
  let Bj : Fin p → Set (Noise n p) := fun j ↦ {ω | √(sqNorm (fun i ↦ θ.X0 i j)) *
    (√(θ.supp.card : ℝ) + √(2 * t)) < √(sqNorm (fun l : θ.supp ↦ ∑ k, ω.2 k l * θ.X0 k j))}
  have hsub : (θ.addColEv)ᶜ ⊆ ⋃ j ∈ θ.suppᶜ, Bj j := by
    intro ω hω
    simp only [Truth.addColEv, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨j, hj, hlt⟩ := hω
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_compl.2 hj)) hlt
  have hP : ∀ j, noiseLaw n p (Bj j) ≤ ENNReal.ofReal (1 / (2 * n * N)) := by
    intro j
    have := leak_B2 θ.supp hS0 (fun i ↦ θ.X0 i j) ht
    rwa [Real.exp_neg, Real.exp_log (by positivity), ← one_div] at this
  calc noiseLaw n p (θ.addColEv)ᶜ ≤ noiseLaw n p (⋃ j ∈ θ.suppᶜ, Bj j) := measure_mono hsub
    _ ≤ ∑ j ∈ θ.suppᶜ, noiseLaw n p (Bj j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ θ.suppᶜ, ENNReal.ofReal (1 / (2 * n * N)) := Finset.sum_le_sum fun j _ ↦ hP j
    _ = ENNReal.ofReal (N * (1 / (2 * n * N))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          Nat.cast_sub hp.le]
    _ = ENNReal.ofReal (1 / (2 * n)) := by
        congr 1; field_simp

set_option maxHeartbeats 1000000 in
-- several nonlinear steps
/-- The bound on the remainder `V_{3,A}` on the column event (proof of Theorem
`appD:thm:addsum`, item `appD:it:gain-rep`), with `δ = b - β⋆` and
`c = |S₀|^{1/2} + (2 log{2n(p - |S₀|)})^{1/2}`:
`‖V_{3,A}‖² ≤ 2α²|A|‖δ‖²{nϑ² + τ_z²(τ_x² + κ)c²}`, given `G_{jj} ≤ τ_x² + κ` and
`|G_{j,S₀}x| ≤ ϑ‖x‖` for `j ∉ S₀`.

Status: proved. -/
theorem addV3_sq_le (hn : 0 < n) (θ : Truth n p) {ω : Noise n p} (hω : ω ∈ θ.addColEv)
    (b : θ.supp → ℝ) (A : Finset (Fin p)) {κ ϑ : ℝ}
    (hG : ∀ j ∉ θ.supp, θ.G s j j ≤ s.τx ^ 2 + κ)
    (hϑ : ∀ j ∉ θ.supp, ∀ x : θ.supp → ℝ, |∑ l : θ.supp, θ.G s j l * x l| ≤ ϑ * √(sqNorm x))
    (_hϑ0 : 0 ≤ ϑ) (hκ : 0 ≤ κ) :
    sqNorm (fun j : Blk θ.supp (θ.supp ∪ A) ↦ s.addV3 θ ω b j.1.1) ≤
      2 * s.α ^ 2 * A.card * sqNorm (b - s.betaStar θ) *
        (n * ϑ ^ 2 + s.τz ^ 2 * (s.τx ^ 2 + κ) *
          (√(θ.supp.card : ℝ) + √(2 * Real.log (2 * n * ((p : ℝ) - θ.supp.card)))) ^ 2) := by
  set δ := b - s.betaStar θ
  set c := √(θ.supp.card : ℝ) + √(2 * Real.log (2 * n * ((p : ℝ) - θ.supp.card)))
  have hc0 : 0 ≤ c := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := s.σ_pos
  have hα := s.α_pos
  have hτ := s.τz_pos
  set d := √(sqNorm δ)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : sqNorm δ = d ^ 2 := (Real.sq_sqrt (sqNorm_nonneg _)).symm
  set K := 2 * s.α ^ 2 * d ^ 2 * (n * ϑ ^ 2 + s.τz ^ 2 * (s.τx ^ 2 + κ) * c ^ 2)
  have hterm : ∀ j : Blk θ.supp (θ.supp ∪ A), s.addV3 θ ω b j.1.1 ^ 2 ≤ K := by
    intro j
    have hj : (j.1.1 : Fin p) ∉ θ.supp := j.2
    have hV3 : s.addV3 θ ω b j.1.1 = s.α * √(n : ℝ) * (∑ l : θ.supp, θ.G s j.1.1 l * δ l)
        + s.α * s.τz * ((∑ k, θ.X0 k j.1.1 * ∑ l : θ.supp, ω.2 k l * δ l) / (√(n : ℝ) * s.σ)) := by
      simp only [addV3, δ, Pi.sub_apply, Finset.sum_div]
    have hg : |∑ l : θ.supp, θ.G s j.1.1 l * δ l| ≤ ϑ * d := hϑ _ hj δ
    have hm : (∑ k, θ.X0 k j.1.1 * ∑ l : θ.supp, ω.2 k l * δ l) =
        (fun l : θ.supp ↦ ∑ k, ω.2 k l * θ.X0 k j.1.1) ⬝ᵥ δ := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hw : √(sqNorm (fun l : θ.supp ↦ ∑ k, ω.2 k l * θ.X0 k j.1.1)) ≤
        √(sqNorm (fun i ↦ θ.X0 i j.1.1)) * c := hω _ hj
    have hX : sqNorm (fun i ↦ θ.X0 i j.1.1) = n * s.σ ^ 2 * θ.G s j.1.1 j.1.1 :=
      s.leak_sqNorm_col θ hn _
    have hmd : |∑ k, θ.X0 k j.1.1 * ∑ l : θ.supp, ω.2 k l * δ l| ≤
        √(sqNorm (fun i ↦ θ.X0 i j.1.1)) * c * d := by
      rw [hm]
      exact (abs_dot_le _ δ).trans (mul_le_mul_of_nonneg_right hw hd0)
    set m := ∑ k, θ.X0 k j.1.1 * ∑ l : θ.supp, ω.2 k l * δ l
    set g := ∑ l : θ.supp, θ.G s j.1.1 l * δ l
    have hm2 : m ^ 2 ≤ n * s.σ ^ 2 * (s.τx ^ 2 + κ) * c ^ 2 * d ^ 2 := by
      have h1 : m ^ 2 ≤ (√(sqNorm (fun i ↦ θ.X0 i j.1.1)) * c * d) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hmd 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (sqNorm_nonneg _), hX] at h1
      have h2 := hG _ hj
      have hnσ : (0 : ℝ) ≤ n * s.σ ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 hnσ) (sq_nonneg c)) (sq_nonneg d)
      linarith
    have hg2 : g ^ 2 ≤ ϑ ^ 2 * d ^ 2 := by
      rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg 2
    rw [hV3]
    have hsn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
    have e1 : (s.α * √(n : ℝ) * g) ^ 2 = s.α ^ 2 * n * g ^ 2 := by
      rw [mul_pow, mul_pow, hsn]
    have e2 : (s.α * s.τz * (m / (√(n : ℝ) * s.σ))) ^ 2 =
        s.α ^ 2 * s.τz ^ 2 * m ^ 2 / (n * s.σ ^ 2) := by
      rw [mul_pow, mul_pow, div_pow, mul_pow, hsn]; ring
    have hsq : (s.α * √(n : ℝ) * g + s.α * s.τz * (m / (√(n : ℝ) * s.σ))) ^ 2 ≤
        2 * (s.α * √(n : ℝ) * g) ^ 2 + 2 * (s.α * s.τz * (m / (√(n : ℝ) * s.σ))) ^ 2 := by
      nlinarith [sq_nonneg (s.α * √(n : ℝ) * g - s.α * s.τz * (m / (√(n : ℝ) * s.σ)))]
    rw [e1, e2] at hsq
    have b1 : s.α ^ 2 * n * g ^ 2 ≤ s.α ^ 2 * n * (ϑ ^ 2 * d ^ 2) := by gcongr
    have b2 : s.α ^ 2 * s.τz ^ 2 * m ^ 2 / (n * s.σ ^ 2) ≤
        s.α ^ 2 * s.τz ^ 2 * ((s.τx ^ 2 + κ) * c ^ 2 * d ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ s.α ^ 2 * s.τz ^ 2)
      nlinarith
    simp only [K]
    linarith [hsq, b1, b2]
  have hcard : (Fintype.card (Blk θ.supp (θ.supp ∪ A)) : ℝ) ≤ A.card := by
    exact_mod_cast card_blk_le θ.supp A
  have hK0 : 0 ≤ K := by
    show 0 ≤ 2 * s.α ^ 2 * d ^ 2 * (n * ϑ ^ 2 + s.τz ^ 2 * (s.τx ^ 2 + κ) * c ^ 2)
    have h1 : 0 ≤ s.τx ^ 2 + κ := by nlinarith [sq_nonneg s.τx]
    exact mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (sq_nonneg _)) (sq_nonneg d))
      (add_nonneg (mul_nonneg hn'.le (sq_nonneg ϑ))
        (mul_nonneg (mul_nonneg (sq_nonneg _) h1) (sq_nonneg c)))
  calc sqNorm (fun j : Blk θ.supp (θ.supp ∪ A) ↦ s.addV3 θ ω b j.1.1)
      = ∑ j : Blk θ.supp (θ.supp ∪ A), s.addV3 θ ω b j.1.1 ^ 2 := rfl
    _ ≤ ∑ _j : Blk θ.supp (θ.supp ∪ A), K := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = Fintype.card (Blk θ.supp (θ.supp ∪ A)) * K := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ A.card * K := mul_le_mul_of_nonneg_right hcard hK0
    _ = _ := by
        show (A.card : ℝ) * (2 * s.α ^ 2 * d ^ 2 * (n * ϑ ^ 2 + s.τz ^ 2 * (s.τx ^ 2 + κ) * c ^ 2))
          = _
        rw [hd2]; ring

end Scales

end BayesEIVR
