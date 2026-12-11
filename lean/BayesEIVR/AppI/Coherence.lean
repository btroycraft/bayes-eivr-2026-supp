import BayesEIVR.AppI.Design

/-!
# Appendix I: Coherence (Condition E3)

Paper: Appendix I, Lemma `appI:lem:E3` (Coherence; `main.tex`, lines 6146--6168).

From the size bounds of Lemma `appI:lem:design`(b), the rate bounds of Lemma `appI:lem:rates`(b),
and the assumption `W ≥ ½ log{e(p - |S₀|)}` eventually, there is a deterministic sequence `η → 0`
such that for all large `n` every realization `X ∈ designEvent s B G n` satisfies
`max {s̄² ϑ₀² / n, s̄² |S₀| / n², s̄² (ϑ⁴ + ρ²) / n, s̄⁴ (ϑ² + ρ) / n³} ≤ η (W + log |S₀|)`.
In particular, every sequence of designs eventually in `designEvent s B G n` satisfies Condition
`E3`.

## Main results

* `coherence_le_opNormSym`: `θ.coherence s ≤ ‖G_{S₀} - τ_x² I‖_op`.
* `gaussian_E3`: Lemma `appI:lem:E3`.

## Departures

* The standing assumptions `G.Setting` and `G.C1 B` of Subsection `appI:sec:setting` are explicit
  hypotheses.
* The lemma is purely deterministic on `designEvent s B G n` (via `design_det`), so it does not
  require `GordonBounds`.
-/

open Filter Topology Asymptotics Matrix

namespace BayesEIVR.AppI

/-- Each off-diagonal row norm `‖G_{j, S₀ \ {j}}‖` is bounded by `‖G_{S₀} - τ_x² I‖_op`, so
`ϑ₀ ≤ ‖G_{S₀} - τ_x² I‖_op`. -/
lemma coherence_le_opNormSym {n p : ℕ} (s : Scales) (θ : Truth n p) :
    θ.coherence s ≤
      opNormSym (θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ)) := by
  set M := θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ)
  have hsymm : Mᵀ = M := by
    rw [transpose_sub, transpose_smul, transpose_one, Truth.Gblk, transpose_submatrix,
      θ.G_transpose s]; rfl
  refine Real.iSup_le (fun j ↦ ?_) (opNormSym_nonneg M)
  set e : θ.supp → ℝ := Pi.single j 1
  have he : sqNorm e = 1 := by simp [e, sqNorm, Pi.single_apply]
  set v : θ.supp → ℝ := M *ᵥ e
  have hv_le : √(sqNorm v) ≤ opNormSym M := by
    by_cases hv : v = 0
    · rw [hv, show sqNorm (0 : θ.supp → ℝ) = 0 by simp [sqNorm], Real.sqrt_zero]
      exact opNormSym_nonneg M
    · have hvpos : 0 < √(sqNorm v) := Real.sqrt_pos.mpr (sqNorm_pos hv)
      have h1 : sqNorm v ≤ opNormSym M * √(sqNorm v) := by
        have hb := abs_bilin_le_opNormSym hsymm v e
        rw [he, Real.sqrt_one, mul_one] at hb
        calc sqNorm v = v ⬝ᵥ (M *ᵥ e) := by rw [sqNorm_eq_dot]
          _ ≤ |v ⬝ᵥ (M *ᵥ e)| := le_abs_self _
          _ ≤ opNormSym M * √(sqNorm v) := hb
      have hsq : sqNorm v = √(sqNorm v) * √(sqNorm v) :=
        (Real.mul_self_sqrt (sqNorm_nonneg v)).symm
      nlinarith
  have hsum_le : ∑ i ∈ θ.supp.erase j.1, θ.G s j.1 i ^ 2 ≤ sqNorm v := by
    let emb : (θ.supp.erase j.1 : Finset (Fin p)) ↪ θ.supp :=
      ⟨fun i ↦ ⟨i.1, Finset.mem_of_mem_erase i.2⟩, fun a b h ↦ Subtype.ext (by simpa using h)⟩
    have h1 : ∑ i ∈ θ.supp.erase j.1, θ.G s j.1 i ^ 2 =
        ∑ i ∈ Finset.univ.map emb, v i ^ 2 := by
      rw [Finset.sum_map, ← Finset.sum_coe_sort (θ.supp.erase j.1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : (⟨i.1, Finset.mem_of_mem_erase i.2⟩ : θ.supp) ≠ j := by
        intro h
        exact (Finset.mem_erase.mp i.2).1 (congrArg Subtype.val h)
      have hvi : v (emb i) = θ.G s j.1 i.1 := by
        have hsymG : θ.G s i.1 j.1 = θ.G s j.1 i.1 := by
          have := congrFun (congrFun (θ.G_transpose s) j.1) i.1
          simpa [Matrix.transpose_apply] using this
        simp only [v, M, mulVec, dotProduct, e, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Truth.Gblk, submatrix_apply]
        change θ.G s i.1 j.1 -
            s.τx ^ 2 * (1 : Matrix θ.supp θ.supp ℝ) ⟨i.1, Finset.mem_of_mem_erase i.2⟩ j =
          θ.G s j.1 i.1
        rw [Matrix.one_apply_ne hne, mul_zero, sub_zero, hsymG]
      rw [hvi]
    rw [h1]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  exact (Real.sqrt_le_sqrt hsum_le).trans hv_le

/-- Helper: if `f n ≤ η n * g n` eventually with `f ≥ 0`, `g ≥ 0` and `η → 0`, then `f = o(g)`. -/
private lemma isLittleO_of_le_mul_tendsto_zero {f g η : ℕ → ℝ}
    (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hg : ∀ᶠ n in atTop, 0 ≤ g n)
    (hle : ∀ᶠ n in atTop, f n ≤ η n * g n) (hη : Tendsto η atTop (𝓝 0)) :
    f =o[atTop] g := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hηc := (tendsto_order.1 hη).2 c hc
  filter_upwards [hf, hg, hle, hηc] with n hf0 hg0 hle' hη'
  rw [Real.norm_of_nonneg hf0, Real.norm_of_nonneg hg0]
  exact hle'.trans (mul_le_mul_of_nonneg_right hη'.le hg0)

/-- Helper: the uniform coherence bound with `η → 0` implies Condition `E3` for every sequence
eventually in `designEvent s B G n`. -/
private lemma E3_of_uniform_bound {s : Scales} {B : ℝ} {G : GaussProblem} {η : ℕ → ℝ}
    (hSet : G.Setting)
    (hW : ∀ᶠ n in atTop, (1 / 2 : ℝ) * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ≤ G.W s n)
    (hη_lim : Tendsto η atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop, ∀ X ∈ designEvent s B G n,
      let θ := G.truth n X
      max (max
          ((G.sbar n : ℝ) ^ 2 * θ.coherence s ^ 2 / n)
          ((G.sbar n : ℝ) ^ 2 * G.s0 n / (n : ℝ) ^ 2))
        (max
          ((G.sbar n : ℝ) ^ 2 * (θ.crossCorr s (G.sbar n) ^ 4 + G.ρ n ^ 2) / n)
          ((G.sbar n : ℝ) ^ 4 * (θ.crossCorr s (G.sbar n) ^ 2 + G.ρ n) / (n : ℝ) ^ 3))
        ≤ η n * (G.W s n + Real.log (G.s0 n)))
    (X : ∀ n, Matrix (Fin n) (Fin (G.p n)) ℝ)
    (hX : ∀ᶠ n in atTop, X n ∈ designEvent s B G n) :
    (G.toProblem X).E3 s := by
  have hV_nonneg : ∀ᶠ n in atTop, 0 ≤ (G.toProblem X).W s n + Real.log ((G.toProblem X).s0 n) := by
    filter_upwards [hSet, hW] with n ⟨hs0_1, hs0_sb, hsb_p, h2s0_p⟩ hWn
    have hL1 : 1 ≤ Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) :=
      (log_ep_bounds (lt_of_le_of_lt hs0_sb hsb_p) h2s0_p).1
    have hlogs0 : 0 ≤ Real.log (G.s0 n) := Real.log_nonneg (by exact_mod_cast hs0_1)
    rw [GaussProblem.toProblem_W, GaussProblem.toProblem_s0]
    linarith
  have h1 : ∀ᶠ n in atTop,
      ((G.toProblem X).sbar n : ℝ) ^ 2 * (G.toProblem X).ϑ₀ s n ^ 2 ≤
        η n * ((n : ℝ) * ((G.toProblem X).W s n + Real.log ((G.toProblem X).s0 n))) := by
    filter_upwards [eventually_ge_atTop 1, hbound, hX] with n hn hb hXn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := (le_max_left _ _).trans ((le_max_left _ _).trans (hb (X n) hXn))
    rw [div_le_iff₀ hn'] at h
    rw [GaussProblem.toProblem_W, GaussProblem.toProblem_s0]
    exact h.trans (le_of_eq (by ring))
  have h2 : ∀ᶠ n in atTop,
      ((G.toProblem X).sbar n : ℝ) ^ 2 * (G.toProblem X).s0 n ≤
        η n * ((n : ℝ) ^ 2 * ((G.toProblem X).W s n + Real.log ((G.toProblem X).s0 n))) := by
    filter_upwards [eventually_ge_atTop 1, hbound, hX] with n hn hb hXn
    have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have h := (le_max_right _ _).trans ((le_max_left _ _).trans (hb (X n) hXn))
    rw [div_le_iff₀ hn'] at h
    rw [GaussProblem.toProblem_W, GaussProblem.toProblem_s0]
    exact h.trans (le_of_eq (by ring))
  have h3 : ∀ᶠ n in atTop,
      ((G.toProblem X).sbar n : ℝ) ^ 2 * ((G.toProblem X).ϑ s n ^ 4 + (G.toProblem X).ρ n ^ 2) ≤
        η n * ((n : ℝ) * ((G.toProblem X).W s n + Real.log ((G.toProblem X).s0 n))) := by
    filter_upwards [eventually_ge_atTop 1, hbound, hX] with n hn hb hXn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans (hb (X n) hXn))
    rw [div_le_iff₀ hn'] at h
    rw [GaussProblem.toProblem_W, GaussProblem.toProblem_s0, GaussProblem.toProblem_ρ]
    exact h.trans (le_of_eq (by ring))
  have h4 : ∀ᶠ n in atTop,
      ((G.toProblem X).sbar n : ℝ) ^ 4 * ((G.toProblem X).ϑ s n ^ 2 + (G.toProblem X).ρ n) ≤
        η n * ((n : ℝ) ^ 3 * ((G.toProblem X).W s n + Real.log ((G.toProblem X).s0 n))) := by
    filter_upwards [eventually_ge_atTop 1, hbound, hX] with n hn hb hXn
    have hn' : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
    have h := (le_max_right _ _).trans ((le_max_right _ _).trans (hb (X n) hXn))
    rw [div_le_iff₀ hn'] at h
    rw [GaussProblem.toProblem_W, GaussProblem.toProblem_s0, GaussProblem.toProblem_ρ]
    exact h.trans (le_of_eq (by ring))
  have hρ_nonneg : ∀ᶠ n in atTop, 0 ≤ (G.toProblem X).ρ n := by
    filter_upwards [eventually_ge_atTop 1, hSet] with n hn ⟨_, hs0_sb, hsb_p, h2s0_p⟩
    rw [GaussProblem.toProblem_ρ]; unfold GaussProblem.ρ
    have hL1 : 1 ≤ Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) :=
      (log_ep_bounds (lt_of_le_of_lt hs0_sb hsb_p) h2s0_p).1
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have : 0 ≤ (G.sbar n : ℝ) * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) := by positivity
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isLittleO_of_le_mul_tendsto_zero (Eventually.of_forall fun _ ↦ by positivity)
      (hV_nonneg.mono fun _ h ↦ by positivity) h1 hη_lim
  · exact isLittleO_of_le_mul_tendsto_zero (Eventually.of_forall fun _ ↦ by positivity)
      (hV_nonneg.mono fun _ h ↦ by positivity) h2 hη_lim
  · exact isLittleO_of_le_mul_tendsto_zero (Eventually.of_forall fun _ ↦ by positivity)
      (hV_nonneg.mono fun _ h ↦ by positivity) h3 hη_lim
  · exact isLittleO_of_le_mul_tendsto_zero
      (hρ_nonneg.mono fun _ h ↦ by positivity)
      (hV_nonneg.mono fun _ h ↦ by positivity) h4 hη_lim

/-- Lemma `appI:lem:E3` (Coherence): under `G1`--`G3` and `W ≥ ½ log{e(p - |S₀|)}` eventually,
there is a deterministic sequence `η → 0` such that for all large `n` every realization
`X ∈ designEvent s B G n` satisfies the four coherence bounds of `E3`; in particular, every
sequence of designs eventually in `designEvent s B G n` satisfies Condition `E3`.

Status: proved. -/
theorem gaussian_E3 {s : Scales} {B CR : ℝ} {G : GaussProblem}
    (hSet : G.Setting) (hC1 : G.C1 B) (hG1 : G.G1 CR) (hG2 : G.G2 CR) (hG3 : G.G3)
    (hW : ∀ᶠ n in atTop, (1 / 2 : ℝ) * Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n)) ≤ G.W s n) :
    (∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ X ∈ designEvent s B G n,
        let θ := G.truth n X
        max (max
            ((G.sbar n : ℝ) ^ 2 * θ.coherence s ^ 2 / n)
            ((G.sbar n : ℝ) ^ 2 * G.s0 n / (n : ℝ) ^ 2))
          (max
            ((G.sbar n : ℝ) ^ 2 * (θ.crossCorr s (G.sbar n) ^ 4 + G.ρ n ^ 2) / n)
            ((G.sbar n : ℝ) ^ 4 * (θ.crossCorr s (G.sbar n) ^ 2 + G.ρ n) / (n : ℝ) ^ 3))
          ≤ η n * (G.W s n + Real.log (G.s0 n))) ∧
    (∀ X : ∀ n, Matrix (Fin n) (Fin (G.p n)) ℝ,
      (∀ᶠ n in atTop, X n ∈ designEvent s B G n) →
      (G.toProblem X).E3 s) := by
  have hCR_pos : 0 < CR := CR_pos_of_G1 hG1
  have hκ := designKappa_pos s B
  set Ca : ℝ := max ((14 * s.τx ^ 2) ^ 2) 1
  set Kϑ : ℝ := 56 * s.τx ^ 2 * (s.τx ^ 2 + designKappa s B)
  have hCa_pos : 0 < Ca := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKϑ0 : 0 ≤ Kϑ := by positivity
  -- Define the deterministic sequence `η`
  let L : ℕ → ℝ := fun n ↦ Real.log (Real.exp 1 * ((G.p n : ℝ) - G.s0 n))
  let S : ℕ → ℝ := fun n ↦ (G.s0 n : ℝ) + Real.log n
  let t1 : ℕ → ℝ := fun n ↦ (G.sbar n : ℝ) ^ 2 * S n / (n : ℝ) ^ 2
  let t2 : ℕ → ℝ := fun n ↦ (G.sbar n : ℝ) ^ 2 * S n ^ 2 / (n : ℝ) ^ 3
  let t3 : ℕ → ℝ := fun n ↦ (G.sbar n : ℝ) ^ 4 * L n / (n : ℝ) ^ 3
  let t4 : ℕ → ℝ := fun n ↦ (G.sbar n : ℝ) ^ 4 * S n / (n : ℝ) ^ 4
  let t5 : ℕ → ℝ := fun n ↦ (G.sbar n : ℝ) ^ 4 * L n / (n : ℝ) ^ 3 * ((G.sbar n : ℝ) / n)
  let η : ℕ → ℝ := fun n ↦
    2 * (Ca * t1 n + 2 * (Kϑ ^ 2 + 1) * (t2 n + t3 n) + (Kϑ + 1) * (t4 n + t5 n))
  -- Step 1: Prove `η → 0`
  have hG3_2 : Tendsto (fun n ↦ (G.sbar n : ℝ) ^ 4 * Real.log (Real.exp 1 * G.p n) / (n : ℝ) ^ 3)
      atTop (𝓝 0) := by
    have h := hG3.2.tendsto_div_nhds_zero
    exact h
  have hsbar_le_n : ∀ᶠ n in atTop, (G.sbar n : ℝ) ≤ n := by
    have hA1 := ((gaussian_rates_a hSet hG1 hG3).1 (fun n ↦ 0)).1.1
    filter_upwards [hA1] with n ⟨_, _, _, h4⟩
    change G.s0 n + G.sbar n ≤ n at h4
    have : G.sbar n ≤ n := by omega
    exact_mod_cast this
  have hsb4_div_n3 : Tendsto (fun n ↦ (G.sbar n : ℝ) ^ 4 / (n : ℝ) ^ 3) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG3_2
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [hSet] with n ⟨h1, h2, h3, _⟩
    have hp1 : (1 : ℝ) ≤ G.p n := by exact_mod_cast (show 1 ≤ G.p n by omega)
    have hLp : 1 ≤ Real.log (Real.exp 1 * G.p n) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      linarith [Real.log_nonneg hp1]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hLp) (by positivity)
  have hsb2_div_n32 : Tendsto (fun n ↦ (G.sbar n : ℝ) ^ 2 / √((n : ℝ) ^ 3)) atTop (𝓝 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hsb4_div_n3
    rw [Real.sqrt_zero] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : √((G.sbar n : ℝ) ^ 4) = (G.sbar n : ℝ) ^ 2 := by
      rw [show (G.sbar n : ℝ) ^ 4 = ((G.sbar n : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    simp only [Function.comp_apply, Real.sqrt_div (by positivity : (0 : ℝ) ≤ (G.sbar n : ℝ) ^ 4),
      h1]
  have hrb := gaussian_rates_b hSet hG1 hG2
  have ht1_lim : Tendsto t1 atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hsb2_div_n32.const_mul (√CR)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      simp only [t1, S]; positivity
    · filter_upwards [eventually_ge_atTop 1, hSet, hrb.1] with n hn ⟨_, h2, h3, h4⟩ hb
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      have hS0 : 0 ≤ S n := by simp only [S]; positivity
      have hL1 : 1 ≤ L n := (log_ep_bounds (lt_of_le_of_lt h2 h3) h4).1
      have hS2_le : S n ^ 2 ≤ CR * n := by
        have h1 : S n ^ 2 * 1 ≤ S n ^ 2 * L n := mul_le_mul_of_nonneg_left hL1 (sq_nonneg _)
        linarith [hb.2.2.2.1]
      have hS_le : S n ≤ √CR * √(n : ℝ) := by
        rw [← Real.sqrt_mul hCR_pos.le, ← Real.sqrt_sq hS0]
        exact Real.sqrt_le_sqrt hS2_le
      have hsq_n4 : √((n : ℝ) ^ 3) * √(n : ℝ) = (n : ℝ) ^ 2 := by
        rw [← Real.sqrt_mul (by positivity), show (n : ℝ) ^ 3 * n = ((n : ℝ) ^ 2) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      simp only [t1]
      calc (G.sbar n : ℝ) ^ 2 * S n / (n : ℝ) ^ 2
          ≤ (G.sbar n : ℝ) ^ 2 * (√CR * √(n : ℝ)) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hS_le (sq_nonneg _)) (by positivity)
        _ = √CR * ((G.sbar n : ℝ) ^ 2 / √((n : ℝ) ^ 3)) := by
            rw [← hsq_n4]; field_simp
  have ht2_lim : Tendsto t2 atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrb.2.1
      (Eventually.of_forall fun n ↦ by simp only [t2]; positivity) ?_
    filter_upwards [eventually_ge_atTop 1, hsbar_le_n] with n hn hsb
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (G.sbar n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hsb 2
    simp only [t2, S]
    calc (G.sbar n : ℝ) ^ 2 * ((G.s0 n : ℝ) + Real.log n) ^ 2 / (n : ℝ) ^ 3
        ≤ (n : ℝ) ^ 2 * ((G.s0 n : ℝ) + Real.log n) ^ 2 / (n : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (by positivity)
      _ = ((G.s0 n : ℝ) + Real.log n) ^ 2 / n := by field_simp
  have ht3_lim : Tendsto t3 atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG3_2 ?_ ?_
    · filter_upwards [hSet] with n ⟨_, h2, h3, h4⟩
      have hL1 : 1 ≤ L n := (log_ep_bounds (lt_of_le_of_lt h2 h3) h4).1
      simp only [t3]; positivity
    · filter_upwards [hSet] with n ⟨_, h2, h3, h4⟩
      have hLle : L n ≤ Real.log (Real.exp 1 * G.p n) :=
        (log_ep_bounds (lt_of_le_of_lt h2 h3) h4).2.1
      simp only [t3]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLle (by positivity))
        (by positivity)
  have ht4_lim : Tendsto t4 atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht1_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      simp only [t4, S]; positivity
    · filter_upwards [eventually_ge_atTop 1, hsbar_le_n] with n hn hsb
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      have hS0 : 0 ≤ S n := by simp only [S]; positivity
      have h1 : (G.sbar n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hsb 2
      simp only [t4, t1]
      calc (G.sbar n : ℝ) ^ 4 * S n / (n : ℝ) ^ 4
          = ((G.sbar n : ℝ) ^ 2 / (n : ℝ) ^ 2) * ((G.sbar n : ℝ) ^ 2 * S n / (n : ℝ) ^ 2) := by
            ring
        _ ≤ 1 * ((G.sbar n : ℝ) ^ 2 * S n / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr h1) (by positivity)
        _ = (G.sbar n : ℝ) ^ 2 * S n / (n : ℝ) ^ 2 := one_mul _
  have ht5_lim : Tendsto t5 atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht3_lim ?_ ?_
    · filter_upwards [hSet] with n ⟨_, h2, h3, h4⟩
      have hL1 : 1 ≤ L n := (log_ep_bounds (lt_of_le_of_lt h2 h3) h4).1
      simp only [t5]; positivity
    · filter_upwards [eventually_ge_atTop 1, hSet, hsbar_le_n] with n hn ⟨_, h2, h3, h4⟩ hsb
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hL1 : 1 ≤ L n := (log_ep_bounds (lt_of_le_of_lt h2 h3) h4).1
      simp only [t5, t3]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hn').mpr hsb)
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    have h1 := ((ht1_lim.const_mul Ca).add
      ((ht2_lim.add ht3_lim).const_mul (2 * (Kϑ ^ 2 + 1)))).add
      ((ht4_lim.add ht5_lim).const_mul (Kϑ + 1))
    simpa [η] using h1.const_mul 2
  -- Step 2: Prove the uniform bound on `designEvent s B G n`
  have hbound : ∀ᶠ n in atTop, ∀ X ∈ designEvent s B G n,
      let θ := G.truth n X
      max (max
          ((G.sbar n : ℝ) ^ 2 * θ.coherence s ^ 2 / n)
          ((G.sbar n : ℝ) ^ 2 * G.s0 n / (n : ℝ) ^ 2))
        (max
          ((G.sbar n : ℝ) ^ 2 * (θ.crossCorr s (G.sbar n) ^ 4 + G.ρ n ^ 2) / n)
          ((G.sbar n : ℝ) ^ 4 * (θ.crossCorr s (G.sbar n) ^ 2 + G.ρ n) / (n : ℝ) ^ 3))
        ≤ η n * (G.W s n + Real.log (G.s0 n)) := by
    filter_upwards [eventually_ge_atTop 1, hSet, hW,
      (design_det (s := s) hSet hC1 hG1 hG3).1] with n hn ⟨hs0_1, hs0_sb, hsb_p, h2s0_p⟩ hWn
      ⟨_, _, _, hdet⟩
    intro X hX
    let θ := G.truth n X
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hlogs0 : 0 ≤ Real.log (G.s0 n) := Real.log_nonneg (by exact_mod_cast hs0_1)
    have hL1 : 1 ≤ L n := (log_ep_bounds (lt_of_le_of_lt hs0_sb hsb_p) h2s0_p).1
    have hV_ge_L : L n ≤ 2 * (G.W s n + Real.log (G.s0 n)) := by linarith
    have hV_ge_1 : 1 ≤ 2 * (G.W s n + Real.log (G.s0 n)) := hL1.trans hV_ge_L
    have hV_pos : 0 < G.W s n + Real.log (G.s0 n) := by linarith
    have hdetX := hdet X hX
    have hEG : opNormSym (θ.Gblk s θ.supp θ.supp - s.τx ^ 2 • (1 : Matrix θ.supp θ.supp ℝ)) ≤
        14 * s.τx ^ 2 * √(S n / n) := hdetX.2.2.2.2.2.2.1
    have hϑ2 : θ.crossCorr s (G.sbar n) ^ 2 ≤ Kϑ * G.ρ n := hdetX.2.2.2.2.2.2.2.2.1
    have hρ0 : 0 ≤ G.ρ n := by
      unfold GaussProblem.ρ
      have : 0 ≤ (G.sbar n : ℝ) * L n := by positivity
      positivity
    have hS0 : 0 ≤ S n := by simp only [S]; positivity
    have h1_nonneg : 0 ≤ t1 n := by simp only [t1]; positivity
    have h2_nonneg : 0 ≤ t2 n := by simp only [t2]; positivity
    have h3_nonneg : 0 ≤ t3 n := by simp only [t3]; positivity
    have h4_nonneg : 0 ≤ t4 n := by simp only [t4]; positivity
    have h5_nonneg : 0 ≤ t5 n := by simp only [t5]; positivity
    -- Bound term 1: `s̄² ϑ₀² / n ≤ Ca * t1 n`
    have hterm1 : (G.sbar n : ℝ) ^ 2 * θ.coherence s ^ 2 / n ≤ Ca * t1 n := by
      have hcoh0 : 0 ≤ θ.coherence s := Real.iSup_nonneg fun _ ↦ Real.sqrt_nonneg _
      have hcoh := (coherence_le_opNormSym s θ).trans hEG
      have hsq : θ.coherence s ^ 2 ≤ (14 * s.τx ^ 2) ^ 2 * (S n / n) := by
        have h1 := pow_le_pow_left₀ hcoh0 hcoh 2
        rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
      have h1 : (G.sbar n : ℝ) ^ 2 * θ.coherence s ^ 2 / n ≤
          (14 * s.τx ^ 2) ^ 2 * t1 n := by
        calc (G.sbar n : ℝ) ^ 2 * θ.coherence s ^ 2 / n
            ≤ (G.sbar n : ℝ) ^ 2 * ((14 * s.τx ^ 2) ^ 2 * (S n / n)) / n :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) hn'.le
          _ = (14 * s.τx ^ 2) ^ 2 * ((G.sbar n : ℝ) ^ 2 * S n / (n : ℝ) ^ 2) := by ring
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h1_nonneg)
    -- Bound term 2: `s̄² |S₀| / n² ≤ Ca * t1 n`
    have hterm2 : (G.sbar n : ℝ) ^ 2 * G.s0 n / (n : ℝ) ^ 2 ≤ Ca * t1 n := by
      have h1 : (G.sbar n : ℝ) ^ 2 * G.s0 n / (n : ℝ) ^ 2 ≤ 1 * t1 n := by
        rw [one_mul]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by simp only [S]; linarith) (sq_nonneg _)) (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h1_nonneg)
    -- Bound `ρ² ≤ 2 S² / n² + 2 s̄² L² / n²`
    have hρ_eq : G.ρ n = (S n + (G.sbar n : ℝ) * L n) / n := by
      simp only [GaussProblem.ρ, S, L]
    have hρ2 : G.ρ n ^ 2 ≤ 2 * S n ^ 2 / (n : ℝ) ^ 2 +
        2 * (G.sbar n : ℝ) ^ 2 * L n ^ 2 / (n : ℝ) ^ 2 := by
      rw [hρ_eq, div_pow]
      have hsq : (S n + (G.sbar n : ℝ) * L n) ^ 2 ≤ 2 * S n ^ 2 + 2 * ((G.sbar n : ℝ) * L n) ^ 2 :=
        by nlinarith [sq_nonneg (S n - (G.sbar n : ℝ) * L n)]
      have hdiv := div_le_div_of_nonneg_right hsq (sq_nonneg (n : ℝ))
      linarith [show (2 * S n ^ 2 + 2 * ((G.sbar n : ℝ) * L n) ^ 2) / (n : ℝ) ^ 2 =
        2 * S n ^ 2 / (n : ℝ) ^ 2 + 2 * (G.sbar n : ℝ) ^ 2 * L n ^ 2 / (n : ℝ) ^ 2 by ring]
    -- Bound term 3: `s̄² (ϑ⁴ + ρ²) / n ≤ 2 (Kϑ² + 1) (t2 n + t3 n * L n)`
    have hterm3 : (G.sbar n : ℝ) ^ 2 * (θ.crossCorr s (G.sbar n) ^ 4 + G.ρ n ^ 2) / n ≤
        2 * (Kϑ ^ 2 + 1) * (t2 n + t3 n * L n) := by
      have hϑ4 : θ.crossCorr s (G.sbar n) ^ 4 ≤ Kϑ ^ 2 * G.ρ n ^ 2 := by
        have h1 := pow_le_pow_left₀ (sq_nonneg _) hϑ2 2
        rwa [← pow_mul, mul_pow] at h1
      have hsum : θ.crossCorr s (G.sbar n) ^ 4 + G.ρ n ^ 2 ≤ (Kϑ ^ 2 + 1) * G.ρ n ^ 2 := by
        linarith
      calc (G.sbar n : ℝ) ^ 2 * (θ.crossCorr s (G.sbar n) ^ 4 + G.ρ n ^ 2) / n
          ≤ (G.sbar n : ℝ) ^ 2 * ((Kϑ ^ 2 + 1) *
              (2 * S n ^ 2 / (n : ℝ) ^ 2 + 2 * (G.sbar n : ℝ) ^ 2 * L n ^ 2 / (n : ℝ) ^ 2)) /
              n := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hn'.le
            exact hsum.trans (mul_le_mul_of_nonneg_left hρ2 (by positivity))
        _ = 2 * (Kϑ ^ 2 + 1) * (t2 n + t3 n * L n) := by simp only [t2, t3]; ring
    -- Bound term 4: `s̄⁴ (ϑ² + ρ) / n³ ≤ (Kϑ + 1) (t4 n + t5 n)`
    have hterm4 : (G.sbar n : ℝ) ^ 4 * (θ.crossCorr s (G.sbar n) ^ 2 + G.ρ n) / (n : ℝ) ^ 3 ≤
        (Kϑ + 1) * (t4 n + t5 n) := by
      have hsum : θ.crossCorr s (G.sbar n) ^ 2 + G.ρ n ≤ (Kϑ + 1) * G.ρ n := by linarith
      calc (G.sbar n : ℝ) ^ 4 * (θ.crossCorr s (G.sbar n) ^ 2 + G.ρ n) / (n : ℝ) ^ 3
          ≤ (G.sbar n : ℝ) ^ 4 * ((Kϑ + 1) * ((S n + (G.sbar n : ℝ) * L n) / n)) / (n : ℝ) ^ 3 := by
            rw [← hρ_eq]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
        _ = (Kϑ + 1) * (t4 n + t5 n) := by simp only [t4, t5]; ring
    -- Combine all four against `η n * (W + log |S₀|)`
    have hRHS : Ca * t1 n + 2 * (Kϑ ^ 2 + 1) * (t2 n + t3 n * L n) + (Kϑ + 1) * (t4 n + t5 n) ≤
        η n * (G.W s n + Real.log (G.s0 n)) := by
      have h1 : Ca * t1 n ≤ Ca * t1 n * (2 * (G.W s n + Real.log (G.s0 n))) :=
        le_mul_of_one_le_right (by positivity) hV_ge_1
      have h2 : 2 * (Kϑ ^ 2 + 1) * t2 n ≤
          2 * (Kϑ ^ 2 + 1) * t2 n * (2 * (G.W s n + Real.log (G.s0 n))) :=
        le_mul_of_one_le_right (by positivity) hV_ge_1
      have h3 : 2 * (Kϑ ^ 2 + 1) * (t3 n * L n) ≤
          2 * (Kϑ ^ 2 + 1) * t3 n * (2 * (G.W s n + Real.log (G.s0 n))) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hV_ge_L (by positivity)
      have h4 : (Kϑ + 1) * (t4 n + t5 n) ≤
          (Kϑ + 1) * (t4 n + t5 n) * (2 * (G.W s n + Real.log (G.s0 n))) :=
        le_mul_of_one_le_right (by positivity) hV_ge_1
      simp only [η]
      linarith
    have hc10 : 0 ≤ Ca * t1 n := by positivity
    have hc30 : 0 ≤ 2 * (Kϑ ^ 2 + 1) * (t2 n + t3 n * L n) := by positivity
    have hc40 : 0 ≤ (Kϑ + 1) * (t4 n + t5 n) := by positivity
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · linarith
    · linarith
    · linarith
    · linarith
  -- Step 3: Deduce `(G.toProblem X).E3 s` for every sequence eventually in `designEvent`
  exact ⟨⟨η, hη_lim, hbound⟩, E3_of_uniform_bound hSet hW hη_lim hbound⟩

end BayesEIVR.AppI
