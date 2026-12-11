import BayesEIVR.AppD.AddsumAux7

/-!
# The addition sum: measurability, conditioning and one-dimensional bounds

Paper: Appendix D (`app:supermodels`), proof of Theorem `appD:thm:addsum`, preparations for the
moment generating function `appD:eq:mgf`.

* Measurability of `X_A` and of `𝓕` at the measurable fit `leakMin` (`measurable_addX`,
  `measurableSet_addFset`).
* `addCongr`: the fit of the true support, `𝓕`, `q̂ᵢ`, the residual vector and `V_{2,j}` depend on
  the noise only through `ε` and the columns of `E` outside `A` (`A ⊆ S₀ᶜ`).
* `addGauss_le`: `(1 - 2sw)^{-1/2}exp{sm²/(1 - 2sw)} ≤ (1 - 2a)^{-1/2}exp{hm²/(1 - 2a)}` for
  `0 ≤ s ≤ h`, `0 ≤ sw ≤ a < ½`.
* `addDen_ge'`: on `𝓕`, `α²gᵢ + d̂ ≥ D(gᵢ)`, the denominator of the ratio in `φ^G` at `gᵢ`.
-/

open MeasureTheory Matrix Filter

namespace BayesEIVR

namespace Problem

variable {P : Problem} {s : Scales} {κ B ε₀ r CF : ℝ} {n : ℕ}

lemma measurable_add_r :
    Measurable (fun z : Noise n (P.p n) × ((P.θ n).supp → ℝ) ↦
      s.r (s.data (P.θ n) z.1) (P.θ n).supp z.2) := by
  unfold Scales.r Scales.resid sqNorm Scales.data; fun_prop

lemma measurable_add_v :
    Measurable (fun z : Noise n (P.p n) × ((P.θ n).supp → ℝ) ↦ s.v z.2) := by
  unfold Scales.v sqNorm; fun_prop

lemma measurable_add_V1 (j : Fin (P.p n)) :
    Measurable (fun z : Noise n (P.p n) × ((P.θ n).supp → ℝ) ↦ s.addV1 (P.θ n) z.1 z.2 j) := by
  unfold Scales.addV1 Scales.addRes Scales.data; fun_prop

lemma measurable_add_V2 (j : Fin (P.p n)) :
    Measurable (fun z : Noise n (P.p n) × ((P.θ n).supp → ℝ) ↦ s.addV2 (P.θ n) z.1 j) := by
  unfold Scales.addV2; fun_prop

lemma measurable_add_Q (A : Finset (Fin (P.p n))) (i : Blk (P.θ n).supp ((P.θ n).supp ∪ A)) :
    Measurable (fun z : Noise n (P.p n) × ((P.θ n).supp → ℝ) ↦
      P.addQ s κ B ε₀ r CF n (s.data (P.θ n) z.1) z.2 A i) := by
  have hr := measurable_add_r (P := P) (s := s) (n := n)
  have hv := measurable_add_v (P := P) (s := s) (n := n)
  unfold addQ addDh
  exact measurable_const.div (hv.mul (measurable_const.add (((measurable_const.add
    (measurable_const.mul (measurable_const.sub (hr.div hv)))).sub measurable_const).sub
      measurable_const)))

lemma measurable_add_dot (A : Finset (Fin (P.p n))) (i : Blk (P.θ n).supp ((P.θ n).supp ∪ A)) :
    Measurable (fun z : Noise n (P.p n) × ((P.θ n).supp → ℝ) ↦
      P.addEt s n A i ⬝ᵥ fun j ↦ s.addV1 (P.θ n) z.1 z.2 j + s.addV2 (P.θ n) z.1 j
        + s.scoreBias (P.θ n) j) := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
    (((measurable_add_V1 j).add (measurable_add_V2 j)).add measurable_const)

lemma measurable_addXb_pair (A : Finset (Fin (P.p n))) :
    Measurable (fun z : Noise n (P.p n) × ((P.θ n).supp → ℝ) ↦
      P.addXb s κ B ε₀ r CF n z.1 z.2 A) := by
  have h : ∀ i, Measurable (fun z : Noise n (P.p n) × ((P.θ n).supp → ℝ) ↦
      P.addQ s κ B ε₀ r CF n (s.data (P.θ n) z.1) z.2 A i *
        (P.addEt s n A i ⬝ᵥ fun j ↦ s.addV1 (P.θ n) z.1 z.2 j + s.addV2 (P.θ n) z.1 j
          + s.scoreBias (P.θ n) j) ^ 2) := fun i ↦
    (measurable_add_Q (κ := κ) (B := B) (ε₀ := ε₀) (r := r) (CF := CF) A i).mul
      ((measurable_add_dot (s := s) A i).pow_const 2)
  unfold addXb
  exact Finset.measurable_sum _ fun i _ ↦ h i

lemma measurable_addX (A : Finset (Fin (P.p n))) : Measurable (P.addX s κ B ε₀ r CF n A) := by
  have h := (measurable_addXb_pair (s := s) (κ := κ) (B := B) (ε₀ := ε₀) (r := r) (CF := CF)
    A).comp (measurable_id.prodMk (s.measurable_leakMin (P.θ n) (P.θ n).supp))
  exact h

lemma measurableSet_addFset : MeasurableSet (P.addFset s κ B ε₀ r n) := by
  have hb := s.measurable_leakMin (P.θ n) (P.θ n).supp
  have hc1 := ((measurable_add_r (P := P) (s := s) (n := n)).div
    (measurable_add_v (P := P) (s := s) (n := n))).comp (measurable_id.prodMk hb)
  have hc2 := (measurable_add_v (P := P) (s := s) (n := n)).comp (measurable_id.prodMk hb)
  exact (measurableSet_le hc1 measurable_const).inter (measurableSet_le measurable_const hc2)

/-- The quantities of the fit of the true support depend on the noise only through `ε` and the
columns of `E` outside `A`, when `A` is disjoint from `S₀`. -/
lemma addCongr {A : Finset (Fin (P.p n))} (hA : Disjoint A (P.θ n).supp)
    {ω ω' : Noise n (P.p n)} (h1 : ω.1 = ω'.1)
    (h2 : ∀ i (l : Fin (P.p n)), l ∉ A → ω.2 i l = ω'.2 i l) :
    s.leakMin (P.θ n) (P.θ n).supp ω = s.leakMin (P.θ n) (P.θ n).supp ω' ∧
    (∀ b, s.r (s.data (P.θ n) ω) (P.θ n).supp b = s.r (s.data (P.θ n) ω') (P.θ n).supp b) ∧
    (∀ b, s.addRes (P.θ n) ω b = s.addRes (P.θ n) ω' b) ∧
    (∀ j, s.addV2 (P.θ n) ω j = s.addV2 (P.θ n) ω' j) := by
  have hS : ∀ i (l : (P.θ n).supp), ω.2 i l = ω'.2 i l :=
    fun i l ↦ h2 i l (Finset.disjoint_right.1 hA l.2)
  have hY : (s.data (P.θ n) ω).Y = (s.data (P.θ n) ω').Y := by
    funext i; simp only [Scales.data, h1]
  have hZ : ∀ i (l : (P.θ n).supp), (s.data (P.θ n) ω).Z i l = (s.data (P.θ n) ω').Z i l := by
    intro i l; simp only [Scales.data, hS]
  obtain ⟨hJ, -⟩ := s.leak_data_congr hY hZ
  have hres : ∀ b, s.resid (s.data (P.θ n) ω) (P.θ n).supp b =
      s.resid (s.data (P.θ n) ω') (P.θ n).supp b := by
    intro b; funext i; simp only [Scales.resid, hY, hZ]
  refine ⟨by unfold Scales.leakMin; rw [hJ], fun b ↦ by unfold Scales.r; rw [hres],
    fun b ↦ ?_, fun j ↦ ?_⟩
  · funext k; simp only [Scales.addRes, hY, hZ]
  · simp only [Scales.addV2, h1, hS]

/-- Monotonicity of `addGauss`: for `0 ≤ s ≤ h`, `0 ≤ w`, `sw ≤ a` and `2a < 1`,
`(1 - 2sw)^{-1/2}exp{sm²/(1 - 2sw)} ≤ (1 - 2a)^{-1/2}exp{hm²/(1 - 2a)}`. -/
lemma addGauss_le {s w m a h : ℝ} (hs : 0 ≤ s) (_hw : 0 ≤ w) (hsw : s * w ≤ a) (ha : 2 * a < 1)
    (hsh : s ≤ h) :
    addGauss s w m ≤ Real.exp (h * m ^ 2 / (1 - 2 * a)) / √(1 - 2 * a) := by
  unfold addGauss
  have h1 : 0 < 1 - 2 * a := by linarith
  have h2 : 1 - 2 * a ≤ 1 - 2 * s * w := by nlinarith
  have h3 : 0 < 1 - 2 * s * w := lt_of_lt_of_le h1 h2
  have hm := sq_nonneg m
  have e1 : s * m ^ 2 / (1 - 2 * s * w) ≤ h * m ^ 2 / (1 - 2 * a) := by
    calc s * m ^ 2 / (1 - 2 * s * w) ≤ h * m ^ 2 / (1 - 2 * s * w) := by gcongr
      _ ≤ h * m ^ 2 / (1 - 2 * a) := by
          apply div_le_div_of_nonneg_left (by nlinarith) h1 h2
  have e2 : √(1 - 2 * a) ≤ √(1 - 2 * s * w) := Real.sqrt_le_sqrt h2
  have e3 : 0 < √(1 - 2 * a) := Real.sqrt_pos.2 h1
  calc Real.exp (s * m ^ 2 / (1 - 2 * s * w)) / √(1 - 2 * s * w)
      ≤ Real.exp (h * m ^ 2 / (1 - 2 * a)) / √(1 - 2 * s * w) := by
        gcongr
    _ ≤ Real.exp (h * m ^ 2 / (1 - 2 * a)) / √(1 - 2 * a) := by
        gcongr

/-- On `𝓕`, `α²gᵢ + d̂` is at least the denominator `D(gᵢ)` of the ratio in `φ^G`. -/
lemma addDen_ge' {D : Data n (P.p n)} {b : (P.θ n).supp → ℝ}
    (hF : P.addF s κ B ε₀ r n D b) (g : ℝ) :
    P.gainDen s κ B ε₀ r CF n g ≤ s.α ^ 2 * g + P.addDh s κ B ε₀ r CF n D b := by
  have hT := addT_lamG (P := P) (s := s) κ B ε₀ r CF n
  have h2 := hF.1
  have hω := s.ω_pos
  unfold addDh gainDen
  unfold lamG at hT
  nlinarith

/-- The ratio in `φ^G` at `g` splits as `a + h(1 + αω‖β⋆‖²)g` with `a = αωt/D(g)` and
`h = α²/(v₀D(g))`. -/
lemma addRatio_split (g : ℝ) (hD : P.gainDen s κ B ε₀ r CF n g ≠ 0) :
    s.α * s.ω * P.addT s κ B ε₀ r n / P.gainDen s κ B ε₀ r CF n g +
      s.α ^ 2 / (P.vZero s κ B ε₀ r n * P.gainDen s κ B ε₀ r CF n g) *
        ((1 + s.α * s.ω * sqNorm (s.betaStar (P.θ n))) * g) =
      P.gainRatio s κ B ε₀ r CF n g := by
  have hv : P.vZero s κ B ε₀ r n ≠ 0 := by
    have : 1 ≤ P.vZero s κ B ε₀ r n := le_max_left _ _
    linarith
  unfold gainRatio addT
  field_simp

end Problem

end BayesEIVR
