import BayesEIVR.AppG.GordonAux1
import BayesEIVR.AppG.GordonAux2
import BayesEIVR.AppG.GordonAux3
import BayesEIVR.AppG.GordonAux4

/-!
# Gordon's bounds on the expected extreme singular values of a Gaussian matrix

Reference: Vershynin (2012), *Introduction to the non-asymptotic analysis of random matrices*,
Theorem 5.32; Gordon (1985), *Some inequalities for Gaussian processes and applications*, Israel J.
Math. 50, 265–289. Cited in `main.tex` at Lemma `appG:lem:norms`.

Let `A` be a `P × d` matrix with independent `N(0, 1)` entries, either under `stdGaussMatrix P d`
on `Fin P → Fin d → ℝ` (definitionally `Matrix (Fin P) (Fin d) ℝ`, matching `noiseLaw`) or under
the flat product `stdGauss (Fin P × Fin d) = Measure.pi fun _ : Fin P × Fin d ↦ gaussianReal 0 1`.
With `singMax A = sup_{‖u‖ = 1} ‖A u‖ = opNormRect A` and
`singMin A = inf_{‖u‖ = 1} ‖A u‖ = √(lamMin (Aᵀ * A))`:

- `gordon_expected_singMax`: `E[singMax A] ≤ √P + √d` for all `P, d : ℕ` (via the sharpened
  bound `gordon_expected_singMax_le_gaussNormMean`: `E[singMax A] ≤ a_P + a_d`).
- `gordon_expected_singMin`: `√P - √d ≤ E[singMin A]` for all `P, d : ℕ` with `0 < d` (via
  `gordon_expected_singMin_ge_gaussNormMean`: `a_P - a_d ≤ E[singMin A]`, and monotonicity of
  `k ↦ √k - a_k` from `GordonAux3`). Note: `0 < d` is required for the `singMin` bound because for
  `d = 0` the unit sphere in `ℝ⁰` is empty and Lean's real `iInf` over an empty index is `0`,
  whereas `√P - √0 = √P > 0` for `P ≥ 1`.
- Corollaries `gordon_expected_singMax_prod`, `gordon_expected_singMin_prod`,
  `gordon_expected_opNormRect`, and `gordon_expected_sqrt_lamMin` state the same bounds under the
  flat product law over `Fin P × Fin d` and in terms of `opNormRect` and `lamMin`.

Supporting results proved in helper modules:
- `GordonAux1`: `stein_oneDim`, `stein_stdGauss`, `stein_linear`, `gaussian_interp_continuousOn`,
  `gaussian_interp_hasDerivAt`, `gaussian_interp_le_of_hess_row_sum_zero`.
- `GordonAux2`: `gordon_minmax`, `gordon_minmax_of_expect_sq`, `sudakov_fernique`,
  `sudakov_fernique_of_expect_sq`.
- `GordonAux3`: `gaussNormMean_le_sqrt`, `gaussNormMean_eq_gamma`, `gaussNormMean_mul_succ`,
  `gaussNormMean_sq_le_rat`, `sqrt_sub_gaussNormMean_succ_le`, `gaussNormMean_sub_ge`.
- `GordonAux4`: `singMax_eq_opNormRect`, `singMax_eq_sqrt_lamMax`, `singMin_eq_sqrt_lamMin`,
  increment comparisons, and `ε`-net reductions.
-/

open MeasureTheory ProbabilityTheory Real Set Matrix

namespace BayesEIVR.Gordon

section Helpers

private lemma integral_netMax_X {P d : ℕ} (U : Finset (Fin d → ℝ)) (V : Finset (Fin P → ℝ))
    [Nonempty ↥U] [Nonempty ↥V] :
    ∫ A, finMax (fun p : ↥U × ↥V ↦ p.2.1 ⬝ᵥ (Matrix.of A *ᵥ p.1.1)) ∂stdGaussMatrix P d =
      ∫ ξ, finMax (matX U V *ᵥ ξ) ∂stdGauss (Fin P × Fin d) := by
  have hmp := measurePreserving_curry_matrix P d
  rw [← hmp.map_eq, integral_map_equiv]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  exact congrArg finMax (funext fun p ↦ (matX_mulVec_apply U V ξ p).symm)

private lemma integral_netMinMax_X {P d : ℕ} (U : Finset (Fin d → ℝ)) (V : Finset (Fin P → ℝ))
    [Nonempty ↥U] [Nonempty ↥V] :
    ∫ A, finMinMax (fun p : ↥U × ↥V ↦ p.2.1 ⬝ᵥ (Matrix.of A *ᵥ p.1.1)) ∂stdGaussMatrix P d =
      ∫ ξ, finMinMax (matX U V *ᵥ ξ) ∂stdGauss (Fin P × Fin d) := by
  have hmp := measurePreserving_curry_matrix P d
  rw [← hmp.map_eq, integral_map_equiv]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  exact congrArg finMinMax (funext fun p ↦ (matX_mulVec_apply U V ξ p).symm)

private lemma integral_netMax_Y_le {P d : ℕ} (U : Finset (Fin d → ℝ)) (V : Finset (Fin P → ℝ))
    [Nonempty ↥U] [Nonempty ↥V] (hU : ∀ u ∈ U, sqNorm u = 1) (hV : ∀ v ∈ V, sqNorm v = 1) :
    ∫ η, finMax (matY U V *ᵥ η) ∂stdGauss (Fin d ⊕ Fin P) ≤
      gaussNormMean P + gaussNormMean d := by
  have hmp := measurePreserving_sum_stdGauss (Fin d) (Fin P)
  set μ := (stdGauss (Fin d)).prod (stdGauss (Fin P))
  have hrew : ∫ η, finMax (matY U V *ᵥ η) ∂stdGauss (Fin d ⊕ Fin P) =
      ∫ q, finMax (fun p : ↥U × ↥V ↦ q.1 ⬝ᵥ p.1.1 + q.2 ⬝ᵥ p.2.1) ∂μ := by
    rw [← hmp.map_eq, integral_map_equiv]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    exact congrArg finMax (funext fun p ↦ matY_mulVec_apply U V η p)
  rw [hrew]
  have hintL : Integrable (fun q : (Fin d → ℝ) × (Fin P → ℝ) ↦
      finMax (fun p : ↥U × ↥V ↦ q.1 ⬝ᵥ p.1.1 + q.2 ⬝ᵥ p.2.1)) μ := by
    have h1 := integrable_finMax_mulVec (matY U V)
    rw [← hmp.map_eq, integrable_map_equiv]
    exact h1.congr (ae_of_all _ fun η ↦ congrArg finMax (funext fun p ↦ matY_mulVec_apply U V η p))
  have hIg : Integrable (fun q : (Fin d → ℝ) × (Fin P → ℝ) ↦ √(sqNorm q.1)) μ :=
    integrable_sqrt_sqNorm_stdGauss.comp_fst (stdGauss (Fin P))
  have hIh : Integrable (fun q : (Fin d → ℝ) × (Fin P → ℝ) ↦ √(sqNorm q.2)) μ :=
    integrable_sqrt_sqNorm_stdGauss.comp_snd (stdGauss (Fin d))
  have hmono : ∫ q, finMax (fun p : ↥U × ↥V ↦ q.1 ⬝ᵥ p.1.1 + q.2 ⬝ᵥ p.2.1) ∂μ ≤
      ∫ q, (√(sqNorm q.1) + √(sqNorm q.2)) ∂μ :=
    integral_mono hintL (hIg.add hIh) fun q ↦ net_Y_max_le hU hV q.1 q.2
  rw [integral_add hIg hIh, integral_fun_fst (fun g ↦ √(sqNorm g)),
    integral_fun_snd (fun h ↦ √(sqNorm h))] at hmono
  simp only [probReal_univ, one_smul] at hmono
  change _ ≤ gaussNormMean d + gaussNormMean P at hmono
  linarith

private lemma integral_netMinMax_Y_ge {P d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (U : Finset (Fin d → ℝ)) (V : Finset (Fin P → ℝ)) [Nonempty ↥U] [Nonempty ↥V]
    (hU : ∀ u ∈ U, sqNorm u = 1) (hV : IsNet ε V) :
    (1 - ε) * gaussNormMean P - gaussNormMean d ≤
      ∫ η, finMinMax (matY U V *ᵥ η) ∂stdGauss (Fin d ⊕ Fin P) := by
  have hmp := measurePreserving_sum_stdGauss (Fin d) (Fin P)
  set μ := (stdGauss (Fin d)).prod (stdGauss (Fin P))
  have hrew : ∫ η, finMinMax (matY U V *ᵥ η) ∂stdGauss (Fin d ⊕ Fin P) =
      ∫ q, finMinMax (fun p : ↥U × ↥V ↦ q.1 ⬝ᵥ p.1.1 + q.2 ⬝ᵥ p.2.1) ∂μ := by
    rw [← hmp.map_eq, integral_map_equiv]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    exact congrArg finMinMax (funext fun p ↦ matY_mulVec_apply U V η p)
  rw [hrew]
  have hintR : Integrable (fun q : (Fin d → ℝ) × (Fin P → ℝ) ↦
      finMinMax (fun p : ↥U × ↥V ↦ q.1 ⬝ᵥ p.1.1 + q.2 ⬝ᵥ p.2.1)) μ := by
    have h1 := integrable_finMinMax_mulVec (matY U V)
    rw [← hmp.map_eq, integrable_map_equiv]
    have heq : (fun η : Fin d ⊕ Fin P → ℝ ↦
        ((fun q : (Fin d → ℝ) × (Fin P → ℝ) ↦
          finMinMax (fun p : ↥U × ↥V ↦ q.1 ⬝ᵥ p.1.1 + q.2 ⬝ᵥ p.2.1)) ∘
          MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin P ↦ ℝ)) η) =
        fun η ↦ finMinMax (matY U V *ᵥ η) := by
      ext η
      dsimp only [Function.comp_apply]
      have harg : (fun p : ↥U × ↥V ↦
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin P ↦ ℝ) η).1 ⬝ᵥ p.1.1 +
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin P ↦ ℝ) η).2 ⬝ᵥ p.2.1) =
          matY U V *ᵥ η := funext fun p ↦ (matY_mulVec_apply U V η p).symm
      rw [harg]
    change Integrable (fun η ↦ ((fun q : (Fin d → ℝ) × (Fin P → ℝ) ↦
        finMinMax (fun p : ↥U × ↥V ↦ q.1 ⬝ᵥ p.1.1 + q.2 ⬝ᵥ p.2.1)) ∘
        MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin P ↦ ℝ)) η) _
    rw [heq]
    exact h1
  have hIg : Integrable (fun q : (Fin d → ℝ) × (Fin P → ℝ) ↦ √(sqNorm q.1)) μ :=
    integrable_sqrt_sqNorm_stdGauss.comp_fst (stdGauss (Fin P))
  have hIh : Integrable (fun q : (Fin d → ℝ) × (Fin P → ℝ) ↦ (1 - ε) * √(sqNorm q.2)) μ :=
    (integrable_sqrt_sqNorm_stdGauss.comp_snd (stdGauss (Fin d))).const_mul (1 - ε)
  have hsub : Integrable (fun q : (Fin d → ℝ) × (Fin P → ℝ) ↦
      (1 - ε) * √(sqNorm q.2) - √(sqNorm q.1)) μ :=
    (hIh.sub hIg).congr (ae_of_all _ fun _ ↦ rfl)
  have hmono : ∫ q, ((1 - ε) * √(sqNorm q.2) - √(sqNorm q.1)) ∂μ ≤
      ∫ q, finMinMax (fun p : ↥U × ↥V ↦ q.1 ⬝ᵥ p.1.1 + q.2 ⬝ᵥ p.2.1) ∂μ :=
    integral_mono hsub hintR fun q ↦ net_Y_minMax_ge hε hU hV q.1 q.2
  rw [integral_sub hIh hIg, integral_const_mul, integral_fun_snd (fun h ↦ √(sqNorm h)),
    integral_fun_fst (fun g ↦ √(sqNorm g))] at hmono
  simp only [probReal_univ, one_smul] at hmono
  exact hmono

end Helpers

/-! ### Main theorems (Vershynin 2012, Theorem 5.32) -/

/-- Gordon's upper bound in terms of the Gaussian norm means `a_P, a_d`:
for a `P × d` standard Gaussian matrix `A`, `E[‖A‖_op] ≤ E‖N(0, I_P)‖ + E‖N(0, I_d)‖`.

Reference: Vershynin (2012), Theorem 5.32; Gordon (1985).

Status: proved. -/
theorem gordon_expected_singMax_le_gaussNormMean (P d : ℕ) :
    ∫ A, singMax (Matrix.of A) ∂stdGaussMatrix P d ≤ gaussNormMean P + gaussNormMean d := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp only [singMax_zero_left, integral_zero]
    exact add_nonneg (gaussNormMean_nonneg 0) (gaussNormMean_nonneg d)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [singMax_zero_right, integral_zero]
    exact add_nonneg (gaussNormMean_nonneg P) (gaussNormMean_nonneg 0)
  have : Nonempty (Fin P) := ⟨⟨0, hP⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set Emax := ∫ A, singMax (Matrix.of A) ∂stdGaussMatrix P d
  have hEmax0 : 0 ≤ Emax := integral_nonneg fun A ↦ singMax_nonneg (Matrix.of A)
  have hstep : ∀ ε : ℝ, 0 < ε → (1 - 2 * ε) * Emax ≤ gaussNormMean P + gaussNormMean d := by
    intro ε hε
    obtain ⟨U, hU, -⟩ := exists_net (ι := Fin d) hε
    obtain ⟨V, hV, -⟩ := exists_net (ι := Fin P) hε
    have : Nonempty ↥U := hU.nonempty.coe_sort
    have : Nonempty ↥V := hV.nonempty.coe_sort
    have hintR : Integrable (fun A : Fin P → Fin d → ℝ ↦
        finMax (fun p : ↥U × ↥V ↦ p.2.1 ⬝ᵥ (Matrix.of A *ᵥ p.1.1))) (stdGaussMatrix P d) := by
      have hmp := measurePreserving_curry_matrix P d
      rw [← hmp.map_eq, integrable_map_equiv]
      exact (integrable_finMax_mulVec (matX U V)).congr
        (ae_of_all _ fun ξ ↦ congrArg finMax (funext fun p ↦ matX_mulVec_apply U V ξ p))
    have h1 : (1 - 2 * ε) * Emax ≤
        ∫ A, finMax (fun p : ↥U × ↥V ↦ p.2.1 ⬝ᵥ (Matrix.of A *ᵥ p.1.1)) ∂stdGaussMatrix P d := by
      rw [← integral_const_mul]
      exact integral_mono ((integrable_singMax P d).const_mul _) hintR
        fun A ↦ one_sub_two_mul_singMax_le_net hP hd hε hU hV (Matrix.of A)
    have h2 : ∫ ξ, finMax (matX U V *ᵥ ξ) ∂stdGauss (Fin P × Fin d) ≤
        ∫ η, finMax (matY U V *ᵥ η) ∂stdGauss (Fin d ⊕ Fin P) :=
      sudakov_fernique (matX U V) (matY U V) (sqNorm_matX_sub_le_matY_sub U V hU.1 hV.1)
    have h3 := integral_netMax_Y_le U V hU.1 hV.1
    rw [integral_netMax_X U V] at h1
    linarith
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hε : 0 < δ / (2 * (Emax + 1)) := by positivity
  have h := hstep (δ / (2 * (Emax + 1))) hε
  have hmul : 2 * (δ / (2 * (Emax + 1))) * Emax ≤ δ := by
    have hne : Emax + 1 ≠ 0 := by linarith
    have heq : 2 * (δ / (2 * (Emax + 1))) * Emax = δ * (Emax / (Emax + 1)) := by field_simp
    rw [heq]
    exact mul_le_of_le_one_right hδ.le ((div_le_one (by positivity)).2 (by linarith))
  linarith

/-- **Gordon's upper bound on the expected largest singular value** [Vershynin 2012, Theorem 5.32]:
for a `P × d` matrix `A` with independent `N(0, 1)` entries, `E[‖A‖_op] ≤ √P + √d`.

Status: proved. -/
theorem gordon_expected_singMax (P d : ℕ) :
    ∫ A, singMax (Matrix.of A) ∂stdGaussMatrix P d ≤ √(P : ℝ) + √(d : ℝ) :=
  (gordon_expected_singMax_le_gaussNormMean P d).trans
    (add_le_add (gaussNormMean_le_sqrt P) (gaussNormMean_le_sqrt d))

/-- Gordon's lower bound in terms of the Gaussian norm means `a_P, a_d`:
for `P ≥ 1` and `d ≥ 1`, `E‖N(0, I_P)‖ - E‖N(0, I_d)‖ ≤ E[s_min(A)]`.

Reference: Vershynin (2012), Theorem 5.32; Gordon (1985).

Status: proved. -/
theorem gordon_expected_singMin_ge_gaussNormMean (P d : ℕ) (hP : 0 < P) (hd : 0 < d) :
    gaussNormMean P - gaussNormMean d ≤
      ∫ A, singMin (Matrix.of A) ∂stdGaussMatrix P d := by
  have : Nonempty (Fin P) := ⟨⟨0, hP⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set Emax := ∫ A, singMax (Matrix.of A) ∂stdGaussMatrix P d
  set Emin := ∫ A, singMin (Matrix.of A) ∂stdGaussMatrix P d
  have hEmax0 : 0 ≤ Emax := integral_nonneg fun A ↦ singMax_nonneg (Matrix.of A)
  have haP0 : 0 ≤ gaussNormMean P := gaussNormMean_nonneg P
  have hstep : ∀ ε : ℝ, 0 < ε →
      gaussNormMean P - gaussNormMean d ≤ Emin + ε * (gaussNormMean P + Emax) := by
    intro ε hε
    obtain ⟨U, hU, -⟩ := exists_net (ι := Fin d) hε
    obtain ⟨V, hV, -⟩ := exists_net (ι := Fin P) hε
    have : Nonempty ↥U := hU.nonempty.coe_sort
    have : Nonempty ↥V := hV.nonempty.coe_sort
    have hintL : Integrable (fun A : Fin P → Fin d → ℝ ↦
        finMinMax (fun p : ↥U × ↥V ↦ p.2.1 ⬝ᵥ (Matrix.of A *ᵥ p.1.1))) (stdGaussMatrix P d) := by
      have hmp := measurePreserving_curry_matrix P d
      rw [← hmp.map_eq, integrable_map_equiv]
      have heq : (fun ξ : Fin P × Fin d → ℝ ↦
          ((fun A : Fin P → Fin d → ℝ ↦
            finMinMax (fun p : ↥U × ↥V ↦ p.2.1 ⬝ᵥ (Matrix.of A *ᵥ p.1.1))) ∘
            curryMeasurableEquiv (Fin P) (Fin d)) ξ) =
          fun ξ ↦ finMinMax (matX U V *ᵥ ξ) := by
        ext ξ
        dsimp only [Function.comp_apply]
        have harg : (fun p : ↥U × ↥V ↦
            p.2.1 ⬝ᵥ (Matrix.of (curryMeasurableEquiv (Fin P) (Fin d) ξ) *ᵥ p.1.1)) =
            matX U V *ᵥ ξ := funext fun p ↦ (matX_mulVec_apply U V ξ p).symm
        rw [harg]
      change Integrable (fun ξ ↦ ((fun A : Fin P → Fin d → ℝ ↦
          finMinMax (fun p : ↥U × ↥V ↦ p.2.1 ⬝ᵥ (Matrix.of A *ᵥ p.1.1))) ∘
          curryMeasurableEquiv (Fin P) (Fin d)) ξ) _
      rw [heq]
      exact integrable_finMinMax_mulVec (matX U V)
    have hsubL : Integrable (fun A : Fin P → Fin d → ℝ ↦
        finMinMax (fun p : ↥U × ↥V ↦ p.2.1 ⬝ᵥ (Matrix.of A *ᵥ p.1.1)) -
          ε * singMax (Matrix.of A)) (stdGaussMatrix P d) :=
      (hintL.sub ((integrable_singMax P d).const_mul ε)).congr (ae_of_all _ fun _ ↦ rfl)
    have h1 : ∫ A, finMinMax (fun p : ↥U × ↥V ↦ p.2.1 ⬝ᵥ (Matrix.of A *ᵥ p.1.1))
        ∂stdGaussMatrix P d - ε * Emax ≤ Emin := by
      have hm := integral_mono hsubL (integrable_singMin P d)
        fun A ↦ net_sub_eps_mul_singMax_le_singMin hd hε hU hV (Matrix.of A)
      rwa [integral_sub hintL ((integrable_singMax P d).const_mul ε), integral_const_mul] at hm
    have h2 : ∫ η, finMinMax (matY U V *ᵥ η) ∂stdGauss (Fin d ⊕ Fin P) ≤
        ∫ ξ, finMinMax (matX U V *ᵥ ξ) ∂stdGauss (Fin P × Fin d) :=
      gordon_minmax (matX U V) (matY U V)
        (fun u v v' ↦ (sqNorm_matX_sub_eq_matY_sub_same U V hU.1 hV.1 u v v').ge)
        (fun u u' v v' _ ↦ sqNorm_matX_sub_le_matY_sub U V hU.1 hV.1 (u, v) (u', v'))
    have h3 := integral_netMinMax_Y_ge hε U V hU.1 hV
    rw [integral_netMinMax_X U V] at h1
    linarith
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set K := gaussNormMean P + Emax + 1
  have hK : 0 < K := by linarith
  have hε : 0 < δ / K := div_pos hδ hK
  have h := hstep (δ / K) hε
  have hmul : δ / K * (gaussNormMean P + Emax) ≤ δ := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hK).2 (by nlinarith)
  linarith

/-- **Gordon's lower bound on the expected smallest singular value** [Vershynin 2012, Theorem 5.32]:
for a `P × d` matrix `A` with independent `N(0, 1)` entries and `0 < d`,
`√P - √d ≤ E[s_min(A)]` (for `P < d`, the right-hand side is nonnegative while `√P - √d < 0`;
for `P ≥ d ≥ 1`, this combines `gordon_expected_singMin_ge_gaussNormMean` with monotonicity of
`k ↦ √k - a_k`).

Status: proved. -/
theorem gordon_expected_singMin (P d : ℕ) (hd : 0 < d) :
    √(P : ℝ) - √(d : ℝ) ≤ ∫ A, singMin (Matrix.of A) ∂stdGaussMatrix P d := by
  rcases lt_or_ge P d with hlt | hge
  · have hnonneg : 0 ≤ ∫ A, singMin (Matrix.of A) ∂stdGaussMatrix P d :=
      integral_nonneg fun A ↦ singMin_nonneg (Matrix.of A)
    have hle : √(P : ℝ) ≤ √(d : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.2 hlt.le)
    linarith
  · have hP : 0 < P := lt_of_lt_of_le hd hge
    exact (gaussNormMean_sub_ge hd hge).trans (gordon_expected_singMin_ge_gaussNormMean P d hP hd)

/-! ### Corollaries: flat product law over `Fin P × Fin d`, `opNormRect`, and `lamMin` -/

/-- Gordon's upper bound under the flat product law `Measure.pi fun _ : Fin P × Fin d ↦ N(0, 1)`.

Reference: Vershynin (2012), Theorem 5.32.

Status: proved. -/
theorem gordon_expected_singMax_prod (P d : ℕ) :
    ∫ A, singMax (Matrix.of (Function.curry A))
        ∂(Measure.pi fun _ : Fin P × Fin d ↦ gaussianReal 0 1) ≤ √(P : ℝ) + √(d : ℝ) := by
  have hmp := measurePreserving_curry_matrix P d
  have h := gordon_expected_singMax P d
  rw [← hmp.map_eq, integral_map_equiv] at h
  exact h

/-- Gordon's lower bound under the flat product law `Measure.pi fun _ : Fin P × Fin d ↦ N(0, 1)`.

Reference: Vershynin (2012), Theorem 5.32.

Status: proved. -/
theorem gordon_expected_singMin_prod (P d : ℕ) (hd : 0 < d) :
    √(P : ℝ) - √(d : ℝ) ≤
      ∫ A, singMin (Matrix.of (Function.curry A))
        ∂(Measure.pi fun _ : Fin P × Fin d ↦ gaussianReal 0 1) := by
  have hmp := measurePreserving_curry_matrix P d
  have h := gordon_expected_singMin P d hd
  rw [← hmp.map_eq, integral_map_equiv] at h
  exact h

/-- Gordon's upper bound stated in terms of `BayesEIVR.opNormRect` (Lemma `appG:lem:norms`).

Reference: Vershynin (2012), Theorem 5.32.

Status: proved. -/
theorem gordon_expected_opNormRect (P d : ℕ) :
    ∫ A, opNormRect (Matrix.of A) ∂stdGaussMatrix P d ≤ √(P : ℝ) + √(d : ℝ) := by
  simp_rw [← singMax_eq_opNormRect]
  exact gordon_expected_singMax P d

/-- Gordon's lower bound stated in terms of `√(lamMin (Aᵀ * A))` (Lemma `appG:lem:norms`).

Reference: Vershynin (2012), Theorem 5.32.

Status: proved. -/
theorem gordon_expected_sqrt_lamMin (P d : ℕ) (hd : 0 < d) :
    √(P : ℝ) - √(d : ℝ) ≤
      ∫ A, √(lamMin ((Matrix.of A)ᵀ * Matrix.of A)) ∂stdGaussMatrix P d := by
  simp_rw [← singMin_eq_sqrt_lamMin hd]
  exact gordon_expected_singMin P d hd

end BayesEIVR.Gordon
