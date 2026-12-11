import BayesEIVR.AppG.GordonAux1

/-!
# Smooth min-max, Gordon's min-max inequality, and Sudakov–Fernique

Reference: Gordon (1985), *Some inequalities for Gaussian processes and applications*, Israel J.
Math. 50, 265–289; Vershynin (2012), Theorem 5.31; Vershynin (2018), Theorems 7.2.11 and 7.2.12
(Sudakov–Fernique and Gordon's min-max comparison inequalities).

For nonempty finite index types `α, γ` and inverse temperature `β > 0`, we approximate
`finMinMax x = min_{u ∈ α} max_{v ∈ γ} x (u, v)` by the smooth function
`smoothMinMax β x = -(1 / β) * log (∑ u, (∑ v, exp (β * x (u, v)))⁻¹)`.
Its gradient has entries in `[0, 1]`, its Hessian is symmetric with zero row sums and bounded
entries, nonpositive on distinct pairs within the same `u`-fibre (`u = u', v ≠ v'`) and
nonnegative across distinct fibres (`u ≠ u'`). Applying Gaussian interpolation (`GordonAux1`) and
sending `β → ∞` proves Gordon's min-max inequality (`gordon_minmax`), and taking `α = PUnit` gives
the Sudakov–Fernique inequality (`sudakov_fernique`).
-/

open MeasureTheory ProbabilityTheory Real Set Matrix

namespace BayesEIVR.Gordon

/-! ### Finite maxima and min-max -/

/-- The maximum of a real function on a nonempty finite type. -/
def finMax {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

/-- The minimum of a real function on a nonempty finite type. -/
def finMin {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty x

/-- The finite min-max `min_{u : α} max_{v : γ} x (u, v)`. -/
def finMinMax {α γ : Type*} [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ]
    (x : α × γ → ℝ) : ℝ :=
  finMin fun u : α ↦ finMax fun v : γ ↦ x (u, v)

lemma le_finMax {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (i : ι) : x i ≤ finMax x :=
  Finset.le_sup' x (Finset.mem_univ i)

lemma finMax_le {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} {c : ℝ}
    (h : ∀ i, x i ≤ c) : finMax x ≤ c :=
  Finset.sup'_le _ _ fun i _ ↦ h i

lemma finMin_le {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (i : ι) : finMin x ≤ x i :=
  Finset.inf'_le x (Finset.mem_univ i)

lemma le_finMin {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} {c : ℝ}
    (h : ∀ i, c ≤ x i) : c ≤ finMin x :=
  Finset.le_inf' _ _ fun i _ ↦ h i

lemma continuous_finMax {ι : Type*} [Fintype ι] [Nonempty ι] :
    Continuous (finMax : (ι → ℝ) → ℝ) := by
  classical
  have : ∀ (s : Finset ι) (hs : s.Nonempty), Continuous (fun x : ι → ℝ ↦ s.sup' hs x) := by
    intro s hs
    refine Finset.Nonempty.cons_induction (fun a ↦ ?_) (fun a t ha ht ih ↦ ?_) hs
    · simpa using continuous_apply a
    · have : (fun x : ι → ℝ ↦ (t.cons a ha).sup' (Finset.cons_nonempty _) x) =
          fun x ↦ max (x a) (t.sup' ht x) := by
        ext x; exact Finset.sup'_cons ht x
      rw [this]
      exact (continuous_apply a).max ih
  exact this Finset.univ Finset.univ_nonempty

lemma continuous_finMin {ι : Type*} [Fintype ι] [Nonempty ι] :
    Continuous (finMin : (ι → ℝ) → ℝ) := by
  classical
  have : ∀ (s : Finset ι) (hs : s.Nonempty), Continuous (fun x : ι → ℝ ↦ s.inf' hs x) := by
    intro s hs
    refine Finset.Nonempty.cons_induction (fun a ↦ ?_) (fun a t ha ht ih ↦ ?_) hs
    · simpa using continuous_apply a
    · have : (fun x : ι → ℝ ↦ (t.cons a ha).inf' (Finset.cons_nonempty _) x) =
          fun x ↦ min (x a) (t.inf' ht x) := by
        ext x; exact Finset.inf'_cons ht x
      rw [this]
      exact (continuous_apply a).min ih
  exact this Finset.univ Finset.univ_nonempty

lemma continuous_finMinMax {α γ : Type*} [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ] :
    Continuous (finMinMax : (α × γ → ℝ) → ℝ) := by
  refine continuous_finMin.comp (continuous_pi fun u ↦ ?_)
  exact continuous_finMax.comp (continuous_pi fun v ↦ continuous_apply (u, v))

lemma abs_finMax_le_sum_abs {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    |finMax x| ≤ ∑ i, |x i| := by
  have hbound : ∀ i : ι, |x i| ≤ ∑ j, |x j| := fun i ↦
    Finset.single_le_sum (f := fun j ↦ |x j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  refine abs_le.2 ⟨?_, finMax_le fun i ↦ (le_abs_self _).trans (hbound i)⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (neg_le_of_abs_le (hbound i₀)).trans (le_finMax x i₀)

lemma abs_finMinMax_le_sum_abs {α γ : Type*} [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ]
    (x : α × γ → ℝ) : |finMinMax x| ≤ ∑ p, |x p| := by
  have hbound : ∀ p : α × γ, |x p| ≤ ∑ q, |x q| := fun p ↦
    Finset.single_le_sum (f := fun q ↦ |x q|) (fun q _ ↦ abs_nonneg _) (Finset.mem_univ p)
  refine abs_le.2 ⟨le_finMin fun u ↦ ?_, ?_⟩
  · obtain ⟨v₀⟩ := ‹Nonempty γ›
    exact (neg_le_of_abs_le (hbound (u, v₀))).trans (le_finMax (fun v ↦ x (u, v)) v₀)
  · obtain ⟨u₀⟩ := ‹Nonempty α›
    exact (finMin_le _ u₀).trans (finMax_le fun v ↦ (le_abs_self _).trans (hbound (u₀, v)))

lemma integrable_finMinMax_mulVec {α γ κ : Type*} [Fintype α] [Nonempty α] [Fintype γ]
    [Nonempty γ] [Fintype κ] (A : Matrix (α × γ) κ ℝ) :
    Integrable (fun ξ : κ → ℝ ↦ finMinMax (A *ᵥ ξ)) (stdGauss κ) := by
  have hA : Continuous (fun ξ : κ → ℝ ↦ A *ᵥ ξ) :=
    continuous_pi fun p ↦ by simp only [mulVec, dotProduct]; fun_prop
  have hdom : Integrable (fun ξ : κ → ℝ ↦ ∑ p, |(A *ᵥ ξ) p|) (stdGauss κ) :=
    integrable_finsetSum Finset.univ fun p _ ↦ integrable_abs_mulVec_stdGauss A p
  refine Integrable.mono' hdom (continuous_finMinMax.comp hA).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_finMinMax_le_sum_abs _

lemma integrable_finMax_mulVec {γ κ : Type*} [Fintype γ] [Nonempty γ] [Fintype κ]
    (A : Matrix γ κ ℝ) :
    Integrable (fun ξ : κ → ℝ ↦ finMax (A *ᵥ ξ)) (stdGauss κ) := by
  have hA : Continuous (fun ξ : κ → ℝ ↦ A *ᵥ ξ) :=
    continuous_pi fun v ↦ by simp only [mulVec, dotProduct]; fun_prop
  have hdom : Integrable (fun ξ : κ → ℝ ↦ ∑ v, |(A *ᵥ ξ) v|) (stdGauss κ) :=
    integrable_finsetSum Finset.univ fun v _ ↦ integrable_abs_mulVec_stdGauss A v
  refine Integrable.mono' hdom (continuous_finMax.comp hA).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_finMax_le_sum_abs _

/-! ### Smooth min-max and its derivatives -/

section SmoothMinMax

variable {α γ : Type*} [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ]

/-- Inner exponential sum `S_u(x) = ∑_{v : γ} exp(β x_{u,v})`. -/
noncomputable def smS (β : ℝ) (x : α × γ → ℝ) (u : α) : ℝ :=
  ∑ v : γ, rexp (β * x (u, v))

/-- Outer inverse sum `T(x) = ∑_{u : α} S_u(x)⁻¹`. -/
noncomputable def smT (β : ℝ) (x : α × γ → ℝ) : ℝ :=
  ∑ u : α, (smS β x u)⁻¹

/-- Smooth approximation to `min_u max_v x_{u,v}` at inverse temperature `β > 0`. -/
noncomputable def smoothMinMax (β : ℝ) (x : α × γ → ℝ) : ℝ :=
  -(1 / β) * Real.log (smT β x)

/-- Inner softmax weight `p_{u,v}(x) = exp(β x_{u,v}) / S_u(x)`. -/
noncomputable def smP (β : ℝ) (x : α × γ → ℝ) (u : α) (v : γ) : ℝ :=
  rexp (β * x (u, v)) / smS β x u

/-- Outer softmin weight `w_u(x) = S_u(x)⁻¹ / T(x)`. -/
noncomputable def smW (β : ℝ) (x : α × γ → ℝ) (u : α) : ℝ :=
  (smS β x u)⁻¹ / smT β x

/-- Gradient of `smoothMinMax β`: `∂_{u,v} F_β(x) = w_u(x) p_{u,v}(x)`. -/
noncomputable def smoothMinMaxGrad (β : ℝ) (x : α × γ → ℝ) (q : α × γ) : ℝ :=
  smW β x q.1 * smP β x q.1 q.2

/-- Hessian of `smoothMinMax β`:
`H_{(u,v),(u',v')} = β w_u w_{u'} p_{u,v} p_{u',v'} - 2β δ_{u,u'} w_u p_{u,v} p_{u,v'}
  + β δ_{u,u'} δ_{v,v'} w_u p_{u,v}`. -/
noncomputable def smoothMinMaxHess [DecidableEq α] [DecidableEq γ] (β : ℝ) (x : α × γ → ℝ)
    (i j : α × γ) : ℝ :=
  β * smW β x i.1 * smW β x j.1 * smP β x i.1 i.2 * smP β x j.1 j.2
    - (if i.1 = j.1 then 2 * β * smW β x i.1 * smP β x i.1 i.2 * smP β x i.1 j.2 else 0)
    + (if i.1 = j.1 ∧ i.2 = j.2 then β * smW β x i.1 * smP β x i.1 i.2 else 0)

omit [Fintype α] [Nonempty α] in
lemma smS_pos (β : ℝ) (x : α × γ → ℝ) (u : α) : 0 < smS β x u :=
  Finset.sum_pos (fun _v _ ↦ Real.exp_pos _) Finset.univ_nonempty

lemma smT_pos (β : ℝ) (x : α × γ → ℝ) : 0 < smT β x :=
  Finset.sum_pos (fun u _ ↦ inv_pos.2 (smS_pos β x u)) Finset.univ_nonempty

omit [Fintype α] [Nonempty α] in
lemma smP_nonneg (β : ℝ) (x : α × γ → ℝ) (u : α) (v : γ) : 0 ≤ smP β x u v :=
  div_nonneg (Real.exp_pos _).le (smS_pos β x u).le

lemma smW_nonneg (β : ℝ) (x : α × γ → ℝ) (u : α) : 0 ≤ smW β x u :=
  div_nonneg (inv_nonneg.2 (smS_pos β x u).le) (smT_pos β x).le

omit [Fintype α] [Nonempty α] in
lemma sum_smP (β : ℝ) (x : α × γ → ℝ) (u : α) : ∑ v : γ, smP β x u v = 1 := by
  simp only [smP, ← Finset.sum_div]
  exact div_self (smS_pos β x u).ne'

lemma sum_smW (β : ℝ) (x : α × γ → ℝ) : ∑ u : α, smW β x u = 1 := by
  simp only [smW, ← Finset.sum_div]
  exact div_self (smT_pos β x).ne'

omit [Fintype α] [Nonempty α] in
lemma smP_le_one (β : ℝ) (x : α × γ → ℝ) (u : α) (v : γ) : smP β x u v ≤ 1 := by
  rw [← sum_smP β x u]
  exact Finset.single_le_sum (f := fun v' ↦ smP β x u v')
    (fun v' _ ↦ smP_nonneg β x u v') (Finset.mem_univ v)

lemma smW_le_one (β : ℝ) (x : α × γ → ℝ) (u : α) : smW β x u ≤ 1 := by
  rw [← sum_smW β x]
  exact Finset.single_le_sum (f := fun u' ↦ smW β x u')
    (fun u' _ ↦ smW_nonneg β x u') (Finset.mem_univ u)

/-- Uniform two-sided approximation error of `smoothMinMax β` relative to `finMinMax`.

Status: proved. -/
theorem smoothMinMax_bounds {β : ℝ} (hβ : 0 < β) (x : α × γ → ℝ) :
    finMinMax x - Real.log (Fintype.card α) / β ≤ smoothMinMax β x ∧
      smoothMinMax β x ≤ finMinMax x + Real.log (Fintype.card γ) / β := by
  set m : α → ℝ := fun u ↦ finMax fun v : γ ↦ x (u, v)
  have hS_lo : ∀ u : α, rexp (β * m u) ≤ smS β x u := by
    intro u
    obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun v : γ ↦ x (u, v))
    have hmem : rexp (β * x (u, v₀)) ≤ smS β x u :=
      Finset.single_le_sum (f := fun v ↦ rexp (β * x (u, v)))
        (fun v _ ↦ (Real.exp_pos _).le) (Finset.mem_univ v₀)
    have hmu : m u = x (u, v₀) := hv₀
    rwa [hmu]
  have hS_hi : ∀ u : α, smS β x u ≤ (Fintype.card γ : ℝ) * rexp (β * m u) := by
    intro u
    calc smS β x u ≤ ∑ _v : γ, rexp (β * m u) :=
          Finset.sum_le_sum fun v _ ↦
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_finMax (fun v' ↦ x (u, v')) v) hβ.le)
      _ = (Fintype.card γ : ℝ) * rexp (β * m u) := by simp
  have hinv_hi : ∀ u : α, (smS β x u)⁻¹ ≤ rexp (-β * m u) := by
    intro u
    rw [neg_mul, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (hS_lo u)
  have hinv_lo : ∀ u : α, (Fintype.card γ : ℝ)⁻¹ * rexp (-β * m u) ≤ (smS β x u)⁻¹ := by
    intro u
    have hγ : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.2 Fintype.card_pos
    rw [neg_mul, Real.exp_neg, ← mul_inv]
    exact inv_anti₀ (smS_pos β x u) (hS_hi u)
  set mm : ℝ := finMinMax x
  have hT_hi : smT β x ≤ (Fintype.card α : ℝ) * rexp (-β * mm) := by
    calc smT β x ≤ ∑ u : α, rexp (-β * m u) := Finset.sum_le_sum fun u _ ↦ hinv_hi u
      _ ≤ ∑ _u : α, rexp (-β * mm) :=
          Finset.sum_le_sum fun u _ ↦ Real.exp_le_exp.2 (by
            have hle : mm ≤ m u := finMin_le m u
            nlinarith)
      _ = (Fintype.card α : ℝ) * rexp (-β * mm) := by simp
  have hT_lo : (Fintype.card γ : ℝ)⁻¹ * rexp (-β * mm) ≤ smT β x := by
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty m
    have hmem : (smS β x u₀)⁻¹ ≤ smT β x :=
      Finset.single_le_sum (f := fun u ↦ (smS β x u)⁻¹)
        (fun u _ ↦ (inv_pos.2 (smS_pos β x u)).le) (Finset.mem_univ u₀)
    have hmm : mm = m u₀ := hu₀
    rw [hmm]
    exact (hinv_lo u₀).trans hmem
  have hα : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hγ : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.2 Fintype.card_pos
  constructor
  · have hlog : Real.log (smT β x) ≤ Real.log (Fintype.card α) - β * mm := by
      calc Real.log (smT β x)
          ≤ Real.log ((Fintype.card α : ℝ) * rexp (-β * mm)) :=
            Real.log_le_log (smT_pos β x) hT_hi
        _ = Real.log (Fintype.card α) + (-β * mm) := by
            rw [Real.log_mul hα.ne' (Real.exp_pos _).ne', Real.log_exp]
        _ = Real.log (Fintype.card α) - β * mm := by ring
    unfold smoothMinMax
    rw [show -(1 / β) * Real.log (smT β x) = -Real.log (smT β x) / β by ring,
      sub_le_iff_le_add, ← add_div, le_div_iff₀ hβ]
    linarith
  · have hlog : -Real.log (Fintype.card γ) - β * mm ≤ Real.log (smT β x) := by
      calc -Real.log (Fintype.card γ) - β * mm
          = Real.log ((Fintype.card γ : ℝ)⁻¹ * rexp (-β * mm)) := by
            rw [Real.log_mul (inv_ne_zero hγ.ne') (Real.exp_pos _).ne',
              Real.log_inv, Real.log_exp]; ring
        _ ≤ Real.log (smT β x) := Real.log_le_log (by positivity) hT_lo
    unfold smoothMinMax
    rw [show -(1 / β) * Real.log (smT β x) = -Real.log (smT β x) / β by ring]
    rw [div_le_iff₀ hβ]
    have hmul : (mm + Real.log (Fintype.card γ) / β) * β = mm * β + Real.log (Fintype.card γ) := by
      field_simp
    linarith

lemma abs_smoothMinMax_le {β : ℝ} (hβ : 0 < β) (x : α × γ → ℝ) :
    |smoothMinMax β x| ≤
      (1 + (Real.log (Fintype.card α) + Real.log (Fintype.card γ)) / β) *
        (1 + ∑ p, |x p|) := by
  obtain ⟨hlo, hhi⟩ := smoothMinMax_bounds hβ x
  have hα : 0 ≤ Real.log (Fintype.card α) :=
    Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  have hγ : 0 ≤ Real.log (Fintype.card γ) :=
    Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  have hsum : 0 ≤ ∑ p : α × γ, |x p| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have habs := abs_finMinMax_le_sum_abs x
  rw [abs_le] at habs ⊢
  have h1 : Real.log (Fintype.card α) / β ≤
      (Real.log (Fintype.card α) + Real.log (Fintype.card γ)) / β :=
    div_le_div_of_nonneg_right (by linarith) hβ.le
  have h2 : Real.log (Fintype.card γ) / β ≤
      (Real.log (Fintype.card α) + Real.log (Fintype.card γ)) / β :=
    div_le_div_of_nonneg_right (by linarith) hβ.le
  have hc0 : 0 ≤ (Real.log (Fintype.card α) + Real.log (Fintype.card γ)) / β := by positivity
  constructor <;> nlinarith

/-! ### Fréchet derivatives of `smoothMinMax` and its gradient -/

omit [Nonempty α] [Nonempty γ] in
private lemma hasFDerivAt_smS [DecidableEq α] (β : ℝ) (x : α × γ → ℝ) (u : α) :
    HasFDerivAt (fun y ↦ smS β y u)
      (dotCLM fun q : α × γ ↦ if q.1 = u then β * rexp (β * x q) else 0) x := by
  have hterm : ∀ v : γ, HasFDerivAt (fun y : α × γ → ℝ ↦ rexp (β * y (u, v)))
      ((β * rexp (β * x (u, v))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α × γ ↦ ℝ) (u, v)) x := by
    intro v
    have hp : HasFDerivAt (fun y : α × γ → ℝ ↦ y (u, v))
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α × γ ↦ ℝ) (u, v)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α × γ ↦ ℝ) (u, v)).hasFDerivAt
    have hmul := hp.const_mul β
    have hexp := hmul.exp
    refine hexp.congr_fderiv ?_
    ext h
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun v _ ↦ hterm v
  refine hsum.congr_fderiv ?_
  ext h
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotCLM_apply, dotProduct, Fintype.sum_prod_type]
  symm
  rw [Finset.sum_eq_single u]
  · simp
  · intro u' _ hu'; simp [hu']
  · simp

omit [Nonempty α] in
private lemma hasFDerivAt_inv_smS [DecidableEq α] (β : ℝ) (x : α × γ → ℝ) (u : α) :
    HasFDerivAt (fun y ↦ (smS β y u)⁻¹)
      (dotCLM fun q : α × γ ↦ if q.1 = u then -(β * (smS β x u)⁻¹ * smP β x u q.2) else 0) x := by
  have h := (hasDerivAt_inv (smS_pos β x u).ne').comp_hasFDerivAt x (hasFDerivAt_smS β x u)
  refine h.congr_fderiv ?_
  ext hvec
  simp only [smul_apply, dotCLM_apply, dotProduct, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs with hq
  · subst hq
    simp only [smP]
    have hne : smS β x q.1 ≠ 0 := (smS_pos β x q.1).ne'
    field_simp
  · ring

private lemma hasFDerivAt_smT (β : ℝ) (x : α × γ → ℝ) :
    HasFDerivAt (smT β)
      (dotCLM fun q : α × γ ↦ -(β * smT β x * smW β x q.1 * smP β x q.1 q.2)) x := by
  classical
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun u _ ↦ hasFDerivAt_inv_smS β x u
  refine hsum.congr_fderiv ?_
  ext hvec
  simp only [FunLike.coe_sum, Finset.sum_apply, dotCLM_apply, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_eq_single q.1]
  · simp only [ite_true, smW]
    have hTne : smT β x ≠ 0 := (smT_pos β x).ne'
    field_simp
  · intro u _ hu; simp [Ne.symm hu]
  · simp

/-- First Fréchet derivative of `smoothMinMax β`.

Status: proved. -/
theorem hasFDerivAt_smoothMinMax {β : ℝ} (hβ : 0 < β) (x : α × γ → ℝ) :
    HasFDerivAt (smoothMinMax β) (dotCLM (smoothMinMaxGrad β x)) x := by
  have hlog := (hasFDerivAt_smT β x).log (smT_pos β x).ne'
  have hmul := hlog.const_mul (-(1 / β))
  refine hmul.congr_fderiv ?_
  ext hvec
  simp only [FunLike.coe_smul, Pi.smul_apply, dotCLM_apply, dotProduct, smul_eq_mul,
    smoothMinMaxGrad]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hTne : smT β x ≠ 0 := (smT_pos β x).ne'
  have hβne : β ≠ 0 := hβ.ne'
  field_simp

omit [Nonempty α] in
private lemma hasFDerivAt_smP [DecidableEq α] [DecidableEq γ] (β : ℝ) (x : α × γ → ℝ)
    (u : α) (v : γ) :
    HasFDerivAt (fun y ↦ smP β y u v)
      (dotCLM fun q : α × γ ↦
        (if q.1 = u ∧ q.2 = v then β * smP β x u v else 0) -
          (if q.1 = u then β * smP β x u v * smP β x u q.2 else 0)) x := by
  have hexp : HasFDerivAt (fun y : α × γ → ℝ ↦ rexp (β * y (u, v)))
      ((β * rexp (β * x (u, v))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α × γ ↦ ℝ) (u, v)) x := by
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α × γ ↦ ℝ) (u, v)).hasFDerivAt
      (x := x)
    refine (hp.const_mul β).exp.congr_fderiv ?_
    ext hvec
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  have hfun : (fun y ↦ smP β y u v) = fun y ↦ rexp (β * y (u, v)) * (smS β y u)⁻¹ := by
    ext y; simp [smP, div_eq_mul_inv]
  rw [hfun]
  have hmul := hexp.mul (hasFDerivAt_inv_smS β x u)
  refine hmul.congr_fderiv ?_
  ext hvec
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, dotCLM_apply, dotProduct,
    smul_eq_mul]
  have hterm1 : (smS β x u)⁻¹ * (β * rexp (β * x (u, v)) * hvec (u, v)) =
      ∑ q : α × γ, (if q.1 = u ∧ q.2 = v then β * smP β x u v else 0) * hvec q := by
    symm
    rw [Finset.sum_eq_single (u, v)]
    · simp only [true_and, ite_true, smP, div_eq_mul_inv]; ring
    · intro q _ hq
      have hne : ¬ (q.1 = u ∧ q.2 = v) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)
      simp [hne]
    · simp
  have hterm2 : rexp (β * x (u, v)) *
      ∑ q : α × γ, (if q.1 = u then -(β * (smS β x u)⁻¹ * smP β x u q.2) else 0) * hvec q =
      -(∑ q : α × γ, (if q.1 = u then β * smP β x u v * smP β x u q.2 else 0) * hvec q) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs
    · simp only [smP, div_eq_mul_inv]; ring
    · ring
  rw [add_comm, hterm1, hterm2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ by ring

private lemma hasFDerivAt_smW [DecidableEq α] (β : ℝ) (x : α × γ → ℝ) (u : α) :
    HasFDerivAt (fun y ↦ smW β y u)
      (dotCLM fun q : α × γ ↦
        β * smW β x u * smW β x q.1 * smP β x q.1 q.2 -
          (if q.1 = u then β * smW β x u * smP β x u q.2 else 0)) x := by
  have hfun : (fun y : α × γ → ℝ ↦ smW β y u) = fun y ↦ (smS β y u)⁻¹ * (smT β y)⁻¹ := by
    ext y; simp [smW, div_eq_mul_inv]
  rw [hfun]
  have hinvT := (hasDerivAt_inv (smT_pos β x).ne').comp_hasFDerivAt x
    (hasFDerivAt_smT (α := α) (γ := γ) β x)
  have hmul := (hasFDerivAt_inv_smS β x u).mul hinvT
  refine hmul.congr_fderiv ?_
  ext hvec
  simp only [add_apply, smul_apply, dotCLM_apply, dotProduct, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hTne : smT β x ≠ 0 := (smT_pos β x).ne'
  split_ifs
  · simp only [smW, Function.comp_apply]; field_simp; ring
  · simp only [smW, Function.comp_apply]; field_simp; ring

/-- Second Fréchet derivative of `smoothMinMax β` (gradient derivative).

Status: proved. -/
theorem hasFDerivAt_smoothMinMaxGrad [DecidableEq α] [DecidableEq γ] (β : ℝ) (i : α × γ)
    (x : α × γ → ℝ) :
    HasFDerivAt (fun y ↦ smoothMinMaxGrad β y i) (dotCLM (smoothMinMaxHess β x i)) x := by
  have hmul := (hasFDerivAt_smW β x i.1).mul (hasFDerivAt_smP β x i.1 i.2)
  refine hmul.congr_fderiv ?_
  ext hvec
  simp only [add_apply, smul_apply, dotCLM_apply, dotProduct, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [smoothMinMaxHess]
  rcases eq_or_ne q.1 i.1 with h1 | h1 <;> rcases eq_or_ne q.2 i.2 with h2 | h2
  · rw [h1, h2]; simp only [and_self, ite_true]; ring
  · rw [h1]; simp only [h2, Ne.symm h2, and_false, ite_true, ite_false]; ring
  · simp only [h1, Ne.symm h1, false_and, ite_false]; ring
  · simp only [h1, Ne.symm h1, false_and, ite_false]; ring

lemma continuous_smoothMinMaxHess [DecidableEq α] [DecidableEq γ] (β : ℝ) (i j : α × γ) :
    Continuous (fun x : α × γ → ℝ ↦ smoothMinMaxHess β x i j) := by
  have hS : ∀ u : α, Continuous (fun x : α × γ → ℝ ↦ smS β x u) := fun u ↦ by
    unfold smS; fun_prop
  have hT : Continuous (fun x : α × γ → ℝ ↦ smT β x) := by
    unfold smT
    have hinv : ∀ u : α, Continuous (fun x : α × γ → ℝ ↦ (smS β x u)⁻¹) :=
      fun u ↦ (hS u).inv₀ fun x ↦ (smS_pos β x u).ne'
    fun_prop
  have hP : ∀ u v, Continuous (fun x : α × γ → ℝ ↦ smP β x u v) := fun u v ↦
    (by fun_prop : Continuous fun x : α × γ → ℝ ↦ rexp (β * x (u, v))).div (hS u)
      fun x ↦ (smS_pos β x u).ne'
  have hW : ∀ u, Continuous (fun x : α × γ → ℝ ↦ smW β x u) := fun u ↦
    ((hS u).inv₀ fun x ↦ (smS_pos β x u).ne').div hT fun x ↦ (smT_pos β x).ne'
  unfold smoothMinMaxHess
  split_ifs <;> fun_prop

lemma abs_smoothMinMaxGrad_le_one (β : ℝ) (x : α × γ → ℝ) (i : α × γ) :
    |smoothMinMaxGrad β x i| ≤ 1 := by
  have hw0 := smW_nonneg β x i.1
  have hp0 := smP_nonneg β x i.1 i.2
  have hw1 := smW_le_one β x i.1
  have hp1 := smP_le_one β x i.1 i.2
  rw [smoothMinMaxGrad, abs_of_nonneg (mul_nonneg hw0 hp0)]
  nlinarith

lemma abs_smoothMinMaxHess_le [DecidableEq α] [DecidableEq γ] {β : ℝ} (hβ : 0 < β)
    (x : α × γ → ℝ) (i j : α × γ) : |smoothMinMaxHess β x i j| ≤ 4 * β := by
  have hw1_0 := smW_nonneg β x i.1
  have hw2_0 := smW_nonneg β x j.1
  have hp1_0 := smP_nonneg β x i.1 i.2
  have hp2_0 := smP_nonneg β x j.1 j.2
  have hp3_0 := smP_nonneg β x i.1 j.2
  have hw1_1 := smW_le_one β x i.1
  have hw2_1 := smW_le_one β x j.1
  have hp1_1 := smP_le_one β x i.1 i.2
  have hp2_1 := smP_le_one β x j.1 j.2
  have hp3_1 := smP_le_one β x i.1 j.2
  have h1 : |β * smW β x i.1 * smW β x j.1 * smP β x i.1 i.2 * smP β x j.1 j.2| ≤ β := by
    rw [abs_of_nonneg (by positivity)]
    have ha : smW β x i.1 * smW β x j.1 ≤ 1 := by nlinarith
    have hb : smP β x i.1 i.2 * smP β x j.1 j.2 ≤ 1 := by nlinarith
    have hc : smW β x i.1 * smW β x j.1 * (smP β x i.1 i.2 * smP β x j.1 j.2) ≤ 1 := by
      nlinarith [mul_nonneg hw1_0 hw2_0, mul_nonneg hp1_0 hp2_0]
    nlinarith
  have h2 : |if i.1 = j.1 then 2 * β * smW β x i.1 * smP β x i.1 i.2 * smP β x i.1 j.2 else 0| ≤
      2 * β := by
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      have ha : smW β x i.1 * smP β x i.1 i.2 ≤ 1 := by nlinarith
      have hb : smW β x i.1 * smP β x i.1 i.2 * smP β x i.1 j.2 ≤ 1 := by nlinarith
      nlinarith
    · rw [abs_zero]; linarith
  have h3 : |if i.1 = j.1 ∧ i.2 = j.2 then β * smW β x i.1 * smP β x i.1 i.2 else 0| ≤ β := by
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      have ha : smW β x i.1 * smP β x i.1 i.2 ≤ 1 := by nlinarith
      nlinarith
    · rw [abs_zero]; linarith
  unfold smoothMinMaxHess
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
  linarith

omit [Nonempty α] [Nonempty γ] in
lemma smoothMinMaxHess_symm [DecidableEq α] [DecidableEq γ] (β : ℝ) (x : α × γ → ℝ)
    (i j : α × γ) : smoothMinMaxHess β x i j = smoothMinMaxHess β x j i := by
  unfold smoothMinMaxHess
  rcases eq_or_ne i.1 j.1 with h1 | h1 <;> rcases eq_or_ne i.2 j.2 with h2 | h2
  · rw [h1, h2]
  · rw [h1]; simp only [h2, Ne.symm h2, and_false, ite_true, ite_false]; ring
  · simp only [h1, Ne.symm h1, false_and, ite_false]; ring
  · simp only [h1, Ne.symm h1, false_and, ite_false]; ring

lemma smoothMinMaxHess_row_sum [DecidableEq α] [DecidableEq γ] (β : ℝ) (x : α × γ → ℝ)
    (i : α × γ) : ∑ j : α × γ, smoothMinMaxHess β x i j = 0 := by
  unfold smoothMinMaxHess
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Fintype.sum_prod_type]
  have h1 : ∑ u : α, ∑ v : γ,
      β * smW β x i.1 * smW β x u * smP β x i.1 i.2 * smP β x u v =
      β * smW β x i.1 * smP β x i.1 i.2 := by
    have hin : ∀ u : α, ∑ v : γ,
        β * smW β x i.1 * smW β x u * smP β x i.1 i.2 * smP β x u v =
        (β * smW β x i.1 * smP β x i.1 i.2) * smW β x u := fun u ↦ by
      rw [← Finset.mul_sum, sum_smP, mul_one]; ring
    simp_rw [hin, ← Finset.mul_sum, sum_smW, mul_one]
  have h2 : ∑ u : α, ∑ v : γ,
      (if i.1 = u then 2 * β * smW β x i.1 * smP β x i.1 i.2 * smP β x i.1 v else 0) =
      2 * β * smW β x i.1 * smP β x i.1 i.2 := by
    rw [Finset.sum_eq_single i.1]
    · simp only [ite_true, ← Finset.mul_sum, sum_smP, mul_one]
    · intro u _ hu; simp [Ne.symm hu]
    · simp
  have h3 : ∑ u : α, ∑ v : γ,
      (if i.1 = u ∧ i.2 = v then β * smW β x i.1 * smP β x i.1 i.2 else 0) =
      β * smW β x i.1 * smP β x i.1 i.2 := by
    rw [Finset.sum_eq_single i.1]
    · rw [Finset.sum_eq_single i.2]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · simp
    · intro u _ hu; simp [Ne.symm hu]
    · simp
  rw [h1, h2, h3]; ring

lemma smoothMinMaxHess_nonneg_of_fst_ne [DecidableEq α] [DecidableEq γ] {β : ℝ} (hβ : 0 < β)
    (x : α × γ → ℝ) {i j : α × γ} (h : i.1 ≠ j.1) : 0 ≤ smoothMinMaxHess β x i j := by
  simp only [smoothMinMaxHess, h, false_and, ite_false, sub_zero, add_zero]
  have := smW_nonneg β x i.1
  have := smW_nonneg β x j.1
  have := smP_nonneg β x i.1 i.2
  have := smP_nonneg β x j.1 j.2
  positivity

lemma smoothMinMaxHess_nonpos_of_fst_eq_snd_ne [DecidableEq α] [DecidableEq γ] {β : ℝ}
    (hβ : 0 < β) (x : α × γ → ℝ) {i j : α × γ} (h1 : i.1 = j.1) (h2 : i.2 ≠ j.2) :
    smoothMinMaxHess β x i j ≤ 0 := by
  simp only [smoothMinMaxHess, h1, h2, and_false, ite_true, ite_false, add_zero]
  have hfact : β * smW β x j.1 * smW β x j.1 * smP β x j.1 i.2 * smP β x j.1 j.2 -
      2 * β * smW β x j.1 * smP β x j.1 i.2 * smP β x j.1 j.2 =
      β * smW β x j.1 * smP β x j.1 i.2 * smP β x j.1 j.2 * (smW β x j.1 - 2) := by ring
  rw [hfact]
  have hpos : 0 ≤ β * smW β x j.1 * smP β x j.1 i.2 * smP β x j.1 j.2 := by
    have := smW_nonneg β x j.1
    have := smP_nonneg β x j.1 i.2
    have := smP_nonneg β x j.1 j.2
    positivity
  have hneg : smW β x j.1 - 2 ≤ 0 := by linarith [smW_le_one β x j.1]
  exact mul_nonpos_of_nonneg_of_nonpos hpos hneg

end SmoothMinMax

/-! ### Gordon's min-max inequality and Sudakov–Fernique -/

/-- **Gordon's min-max comparison inequality** for Gaussian processes `X = A *ᵥ ξ` and
`Y = B *ᵥ η` indexed by `α × γ`: if increments of `X` are at least those of `Y` within each
`u`-fibre and at most those of `Y` across distinct `u`-fibres, then
`E[min_u max_v Y_{u,v}] ≤ E[min_u max_v X_{u,v}]`.

Reference: Gordon (1985); Vershynin (2012), Theorem 5.31; Vershynin (2018), Theorem 7.2.11.

Status: proved. -/
theorem gordon_minmax {α γ κ₁ κ₂ : Type*} [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ]
    [Fintype κ₁] [Fintype κ₂]
    (A : Matrix (α × γ) κ₁ ℝ) (B : Matrix (α × γ) κ₂ ℝ)
    (hsame : ∀ u v v', sqNorm (B (u, v) - B (u, v')) ≤ sqNorm (A (u, v) - A (u, v')))
    (hdiff : ∀ u u' v v', u ≠ u' →
      sqNorm (A (u, v) - A (u', v')) ≤ sqNorm (B (u, v) - B (u', v'))) :
    ∫ η, finMinMax (B *ᵥ η) ∂stdGauss κ₂ ≤ ∫ ξ, finMinMax (A *ᵥ ξ) ∂stdGauss κ₁ := by
  classical
  have hα : 0 ≤ Real.log (Fintype.card α) :=
    Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  have hγ : 0 ≤ Real.log (Fintype.card γ) :=
    Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  have hstep : ∀ β : ℝ, 0 < β →
      ∫ η, finMinMax (B *ᵥ η) ∂stdGauss κ₂ ≤
        ∫ ξ, finMinMax (A *ᵥ ξ) ∂stdGauss κ₁ +
          (Real.log (Fintype.card α) + Real.log (Fintype.card γ)) / β := by
    intro β hβ
    have hsign : ∀ (z : α × γ → ℝ) (i j : α × γ),
        0 ≤ -(sqNorm (A i - A j) - sqNorm (B i - B j)) * smoothMinMaxHess β z i j := by
      intro z i j
      by_cases h1 : i.1 = j.1
      · by_cases h2 : i.2 = j.2
        · have hij : i = j := Prod.ext h1 h2
          subst hij; simp [sqNorm]
        · have hinc : sqNorm (B i - B j) ≤ sqNorm (A i - A j) := by
            have := hsame i.1 i.2 j.2
            have hi : (i.1, i.2) = i := rfl
            have hj : (i.1, j.2) = j := Prod.ext h1 rfl
            rwa [hi, hj] at this
          have hH := smoothMinMaxHess_nonpos_of_fst_eq_snd_ne hβ z h1 h2
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hH
      · have hinc : sqNorm (A i - A j) ≤ sqNorm (B i - B j) := hdiff i.1 j.1 i.2 j.2 h1
        have hH := smoothMinMaxHess_nonneg_of_fst_ne hβ z h1
        exact mul_nonneg (by linarith) hH
    have hcmp := gaussian_interp_le_of_hess_row_sum_zero A B
      (F := smoothMinMax β) (gF := smoothMinMaxGrad β) (HF := smoothMinMaxHess β)
      (C := 1 + (Real.log (Fintype.card α) + Real.log (Fintype.card γ)) / β)
      (M₁ := 1) (M₂ := 4 * β)
      (hasFDerivAt_smoothMinMax hβ)
      (hasFDerivAt_smoothMinMaxGrad β)
      (continuous_smoothMinMaxHess β)
      (abs_smoothMinMax_le hβ)
      (abs_smoothMinMaxGrad_le_one β)
      (abs_smoothMinMaxHess_le hβ)
      (smoothMinMaxHess_symm β)
      (smoothMinMaxHess_row_sum β)
      hsign
    have hFc : Continuous (smoothMinMax β : (α × γ → ℝ) → ℝ) :=
      continuous_iff_continuousAt.2 fun z ↦ (hasFDerivAt_smoothMinMax hβ z).continuousAt
    have hint_smA : Integrable (fun ξ : κ₁ → ℝ ↦ smoothMinMax β (A *ᵥ ξ)) (stdGauss κ₁) := by
      have hA : Continuous (fun ξ : κ₁ → ℝ ↦ A *ᵥ ξ) :=
        continuous_pi fun p ↦ by simp only [mulVec, dotProduct]; fun_prop
      have hdom : Integrable (fun ξ : κ₁ → ℝ ↦
          (1 + (Real.log (Fintype.card α) + Real.log (Fintype.card γ)) / β) *
            (1 + ∑ p, |(A *ᵥ ξ) p|)) (stdGauss κ₁) :=
        ((integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ
          fun p _ ↦ integrable_abs_mulVec_stdGauss A p)).const_mul _
      exact Integrable.mono' hdom (hFc.comp hA).aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ by rw [Real.norm_eq_abs]; exact abs_smoothMinMax_le hβ _)
    have hint_smB : Integrable (fun η : κ₂ → ℝ ↦ smoothMinMax β (B *ᵥ η)) (stdGauss κ₂) := by
      have hB : Continuous (fun η : κ₂ → ℝ ↦ B *ᵥ η) :=
        continuous_pi fun p ↦ by simp only [mulVec, dotProduct]; fun_prop
      have hdom : Integrable (fun η : κ₂ → ℝ ↦
          (1 + (Real.log (Fintype.card α) + Real.log (Fintype.card γ)) / β) *
            (1 + ∑ p, |(B *ᵥ η) p|)) (stdGauss κ₂) :=
        ((integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ
          fun p _ ↦ integrable_abs_mulVec_stdGauss B p)).const_mul _
      exact Integrable.mono' hdom (hFc.comp hB).aestronglyMeasurable
        (ae_of_all _ fun η ↦ by rw [Real.norm_eq_abs]; exact abs_smoothMinMax_le hβ _)
    have hloB : ∫ η, finMinMax (B *ᵥ η) ∂stdGauss κ₂ - Real.log (Fintype.card α) / β ≤
        ∫ η, smoothMinMax β (B *ᵥ η) ∂stdGauss κ₂ := by
      have h1 : ∫ η, (finMinMax (B *ᵥ η) - Real.log (Fintype.card α) / β) ∂stdGauss κ₂ ≤
          ∫ η, smoothMinMax β (B *ᵥ η) ∂stdGauss κ₂ :=
        integral_mono ((integrable_finMinMax_mulVec B).sub (integrable_const _)) hint_smB
          fun η ↦ (smoothMinMax_bounds hβ (B *ᵥ η)).1
      rwa [integral_sub (integrable_finMinMax_mulVec B) (integrable_const _),
        integral_const, probReal_univ, one_smul] at h1
    have hhiA : ∫ ξ, smoothMinMax β (A *ᵥ ξ) ∂stdGauss κ₁ ≤
        ∫ ξ, finMinMax (A *ᵥ ξ) ∂stdGauss κ₁ + Real.log (Fintype.card γ) / β := by
      have h1 : ∫ ξ, smoothMinMax β (A *ᵥ ξ) ∂stdGauss κ₁ ≤
          ∫ ξ, (finMinMax (A *ᵥ ξ) + Real.log (Fintype.card γ) / β) ∂stdGauss κ₁ :=
        integral_mono hint_smA ((integrable_finMinMax_mulVec A).add (integrable_const _))
          fun ξ ↦ (smoothMinMax_bounds hβ (A *ᵥ ξ)).2
      rwa [integral_add (integrable_finMinMax_mulVec A) (integrable_const _),
        integral_const, probReal_univ, one_smul] at h1
    have hsum_div : Real.log (Fintype.card α) / β + Real.log (Fintype.card γ) / β =
        (Real.log (Fintype.card α) + Real.log (Fintype.card γ)) / β := by ring
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set L := Real.log (Fintype.card α) + Real.log (Fintype.card γ)
  have hL : 0 ≤ L := add_nonneg hα hγ
  have hβ : 0 < (L + 1) / ε := by positivity
  have h := hstep ((L + 1) / ε) hβ
  have hle : L / ((L + 1) / ε) ≤ ε := by
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < L + 1)]
    nlinarith
  linarith

/-- Gordon's min-max inequality stated directly in terms of expected squared increments
`E[(X_i - X_j)²]` and `E[(Y_i - Y_j)²]`.

Reference: Gordon (1985); Vershynin (2018), Theorem 7.2.11.

Status: proved. -/
theorem gordon_minmax_of_expect_sq {α γ κ₁ κ₂ : Type*} [Fintype α] [Nonempty α] [Fintype γ]
    [Nonempty γ] [Fintype κ₁] [Fintype κ₂]
    (A : Matrix (α × γ) κ₁ ℝ) (B : Matrix (α × γ) κ₂ ℝ)
    (hsame : ∀ u v v',
      ∫ η, ((B *ᵥ η) (u, v) - (B *ᵥ η) (u, v')) ^ 2 ∂stdGauss κ₂ ≤
        ∫ ξ, ((A *ᵥ ξ) (u, v) - (A *ᵥ ξ) (u, v')) ^ 2 ∂stdGauss κ₁)
    (hdiff : ∀ u u' v v', u ≠ u' →
      ∫ ξ, ((A *ᵥ ξ) (u, v) - (A *ᵥ ξ) (u', v')) ^ 2 ∂stdGauss κ₁ ≤
        ∫ η, ((B *ᵥ η) (u, v) - (B *ᵥ η) (u', v')) ^ 2 ∂stdGauss κ₂) :
    ∫ η, finMinMax (B *ᵥ η) ∂stdGauss κ₂ ≤ ∫ ξ, finMinMax (A *ᵥ ξ) ∂stdGauss κ₁ := by
  refine gordon_minmax A B (fun u v v' ↦ ?_) (fun u u' v v' hne ↦ ?_)
  · simpa only [integral_sub_mulVec_sq_stdGauss] using hsame u v v'
  · simpa only [integral_sub_mulVec_sq_stdGauss] using hdiff u u' v v' hne

/-- **Sudakov–Fernique inequality** for Gaussian processes `X = A *ᵥ ξ` and `Y = B *ᵥ η`:
if `E[(X_v - X_{v'})²] ≤ E[(Y_v - Y_{v'})²]` (equivalently
`sqNorm (A v - A v') ≤ sqNorm (B v - B v')`) for all `v, v'`, then
`E[max_v X_v] ≤ E[max_v Y_v]`. Derived as the `α = Unit` special case of `gordon_minmax`.

Reference: Vershynin (2018), Theorem 7.2.11.

Status: proved. -/
theorem sudakov_fernique {γ κ₁ κ₂ : Type*} [Fintype γ] [Nonempty γ] [Fintype κ₁] [Fintype κ₂]
    (A : Matrix γ κ₁ ℝ) (B : Matrix γ κ₂ ℝ)
    (hinc : ∀ v v', sqNorm (A v - A v') ≤ sqNorm (B v - B v')) :
    ∫ ξ, finMax (A *ᵥ ξ) ∂stdGauss κ₁ ≤ ∫ η, finMax (B *ᵥ η) ∂stdGauss κ₂ := by
  let A' : Matrix (Unit × γ) κ₁ ℝ := fun p k ↦ A p.2 k
  let B' : Matrix (Unit × γ) κ₂ ℝ := fun p k ↦ B p.2 k
  have h := gordon_minmax B' A'
    (fun _ v v' ↦ hinc v v')
    (fun u u' _ _ hne ↦ absurd (Subsingleton.elim u u') hne)
  have hA' : ∀ ξ : κ₁ → ℝ, finMinMax (A' *ᵥ ξ) = finMax (A *ᵥ ξ) := by
    intro ξ
    have hmul : ∀ (u : Unit) (v : γ), (A' *ᵥ ξ) (u, v) = (A *ᵥ ξ) v := fun _ _ ↦ rfl
    simp only [finMinMax, finMin, hmul]
    exact Finset.inf'_const Finset.univ_nonempty _
  have hB' : ∀ η : κ₂ → ℝ, finMinMax (B' *ᵥ η) = finMax (B *ᵥ η) := by
    intro η
    have hmul : ∀ (u : Unit) (v : γ), (B' *ᵥ η) (u, v) = (B *ᵥ η) v := fun _ _ ↦ rfl
    simp only [finMinMax, finMin, hmul]
    exact Finset.inf'_const Finset.univ_nonempty _
  simpa only [hA', hB'] using h

/-- Sudakov–Fernique inequality stated directly in terms of expected squared increments.

Reference: Vershynin (2018), Theorem 7.2.11.

Status: proved. -/
theorem sudakov_fernique_of_expect_sq {γ κ₁ κ₂ : Type*} [Fintype γ] [Nonempty γ]
    [Fintype κ₁] [Fintype κ₂] (A : Matrix γ κ₁ ℝ) (B : Matrix γ κ₂ ℝ)
    (hinc : ∀ v v',
      ∫ ξ, ((A *ᵥ ξ) v - (A *ᵥ ξ) v') ^ 2 ∂stdGauss κ₁ ≤
        ∫ η, ((B *ᵥ η) v - (B *ᵥ η) v') ^ 2 ∂stdGauss κ₂) :
    ∫ ξ, finMax (A *ᵥ ξ) ∂stdGauss κ₁ ≤ ∫ η, finMax (B *ᵥ η) ∂stdGauss κ₂ := by
  refine sudakov_fernique A B fun v v' ↦ ?_
  simpa only [integral_sub_mulVec_sq_stdGauss] using hinc v v'

end BayesEIVR.Gordon
