import BayesEIVR.AppA.Stats
import BayesEIVR.AppB.Nets
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-!
# Derivative tensors and their Euclidean operator norms

Paper: Appendix A, the conventions paragraph (the operator norm of a symmetric `j`-linear form and
Banach's theorem), used in Definition `appA:def:N` (N2), (N3) and in Appendix D.

The `k`-th derivative of `f : ℝ^ι → ℝ` at `x` is Mathlib's `iteratedFDeriv ℝ k f x`, a continuous
`k`-linear form. Mathlib's norm on `ι → ℝ` is the sup norm, so we do not use the operator norm of
that form. Instead `OpBound k f x M` is the paper's Euclidean bound `‖D^k f(x)‖_op ≤ M`, namely
`|D^k f(x)[u₁, …, u_k]| ≤ M ‖u₁‖ ⋯ ‖u_k‖` for all `u` (equivalently, for all unit `uᵢ`).

We prove that `t ↦ D^k f(x + t l)[u]` has derivative `D^{k+1} f(x + t l)[l, u]`
(`hasDerivAt_iteratedFDeriv_line`), so the diagonal values `D^k f(x)[h, …, h]` are the derivatives
along lines, and a polarization bound (`polarization_bound`, `opBound_of_diag`): a symmetric
`k`-linear form whose diagonal is bounded by `M ‖h‖^k` has operator norm at most `k^k / k! · M`.
Where the paper uses Banach's theorem (constant `1`), the Lean proofs use this bound; the constant
is `9/2` for `k = 3` and `32/3` for `k = 4`, which only changes absolute constants.
-/

open scoped ContDiff
open Finset

namespace BayesEIVR

variable {ι : Type*} [Fintype ι]

/-- The Euclidean operator-norm bound `‖D^k f(x)‖_op ≤ M` of the paper's conventions paragraph:
`|D^k f(x)[u₁, …, u_k]| ≤ M ‖u₁‖ ⋯ ‖u_k‖` for all directions. -/
def OpBound (k : ℕ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) (M : ℝ) : Prop :=
  ∀ u : Fin k → ι → ℝ, |iteratedFDeriv ℝ k f x u| ≤ M * ∏ a, √(sqNorm (u a))

lemma OpBound.mono {k : ℕ} {f : (ι → ℝ) → ℝ} {x : ι → ℝ} {M M' : ℝ} (h : OpBound k f x M)
    (hMM : M ≤ M') : OpBound k f x M' := fun u ↦
  (h u).trans (mul_le_mul_of_nonneg_right hMM (prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _))

section Line

variable {f : (ι → ℝ) → ℝ}

/-- The derivative of `t ↦ D^k f(x + t l)[u]` is `D^{k+1} f(x + t l)[l, u]`.

Status: proved. -/
theorem hasDerivAt_iteratedFDeriv_line (hf : ContDiff ℝ ω f) (k : ℕ) (x l : ι → ℝ)
    (u : Fin k → ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ k f (x + s • l) u)
      (iteratedFDeriv ℝ (k + 1) f (x + t • l) (Fin.cons l u)) t := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (x + t • l) :=
    hf.differentiable_iteratedFDeriv (WithTop.coe_lt_top _) _
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • l) l t := by
    simpa using ((hasDerivAt_id t).smul_const l).const_add x
  have h2 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ι → ℝ) ℝ u).hasFDerivAt
    |>.comp_hasDerivAt t (hd.hasFDerivAt.comp_hasDerivAt t hline)
  have h3 : HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ k f (x + s • l) u)
      ((fderiv ℝ (iteratedFDeriv ℝ k f) (x + t • l) l) u) t := h2
  rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
  exact h3

/-- Along a line in the direction `h`, `t ↦ D^k f(x + t h)[h, …, h]` has derivative
`D^{k+1} f(x + t h)[h, …, h]`.

Status: proved. -/
theorem hasDerivAt_iteratedFDeriv_diag (hf : ContDiff ℝ ω f) (k : ℕ) (x h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ k f (x + s • h) (fun _ ↦ h))
      (iteratedFDeriv ℝ (k + 1) f (x + t • h) (fun _ ↦ h)) t := by
  have := hasDerivAt_iteratedFDeriv_line hf k x h (fun _ ↦ h) t
  have hc : (Fin.cons h (fun _ : Fin k ↦ h) : Fin (k + 1) → ι → ℝ) = fun _ ↦ h := by
    funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  rwa [hc] at this

/-- The derivative tensors of an analytic function are symmetric. -/
theorem iteratedFDeriv_symm (hf : ContDiff ℝ ω f) {k : ℕ} (x : ι → ℝ) (v : Fin k → ι → ℝ)
    (σ : Equiv.Perm (Fin k)) : iteratedFDeriv ℝ k f x (v ∘ σ) = iteratedFDeriv ℝ k f x v :=
  ContDiffAt.iteratedFDeriv_comp_perm (hf.contDiffAt (x := x)) v σ

end Line

section Polarization

/-- The sign `±1` of a Boolean. -/
def bsign (e : Bool) : ℝ := if e then 1 else -1

lemma abs_bsign (e : Bool) : |bsign e| = 1 := by cases e <;> simp [bsign]

lemma sum_bsign_pow (m : ℕ) : ∑ e : Bool, bsign e ^ m = if Even m then 2 else 0 := by
  rcases Nat.even_or_odd m with hm | hm
  · simp [bsign, hm.neg_one_pow, hm]
  · simp [bsign, hm.neg_one_pow, Nat.not_even_iff_odd.mpr hm]

/-- The sign sum of the polarization identity: `∑_ε ∏_a ε_a ∏_a ε_{r(a)}` is `2^k` when `r` is a
permutation and `0` otherwise. -/
lemma sum_sign_prod {k : ℕ} (r : Fin k → Fin k) :
    ∑ ε : Fin k → Bool, (∏ a, bsign (ε a)) * ∏ a, bsign (ε (r a))
      = if Function.Bijective r then 2 ^ k else 0 := by
  classical
  have hfib : ∀ ε : Fin k → Bool, ∏ a, bsign (ε (r a))
      = ∏ b, bsign (ε b) ^ Fintype.card {a // r a = b} := by
    intro ε
    rw [← Fintype.prod_fiberwise' r (fun b ↦ bsign (ε b))]
    simp [Finset.prod_const, Finset.card_univ]
  simp_rw [hfib, ← Finset.prod_mul_distrib, ← pow_succ']
  have hps := Fintype.prod_sum
    (fun (b : Fin k) (e : Bool) ↦ bsign e ^ (Fintype.card {a // r a = b} + 1))
  rw [← hps]
  simp_rw [sum_bsign_pow]
  by_cases hr : Function.Bijective r
  · simp only [hr, ↓reduceIte]
    have hone : ∀ b, Fintype.card {a // r a = b} = 1 := by
      intro b
      rw [Fintype.card_eq_one_iff]
      obtain ⟨a, ha⟩ := hr.2 b
      exact ⟨⟨a, ha⟩, fun ⟨a', ha'⟩ ↦ Subtype.ext (hr.1 (ha'.trans ha.symm))⟩
    simp [hone]
  · simp only [hr, ↓reduceIte]
    have hns : ¬ Function.Surjective r := fun hs ↦
      hr ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
    obtain ⟨b, hb⟩ := not_forall.mp hns
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    have hzero : Fintype.card {a // r a = b} = 0 := by
      rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨a, ha⟩ ↦ hb ⟨a, ha⟩⟩
    simp [hzero]

omit [Fintype ι] in
/-- The polarization identity for a symmetric `k`-linear form:
`∑_ε (∏ ε_a) T(∑ ε_b u_b, …, ∑ ε_b u_b) = 2^k k! T(u₁, …, u_k)`.

Status: proved. -/
theorem polarization {k : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ι → ℝ) ℝ)
    (hT : ∀ (v : Fin k → ι → ℝ) (σ : Equiv.Perm (Fin k)), T (v ∘ σ) = T v)
    (u : Fin k → ι → ℝ) :
    ∑ ε : Fin k → Bool, (∏ a, bsign (ε a)) * T (fun _ ↦ ∑ b, bsign (ε b) • u b)
      = 2 ^ k * k.factorial * T u := by
  classical
  have hexp : ∀ ε : Fin k → Bool, T (fun _ ↦ ∑ b, bsign (ε b) • u b)
      = ∑ r : Fin k → Fin k, (∏ a, bsign (ε (r a))) * T (u ∘ r) := by
    intro ε
    rw [T.map_sum (fun _ b ↦ bsign (ε b) • u b)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [T.map_smul_univ (fun a ↦ bsign (ε (r a))) (fun a ↦ u (r a)), smul_eq_mul]
    rfl
  simp_rw [hexp, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_sign_prod, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hperm : ∀ r ∈ univ.filter (fun r : Fin k → Fin k ↦ Function.Bijective r),
      2 ^ k * T (u ∘ r) = 2 ^ k * T u := by
    intro r hr
    rw [Finset.mem_filter] at hr
    have := hT u (Equiv.ofBijective r hr.2)
    simp only [Equiv.coe_ofBijective] at this
    rw [this]
  rw [Finset.sum_congr rfl hperm, Finset.sum_const, nsmul_eq_mul]
  have hcard : (univ.filter (fun r : Fin k → Fin k ↦ Function.Bijective r)).card
      = k.factorial := by
    have hmap : univ.filter (fun r : Fin k → Fin k ↦ Function.Bijective r)
        = univ.map ⟨fun σ : Equiv.Perm (Fin k) ↦ (σ : Fin k → Fin k), DFunLike.coe_injective⟩ := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hr; exact ⟨Equiv.ofBijective r hr, rfl⟩
      · rintro ⟨σ, rfl⟩; exact σ.bijective
    rw [hmap, card_map, card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hcard]
  ring

lemma sqrt_sqNorm_smul (c : ℝ) (x : ι → ℝ) : √(sqNorm (c • x)) = |c| * √(sqNorm x) := by
  rw [sqNorm_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- The triangle inequality for the Euclidean norm of a finite sum. -/
lemma sqrt_sqNorm_sum_le {α : Type*} (s : Finset α) (g : α → ι → ℝ) :
    √(sqNorm (∑ a ∈ s, g a)) ≤ ∑ a ∈ s, √(sqNorm (g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sqNorm]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (sqrt_sqNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Polarization bound: a symmetric `k`-linear form with `|T(h, …, h)| ≤ M ‖h‖^k` satisfies
`|T(u₁, …, u_k)| ≤ (k^k / k!) M ‖u₁‖ ⋯ ‖u_k‖`. This replaces Banach's theorem of the paper, at the
price of the constant `k^k / k!`.

Status: proved. -/
theorem polarization_bound {k : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ι → ℝ) ℝ)
    (hT : ∀ (v : Fin k → ι → ℝ) (σ : Equiv.Perm (Fin k)), T (v ∘ σ) = T v) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ h, |T (fun _ ↦ h)| ≤ M * √(sqNorm h) ^ k) (u : Fin k → ι → ℝ) :
    |T u| ≤ (k : ℝ) ^ k / k.factorial * M * ∏ a, √(sqNorm (u a)) := by
  classical
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  -- the case of directions of norm at most one
  have hunit : ∀ w : Fin k → ι → ℝ, (∀ a, √(sqNorm (w a)) ≤ 1) →
      |T w| ≤ (k : ℝ) ^ k / k.factorial * M := by
    intro w hw
    have hid := polarization T hT w
    have hterm : ∀ ε : Fin k → Bool,
        |(∏ a, bsign (ε a)) * T (fun _ ↦ ∑ b, bsign (ε b) • w b)| ≤ M * (k : ℝ) ^ k := by
      intro ε
      rw [abs_mul, Finset.abs_prod]
      simp only [abs_bsign, prod_const_one, one_mul]
      refine (hM _).trans (mul_le_mul_of_nonneg_left ?_ hM0)
      refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ k
      refine (sqrt_sqNorm_sum_le _ _).trans ?_
      calc ∑ b, √(sqNorm (bsign (ε b) • w b)) ≤ ∑ _b : Fin k, (1 : ℝ) := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            rw [sqrt_sqNorm_smul, abs_bsign, one_mul]; exact hw b
        _ = k := by simp
    have hsum : |2 ^ k * k.factorial * T w| ≤ 2 ^ k * (M * (k : ℝ) ^ k) := by
      rw [← hid]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun ε _ ↦ hterm ε).trans ?_
      simp
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k * k.factorial)] at hsum
    rw [div_mul_eq_mul_div, le_div_iff₀ hfac]
    nlinarith [abs_nonneg (T w), pow_pos (by norm_num : (0 : ℝ) < 2) k]
  by_cases h0 : ∃ a, sqNorm (u a) = 0
  · obtain ⟨a, ha⟩ := h0
    have hua : u a = 0 := (sqNorm_eq_zero_iff (u a)).mp ha
    rw [T.map_coord_zero a hua, abs_zero]
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  · push Not at h0
    set c : Fin k → ℝ := fun a ↦ √(sqNorm (u a)) with hc
    have hcpos : ∀ a, 0 < c a := fun a ↦
      Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg _) (h0 a).symm)
    set w : Fin k → ι → ℝ := fun a ↦ (c a)⁻¹ • u a with hw
    have hwu : u = fun a ↦ c a • w a := by
      funext a; simp only [hw, smul_smul, mul_inv_cancel₀ (hcpos a).ne', one_smul]
    have hwn : ∀ a, √(sqNorm (w a)) ≤ 1 := by
      intro a
      rw [hw, sqrt_sqNorm_smul, abs_inv, abs_of_pos (hcpos a), inv_mul_cancel₀ (hcpos a).ne']
    have hTu : T u = (∏ a, c a) * T w := by
      rw [hwu, T.map_smul_univ, smul_eq_mul]
    rw [hTu, abs_mul, abs_of_pos (prod_pos fun a _ ↦ hcpos a), mul_comm]
    exact mul_le_mul_of_nonneg_right (hunit w hwn) (prod_pos fun a _ ↦ hcpos a).le

/-- A diagonal bound `|D^k f(x)[h, …, h]| ≤ M ‖h‖^k` gives `‖D^k f(x)‖_op ≤ k^k / k! · M`.

Status: proved. -/
theorem opBound_of_diag {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ω f) {k : ℕ} {x : ι → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ h, |iteratedFDeriv ℝ k f x (fun _ ↦ h)| ≤ M * √(sqNorm h) ^ k) :
    OpBound k f x ((k : ℝ) ^ k / k.factorial * M) :=
  fun u ↦ polarization_bound _ (fun v σ ↦ iteratedFDeriv_symm hf x v σ) hM0 hM u

/-- A diagonal bound for unit directions extends to all directions by homogeneity. -/
theorem diag_bound_of_unit {k : ℕ} (hk : 0 < k)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ι → ℝ) ℝ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ h, sqNorm h = 1 → |T (fun _ ↦ h)| ≤ M) (h : ι → ℝ) :
    |T (fun _ ↦ h)| ≤ M * √(sqNorm h) ^ k := by
  by_cases h0 : sqNorm h = 0
  · have : h = 0 := (sqNorm_eq_zero_iff h).mp h0
    subst this
    rw [T.map_coord_zero ⟨0, hk⟩ rfl, abs_zero]; positivity
  · have hc : 0 < √(sqNorm h) := Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm h0))
    set w := (√(sqNorm h))⁻¹ • h with hw
    have hw1 : sqNorm w = 1 := by
      rw [hw, sqNorm_smul, inv_pow, Real.sq_sqrt (sqNorm_nonneg _), inv_mul_cancel₀ h0]
    have hhw : h = √(sqNorm h) • w := by
      rw [hw, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    have hT : T (fun _ ↦ h) = √(sqNorm h) ^ k * T (fun _ ↦ w) := by
      conv_lhs => rw [hhw]
      rw [T.map_smul_univ (fun _ ↦ √(sqNorm h)) (fun _ ↦ w), smul_eq_mul, prod_const, card_univ,
        Fintype.card_fin]
    rw [hT, abs_mul, abs_of_nonneg (pow_nonneg hc.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM w hw1) (pow_nonneg hc.le _)

/-- A linear functional bounded by `c ‖w‖` has a coefficient vector of norm at most `c`. -/
lemma sqrt_sqNorm_le_of_dot {a : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w, |a ⬝ᵥ w| ≤ c * √(sqNorm w)) : √(sqNorm a) ≤ c := by
  have ha := h a
  rw [← sqNorm_eq_dot, abs_of_nonneg (sqNorm_nonneg a)] at ha
  by_cases h0 : sqNorm a = 0
  · rw [h0, Real.sqrt_zero]; exact hc
  · have hpos : 0 < √(sqNorm a) := Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm h0))
    have : √(sqNorm a) * √(sqNorm a) ≤ c * √(sqNorm a) := by
      rwa [Real.mul_self_sqrt (sqNorm_nonneg a)]
    exact le_of_mul_le_mul_right this hpos

end Polarization

end BayesEIVR
