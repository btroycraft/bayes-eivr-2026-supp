import BayesEIVR.AppR.BenchAux4
import BayesEIVR.AppC.Sandwich

/-!
# Appendix R: Elementary symmetric bounds, decomposition, and omission tail (`appR:eq:R`)

Paper: `/repos/bayes_reg/main.tex`, Appendix R ("The regression benchmark"),
subsection "Proof of Proposition `appR:prop:bench`", part (b) deterministic bounds:
- Elementary symmetric polynomial bounds on `e_k(w)`.
- Exact posterior decomposition `appR:eq:decomp` into addition sums `R_k` and omission sum `R_o`.
- Uniform `w̄` bound under R3 (`appR:sec:proof`, line 6514).
- Smallest-eigenvalue bound `appR:eq:lmin` on `X_{S₀ ∪ A}ᵀ X_{S₀ ∪ A}` (`regC3`),
  ridge-penalty bound `regC4`, omission gap bound `appR:eq:D1` (`regC5`), and the
  omission sum bound `appR:eq:R` (`regC0`, `regC2`, `omegaSig`) together with its two
  corollaries (bounded `μ`, and `s̄ = |S₀|`).

Departures from the paper:
- `regC5 CR = 4752 * CR` is an explicit closed-form constant (incorporating the `36` factor
  in `etaSq` from `BenchAux3.lean` and the elementary bound `log(k + 1) ≤ k`).
- In `eq_D1`, the bound `‖ε‖² ≤ 2 n` is derived directly from clauses (iv)–(v) of `regEvent`
  under `epsOne ≤ 1/2` and `s₀ + 6 log(e P) ≤ n` (both hold eventually under R2).
-/

open MeasureTheory Matrix Filter Topology Set
open scoped Real BigOperators

namespace BayesEIVR.Regression

/-! ### Elementary symmetric polynomials and partial exponential sums -/

section ElemSym

/-- Elementary symmetric polynomial `e_k(w) = ∑_{|A|=k} ∏_{j ∈ A} w_j`. -/
def elemSym {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset ι).powersetCard k, ∏ j ∈ A, w j

lemma elemSym_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    elemSym w 0 = 1 := by
  simp [elemSym]

lemma elemSym_one {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    elemSym w 1 = ∑ j : ι, w j := by
  simp [elemSym, Finset.powersetCard_one]

lemma elemSym_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) (k : ℕ) : 0 ≤ elemSym w k :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun j _ ↦ hw j

lemma sum_pow_eq_sum_fun {ι : Type*} [Fintype ι] (w : ι → ℝ) (k : ℕ) :
    (∑ j : ι, w j) ^ k = ∑ f : Fin k → ι, ∏ r : Fin k, w (f r) := by
  have h := Fintype.prod_sum (fun (_ : Fin k) (j : ι) ↦ w j)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

/-- The injective `k`-tuples contribute exactly `k! * e_k(w)`. -/
lemma sum_inj_eq_factorial_mul_elemSym {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (k : ℕ) :
    ∑ f ∈ (Finset.univ : Finset (Fin k → ι)).filter Function.Injective,
      ∏ r : Fin k, w (f r) = (k.factorial : ℝ) * elemSym w k := by
  set Sinj : Finset (Fin k → ι) := Finset.univ.filter Function.Injective
  set img : (Fin k → ι) → Finset ι := fun f ↦ Finset.univ.image f
  have hmaps : ∀ f ∈ Sinj, img f ∈ (Finset.univ : Finset ι).powersetCard k := by
    intro f hf
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, elemSym, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAcard : A.card = k := (Finset.mem_powersetCard.mp hA).2
  have hval : ∀ f ∈ Sinj.filter (fun f ↦ img f = A),
      ∏ r : Fin k, w (f r) = ∏ j ∈ A, w j := by
    intro f hf
    have hf1 := Finset.mem_filter.mp hf
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf1.1).2
    have himg : Finset.univ.image f = A := hf1.2
    rw [← himg, Finset.prod_image fun a _ b _ hab ↦ hinj hab]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- Bijection between `Equiv.Perm (Fin k)` and the fiber `{f ∈ Sinj | img f = A}`
  let eA : Fin k ≃ ↥A :=
    (A.equivFin.trans (Fin.castOrderIso hAcard).toEquiv).symm
  let F := Sinj.filter (fun f ↦ img f = A)
  have hcard : F.card = k.factorial := by
    have hbij : Fintype.card ↥F = Fintype.card (Equiv.Perm (Fin k)) := by
      refine Fintype.card_congr ?_
      refine
        { toFun := fun ⟨f, hf⟩ ↦
            let hf1 := Finset.mem_filter.mp hf
            let hinj : Function.Injective f := (Finset.mem_filter.mp hf1.1).2
            let himg : Finset.univ.image f = A := hf1.2
            let g : Fin k → ↥A := fun r ↦
              ⟨f r, by rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ r)⟩
            have hginj : Function.Injective g := fun r1 r2 h ↦
              hinj (congrArg Subtype.val h)
            have hgbij : Function.Bijective g :=
              (Fintype.bijective_iff_injective_and_card g).mpr
                ⟨hginj, by simp [Fintype.card_coe, hAcard]⟩
            (Equiv.ofBijective g hgbij).trans eA.symm
          invFun := fun σ ↦
            ⟨fun r ↦ (eA (σ r)).1, by
              rw [Finset.mem_filter, Finset.mem_filter]
              refine ⟨⟨Finset.mem_univ _,
                Subtype.val_injective.comp (eA.injective.comp σ.injective)⟩, ?_⟩
              ext x
              simp only [img, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨r, rfl⟩; exact (eA (σ r)).2
              · intro hx; exact ⟨σ.symm (eA.symm ⟨x, hx⟩), by simp⟩⟩
          left_inv := fun ⟨f, hf⟩ ↦ by
            apply Subtype.ext; ext r; simp
          right_inv := fun σ ↦ by
            ext r; simp }
    rw [Fintype.card_coe, Fintype.card_perm, Fintype.card_fin] at hbij
    exact hbij
  exact_mod_cast hcard

/-- Upper bound `e_k(w) ≤ (∑ w_j)^k / k!` for nonnegative weights (`appR:sec:proof`). -/
theorem elemSym_le_pow_div_factorial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (k : ℕ) :
    elemSym w k ≤ (∑ j : ι, w j) ^ k / (k.factorial : ℝ) := by
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [le_div_iff₀ hfac, mul_comm, ← sum_inj_eq_factorial_mul_elemSym, sum_pow_eq_sum_fun]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun f _ _ ↦ Finset.prod_nonneg fun r _ ↦ hw (f r)

private lemma sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    {g : β → ℝ} (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ s.biUnion t, g b ≤ ∑ a ∈ s, ∑ b ∈ t a, g b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun : ∑ b ∈ t a ∪ s.biUnion t, g b ≤ ∑ b ∈ t a, g b + ∑ b ∈ s.biUnion t, g b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := g)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, g b := Finset.sum_nonneg fun b _ ↦ hg b
      linarith
    exact hun.trans (add_le_add le_rfl ih)

/-- Lower bound `((∑ w_j)^k - C(k,2) (∑ w_j²) (∑ w_j)^{k-2}) / k! ≤ e_k(w)` for
nonnegative weights (`appR:sec:proof`). -/
theorem pow_sub_le_elemSym {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (k : ℕ) :
    ((∑ j : ι, w j) ^ k -
      (Nat.choose k 2 : ℝ) * (∑ j : ι, w j ^ 2) * (∑ j : ι, w j) ^ (k - 2)) /
      (k.factorial : ℝ) ≤ elemSym w k := by
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_le_iff₀ hfac, mul_comm (elemSym w k), ← sum_inj_eq_factorial_mul_elemSym]
  set Sinj : Finset (Fin k → ι) := Finset.univ.filter Function.Injective
  set Snon : Finset (Fin k → ι) := Finset.univ.filter (fun f ↦ ¬ Function.Injective f)
  have hsplit : (∑ j : ι, w j) ^ k =
      (∑ f ∈ Sinj, ∏ r : Fin k, w (f r)) + ∑ f ∈ Snon, ∏ r : Fin k, w (f r) := by
    rw [sum_pow_eq_sum_fun]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective _).symm
  suffices hnon : ∑ f ∈ Snon, ∏ r : Fin k, w (f r) ≤
      (Nat.choose k 2 : ℝ) * (∑ j : ι, w j ^ 2) * (∑ j : ι, w j) ^ (k - 2) by linarith
  -- Cover `Snon` by pairs `P ∈ powersetCard 2` on which `f` agrees
  set pairs := (Finset.univ : Finset (Fin k)).powersetCard 2
  set fiber : Finset (Fin k) → Finset (Fin k → ι) :=
    fun P ↦ Finset.univ.filter (fun f ↦ ∀ a ∈ P, ∀ b ∈ P, f a = f b)
  have hcov : Snon ⊆ pairs.biUnion fiber := by
    intro f hf
    have hni : ¬ Function.Injective f := (Finset.mem_filter.mp hf).2
    unfold Function.Injective at hni
    push Not at hni
    obtain ⟨a, b, hfab, hne⟩ := hni
    rw [Finset.mem_biUnion]
    refine ⟨{a, b}, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hne⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x hx y hy ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact hfab
      · exact hfab.symm
      · rfl
  have hfiber_sum : ∀ P ∈ pairs,
      ∑ f ∈ fiber P, ∏ r : Fin k, w (f r) =
        (∑ j : ι, w j ^ 2) * (∑ j : ι, w j) ^ (k - 2) := by
    intro P hP
    have hP2 : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hP2
    let Q : Finset (Fin k) := ({a, b} : Finset (Fin k))ᶜ
    have hQcard : Q.card = k - 2 := by
      dsimp only [Q]
      rw [Finset.card_compl, Finset.card_pair hab, Fintype.card_fin]
    -- Reindex `fiber {a, b}` by `ι × (↥Q → ι)`
    let emb : ι × (↥Q → ι) → Fin k → ι := fun ⟨j, g⟩ r ↦
      if hr : r ∈ Q then g ⟨r, hr⟩ else j
    have hmem : ∀ p : ι × (↥Q → ι), emb p ∈ fiber {a, b} := by
      rintro ⟨j, g⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x hx y hy ↦ ?_⟩
      have hxQ : x ∉ Q := by simp only [Q, Finset.mem_compl, not_not]; exact hx
      have hyQ : y ∉ Q := by simp only [Q, Finset.mem_compl, not_not]; exact hy
      simp [emb, hxQ, hyQ]
    have hbij : ∀ f ∈ fiber {a, b}, ∃! p : ι × (↥Q → ι), emb p = f := by
      intro f hf
      have hf' := (Finset.mem_filter.mp hf).2
      refine ⟨(f a, fun r ↦ f r.1), ?_, ?_⟩
      · ext r
        by_cases hr : r ∈ Q
        · simp [emb, hr]
        · simp only [emb, hr, dite_false]
          have hrP : r ∈ ({a, b} : Finset (Fin k)) := by
            simp only [Q, Finset.mem_compl, not_not] at hr; exact hr
          exact hf' a (by simp) r hrP
      · rintro ⟨j, g⟩ rfl
        apply Prod.ext
        · have haQ : a ∉ Q := by simp only [Q, Finset.mem_compl, not_not]; simp
          simp [emb, haQ]
        · ext r; simp [emb, r.2]
    have hprod_eq : ∀ p : ι × (↥Q → ι),
        ∏ r : Fin k, w (emb p r) = w p.1 ^ 2 * ∏ r : ↥Q, w (p.2 r) := by
      rintro ⟨j, g⟩
      have hdisj : Disjoint ({a, b} : Finset (Fin k)) Q := disjoint_compl_right
      have hunion : ({a, b} : Finset (Fin k)) ∪ Q = Finset.univ := Finset.union_compl _
      rw [← hunion, Finset.prod_union hdisj, Finset.prod_pair hab]
      have haQ : a ∉ Q := by simp only [Q, Finset.mem_compl, not_not]; simp
      have hbQ : b ∉ Q := by simp only [Q, Finset.mem_compl, not_not]; simp
      simp only [emb, haQ, hbQ, dite_false]
      rw [← sq]
      congr 1
      symm
      refine Finset.prod_bij (fun (r : ↥Q) _ ↦ r.1) (fun r _ ↦ r.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun r hr ↦ ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩)
        (fun r _ ↦ by simp [r.2])
    have hsum_eq : ∑ f ∈ fiber {a, b}, ∏ r : Fin k, w (f r) =
        ∑ p : ι × (↥Q → ι), ∏ r : Fin k, w (emb p r) := by
      symm
      refine Finset.sum_bij (fun p _ ↦ emb p) (fun p _ ↦ hmem p) ?_ ?_ (fun _ _ ↦ rfl)
      · intro p1 _ p2 _ heq
        obtain ⟨p, _, huniq⟩ := hbij (emb p1) (hmem p1)
        exact (huniq p1 rfl).trans (huniq p2 heq.symm).symm
      · intro f hf
        obtain ⟨p, hp, _⟩ := hbij f hf
        exact ⟨p, Finset.mem_univ _, hp⟩
    rw [hsum_eq]
    simp_rw [hprod_eq]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    congr 1
    have hQsum := Fintype.prod_sum (fun (_ : ↥Q) (j : ι) ↦ w j)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hQcard] at hQsum
    exact hQsum.symm
  calc ∑ f ∈ Snon, ∏ r : Fin k, w (f r)
      ≤ ∑ f ∈ pairs.biUnion fiber, ∏ r : Fin k, w (f r) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun f _ _ ↦
          Finset.prod_nonneg fun r _ ↦ hw (f r)
    _ ≤ ∑ P ∈ pairs, ∑ f ∈ fiber P, ∏ r : Fin k, w (f r) :=
        sum_biUnion_le pairs fiber fun f ↦ Finset.prod_nonneg fun r _ ↦ hw (f r)
    _ = ∑ P ∈ pairs, (∑ j : ι, w j ^ 2) * (∑ j : ι, w j) ^ (k - 2) :=
        Finset.sum_congr rfl hfiber_sum
    _ = (pairs.card : ℝ) * ((∑ j : ι, w j ^ 2) * (∑ j : ι, w j) ^ (k - 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.choose k 2 : ℝ) * (∑ j : ι, w j ^ 2) * (∑ j : ι, w j) ^ (k - 2) := by
        have hpc : pairs.card = Nat.choose k 2 := by
          simp [pairs, Finset.card_powersetCard]
        rw [hpc]; ring

/-- Elementary bound `∑_{k=0}^l z^k / k! ≤ (1 + z)^l` for `z ≥ 0` (`appR:sec:proof`, line 6626). -/
lemma sum_pow_div_factorial_le_one_add_pow {z : ℝ} (hz : 0 ≤ z) (l : ℕ) :
    ∑ k ∈ Finset.range (l + 1), z ^ k / (k.factorial : ℝ) ≤ (1 + z) ^ l := by
  rw [add_comm 1 z, add_pow]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h2 : (1 : ℝ) ≤ Nat.choose l k := by exact_mod_cast Nat.choose_pos hkl
  have hdiv : z ^ k / (k.factorial : ℝ) ≤ z ^ k := div_le_self (pow_nonneg hz k) h1
  calc z ^ k / (k.factorial : ℝ) ≤ z ^ k := hdiv
    _ = z ^ k * 1 ^ (l - k) * 1 := by rw [one_pow, mul_one, mul_one]
    _ ≤ z ^ k * 1 ^ (l - k) * (Nat.choose l k : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by rw [one_pow, mul_one]; exact pow_nonneg hz k)

/-- Geometric series bound `∑_{l ∈ Icc 1 m} r^l ≤ 2 r` for `0 ≤ r ≤ 1/2`. -/
lemma sum_Icc_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (m : ℕ) :
    ∑ l ∈ Finset.Icc 1 m, r ^ l ≤ 2 * r := by
  induction m with
  | zero => simp; linarith
  | succ m ih =>
    have hsplit : ∑ l ∈ Finset.Icc 1 (m + 1), r ^ l =
        r + r * ∑ l ∈ Finset.Icc 1 m, r ^ l := by
      cases m with
      | zero => simp
      | succ m =>
        have hIcc : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
          ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), pow_one]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun l _ ↦ l - 1) ?_ ?_ ?_ ?_
        · intro l hl
          simp only [Finset.mem_Icc] at hl ⊢; omega
        · intro l1 hl1 l2 hl2 h
          simp only [Finset.mem_Icc] at hl1 hl2; omega
        · intro l hl
          simp only [Finset.mem_Icc] at hl
          exact ⟨l + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro l hl
          simp only [Finset.mem_Icc] at hl
          have : l = (l - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
    rw [hsplit]
    have hle : r * ∑ l ∈ Finset.Icc 1 m, r ^ l ≤ (1 / 2) * (2 * r) :=
      mul_le_mul hr ih (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr0 _) (by norm_num)
    linarith

end ElemSym

/-! ### Exact posterior decomposition `appR:eq:decomp` and uniform `w̄` bound -/

section Decomp

/-- Sum of posterior odds of `k`-variable pure supermodels: `R_k = ∑_{|A|=k, A ⊆ S₀ᶜ} θ_A`
(`appR:eq:decomp`). -/
noncomputable def Radd (s : Scales) {n p : ℕ} (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (πn : ℝ) (S0 : Finset (Fin p)) (k : ℕ) : ℝ :=
  ∑ A ∈ (S0ᶜ).powersetCard k,
    regPosterior s Y X πn Finset.univ (S0 ∪ A) / regPosterior s Y X πn Finset.univ S0

/-- Sum of posterior odds of capped supports that omit at least one true variable: `R_o`
(`appR:eq:decomp`). -/
noncomputable def Romit (s : Scales) {n p : ℕ} (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (πn : ℝ) (S0 : Finset (Fin p)) (sbar : ℕ) : ℝ :=
  ∑ S ∈ (capClass p sbar).filter (fun S ↦ ¬ S0 ⊆ S),
    regPosterior s Y X πn Finset.univ S / regPosterior s Y X πn Finset.univ S0

/-- Limiting Poisson-vanishing probability `F = {∑_{k=0}^{s̄ - |S₀|} μ^k / k!}⁻¹`
of Proposition `appR:prop:bench`(b). -/
noncomputable def poissonLim (s : Scales) (n p s0 sbar : ℕ) (πn : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (sbar - s0 + 1), regMu s n p s0 πn ^ k / (k.factorial : ℝ))⁻¹

lemma Radd_zero (s : Scales) {n p : ℕ} (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {πn : ℝ} (hπ0 : 0 < πn) (hπ1 : πn < 1) (S0 : Finset (Fin p)) :
    Radd s Y X πn S0 0 = 1 := by
  unfold Radd
  rw [Finset.powersetCard_zero, Finset.sum_singleton, Finset.union_empty]
  exact div_self (regPosterior_pos s Y X hπ0 hπ1 (Finset.mem_univ S0)).ne'

lemma Radd_nonneg (s : Scales) {n p : ℕ} (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {πn : ℝ} (hπ0 : 0 < πn) (hπ1 : πn < 1) (S0 : Finset (Fin p)) (k : ℕ) :
    0 ≤ Radd s Y X πn S0 k :=
  Finset.sum_nonneg fun _ _ ↦
    div_nonneg (regPosterior_nonneg s Y X hπ0 hπ1 _ _) (regPosterior_nonneg s Y X hπ0 hπ1 _ _)

lemma Romit_nonneg (s : Scales) {n p : ℕ} (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {πn : ℝ} (hπ0 : 0 < πn) (hπ1 : πn < 1) (S0 : Finset (Fin p)) (sbar : ℕ) :
    0 ≤ Romit s Y X πn S0 sbar :=
  Finset.sum_nonneg fun _ _ ↦
    div_nonneg (regPosterior_nonneg s Y X hπ0 hπ1 _ _) (regPosterior_nonneg s Y X hπ0 hπ1 _ _)

lemma regMu_nonneg (s : Scales) {n p s0 : ℕ} (hs0 : s0 ≤ p) (πn : ℝ) :
    0 ≤ regMu s n p s0 πn := by
  unfold regMu
  have : (0 : ℝ) ≤ (p : ℝ) - s0 := by
    have : (s0 : ℝ) ≤ p := by exact_mod_cast hs0
    linarith
  positivity

lemma one_le_poissonLim_inv (s : Scales) {n p s0 : ℕ} (hs0 : s0 ≤ p) (sbar : ℕ) (πn : ℝ) :
    1 ≤ ∑ k ∈ Finset.range (sbar - s0 + 1), regMu s n p s0 πn ^ k / (k.factorial : ℝ) := by
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  have hnn : 0 ≤ ∑ k ∈ Finset.range (sbar - s0),
      regMu s n p s0 πn ^ (k + 1) / ((k + 1).factorial : ℝ) :=
    Finset.sum_nonneg fun k _ ↦
      div_nonneg (pow_nonneg (regMu_nonneg s hs0 πn) _) (Nat.cast_nonneg _)
  linarith

lemma poissonLim_eq_one_of_eq (s : Scales) (n p s0 : ℕ) (πn : ℝ) :
    poissonLim s n p s0 s0 πn = 1 := by
  simp [poissonLim]

lemma poissonLim_le_inv_one_add (s : Scales) {n p s0 sbar : ℕ} (hs0 : s0 ≤ p)
    (h1 : s0 + 1 ≤ sbar) (πn : ℝ) :
    poissonLim s n p s0 sbar πn ≤ (1 + regMu s n p s0 πn)⁻¹ := by
  unfold poissonLim
  have hmu := regMu_nonneg s (n := n) hs0 πn
  refine inv_anti₀ (by linarith) ?_
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (sbar - s0 + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]
    rcases hk with rfl | rfl <;> omega
  calc 1 + regMu s n p s0 πn
      = ∑ k ∈ ({0, 1} : Finset ℕ), regMu s n p s0 πn ^ k / (k.factorial : ℝ) := by
        rw [Finset.sum_pair (by norm_num)]; simp
    _ ≤ ∑ k ∈ Finset.range (sbar - s0 + 1), regMu s n p s0 πn ^ k / (k.factorial : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
          div_nonneg (pow_nonneg hmu k) (Nat.cast_nonneg _)

private lemma sum_capClass_split {p : ℕ} (S0 : Finset (Fin p)) {sbar : ℕ}
    (hsbar : S0.card ≤ sbar) (f : Finset (Fin p) → ℝ) :
    ∑ S ∈ capClass p sbar, f S =
      (∑ k ∈ Finset.range (sbar - S0.card + 1), ∑ A ∈ (S0ᶜ).powersetCard k, f (S0 ∪ A)) +
      ∑ S ∈ (capClass p sbar).filter (fun S ↦ ¬ S0 ⊆ S), f S := by
  rw [← Finset.sum_filter_add_sum_filter_not (capClass p sbar) (fun S ↦ S0 ⊆ S)]
  congr 1
  set supSet := (capClass p sbar).filter (fun S ↦ S0 ⊆ S)
  have hbij : ∑ S ∈ supSet, f S =
      ∑ A ∈ (Finset.range (sbar - S0.card + 1)).biUnion (fun k ↦ (S0ᶜ).powersetCard k),
        f (S0 ∪ A) := by
    refine Finset.sum_bij (fun S _ ↦ S \ S0) ?_ ?_ ?_ ?_
    · intro S hS
      have hS' := Finset.mem_filter.mp hS
      have hScard : S.card ≤ sbar := (Finset.mem_filter.mp hS'.1).2
      have hSsub : S0 ⊆ S := hS'.2
      rw [Finset.mem_biUnion]
      refine ⟨(S \ S0).card, ?_, ?_⟩
      · rw [Finset.mem_range, Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub]; omega
      · rw [Finset.mem_powersetCard]
        refine ⟨fun j hj ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2, rfl⟩
    · intro S1 hS1 S2 hS2 heq
      have h1 : S0 ⊆ S1 := (Finset.mem_filter.mp hS1).2
      have h2 : S0 ⊆ S2 := (Finset.mem_filter.mp hS2).2
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
    · intro A hA
      rw [Finset.mem_biUnion] at hA
      obtain ⟨k, hk, hA'⟩ := hA
      rw [Finset.mem_range] at hk
      rw [Finset.mem_powersetCard] at hA'
      have hdisj : Disjoint S0 A := Finset.disjoint_left.mpr fun j hjS hjA ↦
        Finset.mem_compl.mp (hA'.1 hjA) hjS
      refine ⟨S0 ∪ A, ?_, Finset.union_sdiff_cancel_left hdisj⟩
      rw [Finset.mem_filter]
      refine ⟨?_, Finset.subset_union_left⟩
      simp only [capClass, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.card_union_of_disjoint hdisj, hA'.2]
      omega
    · intro S hS
      have hsub : S0 ⊆ S := (Finset.mem_filter.mp hS).2
      rw [Finset.union_sdiff_of_subset hsub]
  rw [hbij, Finset.sum_biUnion]
  intro k1 _ k2 _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro A h1 h2
  have c1 := (Finset.mem_powersetCard.mp h1).2
  have c2 := (Finset.mem_powersetCard.mp h2).2
  exact hne (c1.symm.trans c2)

/-- Display `appR:eq:decomp`: for `|S₀| ≤ s̄` and `0 < π_n < 1`,
`Π(S₀ ∣ Y, X, 𝒞)⁻¹ = ∑_{k=0}^{s̄ - |S₀|} R_k + R_o`.

Status: proved. -/
theorem eq_decomp (s : Scales) {n p : ℕ} (Y : Fin n → ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {πn : ℝ} (hπ0 : 0 < πn) (hπ1 : πn < 1) {S0 : Finset (Fin p)} {sbar : ℕ}
    (hsbar : S0.card ≤ sbar) :
    (regPosterior s Y X πn (capClass p sbar) S0)⁻¹ =
      (∑ k ∈ Finset.range (sbar - S0.card + 1), Radd s Y X πn S0 k) +
      Romit s Y X πn S0 sbar := by
  have hS0C : S0 ∈ capClass p sbar := by simp [capClass, hsbar]
  have hpeq := regPosterior_eq s Y X hπ0 hπ1 (capClass p sbar) S0
  simp only [hS0C, ite_true] at hpeq
  have hratio : ∀ S : Finset (Fin p),
      regWeight s Y X πn S / regWeight s Y X πn S0 =
        regPosterior s Y X πn Finset.univ S / regPosterior s Y X πn Finset.univ S0 := fun S ↦
    (regPosterior_div s Y X hπ0 hπ1 (Finset.mem_univ S0) (Finset.mem_univ S)).symm
  have h1 : (regPosterior s Y X πn (capClass p sbar) S0)⁻¹ =
      ∑ T ∈ capClass p sbar,
        regPosterior s Y X πn Finset.univ T / regPosterior s Y X πn Finset.univ S0 := by
    rw [hpeq, inv_div, Finset.sum_div]
    exact Finset.sum_congr rfl fun T _ ↦ hratio T
  rw [h1]
  unfold Radd Romit
  exact sum_capClass_split S0 hsbar
    (fun T ↦ regPosterior s Y X πn Finset.univ T / regPosterior s Y X πn Finset.univ S0)

/-- On `𝓔_K`, for `1 ≤ k ≤ K`, `e_k(w⁻_k) ≤ R_k ≤ e_k(w⁺_k)` (`appR:sec:proof`, line 6557). -/
lemma Radd_bounds_on_regEvent (s : Scales) {B CR : ℝ} (hCR : 1 ≤ CR) {n p K : ℕ}
    {θ : Truth n p} (hR1 : R1At B CR θ) (hn : 0 < n) (h2s : 2 * θ.supp.card ≤ n)
    (hP3 : 3 ≤ p - θ.supp.card)
    (hsnlog : (θ.supp.card : ℝ) + Real.log (Real.exp 1 * (p - θ.supp.card : ℕ)) ≤ n)
    {πn : ℝ} (hπ0 : 0 < πn) (hπ1 : πn < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (heps1 : epsOne (n - θ.supp.card) (p - θ.supp.card) < 1)
    (hdel1 : deltaK (n - θ.supp.card) (p - θ.supp.card) k < 1)
    {ω : Noise n p} (hω : ω ∈ regEvent s CR θ K) :
    let s0 := θ.supp.card
    let P := p - s0
    elemSym (fun r : Fin P ↦ weightMinus s CR n s0 P k πn (zetaVec s hn θ ω r)) k ≤
      Radd s (regY s θ ω) (regX s θ ω) πn θ.supp k ∧
    Radd s (regY s θ ω) (regX s θ ω) πn θ.supp k ≤
      elemSym (fun r : Fin P ↦ weightPlus s B CR n s0 P k πn (zetaVec s hn θ ω r)) k := by
  intro s0 P
  -- Reindex `A ∈ (θ.suppᶜ).powersetCard k` to `B ∈ (Finset.univ : Finset (Fin P)).powersetCard k`
  have hreidx : ∀ f : ℝ → ℝ,
      ∑ A ∈ (θ.suppᶜ).powersetCard k, ∏ j ∈ A, f (zetaScore s hn θ ω j) =
        elemSym (fun r : Fin P ↦ f (zetaVec s hn θ ω r)) k := fun f ↦ by
    unfold elemSym
    refine Finset.sum_bij
      (fun A _ ↦ Finset.univ.filter (fun r : Fin P ↦ ((complEquiv θ).symm r).1 ∈ A))
      ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_powersetCard] at hA ⊢
      refine ⟨Finset.subset_univ _, ?_⟩
      have hcard : (Finset.univ.filter (fun r : Fin P ↦ ((complEquiv θ).symm r).1 ∈ A)).card =
          A.card := by
        refine Finset.card_bij (fun r _ ↦ ((complEquiv θ).symm r).1)
          (fun r hr ↦ (Finset.mem_filter.mp hr).2)
          (fun r1 _ r2 _ h ↦ (complEquiv θ).symm.injective (Subtype.ext h))
          (fun j hj ↦ ⟨complEquiv θ ⟨j, hA.1 hj⟩, by simp [hj], by simp⟩)
      rw [hcard, hA.2]
    · intro A1 hA1 A2 hA2 heq
      have h1 := (Finset.mem_powersetCard.mp hA1).1
      have h2 := (Finset.mem_powersetCard.mp hA2).1
      ext j
      by_cases hj : j ∈ θ.suppᶜ
      · have hmem : complEquiv θ ⟨j, hj⟩ ∈
            Finset.univ.filter (fun r : Fin P ↦ ((complEquiv θ).symm r).1 ∈ A1) ↔
            complEquiv θ ⟨j, hj⟩ ∈
            Finset.univ.filter (fun r : Fin P ↦ ((complEquiv θ).symm r).1 ∈ A2) := by rw [heq]
        simpa using hmem
      · exact ⟨fun h ↦ absurd (h1 h) hj, fun h ↦ absurd (h2 h) hj⟩
    · intro B hB
      rw [Finset.mem_powersetCard] at hB
      let A : Finset (Fin p) := B.image (fun r ↦ ((complEquiv θ).symm r).1)
      refine ⟨A, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
          exact ((complEquiv θ).symm r).2
        · rw [Finset.card_image_of_injective _
            (fun r1 r2 h ↦ (complEquiv θ).symm.injective (Subtype.ext h)), hB.2]
      · ext r
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨r', hr', heq⟩
          have : r' = r := (complEquiv θ).symm.injective (Subtype.ext heq)
          rwa [← this]
        · intro hr; exact ⟨r, hr, rfl⟩
    · intro A hA
      have hAsub := (Finset.mem_powersetCard.mp hA).1
      symm
      refine Finset.prod_bij (fun r _ ↦ ((complEquiv θ).symm r).1)
        (fun r hr ↦ (Finset.mem_filter.mp hr).2)
        (fun r1 _ r2 _ h ↦ (complEquiv θ).symm.injective (Subtype.ext h))
        (fun j hj ↦ ⟨complEquiv θ ⟨j, hAsub hj⟩, by simp [hj], by simp⟩)
        (fun r _ ↦ rfl)
  rw [← hreidx (weightMinus s CR n s0 P k πn), ← hreidx (weightPlus s B CR n s0 P k πn)]
  unfold Radd
  have hterm : ∀ A ∈ (θ.suppᶜ).powersetCard k,
      ∏ j ∈ A, weightMinus s CR n s0 P k πn (zetaScore s hn θ ω j) ≤
        regPosterior s (regY s θ ω) (regX s θ ω) πn Finset.univ (θ.supp ∪ A) /
          regPosterior s (regY s θ ω) (regX s θ ω) πn Finset.univ θ.supp ∧
      regPosterior s (regY s θ ω) (regX s θ ω) πn Finset.univ (θ.supp ∪ A) /
          regPosterior s (regY s θ ω) (regX s θ ω) πn Finset.univ θ.supp ≤
        ∏ j ∈ A, weightPlus s B CR n s0 P k πn (zetaScore s hn θ ω j) := by
    intro A hA
    have hA' := Finset.mem_powersetCard.mp hA
    have hdisj : Disjoint A θ.supp :=
      Finset.disjoint_left.mpr fun j hjA hjS ↦ Finset.mem_compl.mp (hA'.1 hjA) hjS
    have hprod := eq_prod s hCR hR1 hn h2s hP3 hsnlog hπ0 hπ1 hdisj
      (by omega) (by omega) (Finset.mem_univ _) (Finset.mem_univ _) heps1 (by rwa [hA'.2]) hω
    simpa only [hA'.2] using hprod
  exact ⟨Finset.sum_le_sum fun A hA ↦ (hterm A hA).1,
    Finset.sum_le_sum fun A hA ↦ (hterm A hA).2⟩

/-- Pointwise uniform `w̄` bound on `{max_j ζ_j² ≤ u}` (`appR:sec:proof`, line 6514):
when `δ_k ≤ 1/2` and `log(e P) (|κ_k⁺ - 1| + δ_k⁺) ≤ r3KappaBound`,
`∑_{j ∉ S₀} w⁺_{k,j} ≤ barWConst * μ * (V / scale)`. -/
lemma sum_weightPlus_le_barW (s : Scales) {B CR : ℝ} (hCR : 0 < CR)
    {n p : ℕ} (hn : 0 < n) {θ : Truth n p} (h2s : 2 * θ.supp.card ≤ n)
    (hP3 : 3 ≤ p - θ.supp.card) (k : ℕ) (πn : ℝ)
    (hdel_half : deltaK (n - θ.supp.card) (p - θ.supp.card) k ≤ 1 / 2)
    (hkap_bd : Real.log (Real.exp 1 * (p - θ.supp.card : ℕ)) *
      (|kappaPlus s B CR n θ.supp.card (p - θ.supp.card) k - 1| +
        deltaPlus s CR n θ.supp.card (p - θ.supp.card) k) ≤ r3KappaBound s B CR)
    {ω : Noise n p}
    (hmax : ∀ r : Fin (p - θ.supp.card), zetaVec s hn θ ω r ^ 2 ≤ uLevel (p - θ.supp.card)) :
    let s0 := θ.supp.card
    let P := p - s0
    ∑ j ∈ θ.suppᶜ, weightPlus s B CR n s0 P k πn (zetaScore s hn θ ω j) ≤
      barWConst s B CR * regMu s n p s0 πn *
        (expHalfSqSum P (zetaVec s hn θ ω) / expHalfSqScale P) := by
  intro s0 P
  set m := n - s0
  have hsn : s0 < n := by omega
  have hs0p : s0 ≤ p := by simpa [s0] using Finset.card_le_univ θ.supp
  have hdel1 : deltaK m P k < 1 := by linarith
  have hmu_eq := mu_eq_prefactor_mul_scale s (n := n) hs0p hP3 πn
  have hlog : 1 < Real.log P := one_lt_log_of_three_le hP3
  have hP0 : (0 : ℝ) < P := by positivity
  have hsc : 0 < expHalfSqScale P := by unfold expHalfSqScale; positivity
  have hτx := s.τx_pos
  have hmu_pos : 0 < regMu s n p s0 πn := by rw [← hmu_eq]; positivity
  have hVr_nn : 0 ≤ expHalfSqSum P (zetaVec s hn θ ω) / expHalfSqScale P :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) hsc.le
  have hhi := (sum_weights_div_mu_bounds s (B := B) hCR hn hsn hP3 k πn hdel1 hmax).2
  -- `√(n / (m (1 - δ_k))) ≤ 2`
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_ge : (n : ℝ) / 2 ≤ m := by
    have : (m : ℝ) = (n : ℝ) - s0 := Nat.cast_sub hsn.le
    have : 2 * (s0 : ℝ) ≤ n := by exact_mod_cast h2s
    linarith
  have hden_ge : (n : ℝ) / 4 ≤ (m : ℝ) * (1 - deltaK m P k) := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - deltaK m P k := by linarith
    nlinarith
  have hsqrt_le : Real.sqrt ((n : ℝ) / ((m : ℝ) * (1 - deltaK m P k))) ≤ 2 := by
    have h4 : (n : ℝ) / ((m : ℝ) * (1 - deltaK m P k)) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    calc Real.sqrt ((n : ℝ) / ((m : ℝ) * (1 - deltaK m P k)))
        ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  -- `|κ⁺ - 1| * u / 2 ≤ 3 * r3KappaBound / 2`
  have hexp_le : Real.exp (|kappaPlus s B CR n s0 P k - 1| * uLevel P / 2) ≤
      Real.exp (3 * r3KappaBound s B CR / 2) := by
    apply Real.exp_le_exp.mpr
    have hu := uLevel_le_three_log hP3
    have hdp := deltaPlus_nonneg s hCR n s0 P k hP3
    have hL1 := one_le_log_exp_mul hP3
    have hLkp : Real.log (Real.exp 1 * P) * |kappaPlus s B CR n s0 P k - 1| ≤
        r3KappaBound s B CR := by
      have : 0 ≤ Real.log (Real.exp 1 * P) * deltaPlus s CR n s0 P k := by positivity
      linarith [show Real.log (Real.exp 1 * P) *
          (|kappaPlus s B CR n s0 P k - 1| + deltaPlus s CR n s0 P k) =
        Real.log (Real.exp 1 * P) * |kappaPlus s B CR n s0 P k - 1| +
          Real.log (Real.exp 1 * P) * deltaPlus s CR n s0 P k by ring]
    have h1 : |kappaPlus s B CR n s0 P k - 1| * uLevel P ≤
        3 * r3KappaBound s B CR := by
      calc |kappaPlus s B CR n s0 P k - 1| * uLevel P
          ≤ |kappaPlus s B CR n s0 P k - 1| * (3 * Real.log (Real.exp 1 * P)) :=
            mul_le_mul_of_nonneg_left hu (abs_nonneg _)
        _ = 3 * (Real.log (Real.exp 1 * P) * |kappaPlus s B CR n s0 P k - 1|) := by ring
        _ ≤ 3 * r3KappaBound s B CR := by linarith
    linarith
  have hprod_le : Real.sqrt ((n : ℝ) / ((m : ℝ) * (1 - deltaK m P k))) *
      Real.exp (|kappaPlus s B CR n s0 P k - 1| * uLevel P / 2) ≤ barWConst s B CR := by
    unfold barWConst
    exact mul_le_mul hsqrt_le hexp_le (Real.exp_pos _).le (by norm_num)
  have hinv_le : (regMu s n p s0 πn)⁻¹ *
      ∑ j ∈ θ.suppᶜ, weightPlus s B CR n s0 P k πn (zetaScore s hn θ ω j) ≤
      barWConst s B CR * (expHalfSqSum P (zetaVec s hn θ ω) / expHalfSqScale P) :=
    hhi.trans (mul_le_mul_of_nonneg_right hprod_le hVr_nn)
  have hmul := mul_le_mul_of_nonneg_left hinv_le hmu_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hmu_pos.ne', one_mul] at hmul
  linarith [show regMu s n p s0 πn *
      (barWConst s B CR * (expHalfSqSum P (zetaVec s hn θ ω) / expHalfSqScale P)) =
    barWConst s B CR * regMu s n p s0 πn *
      (expHalfSqSum P (zetaVec s hn θ ω) / expHalfSqScale P) by ring]

/-- Pointwise bound `R_k ≤ w̄^k / k!` for all `0 ≤ k ≤ K` on `𝓔_K ∩ {max ζ² ≤ u}`
(`appR:sec:proof`, line 6558). -/
lemma Radd_le_barW_pow (s : Scales) {B CR : ℝ} (hCR : 1 ≤ CR) {n p K : ℕ}
    {θ : Truth n p} (hR1 : R1At B CR θ) (hn : 0 < n) (h2s : 2 * θ.supp.card ≤ n)
    (hP3 : 3 ≤ p - θ.supp.card)
    (hsnlog : (θ.supp.card : ℝ) + Real.log (Real.exp 1 * (p - θ.supp.card : ℕ)) ≤ n)
    {πn : ℝ} (hπ0 : 0 < πn) (hπ1 : πn < 1)
    (heps1 : epsOne (n - θ.supp.card) (p - θ.supp.card) < 1)
    (hR3k : ∀ k, 1 ≤ k → k ≤ K →
      deltaK (n - θ.supp.card) (p - θ.supp.card) k ≤ 1 / 2 ∧
      Real.log (Real.exp 1 * (p - θ.supp.card : ℕ)) *
        (|kappaPlus s B CR n θ.supp.card (p - θ.supp.card) k - 1| +
          deltaPlus s CR n θ.supp.card (p - θ.supp.card) k) ≤ r3KappaBound s B CR)
    {ω : Noise n p} (hω : ω ∈ regEvent s CR θ K)
    (hmax : ∀ r : Fin (p - θ.supp.card), zetaVec s hn θ ω r ^ 2 ≤ uLevel (p - θ.supp.card))
    {k : ℕ} (hkK : k ≤ K) :
    let s0 := θ.supp.card
    let P := p - s0
    let wbar := barWConst s B CR * regMu s n p s0 πn *
      (expHalfSqSum P (zetaVec s hn θ ω) / expHalfSqScale P)
    Radd s (regY s θ ω) (regX s θ ω) πn θ.supp k ≤ wbar ^ k / (k.factorial : ℝ) := by
  intro s0 P wbar
  cases k with
  | zero =>
    rw [Radd_zero s _ _ hπ0 hπ1]; simp
  | succ k =>
    have hCR0 : 0 < CR := by linarith
    obtain ⟨hdel_half, hkap_bd⟩ := hR3k (k + 1) (Nat.succ_pos k) hkK
    have hdel1 : deltaK (n - s0) P (k + 1) < 1 := by linarith
    have hRle := (Radd_bounds_on_regEvent s hCR hR1 hn h2s hP3 hsnlog hπ0 hπ1
      (Nat.succ_pos k) hkK heps1 hdel1 hω).2
    have helem := elemSym_le_pow_div_factorial
      (w := fun r : Fin P ↦ weightPlus s B CR n s0 P (k + 1) πn (zetaVec s hn θ ω r))
      (fun r ↦ weightPlus_nonneg _ _ _ _ _ _ _ _ _) (k + 1)
    have hsum_eq : ∑ r : Fin P, weightPlus s B CR n s0 P (k + 1) πn (zetaVec s hn θ ω r) =
        ∑ j ∈ θ.suppᶜ, weightPlus s B CR n s0 P (k + 1) πn (zetaScore s hn θ ω j) := by
      rw [← Finset.sum_coe_sort (θ.suppᶜ)]
      exact (complEquiv θ).symm.sum_comp
        (fun j : ↥(θ.suppᶜ) ↦ weightPlus s B CR n s0 P (k + 1) πn (zetaScore s hn θ ω j.1))
    have hsum_le := sum_weightPlus_le_barW s hCR0 hn h2s hP3 (k + 1) πn hdel_half hkap_bd hmax
    have hsum_nn : 0 ≤ ∑ j ∈ θ.suppᶜ,
        weightPlus s B CR n s0 P (k + 1) πn (zetaScore s hn θ ω j) :=
      Finset.sum_nonneg fun _ _ ↦ weightPlus_nonneg _ _ _ _ _ _ _ _ _
    calc Radd s (regY s θ ω) (regX s θ ω) πn θ.supp (k + 1)
        ≤ elemSym (fun r : Fin P ↦ weightPlus s B CR n s0 P (k + 1) πn (zetaVec s hn θ ω r))
            (k + 1) := hRle
      _ ≤ (∑ r : Fin P, weightPlus s B CR n s0 P (k + 1) πn (zetaVec s hn θ ω r)) ^ (k + 1) /
            ((k + 1).factorial : ℝ) := helem
      _ = (∑ j ∈ θ.suppᶜ, weightPlus s B CR n s0 P (k + 1) πn (zetaScore s hn θ ω j)) ^ (k + 1) /
            ((k + 1).factorial : ℝ) := by rw [hsum_eq]
      _ ≤ wbar ^ (k + 1) / ((k + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hsum_nn hsum_le _) (Nat.cast_nonneg _)

end Decomp

/-! ### Omission constants, `appR:eq:lmin`, `appR:eq:D1`, and `appR:eq:R` -/

section Omissions

/-- Explicit constant `C_2 = ((C_R + τ_β⁻²) / (2 π σ²))^{1/2}` (`appR:sec:proof`, line 6568). -/
noncomputable def regC2 (s : Scales) (CR : ℝ) : ℝ :=
  Real.sqrt ((CR + (s.τβ ^ 2)⁻¹) / (2 * π * s.σ ^ 2))

/-- Explicit constant `C_3 = min((2 C_R)⁻¹, τ_x² σ² / 8)` (`appR:eq:lmin`). -/
noncomputable def regC3 (s : Scales) (CR : ℝ) : ℝ :=
  min ((2 * CR)⁻¹) (s.τx ^ 2 * s.σ ^ 2 / 8)

/-- Explicit constant `C_4 = 2 (C_R B² + 2 σ²) / (C_3 τ_β²)` (`appR:sec:proof`, line 6590). -/
noncomputable def regC4 (s : Scales) (B CR : ℝ) : ℝ :=
  2 * (CR * B ^ 2 + 2 * s.σ ^ 2) / (regC3 s CR * s.τβ ^ 2)

/-- Explicit constant `C_5 = 4752 C_R` (`appR:eq:D1`). -/
noncomputable def regC5 (CR : ℝ) : ℝ := 4752 * CR

/-- Explicit prefactor `C_0 = exp(C_5 / 2 + C_4 / (2 σ²))` in `appR:eq:R`. -/
noncomputable def regC0 (s : Scales) (B CR : ℝ) : ℝ :=
  Real.exp (regC5 CR / 2 + regC4 s B CR / (2 * s.σ ^ 2))

/-- Signal excess `Ω^{sig} = C_3 n b_{min}² / (16 σ²) - W - log C_2 - log s₀`
(`appR:sec:proof`, line 6618). -/
noncomputable def omegaSig (s : Scales) (CR : ℝ) (n s0 : ℕ) (πn bmin : ℝ) : ℝ :=
  regC3 s CR * n * bmin ^ 2 / (16 * s.σ ^ 2) - regW s n πn -
    Real.log (regC2 s CR) - Real.log s0

lemma regC2_pos (s : Scales) {CR : ℝ} (hCR : 0 < CR) : 0 < regC2 s CR := by
  unfold regC2; have := s.σ_pos; have := s.τβ_pos; positivity

lemma regC3_pos (s : Scales) {CR : ℝ} (hCR : 0 < CR) : 0 < regC3 s CR := by
  unfold regC3; have := s.σ_pos; have := s.τx_pos; exact lt_min (by positivity) (by positivity)

lemma regC4_nonneg (s : Scales) (B : ℝ) {CR : ℝ} (hCR : 0 < CR) : 0 ≤ regC4 s B CR := by
  unfold regC4; have := regC3_pos s hCR; have := s.σ_pos; have := s.τβ_pos; positivity

lemma regC5_nonneg {CR : ℝ} (hCR : 0 ≤ CR) : 0 ≤ regC5 CR := by unfold regC5; positivity

lemma regC0_pos (s : Scales) (B CR : ℝ) : 0 < regC0 s B CR := Real.exp_pos _

private lemma sqNorm_pos_of_ne {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < sqNorm v := by
  have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (f := fun j ↦ v j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))

private lemma sqNorm_zero' {ι : Type*} [Fintype ι] : sqNorm (0 : ι → ℝ) = 0 := by
  simp [sqNorm]

private lemma posDef_of_quad_pos {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hMT : Mᵀ = M) (hpos : ∀ v : ι → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v)) :
    M.PosDef := by
  classical
  exact Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_transpose hMT, fun v hv ↦ by simpa using hpos v hv⟩

private lemma sum_subtype_union_split {α : Type*} [DecidableEq α] {S1 S2 T : Finset α}
    (hdisj : Disjoint S1 S2) (hu : S1 ∪ S2 = T) (f : ↥T → ℝ) :
    ∑ x : ↥T, f x =
      (∑ x : ↥S1, f ⟨x.1, hu ▸ Finset.mem_union_left S2 x.2⟩) +
      ∑ x : ↥S2, f ⟨x.1, hu ▸ Finset.mem_union_right S1 x.2⟩ := by
  let f' : α → ℝ := fun a ↦ if h : a ∈ T then f ⟨a, h⟩ else 0
  have hT : ∑ x : ↥T, f x = ∑ a ∈ T, f' a := by
    rw [← Finset.sum_coe_sort T f']
    exact Finset.sum_congr rfl fun x _ ↦ by simp [f', x.2]
  have h1 : ∑ x : ↥S1, f ⟨x.1, hu ▸ Finset.mem_union_left S2 x.2⟩ = ∑ a ∈ S1, f' a := by
    rw [← Finset.sum_coe_sort S1 f']
    exact Finset.sum_congr rfl fun x _ ↦ by
      have hxT : x.1 ∈ T := hu ▸ Finset.mem_union_left S2 x.2
      simp [f', hxT]
  have h2 : ∑ x : ↥S2, f ⟨x.1, hu ▸ Finset.mem_union_right S1 x.2⟩ = ∑ a ∈ S2, f' a := by
    rw [← Finset.sum_coe_sort S2 f']
    exact Finset.sum_congr rfl fun x _ ↦ by
      have hxT : x.1 ∈ T := hu ▸ Finset.mem_union_right S1 x.2
      simp [f', hxT]
  rw [hT, h1, h2, ← hu, Finset.sum_union hdisj]

private lemma sum_subtype_subset_ext {α : Type*} {S T : Finset α}
    (hST : S ⊆ T) (f : ↥T → ℝ) (hzero : ∀ j : ↥T, j.1 ∉ S → f j = 0) :
    ∑ x : ↥T, f x = ∑ x : ↥S, f ⟨x.1, hST x.2⟩ := by
  classical
  let f' : α → ℝ := fun a ↦ if h : a ∈ T then f ⟨a, h⟩ else 0
  have hT : ∑ x : ↥T, f x = ∑ a ∈ T, f' a := by
    rw [← Finset.sum_coe_sort T f']
    exact Finset.sum_congr rfl fun x _ ↦ by simp [f', x.2]
  have hS : ∑ x : ↥S, f ⟨x.1, hST x.2⟩ = ∑ a ∈ S, f' a := by
    rw [← Finset.sum_coe_sort S f']
    exact Finset.sum_congr rfl fun x _ ↦ by simp [f', hST x.2]
  rw [hT, hS]
  symm
  refine Finset.sum_subset hST fun a haT haS ↦ ?_
  simp only [f', haT, dite_true]
  exact hzero ⟨a, haT⟩ haS

/-- Display `appR:eq:lmin`: on `𝓔_K`, for `A ⊆ S₀ᶜ` with `|A| ≤ K`,
`‖X_{S₀ ∪ A} u‖² ≥ C_3 n ‖u‖²` whenever `2|S₀| ≤ n` and (if `A ≠ ∅`) `δ_{|A|} ≤ 1/2`
and `η_{|A|}² ≤ τ_x² σ² n / 8`.

Status: proved. -/
theorem eq_lmin (s : Scales) {B CR : ℝ} (hCR : 0 < CR) {n p K : ℕ} {θ : Truth n p}
    (hR1 : R1At B CR θ) (hn : 0 < n) (h2s : 2 * θ.supp.card ≤ n)
    {ω : Noise n p} (hω : ω ∈ regEvent s CR θ K)
    {A : Finset (Fin p)} (hdisj : Disjoint A θ.supp) (hkK : A.card ≤ K)
    (hdel : 1 ≤ A.card → deltaK (n - θ.supp.card) (p - θ.supp.card) A.card ≤ 1 / 2)
    (heta : 1 ≤ A.card → etaSq s θ.supp.card (p - θ.supp.card) A.card ≤
      s.τx ^ 2 * s.σ ^ 2 * n / 8)
    (u : ↥(θ.supp ∪ A) → ℝ) :
    regC3 s CR * n * sqNorm u ≤ sqNorm (Xcol (regX s θ ω) (θ.supp ∪ A) *ᵥ u) := by
  set X := regX s θ ω
  have hG0 : ((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp).PosDef := by
    refine posDef_of_quad_pos (by ext i j; simp [Matrix.mul_apply, mul_comm]) fun v hv ↦ ?_
    exact lt_of_lt_of_le (mul_pos (by positivity) (sqNorm_pos_of_ne hv)) (hR1.1 v).1
  by_cases hA : A.card = 0
  · have hAe : A = ∅ := Finset.card_eq_zero.mp hA
    let u0 : ↥θ.supp → ℝ := fun j ↦ u ⟨j.1, Finset.mem_union_left A j.2⟩
    have hsq_u : sqNorm u = sqNorm u0 := by
      unfold sqNorm
      exact sum_subtype_subset_ext Finset.subset_union_left (fun j ↦ u j ^ 2)
        fun j hj ↦ absurd (by simpa [hAe] using j.2) hj
    have hXu : Xcol X (θ.supp ∪ A) *ᵥ u = Xcol θ.X0 θ.supp *ᵥ u0 := by
      ext i
      simp only [mulVec, dotProduct, Xcol]
      rw [sum_subtype_subset_ext Finset.subset_union_left (fun j ↦ X i j.1 * u j)
        fun j hj ↦ absurd (by simpa [hAe] using j.2) hj]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [X, regX, j.2, u0]
    rw [hsq_u, hXu]
    have hq : sqNorm (Xcol θ.X0 θ.supp *ᵥ u0) =
        u0 ⬝ᵥ (((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp) *ᵥ u0) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
        ← sqNorm_eq_dot]
    rw [hq]
    have h1 := (hR1.1 u0).1
    have hC3 : regC3 s CR ≤ (2 * CR)⁻¹ := min_le_left _ _
    have h2 : (2 * CR)⁻¹ * n ≤ n / CR := by
      rw [div_eq_mul_inv]
      have hinv : (2 * CR)⁻¹ ≤ CR⁻¹ := inv_anti₀ hCR (by linarith)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc regC3 s CR * n * sqNorm u0 ≤ (2 * CR)⁻¹ * n * sqNorm u0 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3 (Nat.cast_nonneg n))
            (sqNorm_nonneg u0)
      _ ≤ (n / CR) * sqNorm u0 := mul_le_mul_of_nonneg_right h2 (sqNorm_nonneg u0)
      _ ≤ _ := h1
  · have hk1 : 1 ≤ A.card := Nat.pos_of_ne_zero hA
    have hdel_le := hdel hk1
    have heta_le := heta hk1
    have hsn : θ.supp.card < n := by omega
    set m := n - θ.supp.card
    set P := p - θ.supp.card
    have hm_ge : (n : ℝ) / 2 ≤ m := by
      have : (m : ℝ) = (n : ℝ) - θ.supp.card := Nat.cast_sub hsn.le
      have : 2 * (θ.supp.card : ℝ) ≤ n := by exact_mod_cast h2s
      linarith
    have hm : 0 < m := by omega
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hσ := s.σ_pos; have hτx := s.τx_pos
    -- Split `u` into `q` on `θ.supp` and `q'` on `A`
    let q : ↥θ.supp → ℝ := fun j ↦ u ⟨j.1, Finset.mem_union_left A j.2⟩
    let q' : ↥A → ℝ := fun j ↦ u ⟨j.1, Finset.mem_union_right θ.supp j.2⟩
    have hsq_u : sqNorm u = sqNorm q + sqNorm q' := by
      unfold sqNorm
      exact sum_subtype_union_split hdisj.symm rfl (fun j ↦ u j ^ 2)
    have hXu : Xcol X (θ.supp ∪ A) *ᵥ u =
        Xcol θ.X0 θ.supp *ᵥ q + Xcol X A *ᵥ q' := by
      ext i
      simp only [mulVec, dotProduct, Pi.add_apply, Xcol]
      rw [sum_subtype_union_split hdisj.symm rfl (fun j ↦ X i j.1 * u j)]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by simp [X, regX, j.2, q]
    set P0 := projMat θ.X0 θ.supp
    have hPeq : projMat X θ.supp = P0 := by simp [P0, X, projMat, Xcol_regX_supp]
    have hG0X : ((Xcol X θ.supp)ᵀ * Xcol X θ.supp).PosDef := by
      simpa [X, Xcol_regX_supp] using hG0
    have hpyth := projMat_pythagoras θ.X0 hG0 (Xcol θ.X0 θ.supp *ᵥ q + Xcol X A *ᵥ q')
    have hP0_sum : P0 *ᵥ (Xcol θ.X0 θ.supp *ᵥ q + Xcol X A *ᵥ q') =
        Xcol θ.X0 θ.supp *ᵥ q + P0 *ᵥ (Xcol X A *ᵥ q') := by
      rw [mulVec_add, mulVec_mulVec, projMat_mul_Xcol θ.X0 hG0]
    have h1mP0_sum : (1 - P0) *ᵥ (Xcol θ.X0 θ.supp *ᵥ q + Xcol X A *ᵥ q') =
        (1 - P0) *ᵥ (Xcol X A *ᵥ q') := by
      rw [mulVec_add, mulVec_mulVec, compl_projMat_mul_Xcol θ.X0 hG0, zero_mulVec, zero_add]
    -- Young's inequality: `‖x + y‖² ≥ (1/2) ‖x‖² - ‖y‖²`
    have hyoung : ∀ x y : Fin n → ℝ, (1 / 2 : ℝ) * sqNorm x - sqNorm y ≤ sqNorm (x + y) := by
      intro x y
      have h1 := sqNorm_add_smul x y 1
      have h2 := sqNorm_add_smul x y 2
      have hnn := sqNorm_nonneg (x + (2 : ℝ) • y)
      rw [one_smul] at h1
      linarith
    have hX0q : (n : ℝ) / CR * sqNorm q ≤ sqNorm (Xcol θ.X0 θ.supp *ᵥ q) := by
      have hq : sqNorm (Xcol θ.X0 θ.supp *ᵥ q) =
          q ⬝ᵥ (((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp) *ᵥ q) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
          ← sqNorm_eq_dot]
      rw [hq]; exact (hR1.1 q).1
    obtain ⟨h_i, h_ii, _⟩ := hω.1 A hdisj hk1 hkK
    -- Bound `‖P0 X_A q'‖² ≤ η_k² ‖q'‖²`
    have hP0_bd : sqNorm (P0 *ᵥ (Xcol X A *ᵥ q')) ≤
        etaSq s θ.supp.card P A.card * sqNorm q' := by
      rw [mulVec_mulVec]
      set z := (P0 * Xcol X A) *ᵥ q'
      have hcs := abs_dot_le_opNormRect (P0 * Xcol X A) z q'
      rw [← sqNorm_eq_dot, abs_of_nonneg (sqNorm_nonneg z)] at hcs
      have hle : Real.sqrt (sqNorm z) ≤ opNormRect (P0 * Xcol X A) * Real.sqrt (sqNorm q') := by
        by_cases hz : sqNorm z = 0
        · rw [hz, Real.sqrt_zero]; exact mul_nonneg (opNormRect_nonneg _) (Real.sqrt_nonneg _)
        have hpos : 0 < Real.sqrt (sqNorm z) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm hz))
        have hsq : Real.sqrt (sqNorm z) * Real.sqrt (sqNorm z) = sqNorm z :=
          Real.mul_self_sqrt (sqNorm_nonneg _)
        exact le_of_mul_le_mul_left (by rw [hsq]; linarith) hpos
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rw [Real.sq_sqrt (sqNorm_nonneg z), mul_pow, Real.sq_sqrt (sqNorm_nonneg q')] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right h_ii (sqNorm_nonneg q'))
    -- Bound `‖(1 - P0) X_A q'‖² = q'ᵀ M_A q' ≥ (1/4) τ_x² σ² n ‖q'‖²`
    have hM_bd : s.τx ^ 2 * s.σ ^ 2 * n / 4 * sqNorm q' ≤
        sqNorm ((1 - P0) *ᵥ (Xcol X A *ᵥ q')) := by
      have hMeq : sqNorm ((1 - P0) *ᵥ (Xcol X A *ᵥ q')) = q' ⬝ᵥ (Mmat X θ.supp A *ᵥ q') := by
        rw [← hPeq, Mmat_quad X hG0X, hPeq]
      rw [hMeq]
      have htsm : 0 < s.τx ^ 2 * s.σ ^ 2 * m := by positivity
      have hMA_abs : |q' ⬝ᵥ (((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat X θ.supp A - 1) *ᵥ q')| ≤
          deltaK m P A.card * sqNorm q' :=
        (abs_quad_le_opNormSym _ q').trans (mul_le_mul_of_nonneg_right h_i (sqNorm_nonneg q'))
      have hMA_expr : q' ⬝ᵥ (((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat X θ.supp A - 1) *ᵥ q') =
          (s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ * (q' ⬝ᵥ (Mmat X θ.supp A *ᵥ q')) - sqNorm q' := by
        simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, ← sqNorm_eq_dot]
      rw [hMA_expr] at hMA_abs
      have h1 : (1 - deltaK m P A.card) * sqNorm q' ≤
          (s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ * (q' ⬝ᵥ (Mmat X θ.supp A *ᵥ q')) := by
        linarith [(abs_le.mp hMA_abs).1]
      have h2 : s.τx ^ 2 * s.σ ^ 2 * m * (1 - deltaK m P A.card) * sqNorm q' ≤
          q' ⬝ᵥ (Mmat X θ.supp A *ᵥ q') := by
        calc s.τx ^ 2 * s.σ ^ 2 * m * (1 - deltaK m P A.card) * sqNorm q'
            = (s.τx ^ 2 * s.σ ^ 2 * m) * ((1 - deltaK m P A.card) * sqNorm q') := by ring
          _ ≤ (s.τx ^ 2 * s.σ ^ 2 * m) *
              ((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ * (q' ⬝ᵥ (Mmat X θ.supp A *ᵥ q'))) :=
              mul_le_mul_of_nonneg_left h1 htsm.le
          _ = q' ⬝ᵥ (Mmat X θ.supp A *ᵥ q') := by field_simp
      have h3 : s.τx ^ 2 * s.σ ^ 2 * n / 4 ≤
          s.τx ^ 2 * s.σ ^ 2 * m * (1 - deltaK m P A.card) := by
        have h4 : (n : ℝ) / 4 ≤ (m : ℝ) * (1 - deltaK m P A.card) := by nlinarith
        nlinarith [mul_pos (sq_pos_of_pos hτx) (sq_pos_of_pos hσ)]
      exact (mul_le_mul_of_nonneg_right h3 (sqNorm_nonneg q')).trans h2
    -- Combine all bounds
    have hC3a : regC3 s CR ≤ (2 * CR)⁻¹ := min_le_left _ _
    have hC3b : regC3 s CR ≤ s.τx ^ 2 * s.σ ^ 2 / 8 := min_le_right _ _
    have hhalf : (1 / 2 : ℝ) * ((n : ℝ) / CR * sqNorm q) = (2 * CR)⁻¹ * n * sqNorm q := by
      field_simp
    have h1 := hyoung (Xcol θ.X0 θ.supp *ᵥ q) (P0 *ᵥ (Xcol X A *ᵥ q'))
    have h2 : (2 * CR)⁻¹ * n * sqNorm q ≤ (1 / 2 : ℝ) * sqNorm (Xcol θ.X0 θ.supp *ᵥ q) := by
      linarith
    have h3 : regC3 s CR * n * sqNorm q ≤ (2 * CR)⁻¹ * n * sqNorm q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3a (Nat.cast_nonneg n))
        (sqNorm_nonneg q)
    have h4 : regC3 s CR * n * sqNorm q' ≤ (s.τx ^ 2 * s.σ ^ 2 * n / 8) * sqNorm q' := by
      have : regC3 s CR * n ≤ s.τx ^ 2 * s.σ ^ 2 * n / 8 := by
        have := mul_le_mul_of_nonneg_right hC3b (Nat.cast_nonneg n); linarith
      exact mul_le_mul_of_nonneg_right this (sqNorm_nonneg q')
    have h5 : etaSq s θ.supp.card P A.card * sqNorm q' ≤
        (s.τx ^ 2 * s.σ ^ 2 * n / 8) * sqNorm q' :=
      mul_le_mul_of_nonneg_right heta_le (sqNorm_nonneg q')
    rw [hsq_u, hXu, hpyth, hP0_sum, h1mP0_sum]
    linarith

/-- Corollary of `eq_lmin`: if `X_Tᵀ X_T ⪰ c I` (`c > 0`), then for every `S ⊆ T`,
`X_Sᵀ X_S ⪰ c I` (hence positive definite), and for `O = T \ S`,
`‖(1 - P_S) X_O v‖² ≥ c ‖v‖²`. -/
lemma subset_gram_and_schur_ge {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {T S : Finset (Fin p)} (hST : S ⊆ T) {c : ℝ} (hc : 0 < c)
    (hT : ∀ u : ↥T → ℝ, c * sqNorm u ≤ sqNorm (Xcol X T *ᵥ u)) :
    ((Xcol X S)ᵀ * Xcol X S).PosDef ∧
    ((Xcol X T)ᵀ * Xcol X T).PosDef ∧
    ∀ v : ↥(T \ S) → ℝ, c * sqNorm v ≤ sqNorm ((1 - projMat X S) *ᵥ (Xcol X (T \ S) *ᵥ v)) := by
  have hT_pd : ((Xcol X T)ᵀ * Xcol X T).PosDef := by
    refine posDef_of_quad_pos (by ext i j; simp [Matrix.mul_apply, mul_comm]) fun u hu ↦ ?_
    have hq : u ⬝ᵥ (((Xcol X T)ᵀ * Xcol X T) *ᵥ u) = sqNorm (Xcol X T *ᵥ u) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
        ← sqNorm_eq_dot]
    rw [hq]
    exact lt_of_lt_of_le (mul_pos hc (sqNorm_pos_of_ne hu)) (hT u)
  -- Extend any `w : S → ℝ` by zero to `T → ℝ`
  have hS_lb : ∀ w : ↥S → ℝ, c * sqNorm w ≤ sqNorm (Xcol X S *ᵥ w) := by
    intro w
    let u : ↥T → ℝ := fun j ↦ if h : j.1 ∈ S then w ⟨j.1, h⟩ else 0
    have hsq : sqNorm u = sqNorm w := by
      unfold sqNorm
      rw [sum_subtype_subset_ext hST (fun j ↦ u j ^ 2) fun j hj ↦ by simp [u, hj]]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [u, j.2]
    have hX : Xcol X T *ᵥ u = Xcol X S *ᵥ w := by
      ext i
      simp only [mulVec, dotProduct, Xcol]
      rw [sum_subtype_subset_ext hST (fun j ↦ X i j.1 * u j) fun j hj ↦ by simp [u, hj]]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [u, j.2]
    rw [← hsq, ← hX]
    exact hT u
  have hS_pd : ((Xcol X S)ᵀ * Xcol X S).PosDef := by
    refine posDef_of_quad_pos (by ext i j; simp [Matrix.mul_apply, mul_comm]) fun w hw ↦ ?_
    have hq : w ⬝ᵥ (((Xcol X S)ᵀ * Xcol X S) *ᵥ w) = sqNorm (Xcol X S *ᵥ w) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
        ← sqNorm_eq_dot]
    rw [hq]
    exact lt_of_lt_of_le (mul_pos hc (sqNorm_pos_of_ne hw)) (hS_lb w)
  refine ⟨hS_pd, hT_pd, fun v ↦ ?_⟩
  -- Let `bS = -(X_Sᵀ X_S)⁻¹ X_Sᵀ X_O v`, so `(1 - P_S) X_O v = X_S bS + X_O v = X_T u`
  let bS : ↥S → ℝ := -(((Xcol X S)ᵀ * Xcol X S)⁻¹ *ᵥ ((Xcol X S)ᵀ *ᵥ (Xcol X (T \ S) *ᵥ v)))
  let u : ↥T → ℝ := fun j ↦
    if h : j.1 ∈ S then bS ⟨j.1, h⟩ else v ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, h⟩⟩
  have hdisj : Disjoint S (T \ S) := Finset.disjoint_sdiff
  have hunion : S ∪ (T \ S) = T := Finset.union_sdiff_of_subset hST
  have hsq_u : sqNorm u = sqNorm bS + sqNorm v := by
    unfold sqNorm
    rw [sum_subtype_union_split hdisj hunion (fun j ↦ u j ^ 2)]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [u, j.2]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        have hjS : j.1 ∉ S := (Finset.mem_sdiff.mp j.2).2
        simp [u, hjS]
  have hXu : Xcol X T *ᵥ u = (1 - projMat X S) *ᵥ (Xcol X (T \ S) *ᵥ v) := by
    have hsplit : Xcol X T *ᵥ u = Xcol X S *ᵥ bS + Xcol X (T \ S) *ᵥ v := by
      ext i
      simp only [mulVec, dotProduct, Pi.add_apply, Xcol]
      rw [sum_subtype_union_split hdisj hunion (fun j ↦ X i j.1 * u j)]
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [u, j.2]
      · exact Finset.sum_congr rfl fun j _ ↦ by
          have hjS : j.1 ∉ S := (Finset.mem_sdiff.mp j.2).2
          simp [u, hjS]
    rw [hsplit, sub_mulVec, one_mulVec]
    have hPb : Xcol X S *ᵥ bS = -(projMat X S *ᵥ (Xcol X (T \ S) *ᵥ v)) := by
      simp only [bS, projMat, mulVec_neg, mulVec_mulVec, Matrix.mul_assoc]
    rw [hPb]; abel
  rw [← hXu]
  calc c * sqNorm v ≤ c * (sqNorm bS + sqNorm v) :=
        mul_le_mul_of_nonneg_left (by linarith [sqNorm_nonneg bS]) hc.le
    _ = c * sqNorm u := by rw [hsq_u]
    _ ≤ sqNorm (Xcol X T *ᵥ u) := hT u

/-- Noise projection bound used in `omit_odds_bound` (`appR:eq:D1`). -/
private lemma omit_noise_bound (s : Scales) {CR : ℝ} (hCR : 1 ≤ CR) {n p sbar : ℕ}
    {θ : Truth n p} (hn : 0 < n) (hs0 : 1 ≤ θ.supp.card)
    (h2s : 2 * θ.supp.card ≤ n) (hP3 : 3 ≤ p - θ.supp.card)
    (hs0bar : θ.supp.card ≤ sbar)
    (hR3 : (sbar : ℝ) * Real.log (Real.exp 1 * (p - θ.supp.card : ℕ)) ^ 3 ≤ CR * n)
    (hdel_all : ∀ k, 1 ≤ k → k ≤ sbar →
      deltaK (n - θ.supp.card) (p - θ.supp.card) k ≤ 1 / 2)
    {ω : Noise n p} (hω : ω ∈ regEvent s CR θ sbar)
    {S : Finset (Fin p)} (hSC : S ∈ capClass p sbar)
    (hG0X : ((Xcol (regX s θ ω) θ.supp)ᵀ * Xcol (regX s θ ω) θ.supp).PosDef)
    (hGS : ((Xcol (regX s θ ω) S)ᵀ * Xcol (regX s θ ω) S).PosDef)
    (hGT : ((Xcol (regX s θ ω) (θ.supp ∪ (S \ θ.supp)))ᵀ *
      Xcol (regX s θ ω) (θ.supp ∪ (S \ θ.supp))).PosDef) :
    let X := regX s θ ω
    let A := S \ θ.supp
    let T := θ.supp ∪ A
    let P0 := projMat θ.X0 θ.supp
    sqNorm ((projMat X T - projMat X S) *ᵥ (s.σ • ((projMat X T - P0) *ᵥ ω.1))) ≤
      regC5 CR * s.σ ^ 2 * (A.card + 1) := by
  intro X A T P0
  have hCR0 : 0 < CR := by linarith
  have hσ := s.σ_pos; have hτx := s.τx_pos
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn : θ.supp.card < n := by omega
  set s0 := θ.supp.card
  set P := p - s0
  set m := n - s0
  have hdisjA : Disjoint A θ.supp := Finset.sdiff_disjoint
  have hST : S ⊆ T := by
    intro j hj
    by_cases h : j ∈ θ.supp
    · exact Finset.mem_union_left A h
    · exact Finset.mem_union_right θ.supp (Finset.mem_sdiff.mpr ⟨hj, h⟩)
  have hAcard : A.card ≤ sbar :=
    (Finset.card_le_card Finset.sdiff_subset).trans (Finset.mem_filter.mp hSC).2
  have hP0eq : projMat X θ.supp = P0 := by simp [P0, X, projMat, Xcol_regX_supp]
  by_cases hA0 : A.card = 0
  · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
    have hTeq : T = θ.supp := by simp [T, hAe]
    rw [hTeq, hP0eq, sub_self, zero_mulVec, smul_zero, mulVec_zero, sqNorm_zero']
    have := regC5_nonneg hCR0.le
    positivity
  · have hk1 : 1 ≤ A.card := Nat.pos_of_ne_zero hA0
    have hdel_le := hdel_all A.card hk1 hAcard
    obtain ⟨h_i, h_ii, h_iii⟩ := hω.1 A hdisjA hk1 hAcard
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm_ge : (n : ℝ) / 2 ≤ m := by
      have : (m : ℝ) = (n : ℝ) - s0 := Nat.cast_sub hsn.le
      have : 2 * (s0 : ℝ) ≤ n := by exact_mod_cast h2s
      linarith
    have hMA_lb : ∀ v : A → ℝ, s.τx ^ 2 * s.σ ^ 2 * n / 4 * sqNorm v ≤
        v ⬝ᵥ (Mmat X θ.supp A *ᵥ v) := fun v ↦ by
      have htsm : 0 < s.τx ^ 2 * s.σ ^ 2 * m := by positivity
      have hMA_abs : |v ⬝ᵥ (((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat X θ.supp A - 1) *ᵥ v)| ≤
          deltaK m P A.card * sqNorm v :=
        (abs_quad_le_opNormSym _ v).trans (mul_le_mul_of_nonneg_right h_i (sqNorm_nonneg v))
      have hMA_expr : v ⬝ᵥ (((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ • Mmat X θ.supp A - 1) *ᵥ v) =
          (s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ * (v ⬝ᵥ (Mmat X θ.supp A *ᵥ v)) - sqNorm v := by
        simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, ← sqNorm_eq_dot]
      rw [hMA_expr] at hMA_abs
      have h1 : (1 - deltaK m P A.card) * sqNorm v ≤
          (s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ * (v ⬝ᵥ (Mmat X θ.supp A *ᵥ v)) := by
        linarith [(abs_le.mp hMA_abs).1]
      have h2 : s.τx ^ 2 * s.σ ^ 2 * m * (1 - deltaK m P A.card) * sqNorm v ≤
          v ⬝ᵥ (Mmat X θ.supp A *ᵥ v) := by
        calc s.τx ^ 2 * s.σ ^ 2 * m * (1 - deltaK m P A.card) * sqNorm v
            = (s.τx ^ 2 * s.σ ^ 2 * m) * ((1 - deltaK m P A.card) * sqNorm v) := by ring
          _ ≤ (s.τx ^ 2 * s.σ ^ 2 * m) *
              ((s.τx ^ 2 * s.σ ^ 2 * m)⁻¹ * (v ⬝ᵥ (Mmat X θ.supp A *ᵥ v))) :=
              mul_le_mul_of_nonneg_left h1 htsm.le
          _ = v ⬝ᵥ (Mmat X θ.supp A *ᵥ v) := by field_simp
      have h3 : s.τx ^ 2 * s.σ ^ 2 * n / 4 ≤
          s.τx ^ 2 * s.σ ^ 2 * m * (1 - deltaK m P A.card) := by
        have h4 : (1 / 2 : ℝ) ≤ 1 - deltaK m P A.card := by linarith
        have h5 : (n : ℝ) / 4 ≤ (m : ℝ) * (1 - deltaK m P A.card) := by
          calc (n : ℝ) / 4 = ((n : ℝ) / 2) * (1 / 2) := by ring
            _ ≤ (m : ℝ) * (1 - deltaK m P A.card) :=
              mul_le_mul hm_ge h4 (by norm_num) hm'.le
        calc s.τx ^ 2 * s.σ ^ 2 * n / 4 = (s.τx ^ 2 * s.σ ^ 2) * ((n : ℝ) / 4) := by ring
          _ ≤ (s.τx ^ 2 * s.σ ^ 2) * ((m : ℝ) * (1 - deltaK m P A.card)) :=
              mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = s.τx ^ 2 * s.σ ^ 2 * m * (1 - deltaK m P A.card) := by ring
      exact (mul_le_mul_of_nonneg_right h3 (sqNorm_nonneg v)).trans h2
    have hMA_pd : (Mmat X θ.supp A).PosDef :=
      posDef_of_quad_pos (Mmat_symm X) fun v hv ↦
        lt_of_lt_of_le (mul_pos (by positivity) (sqNorm_pos_of_ne hv)) (hMA_lb v)
    set dA : A → ℝ := (Mmat X θ.supp A)⁻¹ *ᵥ ((Xcol X A)ᵀ *ᵥ ((1 - P0) *ᵥ ω.1))
    have hsub_eq : (projMat X T - P0) *ᵥ ω.1 = (1 - P0) *ᵥ (Xcol X A *ᵥ dA) := by
      rw [← hP0eq]
      have h := projMat_union_sub X hG0X hMA_pd hGT
      have hv := congrArg (· *ᵥ ω.1) h
      simpa only [dA, hP0eq, mulVec_mulVec, Matrix.mul_assoc] using hv
    have hPS_dA : (projMat X T - projMat X S) *ᵥ ((projMat X T - P0) *ᵥ ω.1) =
        -((1 - projMat X S) *ᵥ (P0 *ᵥ (Xcol X A *ᵥ dA))) := by
      have hsub2 : (projMat X T - P0) *ᵥ ω.1 = Xcol X A *ᵥ dA - P0 *ᵥ (Xcol X A *ᵥ dA) := by
        rw [hsub_eq, sub_mulVec, one_mulVec]
      rw [hsub2, mulVec_sub]
      have hAS : A ⊆ S := Finset.sdiff_subset
      have hAT : A ⊆ T := hAS.trans hST
      have h1 : (projMat X T - projMat X S) *ᵥ (Xcol X A *ᵥ dA) = 0 := by
        have hT1 : ∀ v : A → ℝ, projMat X T *ᵥ (Xcol X A *ᵥ v) = Xcol X A *ᵥ v := fun v ↦ by
          rw [mulVec_mulVec, projMat_nested_Xcol X hAT hGT]
        have hS1 : ∀ v : A → ℝ, projMat X S *ᵥ (Xcol X A *ᵥ v) = Xcol X A *ᵥ v := fun v ↦ by
          rw [mulVec_mulVec, projMat_nested_Xcol X hAS hGS]
        rw [sub_mulVec, hT1, hS1, sub_self]
      have h2 : projMat X T *ᵥ (P0 *ᵥ (Xcol X A *ᵥ dA)) = P0 *ᵥ (Xcol X A *ᵥ dA) := by
        rw [← hP0eq, mulVec_mulVec,
          projMat_nested_mul_left X Finset.subset_union_left hGT]
      rw [h1, zero_sub, sub_mulVec, h2, sub_mulVec, one_mulVec]
    have hsq_neg : ∀ v : Fin n → ℝ, sqNorm (-v) = sqNorm v := fun v ↦ by simp [sqNorm]
    rw [mulVec_smul, hPS_dA, smul_neg, hsq_neg, sqNorm_smul]
    have hcomp_le : sqNorm ((1 - projMat X S) *ᵥ (P0 *ᵥ (Xcol X A *ᵥ dA))) ≤
        sqNorm (P0 *ᵥ (Xcol X A *ᵥ dA)) := sqNorm_compl_projMat_le X hGS _
    have hP0_dA : sqNorm (P0 *ᵥ (Xcol X A *ᵥ dA)) ≤ etaSq s s0 P A.card * sqNorm dA := by
      rw [mulVec_mulVec]
      set z := (P0 * Xcol X A) *ᵥ dA
      have hcs := abs_dot_le_opNormRect (P0 * Xcol X A) z dA
      rw [← sqNorm_eq_dot, abs_of_nonneg (sqNorm_nonneg z)] at hcs
      have hle : Real.sqrt (sqNorm z) ≤ opNormRect (P0 * Xcol X A) * Real.sqrt (sqNorm dA) := by
        by_cases hz : sqNorm z = 0
        · rw [hz, Real.sqrt_zero]; exact mul_nonneg (opNormRect_nonneg _) (Real.sqrt_nonneg _)
        have hpos : 0 < Real.sqrt (sqNorm z) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm hz))
        have hsq : Real.sqrt (sqNorm z) * Real.sqrt (sqNorm z) = sqNorm z :=
          Real.mul_self_sqrt (sqNorm_nonneg _)
        exact le_of_mul_le_mul_left (by rw [hsq]; linarith) hpos
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rw [Real.sq_sqrt (sqNorm_nonneg z), mul_pow, Real.sq_sqrt (sqNorm_nonneg dA)] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right h_ii (sqNorm_nonneg dA))
    have hdA_quad : dA ⬝ᵥ (Mmat X θ.supp A *ᵥ dA) ≤ 2 * A.card + 3 * tLevel P A.card := by
      have hMd : Mmat X θ.supp A *ᵥ dA = (Xcol X A)ᵀ *ᵥ ((1 - P0) *ᵥ ω.1) := by
        dsimp only [dA]
        rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_of_posDef hMA_pd), one_mulVec]
      have hdet_pos : 0 < (Mmat X θ.supp A).det :=
        det_pos_of_quad (Mmat_symm X) (by positivity) hMA_lb
      rw [hMd, dotProduct_comm]
      exact h_iii hdet_pos
    have hdA_sq : s.σ ^ 2 * sqNorm dA ≤
        4 * (2 * A.card + 3 * tLevel P A.card) / (s.τx ^ 2 * n) := by
      have h1 : s.τx ^ 2 * s.σ ^ 2 * n / 4 * sqNorm dA ≤ 2 * A.card + 3 * tLevel P A.card :=
        (hMA_lb dA).trans hdA_quad
      rw [le_div_iff₀ (by positivity)]
      linarith
    set L := Real.log (Real.exp 1 * P)
    have hL1 : 1 ≤ L := one_le_log_exp_mul hP3
    have heta_ub : etaSq s s0 P A.card ≤ 108 * s.τx ^ 2 * s.σ ^ 2 * sbar * L := by
      unfold etaSq
      have hs0_le : (s0 : ℝ) ≤ sbar := by exact_mod_cast hs0bar
      have hk_le : (A.card : ℝ) ≤ sbar := by exact_mod_cast hAcard
      have hsbar1 : (1 : ℝ) ≤ sbar := by exact_mod_cast (le_trans hs0 hs0bar)
      have hinner : (s0 : ℝ) + ((A.card : ℝ) + 1) * L ≤ 3 * sbar * L := by nlinarith
      have hfac : 0 ≤ 36 * s.τx ^ 2 * s.σ ^ 2 := by positivity
      nlinarith
    have htk_ub : 2 * (A.card : ℝ) + 3 * tLevel P A.card ≤ 11 * ((A.card : ℝ) + 1) * L := by
      unfold tLevel
      have hlogk : Real.log ((A.card + 1 : ℕ) : ℝ) ≤ A.card := by
        rw [Nat.cast_add, Nat.cast_one]
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (A.card : ℝ) + 1 by positivity)
        linarith
      change 2 * (A.card : ℝ) + 3 * (((A.card : ℝ) + 1) * L + 2 * Real.log ((A.card + 1 : ℕ) : ℝ)) ≤
        11 * ((A.card : ℝ) + 1) * L
      nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
    have hR3L2 : (sbar : ℝ) * L ^ 2 / n ≤ CR := by
      rw [div_le_iff₀ hn']
      have hL23 : L ^ 2 ≤ L ^ 3 := by nlinarith
      calc (sbar : ℝ) * L ^ 2 ≤ (sbar : ℝ) * L ^ 3 :=
            mul_le_mul_of_nonneg_left hL23 (Nat.cast_nonneg _)
        _ ≤ CR * n := hR3
    calc s.σ ^ 2 * sqNorm ((1 - projMat X S) *ᵥ (P0 *ᵥ (Xcol X A *ᵥ dA)))
        ≤ s.σ ^ 2 * sqNorm (P0 *ᵥ (Xcol X A *ᵥ dA)) :=
          mul_le_mul_of_nonneg_left hcomp_le (sq_nonneg s.σ)
      _ ≤ s.σ ^ 2 * (etaSq s s0 P A.card * sqNorm dA) :=
          mul_le_mul_of_nonneg_left hP0_dA (sq_nonneg s.σ)
      _ = etaSq s s0 P A.card * (s.σ ^ 2 * sqNorm dA) := by ring
      _ ≤ (108 * s.τx ^ 2 * s.σ ^ 2 * sbar * L) *
          (4 * (11 * ((A.card : ℝ) + 1) * L) / (s.τx ^ 2 * n)) := by
          have h1 : s.σ ^ 2 * sqNorm dA ≤ 4 * (11 * ((A.card : ℝ) + 1) * L) / (s.τx ^ 2 * n) :=
            hdA_sq.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
          have h2 : 0 ≤ s.σ ^ 2 * sqNorm dA := mul_nonneg (sq_nonneg _) (sqNorm_nonneg _)
          exact mul_le_mul heta_ub h1 h2 (by positivity)
      _ = 4752 * ((sbar : ℝ) * L ^ 2 / n) * s.σ ^ 2 * (A.card + 1) := by field_simp; ring
      _ ≤ 4752 * CR * s.σ ^ 2 * (A.card + 1) := by
          have : 0 ≤ s.σ ^ 2 * ((A.card : ℝ) + 1) := by positivity
          nlinarith
      _ = regC5 CR * s.σ ^ 2 * (A.card + 1) := rfl

/-- Display `appR:eq:D1` and the single-support omission odds bound (`appR:sec:proof`,
lines 6564–6617): on `𝓔_{s̄}`, for every `S ∈ capClass p sbar` with `O = S₀ \ S ≠ ∅`
and `A = S \ S₀`,
`Π(S) / Π(S₀ ∪ A) ≤ C_0 exp(C_5 |A| / 2) exp(-|O| (C_3 n b_{min}² / (16 σ²) - W - log C_2))`.

Status: proved. -/
theorem omit_odds_bound (s : Scales) {B CR : ℝ} (hCR : 1 ≤ CR) {n p sbar : ℕ}
    {θ : Truth n p} (hR1 : R1At B CR θ) (hn : 0 < n) (hs0 : 1 ≤ θ.supp.card)
    (h2s : 2 * θ.supp.card ≤ n) (hP3 : 3 ≤ p - θ.supp.card)
    (hs0bar : θ.supp.card ≤ sbar)
    (hR3 : (sbar : ℝ) * Real.log (Real.exp 1 * (p - θ.supp.card : ℕ)) ^ 3 ≤ CR * n)
    (hdel_all : ∀ k, 1 ≤ k → k ≤ sbar →
      deltaK (n - θ.supp.card) (p - θ.supp.card) k ≤ 1 / 2)
    (heta_all : ∀ k, 1 ≤ k → k ≤ sbar →
      etaSq s θ.supp.card (p - θ.supp.card) k ≤ s.τx ^ 2 * s.σ ^ 2 * n / 8)
    (hbmin : s.σ * Real.sqrt (2 * CR *
      (Real.log θ.supp.card + Real.log (Real.exp 1 * (p - θ.supp.card : ℕ))) / n) ≤
      θ.betaMin / 2)
    {πn : ℝ} (hπ0 : 0 < πn) (hπ1 : πn < 1)
    {ω : Noise n p} (hω : ω ∈ regEvent s CR θ sbar)
    {S : Finset (Fin p)} (hSC : S ∈ capClass p sbar) (_hnot : ¬ θ.supp ⊆ S) :
    let X := regX s θ ω
    let Y := regY s θ ω
    let A := S \ θ.supp
    let O := θ.supp \ S
    regPosterior s Y X πn Finset.univ S /
      regPosterior s Y X πn Finset.univ (θ.supp ∪ A) ≤
      regC0 s B CR * Real.exp (regC5 CR * A.card / 2) *
        Real.exp (-(O.card : ℝ) *
          (regC3 s CR * n * θ.betaMin ^ 2 / (16 * s.σ ^ 2) -
            regW s n πn - Real.log (regC2 s CR))) := by
  intro X Y A O
  have hCR0 : 0 < CR := by linarith
  have hσ := s.σ_pos; have hτx := s.τx_pos; have hτβ := s.τβ_pos
  have hC2 := regC2_pos s hCR0; have hC3 := regC3_pos s hCR0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn : θ.supp.card < n := by omega
  set s0 := θ.supp.card
  set P := p - s0
  set m := n - s0
  set T := θ.supp ∪ A
  have hdisjA : Disjoint A θ.supp := Finset.sdiff_disjoint
  have hST : S ⊆ T := by
    intro j hj
    by_cases h : j ∈ θ.supp
    · exact Finset.mem_union_left A h
    · exact Finset.mem_union_right θ.supp (Finset.mem_sdiff.mpr ⟨hj, h⟩)
  have hTsdiffS : T \ S = O := by
    ext j
    simp only [T, A, O, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hAcard : A.card ≤ sbar :=
    (Finset.card_le_card Finset.sdiff_subset).trans (Finset.mem_filter.mp hSC).2
  have hG0 : ((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp).PosDef := by
    refine posDef_of_quad_pos (by ext i j; simp [Matrix.mul_apply, mul_comm]) fun v hv ↦ ?_
    exact lt_of_lt_of_le (mul_pos (by positivity) (sqNorm_pos_of_ne hv)) (hR1.1 v).1
  -- Apply `eq_lmin` and `subset_gram_and_schur_ge`
  have hlmin : ∀ u : ↥T → ℝ, regC3 s CR * n * sqNorm u ≤ sqNorm (Xcol X T *ᵥ u) :=
    eq_lmin s hCR0 hR1 hn h2s hω hdisjA hAcard
      (fun hk1 ↦ hdel_all A.card hk1 hAcard) (fun hk1 ↦ heta_all A.card hk1 hAcard)
  obtain ⟨hGS, hGT, hschur⟩ := subset_gram_and_schur_ge X hST (by positivity) hlmin
  -- Step 1: Exact odds from `lemma_odds_a_odds` applied to `S ⊆ T`
  have hodds := lemma_odds_a_odds s Y X hπ0 hπ1 (Finset.mem_univ S) (Finset.mem_univ T) hST
  have hexp_eq := lemma_odds_a_exponent s Y X hST
  dsimp only at hodds hexp_eq
  rw [hexp_eq, hTsdiffS] at hodds
  have hpos_T : 0 < regPosterior s Y X πn Finset.univ T :=
    regPosterior_pos s Y X hπ0 hπ1 (Finset.mem_univ T)
  have hpos_S : 0 < regPosterior s Y X πn Finset.univ S :=
    regPosterior_pos s Y X hπ0 hπ1 (Finset.mem_univ S)
  have hinv_odds : regPosterior s Y X πn Finset.univ S /
      regPosterior s Y X πn Finset.univ T =
      ((1 - πn) / πn) ^ O.card *
        Real.sqrt (1 + s.τβ ^ 2 • ((Xcol X O)ᵀ * Qmat s X S * Xcol X O)).det *
        Real.exp (-((Y ⬝ᵥ (Qmat s X S *ᵥ Y) - Y ⬝ᵥ (Qmat s X T *ᵥ Y)) / (2 * s.σ ^ 2))) := by
    have h1 : regPosterior s Y X πn Finset.univ S / regPosterior s Y X πn Finset.univ T =
        (regPosterior s Y X πn Finset.univ T / regPosterior s Y X πn Finset.univ S)⁻¹ := by
      field_simp
    rw [h1, hodds, mul_inv, mul_inv, ← inv_pow, inv_div, inv_inv, ← Real.exp_neg]
  -- Step 2: Prefactor bound `((1 - πn)/πn)^{|O|} det^{1/2} ≤ C_2^{|O|} exp(|O| W)`
  have hpref_bd : ((1 - πn) / πn) ^ O.card *
      Real.sqrt (1 + s.τβ ^ 2 • ((Xcol X O)ᵀ * Qmat s X S * Xcol X O)).det ≤
      (regC2 s CR) ^ O.card * Real.exp ((O.card : ℝ) * regW s n πn) := by
    set MO : Matrix O O ℝ := 1 + s.τβ ^ 2 • ((Xcol X O)ᵀ * Qmat s X S * Xcol X O)
    have hMOT : MOᵀ = MO := by
      simp only [MO, transpose_add, transpose_one, transpose_smul, transpose_mul,
        transpose_transpose, Qmat_symm, Matrix.mul_assoc]
    have hMO_psd : ∀ v : O → ℝ, 0 ≤ v ⬝ᵥ (MO *ᵥ v) := fun v ↦ by
      simp only [MO, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, ← sqNorm_eq_dot]
      have hq : 0 ≤ v ⬝ᵥ (((Xcol X O)ᵀ * Qmat s X S * Xcol X O) *ᵥ v) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          ← mulVec_transpose, transpose_transpose]
        exact Qmat_quad_nonneg s X S _
      linarith [sqNorm_nonneg v, mul_nonneg (sq_nonneg s.τβ) hq]
    have hMO_hi : ∀ v : O → ℝ,
        v ⬝ᵥ (MO *ᵥ v) ≤ (n * s.τβ ^ 2 * (CR + (s.τβ ^ 2)⁻¹)) * sqNorm v := fun v ↦ by
      simp only [MO, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, ← sqNorm_eq_dot]
      have hQle : v ⬝ᵥ (((Xcol X O)ᵀ * Qmat s X S * Xcol X O) *ᵥ v) ≤
          sqNorm (Xcol X O *ᵥ v) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          ← mulVec_transpose, transpose_transpose]
        exact Qmat_quad_le s X S _
      have hXO : sqNorm (Xcol X O *ᵥ v) ≤ n * CR * sqNorm v := by
        have hOS0 : O ⊆ θ.supp := Finset.sdiff_subset
        let v0 : ↥θ.supp → ℝ := fun j ↦ if h : j.1 ∈ O then v ⟨j.1, h⟩ else 0
        have hsq0 : sqNorm v0 = sqNorm v := by
          unfold sqNorm
          rw [sum_subtype_subset_ext hOS0 (fun j ↦ v0 j ^ 2)
            fun j hj ↦ by simp only [v0, hj, dite_false, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow]]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [v0, j.2, dite_true]
        have hX0v' : Xcol X O *ᵥ v = Xcol θ.X0 θ.supp *ᵥ v0 := by
          ext i
          simp only [mulVec, dotProduct, Xcol]
          rw [sum_subtype_subset_ext hOS0 (fun j ↦ θ.X0 i j.1 * v0 j)
            fun j hj ↦ by simp only [v0, hj, dite_false, mul_zero]]
          exact Finset.sum_congr rfl fun j _ ↦ by
            have hjS0 : j.1 ∈ θ.supp := hOS0 j.2
            simp only [X, regX, hjS0, ite_true, v0, j.2, dite_true]
        rw [hX0v', ← hsq0]
        have hq : sqNorm (Xcol θ.X0 θ.supp *ᵥ v0) =
            v0 ⬝ᵥ (((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp) *ᵥ v0) := by
          rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
            ← sqNorm_eq_dot]
        rw [hq]; exact (hR1.1 v0).2
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hcoef : 1 + s.τβ ^ 2 * (n * CR) ≤ n * s.τβ ^ 2 * (CR + (s.τβ ^ 2)⁻¹) := by
        have : n * s.τβ ^ 2 * (CR + (s.τβ ^ 2)⁻¹) = n + s.τβ ^ 2 * (n * CR) := by
          field_simp; ring
        linarith
      nlinarith [sqNorm_nonneg v, sq_nonneg s.τβ]
    have hdet_le : MO.det ≤ (n * s.τβ ^ 2 * (CR + (s.τβ ^ 2)⁻¹)) ^ O.card := by
      simpa [Fintype.card_coe] using det_le_pow hMOT hMO_psd hMO_hi
    have hsqrt_pow : ∀ {x : ℝ}, 0 ≤ x → ∀ r : ℕ, Real.sqrt (x ^ r) = Real.sqrt x ^ r := by
      intro x hx r
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx _), ih]
    have hsqrt_det : Real.sqrt MO.det ≤
        (Real.sqrt (n * s.τβ ^ 2 * (CR + (s.τβ ^ 2)⁻¹))) ^ O.card := by
      rw [← hsqrt_pow (by positivity)]
      exact Real.sqrt_le_sqrt hdet_le
    have h1π : 0 < 1 - πn := by linarith
    have hsingle : ((1 - πn) / πn) * Real.sqrt (n * s.τβ ^ 2 * (CR + (s.τβ ^ 2)⁻¹)) =
        regC2 s CR * Real.exp (regW s n πn) := by
      have hpr := prior_ratio_eq_exp_neg_W s hn hπ0 hπ1
      have hinv_pr : (1 - πn) / πn =
          Real.exp (regW s n πn) / (Real.sqrt (2 * π * n) * (s.τβ * s.σ)) := by
        have h1 : πn / (1 - πn) =
            Real.sqrt (2 * π * n) * Real.exp (-(regW s n πn)) * (s.τβ * s.σ) := by
          rw [← hpr]; field_simp
        rw [Real.exp_neg] at h1
        have h2 : (1 - πn) / πn = (πn / (1 - πn))⁻¹ := (inv_div _ _).symm
        rw [h2, h1]; field_simp
      rw [hinv_pr]
      unfold regC2
      have hsq1 : Real.sqrt (2 * π * n) = Real.sqrt (2 * π) * Real.sqrt n :=
        Real.sqrt_mul (by positivity) _
      have hsq2 : Real.sqrt (2 * π * s.σ ^ 2) = Real.sqrt (2 * π) * s.σ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
      have hsq3 : Real.sqrt (n * s.τβ ^ 2 * (CR + (s.τβ ^ 2)⁻¹)) =
          Real.sqrt n * s.τβ * Real.sqrt (CR + (s.τβ ^ 2)⁻¹) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hτβ.le]
      rw [Real.sqrt_div (by positivity), hsq1, hsq2, hsq3]
      field_simp
    calc ((1 - πn) / πn) ^ O.card * Real.sqrt MO.det
        ≤ ((1 - πn) / πn) ^ O.card *
            (Real.sqrt (n * s.τβ ^ 2 * (CR + (s.τβ ^ 2)⁻¹))) ^ O.card :=
          mul_le_mul_of_nonneg_left hsqrt_det (pow_nonneg (div_nonneg h1π.le hπ0.le) _)
      _ = (((1 - πn) / πn) * Real.sqrt (n * s.τβ ^ 2 * (CR + (s.τβ ^ 2)⁻¹))) ^ O.card :=
          (mul_pow _ _ _).symm
      _ = (regC2 s CR * Real.exp (regW s n πn)) ^ O.card := by rw [hsingle]
      _ = (regC2 s CR) ^ O.card * Real.exp ((O.card : ℝ) * regW s n πn) := by
          rw [mul_pow, ← Real.exp_nat_mul]
  -- Step 3: Bound `‖Y‖² ≤ 2 n (CR B² + 2 σ²)` and `Yᵀ Q_T Y ≤ ‖(1 - P_T) Y‖² + C_4`
  have hY_sq : sqNorm Y ≤ 2 * n * (CR * B ^ 2 + 2 * s.σ ^ 2) := by
    have hY_eq : Y = Xcol θ.X0 θ.supp *ᵥ (fun j : θ.supp ↦ θ.β0 j) + s.σ • ω.1 := by
      ext i
      simp only [Y, regY, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Xcol]
      congr 1
      rw [Finset.sum_coe_sort θ.supp (fun j ↦ θ.X0 i j * θ.β0 j)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      simp [θ.β0_eq_zero_of_not_mem hj]
    have hadd : ∀ u v : Fin n → ℝ, sqNorm (u + v) ≤ 2 * sqNorm u + 2 * sqNorm v := fun u v ↦ by
      have h1 := sqNorm_add_smul u v 1
      have h2 := sqNorm_sub u v
      rw [one_smul, mul_one, one_pow, one_mul] at h1
      linarith [sqNorm_nonneg (u - v)]
    have hβ_sq : sqNorm (fun j : θ.supp ↦ θ.β0 j) ≤ B ^ 2 := by
      have h1 : sqNorm (fun j : θ.supp ↦ θ.β0 j) = sqNorm θ.β0 := by
        unfold sqNorm
        rw [Finset.sum_coe_sort θ.supp (fun j ↦ θ.β0 j ^ 2)]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        simp [θ.β0_eq_zero_of_not_mem hj]
      rw [h1, ← Real.sq_sqrt (sqNorm_nonneg θ.β0)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hR1.2 2
    have hXβ : sqNorm (Xcol θ.X0 θ.supp *ᵥ (fun j : θ.supp ↦ θ.β0 j)) ≤ n * CR * B ^ 2 := by
      have hq : sqNorm (Xcol θ.X0 θ.supp *ᵥ (fun j : θ.supp ↦ θ.β0 j)) =
          (fun j : θ.supp ↦ θ.β0 j) ⬝ᵥ
            (((Xcol θ.X0 θ.supp)ᵀ * Xcol θ.X0 θ.supp) *ᵥ (fun j : θ.supp ↦ θ.β0 j)) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
          ← sqNorm_eq_dot]
      rw [hq]
      exact (hR1.1 _).2.trans (mul_le_mul_of_nonneg_left hβ_sq (by positivity))
    have hε_sq : sqNorm ω.1 ≤ 2 * n := hω.2.2.2.1
    rw [hY_eq]
    have h1 := hadd (Xcol θ.X0 θ.supp *ᵥ (fun j : θ.supp ↦ θ.β0 j)) (s.σ • ω.1)
    rw [sqNorm_smul] at h1
    nlinarith [sq_nonneg s.σ]
  have hQT_ub : Y ⬝ᵥ (Qmat s X T *ᵥ Y) ≤ sqNorm ((1 - projMat X T) *ᵥ Y) + regC4 s B CR := by
    let bhat : ↥T → ℝ := ((Xcol X T)ᵀ * Xcol X T)⁻¹ *ᵥ ((Xcol X T)ᵀ *ᵥ Y)
    have hXb : Xcol X T *ᵥ bhat = projMat X T *ᵥ Y := by
      simp only [bhat, projMat, mulVec_mulVec, Matrix.mul_assoc]
    have hres : Y - Xcol X T *ᵥ bhat = (1 - projMat X T) *ᵥ Y := by
      rw [hXb, sub_mulVec, one_mulVec]
    have hb_sq : sqNorm bhat / s.τβ ^ 2 ≤ regC4 s B CR := by
      have h1 : regC3 s CR * n * sqNorm bhat ≤ sqNorm Y := by
        calc regC3 s CR * n * sqNorm bhat ≤ sqNorm (Xcol X T *ᵥ bhat) := hlmin bhat
          _ = sqNorm (projMat X T *ᵥ Y) := by rw [hXb]
          _ ≤ sqNorm Y := sqNorm_projMat_le X hGT Y
      have h2 : sqNorm bhat ≤ 2 * (CR * B ^ 2 + 2 * s.σ ^ 2) / regC3 s CR := by
        have h3 : regC3 s CR * n * sqNorm bhat ≤ 2 * n * (CR * B ^ 2 + 2 * s.σ ^ 2) :=
          h1.trans hY_sq
        rw [le_div_iff₀ hC3]
        have : n * (sqNorm bhat * regC3 s CR) ≤ n * (2 * (CR * B ^ 2 + 2 * s.σ ^ 2)) := by
          linarith
        exact le_of_mul_le_mul_left this hn'
      unfold regC4
      rw [← div_div]
      exact div_le_div_of_nonneg_right h2 (sq_nonneg s.τβ)
    calc Y ⬝ᵥ (Qmat s X T *ᵥ Y)
        ≤ sqNorm (Y - Xcol X T *ᵥ bhat) + sqNorm bhat / s.τβ ^ 2 := Qmat_quad_le_ridge s Y X T bhat
      _ = sqNorm ((1 - projMat X T) *ᵥ Y) + sqNorm bhat / s.τβ ^ 2 := by rw [hres]
      _ ≤ sqNorm ((1 - projMat X T) *ᵥ Y) + regC4 s B CR := by linarith
  -- Step 4: Lower bound `Yᵀ Q_S Y - Yᵀ Q_T Y ≥ ‖(P_T - P_S) Y‖² - C_4`
  have hgap_pyth : sqNorm ((projMat X T - projMat X S) *ᵥ Y) - regC4 s B CR ≤
      Y ⬝ᵥ (Qmat s X S *ᵥ Y) - Y ⬝ᵥ (Qmat s X T *ᵥ Y) := by
    have hQS_lb := sqNorm_compl_projMat_le_Qmat X s hGS Y
    have hpyth := projMat_nested_pythagoras X hST hGT Y
    linarith
  -- Step 5: Compute `(P_T - P_S) Y` and lower bound `‖(P_T - P_S) Y‖²`
  set P0 := projMat θ.X0 θ.supp
  have hP0eq : projMat X θ.supp = P0 := by simp [P0, X, projMat, Xcol_regX_supp]
  have hG0X : ((Xcol X θ.supp)ᵀ * Xcol X θ.supp).PosDef := by
    simpa [X, Xcol_regX_supp] using hG0
  have hP0_xi : P0 *ᵥ ω.1 = Xcol X θ.supp *ᵥ xiVec θ ω.1 := by
    rw [Xcol_regX_supp]; simp only [P0, projMat, xiVec, mulVec_mulVec, Matrix.mul_assoc]
  have hY_sig : Y = Xcol X θ.supp *ᵥ (fun j : θ.supp ↦ θ.β0 j + s.σ * xiVec θ ω.1 j) +
      s.σ • ((projMat X T - P0) *ᵥ ω.1) + s.σ • ((1 - projMat X T) *ᵥ ω.1) := by
    have hY_eq : Y = Xcol X θ.supp *ᵥ (fun j : θ.supp ↦ θ.β0 j) + s.σ • ω.1 := by
      ext i
      simp only [Y, regY, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Xcol]
      congr 1
      rw [Finset.sum_coe_sort θ.supp (fun j ↦ X i j * θ.β0 j)]
      calc ∑ j : Fin p, θ.X0 i j * θ.β0 j
          = ∑ j ∈ θ.supp, θ.X0 i j * θ.β0 j := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
            simp [θ.β0_eq_zero_of_not_mem hj]
        _ = ∑ j ∈ θ.supp, X i j * θ.β0 j :=
            Finset.sum_congr rfl fun j hj ↦ by simp [X, regX, hj]
    have hε_split : ω.1 = P0 *ᵥ ω.1 + (projMat X T - P0) *ᵥ ω.1 + (1 - projMat X T) *ᵥ ω.1 := by
      simp only [sub_mulVec, one_mulVec]; abel
    have hadd_vec : Xcol X θ.supp *ᵥ (fun j : θ.supp ↦ θ.β0 j + s.σ * xiVec θ ω.1 j) =
        Xcol X θ.supp *ᵥ (fun j : θ.supp ↦ θ.β0 j) + s.σ • (P0 *ᵥ ω.1) := by
      rw [hP0_xi, ← mulVec_smul, ← mulVec_add]
      congr 1
    rw [hY_eq]
    conv_lhs => rw [hε_split]
    rw [smul_add, smul_add, hadd_vec]
    abel
  -- `(P_T - P_S) * (1 - P_T) = 0`
  have hann_comp : (projMat X T - projMat X S) *ᵥ ((1 - projMat X T) *ᵥ ω.1) = 0 := by
    rw [mulVec_mulVec, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_one, projMat_idem X hGT, projMat_nested_mul_right X hST hGT]
    simp
  -- `(P_T - P_S) *ᵥ (Xcol X θ.supp *ᵥ v) = (1 - P_S) *ᵥ (Xcol X O *ᵥ v|_O)`
  let vS0 : ↥θ.supp → ℝ := fun j ↦ θ.β0 j + s.σ * xiVec θ ω.1 j
  let vO : ↥O → ℝ := fun j ↦ vS0 ⟨j.1, Finset.sdiff_subset j.2⟩
  have hsig_proj : (projMat X T - projMat X S) *ᵥ (Xcol X θ.supp *ᵥ vS0) =
      (1 - projMat X S) *ᵥ (Xcol X O *ᵥ vO) := by
    -- Split `θ.supp = (θ.supp ∩ S) ∪ O`
    have hdisjO : Disjoint (θ.supp ∩ S) O :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hunionO : (θ.supp ∩ S) ∪ O = θ.supp := by
      ext j; simp only [O, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    let vIn : ↥(θ.supp ∩ S) → ℝ := fun j ↦ vS0 ⟨j.1, (Finset.mem_inter.mp j.2).1⟩
    have hXsplit : Xcol X θ.supp *ᵥ vS0 = Xcol X (θ.supp ∩ S) *ᵥ vIn + Xcol X O *ᵥ vO := by
      ext i
      simp only [mulVec, dotProduct, Pi.add_apply, Xcol]
      rw [sum_subtype_union_split hdisjO hunionO (fun j ↦ X i j.1 * vS0 j)]
    have hInS : θ.supp ∩ S ⊆ S := Finset.inter_subset_right
    have hInT : θ.supp ∩ S ⊆ T := hInS.trans hST
    have hOT : O ⊆ T := Finset.sdiff_subset.trans Finset.subset_union_left
    rw [hXsplit, mulVec_add, sub_mulVec, sub_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, projMat_nested_Xcol X hInT hGT, projMat_nested_Xcol X hInS hGS,
      projMat_nested_Xcol X hOT hGT, sub_self, zero_add, sub_mulVec, one_mulVec, ← mulVec_mulVec]
  -- Signal norm lower bound `‖(1 - P_S) X_O vO‖² ≥ (1/4) C_3 n |O| b_{min}²`
  have hsig_lb : (1 / 4 : ℝ) * regC3 s CR * n * O.card * θ.betaMin ^ 2 ≤
      sqNorm ((1 - projMat X S) *ᵥ (Xcol X O *ᵥ vO)) := by
    have hvO_lb : (O.card : ℝ) * (θ.betaMin / 2) ^ 2 ≤ sqNorm vO := by
      unfold sqNorm
      have hcard_eq : (O.card : ℝ) * (θ.betaMin / 2) ^ 2 = ∑ _j : ↥O, (θ.betaMin / 2) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      rw [hcard_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hjS0 : j.1 ∈ θ.supp := Finset.sdiff_subset j.2
      have hxi : |xiVec θ ω.1 ⟨j.1, hjS0⟩| ≤
          Real.sqrt (2 * CR * (Real.log s0 + Real.log (Real.exp 1 * P)) / n) :=
        hω.2.2.2.2 ⟨j.1, hjS0⟩
      have hbm : θ.betaMin ≤ |θ.β0 j.1| := θ.betaMin_le hjS0
      have hbm0 : 0 ≤ θ.betaMin := Real.iInf_nonneg fun _ ↦ abs_nonneg _
      have habs : θ.betaMin / 2 ≤ |vO j| := by
        have h1 : |θ.β0 j.1| - |s.σ * xiVec θ ω.1 ⟨j.1, hjS0⟩| ≤
            |θ.β0 j.1 + s.σ * xiVec θ ω.1 ⟨j.1, hjS0⟩| := by
          have := abs_sub_abs_le_abs_sub (θ.β0 j.1) (-(s.σ * xiVec θ ω.1 ⟨j.1, hjS0⟩))
          simpa [sub_neg_eq_add, abs_neg] using this
        have h2 : |s.σ * xiVec θ ω.1 ⟨j.1, hjS0⟩| ≤ θ.betaMin / 2 := by
          rw [abs_mul, abs_of_pos hσ]
          exact (mul_le_mul_of_nonneg_left hxi hσ.le).trans hbmin
        change θ.betaMin / 2 ≤ |θ.β0 j.1 + s.σ * xiVec θ ω.1 ⟨j.1, hjS0⟩|
        linarith
      calc (θ.betaMin / 2) ^ 2 ≤ |vO j| ^ 2 :=
            pow_le_pow_left₀ (by linarith) habs 2
        _ = vO j ^ 2 := sq_abs _
    have hsch : regC3 s CR * n * sqNorm vO ≤ sqNorm ((1 - projMat X S) *ᵥ (Xcol X O *ᵥ vO)) := by
      let vTS : ↥(T \ S) → ℝ := fun j ↦ vO ⟨j.1, hTsdiffS ▸ j.2⟩
      have hsch' := hschur vTS
      have hsqeq : sqNorm vTS = sqNorm vO := by
        unfold sqNorm
        refine Finset.sum_bij (fun j _ ↦ ⟨j.1, hTsdiffS ▸ j.2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
          (fun j _ ↦ ⟨⟨j.1, hTsdiffS.symm ▸ j.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      have hXeq : Xcol X (T \ S) *ᵥ vTS = Xcol X O *ᵥ vO := by
        ext i
        simp only [mulVec, dotProduct, Xcol]
        refine Finset.sum_bij (fun j _ ↦ ⟨j.1, hTsdiffS ▸ j.2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
          (fun j _ ↦ ⟨⟨j.1, hTsdiffS.symm ▸ j.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      rwa [hsqeq, hXeq] at hsch'
    calc (1 / 4 : ℝ) * regC3 s CR * n * O.card * θ.betaMin ^ 2
        = regC3 s CR * n * ((O.card : ℝ) * (θ.betaMin / 2) ^ 2) := by ring
      _ ≤ regC3 s CR * n * sqNorm vO :=
          mul_le_mul_of_nonneg_left hvO_lb (by positivity)
      _ ≤ sqNorm ((1 - projMat X S) *ᵥ (Xcol X O *ᵥ vO)) := hsch
  -- Noise term bound: `‖(P_T - P_S) (σ (P_T - P_0) ε)‖² ≤ C_5 σ² (|A| + 1)`
  have hnoise_lb : sqNorm ((projMat X T - projMat X S) *ᵥ (s.σ • ((projMat X T - P0) *ᵥ ω.1))) ≤
      regC5 CR * s.σ ^ 2 * (A.card + 1) :=
    omit_noise_bound s hCR hn hs0 h2s hP3 hs0bar hR3 hdel_all hω hSC hG0X hGS hGT
  -- Step 6: Young's inequality on `(P_T - P_S) Y` and final combination
  have hY_proj : (projMat X T - projMat X S) *ᵥ Y =
      (1 - projMat X S) *ᵥ (Xcol X O *ᵥ vO) +
      (projMat X T - projMat X S) *ᵥ (s.σ • ((projMat X T - P0) *ᵥ ω.1)) := by
    conv_lhs => rw [hY_sig]
    rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, hann_comp, smul_zero, add_zero, hsig_proj]
  have hyoung : ∀ x y : Fin n → ℝ, (1 / 2 : ℝ) * sqNorm x - sqNorm y ≤ sqNorm (x + y) := by
    intro x y
    have h1 := sqNorm_add_smul x y 1
    have h2 := sqNorm_add_smul x y 2
    rw [one_smul] at h1
    linarith [sqNorm_nonneg (x + (2 : ℝ) • y)]
  have hD_lb : (1 / 8 : ℝ) * regC3 s CR * n * O.card * θ.betaMin ^ 2 -
      regC5 CR * s.σ ^ 2 * (A.card + 1) - regC4 s B CR ≤
      Y ⬝ᵥ (Qmat s X S *ᵥ Y) - Y ⬝ᵥ (Qmat s X T *ᵥ Y) := by
    have h1 := hyoung ((1 - projMat X S) *ᵥ (Xcol X O *ᵥ vO))
      ((projMat X T - projMat X S) *ᵥ (s.σ • ((projMat X T - P0) *ᵥ ω.1)))
    rw [← hY_proj] at h1
    linarith
  have hexp_ub : -((Y ⬝ᵥ (Qmat s X S *ᵥ Y) - Y ⬝ᵥ (Qmat s X T *ᵥ Y)) / (2 * s.σ ^ 2)) ≤
      -(O.card : ℝ) * (regC3 s CR * n * θ.betaMin ^ 2 / (16 * s.σ ^ 2)) +
      regC5 CR * (A.card + 1) / 2 + regC4 s B CR / (2 * s.σ ^ 2) := by
    have hdiv := div_le_div_of_nonneg_right hD_lb (by positivity : (0 : ℝ) ≤ 2 * s.σ ^ 2)
    have hre : ((1 / 8 : ℝ) * regC3 s CR * n * O.card * θ.betaMin ^ 2 -
        regC5 CR * s.σ ^ 2 * (A.card + 1) - regC4 s B CR) / (2 * s.σ ^ 2) =
        (O.card : ℝ) * (regC3 s CR * n * θ.betaMin ^ 2 / (16 * s.σ ^ 2)) -
          regC5 CR * (A.card + 1) / 2 - regC4 s B CR / (2 * s.σ ^ 2) := by
      field_simp; ring
    linarith
  rw [hinv_odds]
  have hpref_nn : 0 ≤ ((1 - πn) / πn) ^ O.card *
      Real.sqrt (1 + s.τβ ^ 2 • ((Xcol X O)ᵀ * Qmat s X S * Xcol X O)).det :=
    mul_nonneg (pow_nonneg (div_nonneg (by linarith) hπ0.le) _) (Real.sqrt_nonneg _)
  calc ((1 - πn) / πn) ^ O.card *
        Real.sqrt (1 + s.τβ ^ 2 • ((Xcol X O)ᵀ * Qmat s X S * Xcol X O)).det *
        Real.exp (-((Y ⬝ᵥ (Qmat s X S *ᵥ Y) - Y ⬝ᵥ (Qmat s X T *ᵥ Y)) / (2 * s.σ ^ 2)))
      ≤ ((regC2 s CR) ^ O.card * Real.exp ((O.card : ℝ) * regW s n πn)) *
        Real.exp (-(O.card : ℝ) * (regC3 s CR * n * θ.betaMin ^ 2 / (16 * s.σ ^ 2)) +
          regC5 CR * (A.card + 1) / 2 + regC4 s B CR / (2 * s.σ ^ 2)) :=
        mul_le_mul hpref_bd (Real.exp_le_exp.mpr hexp_ub) (Real.exp_pos _).le (by positivity)
    _ = regC0 s B CR * Real.exp (regC5 CR * A.card / 2) *
        Real.exp (-(O.card : ℝ) *
          (regC3 s CR * n * θ.betaMin ^ 2 / (16 * s.σ ^ 2) -
            regW s n πn - Real.log (regC2 s CR))) := by
        have hC2pow : (regC2 s CR) ^ O.card = Real.exp ((O.card : ℝ) * Real.log (regC2 s CR)) := by
          rw [Real.exp_nat_mul, Real.exp_log hC2]
        rw [hC2pow]
        unfold regC0
        simp only [← Real.exp_add]
        congr 1; ring

/-- Display `appR:eq:R`: on `𝓔_{s̄}`, the omission sum satisfies
`R_o ≤ C_0 ∑_{k=0}^{s̄} exp(C_5 k / 2) R_k ∑_{l=max(1, k-(s̄-|S₀|))}^{|S₀|} exp(-l Ω^{sig})`.

Status: proved. -/
theorem eq_R (s : Scales) {B CR : ℝ} (hCR : 1 ≤ CR) {n p sbar : ℕ}
    {θ : Truth n p} (hR1 : R1At B CR θ) (hn : 0 < n) (hs0 : 1 ≤ θ.supp.card)
    (h2s : 2 * θ.supp.card ≤ n) (hP3 : 3 ≤ p - θ.supp.card)
    (hs0bar : θ.supp.card ≤ sbar)
    (hR3 : (sbar : ℝ) * Real.log (Real.exp 1 * (p - θ.supp.card : ℕ)) ^ 3 ≤ CR * n)
    (hdel_all : ∀ k, 1 ≤ k → k ≤ sbar →
      deltaK (n - θ.supp.card) (p - θ.supp.card) k ≤ 1 / 2)
    (heta_all : ∀ k, 1 ≤ k → k ≤ sbar →
      etaSq s θ.supp.card (p - θ.supp.card) k ≤ s.τx ^ 2 * s.σ ^ 2 * n / 8)
    (hbmin : s.σ * Real.sqrt (2 * CR *
      (Real.log θ.supp.card + Real.log (Real.exp 1 * (p - θ.supp.card : ℕ))) / n) ≤
      θ.betaMin / 2)
    {πn : ℝ} (hπ0 : 0 < πn) (hπ1 : πn < 1)
    {ω : Noise n p} (hω : ω ∈ regEvent s CR θ sbar) :
    let X := regX s θ ω
    let Y := regY s θ ω
    let s0 := θ.supp.card
    let Ω := omegaSig s CR n s0 πn θ.betaMin
    Romit s Y X πn θ.supp sbar ≤
      regC0 s B CR * ∑ k ∈ Finset.range (sbar + 1),
        Real.exp (regC5 CR * k / 2) * Radd s Y X πn θ.supp k *
          ∑ l ∈ Finset.Icc (max 1 (k - (sbar - s0))) s0, Real.exp (-(l : ℝ) * Ω) := by
  intro X Y s0 Ω
  have hCR0 : 0 < CR := by linarith
  have hs0pos : (0 : ℝ) < s0 := Nat.cast_pos.mpr hs0
  set omSet := (capClass p sbar).filter (fun S ↦ ¬ θ.supp ⊆ S)
  -- Index set of valid triples `(k, A, l, O)` via fiberwise sum over `(k, A, l)`
  have hterm_bd : ∀ S ∈ omSet,
      regPosterior s Y X πn Finset.univ S / regPosterior s Y X πn Finset.univ θ.supp ≤
        (regPosterior s Y X πn Finset.univ (θ.supp ∪ (S \ θ.supp)) /
          regPosterior s Y X πn Finset.univ θ.supp) *
        (regC0 s B CR * Real.exp (regC5 CR * (S \ θ.supp).card / 2) *
          Real.exp (-((θ.supp \ S).card : ℝ) * (Ω + Real.log s0))) := by
    intro S hS
    have hS' := Finset.mem_filter.mp hS
    have hpos_U := regPosterior_pos s Y X hπ0 hπ1 (Finset.mem_univ (θ.supp ∪ (S \ θ.supp)))
    have hpos_0 := regPosterior_pos s Y X hπ0 hπ1 (Finset.mem_univ θ.supp)
    have hfac : regPosterior s Y X πn Finset.univ S / regPosterior s Y X πn Finset.univ θ.supp =
        (regPosterior s Y X πn Finset.univ (θ.supp ∪ (S \ θ.supp)) /
          regPosterior s Y X πn Finset.univ θ.supp) *
        (regPosterior s Y X πn Finset.univ S /
          regPosterior s Y X πn Finset.univ (θ.supp ∪ (S \ θ.supp))) := by
      field_simp
    rw [hfac]
    have hob := omit_odds_bound s hCR hR1 hn hs0 h2s hP3 hs0bar hR3 hdel_all
      heta_all hbmin hπ0 hπ1 hω hS'.1 hS'.2
    have hOm : Ω + Real.log s0 = regC3 s CR * n * θ.betaMin ^ 2 / (16 * s.σ ^ 2) -
        regW s n πn - Real.log (regC2 s CR) := by unfold Ω omegaSig; ring
    rw [hOm]
    exact mul_le_mul_of_nonneg_left hob (div_nonneg hpos_U.le hpos_0.le)
  -- Reindex `omSet` into `(A, O)` pairs
  set pairSet : Finset (Finset (Fin p) × Finset (Fin p)) :=
    (Finset.range (sbar + 1)).biUnion fun k ↦
      ((θ.suppᶜ).powersetCard k).biUnion fun A ↦
        (Finset.Icc (max 1 (k - (sbar - s0))) s0).biUnion fun l ↦
          (θ.supp.powersetCard l).image fun O ↦ (A, O)
  let fpair : Finset (Fin p) × Finset (Fin p) → ℝ := fun ⟨A, O⟩ ↦
    (regPosterior s Y X πn Finset.univ (θ.supp ∪ A) / regPosterior s Y X πn Finset.univ θ.supp) *
    (regC0 s B CR * Real.exp (regC5 CR * A.card / 2) *
      Real.exp (-(O.card : ℝ) * (Ω + Real.log s0)))
  have hsum_pair : Romit s Y X πn θ.supp sbar ≤ ∑ P0 ∈ pairSet, fpair P0 := by
    unfold Romit
    calc ∑ S ∈ omSet,
          regPosterior s Y X πn Finset.univ S / regPosterior s Y X πn Finset.univ θ.supp
        ≤ ∑ S ∈ omSet, fpair (S \ θ.supp, θ.supp \ S) :=
          Finset.sum_le_sum hterm_bd
      _ = ∑ P0 ∈ omSet.image (fun S ↦ (S \ θ.supp, θ.supp \ S)), fpair P0 := by
          symm
          refine Finset.sum_image fun S1 _ S2 _ heq ↦ ?_
          have hAeq : S1 \ θ.supp = S2 \ θ.supp := congrArg Prod.fst heq
          have hOeq : θ.supp \ S1 = θ.supp \ S2 := congrArg Prod.snd heq
          ext j
          by_cases hj : j ∈ θ.supp
          · have h1 : j ∈ θ.supp \ S1 ↔ j ∈ θ.supp \ S2 := by rw [hOeq]
            simp only [Finset.mem_sdiff, hj, true_and, not_iff_not] at h1
            exact h1
          · have h1 : j ∈ S1 \ θ.supp ↔ j ∈ S2 \ θ.supp := by rw [hAeq]
            simp only [Finset.mem_sdiff, hj, not_false_eq_true, and_true] at h1
            exact h1
      _ ≤ ∑ P0 ∈ pairSet, fpair P0 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P0 _ _ ↦ by
            dsimp only [fpair]
            have := regPosterior_nonneg s Y X hπ0 hπ1 Finset.univ (θ.supp ∪ P0.1)
            have := regPosterior_nonneg s Y X hπ0 hπ1 Finset.univ θ.supp
            have := regC0_pos s B CR
            positivity
          intro P0 hP0
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hP0
          have hS' := Finset.mem_filter.mp hS
          have hScard : S.card ≤ sbar := (Finset.mem_filter.mp hS'.1).2
          have hAsub : S \ θ.supp ⊆ θ.suppᶜ := fun j hj ↦
            Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
          have hAcard : (S \ θ.supp).card ≤ sbar :=
            (Finset.card_le_card Finset.sdiff_subset).trans hScard
          have hOne : (θ.supp \ S).Nonempty := Finset.sdiff_nonempty.mpr hS'.2
          have hOpos : 1 ≤ (θ.supp \ S).card := Finset.card_pos.mpr hOne
          have hOle : (θ.supp \ S).card ≤ s0 := Finset.card_le_card Finset.sdiff_subset
          have hScard_eq : S.card + (θ.supp \ S).card = s0 + (S \ θ.supp).card := by
            have h1 := Finset.card_sdiff_add_card_inter θ.supp S
            have h2 := Finset.card_sdiff_add_card_inter S θ.supp
            rw [Finset.inter_comm] at h2
            omega
          simp only [pairSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
            Finset.mem_Icc, Finset.mem_image]
          exact ⟨(S \ θ.supp).card, by omega, S \ θ.supp, ⟨hAsub, rfl⟩, (θ.supp \ S).card,
            ⟨by omega, hOle⟩, θ.supp \ S, ⟨Finset.sdiff_subset, rfl⟩, rfl⟩
  -- Evaluate / upper-bound `∑ P0 ∈ pairSet, fpair P0`
  have hf_nn : ∀ P0, 0 ≤ fpair P0 := fun P0 ↦ by
    dsimp only [fpair]
    have := regPosterior_nonneg s Y X hπ0 hπ1 Finset.univ (θ.supp ∪ P0.1)
    have := regPosterior_nonneg s Y X hπ0 hπ1 Finset.univ θ.supp
    have := regC0_pos s B CR
    positivity
  have hpair_bd : ∑ P0 ∈ pairSet, fpair P0 ≤
      regC0 s B CR * ∑ k ∈ Finset.range (sbar + 1),
        Real.exp (regC5 CR * k / 2) * Radd s Y X πn θ.supp k *
          ∑ l ∈ Finset.Icc (max 1 (k - (sbar - s0))) s0, Real.exp (-(l : ℝ) * Ω) := by
    calc ∑ P0 ∈ pairSet, fpair P0
        ≤ ∑ k ∈ Finset.range (sbar + 1),
            ∑ A ∈ (θ.suppᶜ).powersetCard k,
              ∑ l ∈ Finset.Icc (max 1 (k - (sbar - s0))) s0,
                ∑ P0 ∈ (θ.supp.powersetCard l).image (fun O ↦ (A, O)), fpair P0 := by
          refine (sum_biUnion_le _ _ hf_nn).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          refine (sum_biUnion_le _ _ hf_nn).trans (Finset.sum_le_sum fun A _ ↦ ?_)
          exact sum_biUnion_le _ _ hf_nn
      _ ≤ ∑ k ∈ Finset.range (sbar + 1),
            regC0 s B CR * (Real.exp (regC5 CR * k / 2) * Radd s Y X πn θ.supp k *
              ∑ l ∈ Finset.Icc (max 1 (k - (sbar - s0))) s0, Real.exp (-(l : ℝ) * Ω)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hA_bd : ∀ A ∈ (θ.suppᶜ).powersetCard k,
              ∑ l ∈ Finset.Icc (max 1 (k - (sbar - s0))) s0,
                ∑ P0 ∈ (θ.supp.powersetCard l).image (fun O ↦ (A, O)), fpair P0 ≤
              (regPosterior s Y X πn Finset.univ (θ.supp ∪ A) /
                regPosterior s Y X πn Finset.univ θ.supp) *
              (regC0 s B CR * Real.exp (regC5 CR * k / 2) *
                ∑ l ∈ Finset.Icc (max 1 (k - (sbar - s0))) s0, Real.exp (-(l : ℝ) * Ω)) := by
            intro A hA
            have hAk : A.card = k := (Finset.mem_powersetCard.mp hA).2
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [Finset.sum_image (fun O1 _ O2 _ h ↦ congrArg Prod.snd h)]
            have hconst : ∀ O ∈ θ.supp.powersetCard l,
                fpair (A, O) =
                  (regPosterior s Y X πn Finset.univ (θ.supp ∪ A) /
                    regPosterior s Y X πn Finset.univ θ.supp) *
                  (regC0 s B CR * Real.exp (regC5 CR * k / 2) *
                    Real.exp (-(l : ℝ) * (Ω + Real.log s0))) := fun O hO ↦ by
              simp only [fpair, hAk, (Finset.mem_powersetCard.mp hO).2]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
              nsmul_eq_mul]
            have hch : (Nat.choose s0 l : ℝ) * Real.exp (-(l : ℝ) * (Ω + Real.log s0)) ≤
                Real.exp (-(l : ℝ) * Ω) := by
              have hle : (Nat.choose s0 l : ℝ) ≤ (s0 : ℝ) ^ l := by
                exact_mod_cast Nat.choose_le_pow s0 l
              have hs0pow : (s0 : ℝ) ^ l = Real.exp ((l : ℝ) * Real.log s0) := by
                rw [Real.exp_nat_mul, Real.exp_log hs0pos]
              calc (Nat.choose s0 l : ℝ) * Real.exp (-(l : ℝ) * (Ω + Real.log s0))
                  ≤ Real.exp ((l : ℝ) * Real.log s0) *
                      Real.exp (-(l : ℝ) * (Ω + Real.log s0)) := by
                    rw [← hs0pow]
                    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
                _ = Real.exp (-(l : ℝ) * Ω) := by
                    rw [← Real.exp_add]; congr 1; ring
            have hnn : 0 ≤ (regPosterior s Y X πn Finset.univ (θ.supp ∪ A) /
                regPosterior s Y X πn Finset.univ θ.supp) *
                (regC0 s B CR * Real.exp (regC5 CR * k / 2)) := by
              have := regPosterior_nonneg s Y X hπ0 hπ1 Finset.univ (θ.supp ∪ A)
              have := regPosterior_nonneg s Y X hπ0 hπ1 Finset.univ θ.supp
              have := regC0_pos s B CR
              positivity
            calc (Nat.choose s0 l : ℝ) *
                  ((regPosterior s Y X πn Finset.univ (θ.supp ∪ A) /
                    regPosterior s Y X πn Finset.univ θ.supp) *
                    (regC0 s B CR * Real.exp (regC5 CR * k / 2) *
                      Real.exp (-(l : ℝ) * (Ω + Real.log s0))))
                = ((regPosterior s Y X πn Finset.univ (θ.supp ∪ A) /
                    regPosterior s Y X πn Finset.univ θ.supp) *
                    (regC0 s B CR * Real.exp (regC5 CR * k / 2))) *
                  ((Nat.choose s0 l : ℝ) * Real.exp (-(l : ℝ) * (Ω + Real.log s0))) := by ring
              _ ≤ ((regPosterior s Y X πn Finset.univ (θ.supp ∪ A) /
                    regPosterior s Y X πn Finset.univ θ.supp) *
                    (regC0 s B CR * Real.exp (regC5 CR * k / 2))) *
                  Real.exp (-(l : ℝ) * Ω) := mul_le_mul_of_nonneg_left hch hnn
              _ = _ := by ring
          calc ∑ A ∈ (θ.suppᶜ).powersetCard k,
                ∑ l ∈ Finset.Icc (max 1 (k - (sbar - s0))) s0,
                  ∑ P0 ∈ (θ.supp.powersetCard l).image (fun O ↦ (A, O)), fpair P0
              ≤ ∑ A ∈ (θ.suppᶜ).powersetCard k,
                  (regPosterior s Y X πn Finset.univ (θ.supp ∪ A) /
                    regPosterior s Y X πn Finset.univ θ.supp) *
                  (regC0 s B CR * Real.exp (regC5 CR * k / 2) *
                    ∑ l ∈ Finset.Icc (max 1 (k - (sbar - s0))) s0, Real.exp (-(l : ℝ) * Ω)) :=
                Finset.sum_le_sum hA_bd
            _ = Radd s Y X πn θ.supp k *
                  (regC0 s B CR * Real.exp (regC5 CR * k / 2) *
                    ∑ l ∈ Finset.Icc (max 1 (k - (sbar - s0))) s0, Real.exp (-(l : ℝ) * Ω)) := by
                rw [← Finset.sum_mul]; rfl
            _ = _ := by ring
      _ = _ := by rw [← Finset.mul_sum]
  exact hsum_pair.trans hpair_bd

/-- Corollary of `appR:eq:R` for bounded `μ` (`appR:sec:proof`, line 6625):
when `log 2 ≤ Ω^{sig}` and `R_k ≤ w̄^k / k!` for all `k ≤ s̄`,
`R_o ≤ 2 C_0 exp(-Ω^{sig}) exp(exp(C_5 / 2) w̄)`. -/
lemma Romit_le_of_bdd_wbar {C0 C5 Ω wbar : ℝ} (hC0 : 0 ≤ C0) (hw : 0 ≤ wbar)
    (hOm : Real.log 2 ≤ Ω) {s0 sbar : ℕ} {R : ℕ → ℝ}
    (hR : ∀ k ≤ sbar, R k ≤ wbar ^ k / (k.factorial : ℝ)) :
    C0 * ∑ k ∈ Finset.range (sbar + 1),
      Real.exp (C5 * k / 2) * R k *
        ∑ l ∈ Finset.Icc (max 1 (k - (sbar - s0))) s0, Real.exp (-(l : ℝ) * Ω) ≤
    2 * C0 * Real.exp (-Ω) * Real.exp (Real.exp (C5 / 2) * wbar) := by
  have hr_le : Real.exp (-Ω) ≤ 1 / 2 := by
    calc Real.exp (-Ω) ≤ Real.exp (-(Real.log 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hinner : ∀ k, ∑ l ∈ Finset.Icc (max 1 (k - (sbar - s0))) s0, Real.exp (-(l : ℝ) * Ω) ≤
      2 * Real.exp (-Ω) := fun k ↦ by
    calc ∑ l ∈ Finset.Icc (max 1 (k - (sbar - s0))) s0, Real.exp (-(l : ℝ) * Ω)
        ≤ ∑ l ∈ Finset.Icc 1 s0, Real.exp (-(l : ℝ) * Ω) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc (le_max_left _ _) le_rfl) fun _ _ _ ↦ (Real.exp_pos _).le
      _ = ∑ l ∈ Finset.Icc 1 s0, (Real.exp (-Ω)) ^ l :=
          Finset.sum_congr rfl fun l _ ↦ by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ 2 * Real.exp (-Ω) := sum_Icc_geom_le (Real.exp_pos _).le hr_le s0
  have hsum_k : ∑ k ∈ Finset.range (sbar + 1),
      Real.exp (C5 * k / 2) * (wbar ^ k / (k.factorial : ℝ)) ≤
      Real.exp (Real.exp (C5 / 2) * wbar) := by
    have heq : ∑ k ∈ Finset.range (sbar + 1),
        Real.exp (C5 * k / 2) * (wbar ^ k / (k.factorial : ℝ)) =
        ∑ k ∈ Finset.range (sbar + 1),
          (Real.exp (C5 / 2) * wbar) ^ k / (k.factorial : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      have : (k : ℝ) * (C5 / 2) = C5 * k / 2 := by ring
      rw [this]; ring
    rw [heq]
    exact Real.sum_le_exp_of_nonneg (mul_nonneg (Real.exp_pos _).le hw) _
  have houter : ∑ k ∈ Finset.range (sbar + 1),
      Real.exp (C5 * k / 2) * R k *
        ∑ l ∈ Finset.Icc (max 1 (k - (sbar - s0))) s0, Real.exp (-(l : ℝ) * Ω) ≤
      (2 * Real.exp (-Ω)) * Real.exp (Real.exp (C5 / 2) * wbar) := by
    calc ∑ k ∈ Finset.range (sbar + 1),
          Real.exp (C5 * k / 2) * R k *
            ∑ l ∈ Finset.Icc (max 1 (k - (sbar - s0))) s0, Real.exp (-(l : ℝ) * Ω)
        ≤ ∑ k ∈ Finset.range (sbar + 1),
            Real.exp (C5 * k / 2) * (wbar ^ k / (k.factorial : ℝ)) * (2 * Real.exp (-Ω)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hks : k ≤ sbar := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have h1 : Real.exp (C5 * k / 2) * R k ≤
              Real.exp (C5 * k / 2) * (wbar ^ k / (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hR k hks) (Real.exp_pos _).le
          have h2 : 0 ≤ ∑ l ∈ Finset.Icc (max 1 (k - (sbar - s0))) s0, Real.exp (-(l : ℝ) * Ω) :=
            Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
          exact mul_le_mul h1 (hinner k) h2 (by positivity)
      _ = (2 * Real.exp (-Ω)) * ∑ k ∈ Finset.range (sbar + 1),
            Real.exp (C5 * k / 2) * (wbar ^ k / (k.factorial : ℝ)) := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (2 * Real.exp (-Ω)) * Real.exp (Real.exp (C5 / 2) * wbar) :=
          mul_le_mul_of_nonneg_left hsum_k (by positivity)
  calc C0 * ∑ k ∈ Finset.range (sbar + 1),
        Real.exp (C5 * k / 2) * R k *
          ∑ l ∈ Finset.Icc (max 1 (k - (sbar - s0))) s0, Real.exp (-(l : ℝ) * Ω)
      ≤ C0 * ((2 * Real.exp (-Ω)) * Real.exp (Real.exp (C5 / 2) * wbar)) :=
        mul_le_mul_of_nonneg_left houter hC0
    _ = 2 * C0 * Real.exp (-Ω) * Real.exp (Real.exp (C5 / 2) * wbar) := by ring

/-- Corollary of `appR:eq:R` for `s̄ = |S₀|` (`appR:sec:proof`, lines 6626–6628):
when `exp(-Ω^{sig}) (1 + exp(C_5 / 2) w̄) ≤ 1 / 2` and `R_k ≤ w̄^k / k!` for all `k ≤ |S₀|`,
`R_o ≤ 2 C_0 exp(-Ω^{sig}) (1 + exp(C_5 / 2) w̄)`. -/
lemma Romit_le_of_eq_s0 {C0 C5 Ω wbar : ℝ} (hC0 : 0 ≤ C0) (hw : 0 ≤ wbar)
    (hsmall : Real.exp (-Ω) * (1 + Real.exp (C5 / 2) * wbar) ≤ 1 / 2)
    {s0 : ℕ} {R : ℕ → ℝ} (hR : ∀ k ≤ s0, R k ≤ wbar ^ k / (k.factorial : ℝ)) :
    C0 * ∑ k ∈ Finset.range (s0 + 1),
      Real.exp (C5 * k / 2) * R k *
        ∑ l ∈ Finset.Icc (max 1 (k - (s0 - s0))) s0, Real.exp (-(l : ℝ) * Ω) ≤
    2 * C0 * (Real.exp (-Ω) * (1 + Real.exp (C5 / 2) * wbar)) := by
  set z := Real.exp (C5 / 2) * wbar
  have hz : 0 ≤ z := mul_nonneg (Real.exp_pos _).le hw
  have h1 : ∑ k ∈ Finset.range (s0 + 1),
      Real.exp (C5 * k / 2) * R k *
        ∑ l ∈ Finset.Icc (max 1 (k - (s0 - s0))) s0, Real.exp (-(l : ℝ) * Ω) ≤
      ∑ k ∈ Finset.range (s0 + 1),
        (z ^ k / (k.factorial : ℝ)) *
          ∑ l ∈ Finset.Icc (max 1 k) s0, Real.exp (-(l : ℝ) * Ω) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hks : k ≤ s0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.sub_self, Nat.sub_zero]
    have hzk : Real.exp (C5 * k / 2) * (wbar ^ k / (k.factorial : ℝ)) =
        z ^ k / (k.factorial : ℝ) := by
      simp only [z, mul_pow, ← Real.exp_nat_mul]
      have : (k : ℝ) * (C5 / 2) = C5 * k / 2 := by ring
      rw [this]; ring
    have hnn : 0 ≤ ∑ l ∈ Finset.Icc (max 1 k) s0, Real.exp (-(l : ℝ) * Ω) :=
      Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    refine mul_le_mul_of_nonneg_right ?_ hnn
    rw [← hzk]
    exact mul_le_mul_of_nonneg_left (hR k hks) (Real.exp_pos _).le
  -- Swap the order of summation over `k ∈ range (s0 + 1)` and `l ∈ Icc 1 s0` with `k ≤ l`
  have hswap : ∑ k ∈ Finset.range (s0 + 1),
      (z ^ k / (k.factorial : ℝ)) * ∑ l ∈ Finset.Icc (max 1 k) s0, Real.exp (-(l : ℝ) * Ω) =
      ∑ l ∈ Finset.Icc 1 s0,
        Real.exp (-(l : ℝ) * Ω) * ∑ k ∈ Finset.range (l + 1), z ^ k / (k.factorial : ℝ) := by
    simp_rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range (s0 + 1), ∑ l ∈ Finset.Icc (max 1 k) s0,
          z ^ k / (k.factorial : ℝ) * Real.exp (-(l : ℝ) * Ω)
        = ∑ k ∈ Finset.range (s0 + 1), ∑ l ∈ Finset.Icc 1 s0,
            if k ≤ l then z ^ k / (k.factorial : ℝ) * Real.exp (-(l : ℝ) * Ω) else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext l; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      _ = ∑ l ∈ Finset.Icc 1 s0, ∑ k ∈ Finset.range (s0 + 1),
            if k ≤ l then z ^ k / (k.factorial : ℝ) * Real.exp (-(l : ℝ) * Ω) else 0 :=
          Finset.sum_comm
      _ = ∑ l ∈ Finset.Icc 1 s0, ∑ k ∈ Finset.range (l + 1),
            Real.exp (-(l : ℝ) * Ω) * (z ^ k / (k.factorial : ℝ)) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hls0 : l ≤ s0 := (Finset.mem_Icc.mp hl).2
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ ↦ by ring)
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have h2 : ∑ l ∈ Finset.Icc 1 s0,
      Real.exp (-(l : ℝ) * Ω) * ∑ k ∈ Finset.range (l + 1), z ^ k / (k.factorial : ℝ) ≤
      2 * (Real.exp (-Ω) * (1 + z)) := by
    calc ∑ l ∈ Finset.Icc 1 s0,
          Real.exp (-(l : ℝ) * Ω) * ∑ k ∈ Finset.range (l + 1), z ^ k / (k.factorial : ℝ)
        ≤ ∑ l ∈ Finset.Icc 1 s0, Real.exp (-(l : ℝ) * Ω) * (1 + z) ^ l :=
          Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_left
              (sum_pow_div_factorial_le_one_add_pow hz l) (Real.exp_pos _).le
      _ = ∑ l ∈ Finset.Icc 1 s0, (Real.exp (-Ω) * (1 + z)) ^ l :=
          Finset.sum_congr rfl fun l _ ↦ by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      _ ≤ 2 * (Real.exp (-Ω) * (1 + z)) :=
          sum_Icc_geom_le (by positivity) hsmall s0
  calc C0 * ∑ k ∈ Finset.range (s0 + 1),
        Real.exp (C5 * k / 2) * R k *
          ∑ l ∈ Finset.Icc (max 1 (k - (s0 - s0))) s0, Real.exp (-(l : ℝ) * Ω)
      ≤ C0 * (2 * (Real.exp (-Ω) * (1 + z))) :=
        mul_le_mul_of_nonneg_left (h1.trans (hswap.trans_le h2)) hC0
    _ = 2 * C0 * (Real.exp (-Ω) * (1 + z)) := by ring

end Omissions

end BayesEIVR.Regression
