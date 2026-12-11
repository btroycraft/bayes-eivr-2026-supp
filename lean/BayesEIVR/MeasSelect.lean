import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Borel measurable selection of global minimizers

Canonical explicit Borel measurable selection of global minimizers on finite-dimensional spaces
`ι → ℝ` via nested dyadic bisection (`dyadicSelMin`), used for both the measurable empirical fit
`Scales.leakMin` (Appendix D, Lemma `appD:lem:leak` and Theorem `appD:thm:addsum`) and the
measurable pseudo-true coefficient `AppI.measBetaStar` (Appendix I, Lemma `appI:lem:design` and
Corollary `cor:gaussian`).

## Choice of construction

Two elementary constructions avoid invoking the measurable maximum theorem (Aliprantis--Border,
Theorem 18.19):
1. *Rational near-minimizers* (`Nat.find` over a dense enumeration of `ι → ℚ` with
   `f(q_m) < inf + 1/(k + 1)`): requires only coordinatewise measurability of `x ↦ F x q` for each
   rational `q` (no topology on `Ω`), but when `f` has multiple global minimizers the sequence of
   first rational near-minimizers can oscillate between distinct minimizers and fail to converge;
   proving convergence even under uniqueness requires an extra coercivity / compact-sublevel
   argument (`leak_tendsto`).
2. *Nested dyadic bisection* (`dyadicSelMin`, kept here): inductively selects the first compact
   dyadic cube `C_k` of side `2^{-k}` (nested inside `C_{k-1}`) that contains a global minimizer
   of `f`, and takes `limUnder atTop` of the cube centers.

We keep nested dyadic bisection because it is strictly stronger and simpler to apply in this
library:
* For every continuous `f : (ι → ℝ) → ℝ` attaining a global minimum—even when minimizers are not
  unique—`dyadicSelMin f` is a global minimizer (`dyadicSelMin_isMin`), which `AppI.measBetaStar`
  needs on all design matrices.
* Equality with a unique global minimizer (`dyadicSelMin_eq_of_unique`) is an immediate one-line
  corollary, eliminating the coercivity / sublevel-compactness argument.
* Defining `dyadicSelMin` pointwisely on a single function `f : (ι → ℝ) → ℝ` (with a safe fallback
  when no minimizer exists) makes congruence `f = g → dyadicSelMin f = dyadicSelMin g` trivial and
  removes any existence proof from the definition and from `measurable_dyadicSelMin`.
* Both applications (`Scales.J (s.data θ ω) S` on `Noise n p` and `popJS0` on `Fin n → S₀ → ℝ`)
  are jointly continuous on finite-dimensional metric spaces, so the closedness of hitting sets
  `isClosed_minHitSet` applies directly to both.

## Main results

* `dyadicSelMin`: explicit selector `((ι → ℝ) → ℝ) → (ι → ℝ)`.
* `measurable_dyadicSelMin`: `x ↦ dyadicSelMin (F x)` is Borel measurable for any jointly
  continuous family `F : Ω → (ι → ℝ) → ℝ` on a metric space `Ω` with `[OpensMeasurableSpace Ω]`.
* `dyadicSelMin_isMin`: `dyadicSelMin f` is a global minimizer whenever `f` is continuous and has
  a global minimizer.
* `dyadicSelMin_eq_of_unique`: `dyadicSelMin f = bh` whenever `f` is continuous and `bh` is its
  unique global minimizer.
-/

open MeasureTheory Set Filter Topology

namespace BayesEIVR

section DyadicSelection

/-- Closed dyadic cube `∏_j [z_j / 2^k, (z_j + 1) / 2^k]` in `ℝ^ι`. -/
noncomputable def dyadicCube {ι : Type*} (k : ℕ) (z : ι → ℤ) : Set (ι → ℝ) :=
  Set.univ.pi fun j ↦ Set.Icc ((z j : ℝ) / (2 : ℝ) ^ k) (((z j : ℝ) + 1) / (2 : ℝ) ^ k)

/-- Center of a dyadic cube. -/
noncomputable def dyadicCenter {ι : Type*} (k : ℕ) (z : ι → ℤ) : ι → ℝ :=
  fun j ↦ ((z j : ℝ) + 1 / 2) / (2 : ℝ) ^ k

lemma isCompact_dyadicCube {ι : Type*} (k : ℕ) (z : ι → ℤ) : IsCompact (dyadicCube k z) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma mem_dyadicCube_floor {ι : Type*} (k : ℕ) (b : ι → ℝ) :
    b ∈ dyadicCube k (fun j ↦ ⌊b j * (2 : ℝ) ^ k⌋) := by
  intro j _
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  refine ⟨(div_le_iff₀ h2).mpr (Int.floor_le _), (le_div_iff₀ h2).mpr ?_⟩
  exact (Int.lt_floor_add_one _).le

lemma dyadicCube_subcube_exists {ι : Type*} (k : ℕ) (z : ι → ℤ) {b : ι → ℝ}
    (hb : b ∈ dyadicCube k z) :
    ∃ z' : ι → ℤ, dyadicCube (k + 1) z' ⊆ dyadicCube k z ∧ b ∈ dyadicCube (k + 1) z' := by
  classical
  let z' : ι → ℤ := fun j ↦
    if (((2 * (z j : ℝ) + 1) / (2 : ℝ) ^ (k + 1)) ≤ b j) then 2 * z j + 1 else 2 * z j
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h21 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  refine ⟨z', ?_, ?_⟩
  · intro x hx j _
    have hxj := hx j (mem_univ j)
    simp only [z'] at hxj
    split_ifs at hxj with h
    · push_cast at hxj
      constructor
      · calc (z j : ℝ) / (2 : ℝ) ^ k
            = (2 * (z j : ℝ)) / (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; field_simp
          _ ≤ (2 * (z j : ℝ) + 1) / (2 : ℝ) ^ (k + 1) :=
              div_le_div_of_nonneg_right (by linarith) h21.le
          _ ≤ x j := hxj.1
      · calc x j ≤ (2 * (z j : ℝ) + 1 + 1) / (2 : ℝ) ^ (k + 1) := hxj.2
          _ = ((z j : ℝ) + 1) / (2 : ℝ) ^ k := by rw [pow_succ]; field_simp; ring
    · push_cast at hxj
      constructor
      · calc (z j : ℝ) / (2 : ℝ) ^ k
            = (2 * (z j : ℝ)) / (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; field_simp
          _ ≤ x j := hxj.1
      · calc x j ≤ (2 * (z j : ℝ) + 1) / (2 : ℝ) ^ (k + 1) := hxj.2
          _ ≤ (2 * (z j : ℝ) + 2) / (2 : ℝ) ^ (k + 1) :=
              div_le_div_of_nonneg_right (by linarith) h21.le
          _ = ((z j : ℝ) + 1) / (2 : ℝ) ^ k := by rw [pow_succ]; field_simp
  · intro j _
    have hbj := hb j (mem_univ j)
    simp only [z']
    split_ifs with h
    · push_cast
      refine ⟨h, ?_⟩
      calc b j ≤ ((z j : ℝ) + 1) / (2 : ℝ) ^ k := hbj.2
        _ = (2 * (z j : ℝ) + 1 + 1) / (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; field_simp; ring
    · push_cast
      refine ⟨?_, (not_le.mp h).le⟩
      calc (2 * (z j : ℝ)) / (2 : ℝ) ^ (k + 1)
          = (z j : ℝ) / (2 : ℝ) ^ k := by rw [pow_succ]; field_simp
        _ ≤ b j := hbj.1

/-- Predicate that `f` attains a global minimum inside `C`. -/
def minHits {ι : Type*} (f : (ι → ℝ) → ℝ) (C : Set (ι → ℝ)) : Prop :=
  ∃ b ∈ C, ∀ b', f b ≤ f b'

/-- Hitting set: points `x ∈ Ω` for which `F x` has a global minimizer in `C`. -/
def minHitSet {Ω ι : Type*} (F : Ω → (ι → ℝ) → ℝ) (C : Set (ι → ℝ)) : Set Ω :=
  {x | minHits (F x) C}

/-- For jointly continuous `F` and compact `C`, `minHitSet F C` is closed (hence Borel). -/
lemma isClosed_minHitSet {Ω ι : Type*} [MetricSpace Ω] [Finite ι]
    {F : Ω → (ι → ℝ) → ℝ} (hF : Continuous (Function.uncurry F))
    {C : Set (ι → ℝ)} (hC : IsCompact C) : IsClosed (minHitSet F C) := by
  refine IsSeqClosed.isClosed fun x x₀ hx hxtend ↦ ?_
  choose b hbC hbmin using hx
  obtain ⟨b₀, hb₀C, φ, hφmono, hφtend⟩ := hC.tendsto_subseq hbC
  refine ⟨b₀, hb₀C, fun b' ↦ ?_⟩
  have hxφ : Tendsto (x ∘ φ) atTop (𝓝 x₀) := hxtend.comp hφmono.tendsto_atTop
  have h1 : Tendsto (fun m ↦ F (x (φ m)) (b (φ m))) atTop (𝓝 (F x₀ b₀)) :=
    (hF.tendsto (x₀, b₀)).comp (hxφ.prodMk_nhds hφtend)
  have h2 : Tendsto (fun m ↦ F (x (φ m)) b') atTop (𝓝 (F x₀ b')) :=
    (hF.tendsto (x₀, b')).comp (hxφ.prodMk_nhds tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun m ↦ hbmin (φ m) b')

/-- Surjective enumeration of `ι → ℤ` by `ℕ`. -/
noncomputable def dyadicEnumZ (ι : Type*) [Fintype ι] : ℕ → (ι → ℤ) :=
  Classical.choose (exists_surjective_nat (ι → ℤ))

lemma dyadicEnumZ_surj (ι : Type*) [Fintype ι] : Function.Surjective (dyadicEnumZ ι) :=
  Classical.choose_spec (exists_surjective_nat (ι → ℤ))

private lemma dyadic_exists_zero {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hmin : ∃ b, ∀ b', f b ≤ f b') :
    ∃ m : ℕ, minHits f (dyadicCube 0 (dyadicEnumZ ι m)) := by
  obtain ⟨b, hb⟩ := hmin
  obtain ⟨m, hm⟩ := dyadicEnumZ_surj ι (fun j ↦ ⌊b j * (2 : ℝ) ^ 0⌋)
  exact ⟨m, b, hm ▸ mem_dyadicCube_floor 0 b, hb⟩

private lemma dyadic_exists_step {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    {k : ℕ} {z : ι → ℤ} (hf : minHits f (dyadicCube k z)) :
    ∃ m : ℕ, dyadicCube (k + 1) (dyadicEnumZ ι m) ⊆ dyadicCube k z ∧
      minHits f (dyadicCube (k + 1) (dyadicEnumZ ι m)) := by
  obtain ⟨b, hbC, hbmin⟩ := hf
  obtain ⟨z', hsub, hbz'⟩ := dyadicCube_subcube_exists k z hbC
  obtain ⟨m, hm⟩ := dyadicEnumZ_surj ι z'
  exact ⟨m, hm ▸ hsub, b, hm ▸ hbz', hbmin⟩

private noncomputable def findOrZero (P : ℕ → Prop) : ℕ :=
  open Classical in if h : ∃ m, P m then Nat.find h else 0

private lemma findOrZero_spec {P : ℕ → Prop} (h : ∃ m, P m) : P (findOrZero P) := by
  classical
  unfold findOrZero
  rw [dite_eq_left h]
  exact Nat.find_spec h

/-- Inductively chosen cube index `m_k(f)` for a function `f : (ι → ℝ) → ℝ` (defaulting to `0`
if no admissible cube exists). -/
noncomputable def dyadicIdx {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) : ℕ → ℕ
  | 0 => findOrZero fun m ↦ minHits f (dyadicCube 0 (dyadicEnumZ ι m))
  | k + 1 =>
      let prev := dyadicIdx f k
      findOrZero fun m ↦
        dyadicCube (k + 1) (dyadicEnumZ ι m) ⊆ dyadicCube k (dyadicEnumZ ι prev) ∧
          minHits f (dyadicCube (k + 1) (dyadicEnumZ ι m))

lemma dyadicIdx_mem {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hmin : ∃ b, ∀ b', f b ≤ f b') :
    ∀ k : ℕ, minHits f (dyadicCube k (dyadicEnumZ ι (dyadicIdx f k)))
  | 0 => findOrZero_spec (dyadic_exists_zero hmin)
  | k + 1 => (findOrZero_spec (dyadic_exists_step (dyadicIdx_mem hmin k))).2

lemma dyadicIdx_step_subset {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hmin : ∃ b, ∀ b', f b ≤ f b') (k : ℕ) :
    dyadicCube (k + 1) (dyadicEnumZ ι (dyadicIdx f (k + 1))) ⊆
      dyadicCube k (dyadicEnumZ ι (dyadicIdx f k)) :=
  (findOrZero_spec (dyadic_exists_step (dyadicIdx_mem hmin k))).1

lemma dyadicIdx_antitone {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hmin : ∃ b, ∀ b', f b ≤ f b') {k l : ℕ} (hkl : k ≤ l) :
    dyadicCube l (dyadicEnumZ ι (dyadicIdx f l)) ⊆
      dyadicCube k (dyadicEnumZ ι (dyadicIdx f k)) := by
  induction hkl with
  | refl => exact Subset.rfl
  | step _ ih => exact (dyadicIdx_step_subset hmin _).trans ih

private lemma measurable_findOrZero {Ω : Type*} [MeasurableSpace Ω] {p : ℕ → Ω → Prop}
    (hp : ∀ m, MeasurableSet {x | p m x}) :
    Measurable fun x ↦ findOrZero (p · x) := by
  classical
  let q : ℕ → Ω → Prop := fun m x ↦ p m x ∨ ¬ ∃ k, p k x
  have hq_ex : ∀ x, ∃ m, q m x := fun x ↦ by
    by_cases h : ∃ k, p k x
    · obtain ⟨m, hm⟩ := h; exact ⟨m, Or.inl hm⟩
    · exact ⟨0, Or.inr h⟩
  have hE : MeasurableSet {x | ∃ k, p k x} := by
    have heq : {x | ∃ k, p k x} = ⋃ k, {x | p k x} := by ext x; simp
    rw [heq]
    exact MeasurableSet.iUnion hp
  have hq_meas : ∀ m, MeasurableSet {x | q m x} := fun m ↦ (hp m).union hE.compl
  have hmeas : Measurable fun x ↦ Nat.find (hq_ex x) := measurable_find hq_ex hq_meas
  have hcongr : (fun x ↦ findOrZero (p · x)) = fun x ↦ Nat.find (hq_ex x) := by
    funext x
    unfold findOrZero
    by_cases h : ∃ m, p m x
    · rw [dite_eq_left h]
      refine ((Nat.find_eq_iff (hq_ex x)).mpr ⟨Or.inl (Nat.find_spec h), fun m hm hq ↦ ?_⟩).symm
      exact Nat.find_min h hm (hq.resolve_right (not_not.mpr h))
    · rw [dite_eq_right h]
      exact (Nat.find_eq_zero (hq_ex x)).mpr (Or.inr h) |>.symm
  rw [hcongr]
  exact hmeas

lemma measurable_dyadicIdx {Ω ι : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [Fintype ι] {F : Ω → (ι → ℝ) → ℝ}
    (hF : Continuous (Function.uncurry F)) (k : ℕ) :
    Measurable fun x ↦ dyadicIdx (F x) k := by
  induction k with
  | zero =>
    refine measurable_findOrZero
      (p := fun m x ↦ minHits (F x) (dyadicCube 0 (dyadicEnumZ ι m))) fun m ↦ ?_
    exact (isClosed_minHitSet hF (isCompact_dyadicCube 0 (dyadicEnumZ ι m))).measurableSet
  | succ k ih =>
    refine measurable_findOrZero (p := fun m x ↦
      dyadicCube (k + 1) (dyadicEnumZ ι m) ⊆ dyadicCube k (dyadicEnumZ ι (dyadicIdx (F x) k)) ∧
        minHits (F x) (dyadicCube (k + 1) (dyadicEnumZ ι m))) fun m ↦ ?_
    have heq : {x : Ω |
        dyadicCube (k + 1) (dyadicEnumZ ι m) ⊆
          dyadicCube k (dyadicEnumZ ι (dyadicIdx (F x) k)) ∧
        minHits (F x) (dyadicCube (k + 1) (dyadicEnumZ ι m))} =
        (fun x ↦ dyadicIdx (F x) k) ⁻¹'
          {m' : ℕ | dyadicCube (k + 1) (dyadicEnumZ ι m) ⊆ dyadicCube k (dyadicEnumZ ι m')} ∩
          minHitSet F (dyadicCube (k + 1) (dyadicEnumZ ι m)) := rfl
    rw [heq]
    exact (ih MeasurableSet.of_discrete).inter
      (isClosed_minHitSet hF (isCompact_dyadicCube (k + 1) (dyadicEnumZ ι m))).measurableSet

/-- Center of the `k`-th selected dyadic cube for `f`. -/
noncomputable def dyadicSelSeq {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (k : ℕ) : ι → ℝ :=
  dyadicCenter k (dyadicEnumZ ι (dyadicIdx f k))

/-- Explicit Borel measurable selection of global minimizers of `f : (ι → ℝ) → ℝ`. -/
noncomputable def dyadicSelMin {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) : ι → ℝ :=
  limUnder atTop (dyadicSelSeq f)

/-- `x ↦ dyadicSelMin (F x)` is Borel measurable for any jointly continuous family `F`.

Status: proved. -/
theorem measurable_dyadicSelMin {Ω ι : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [Fintype ι] {F : Ω → (ι → ℝ) → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Measurable fun x ↦ dyadicSelMin (F x) := by
  have hseq : ∀ k, Measurable fun x ↦ dyadicSelSeq (F x) k := fun k ↦ by
    change Measurable ((fun m ↦ dyadicCenter k (dyadicEnumZ ι m)) ∘ fun x ↦ dyadicIdx (F x) k)
    exact measurable_from_nat.comp (measurable_dyadicIdx hF k)
  exact (StronglyMeasurable.limUnder fun k ↦ (hseq k).stronglyMeasurable).measurable

/-- `dyadicSelMin f` is a global minimizer of `f` whenever `f` is continuous and attains a global
minimum.

Status: proved. -/
theorem dyadicSelMin_isMin {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : Continuous f) (hmin : ∃ b, ∀ b', f b ≤ f b') (b' : ι → ℝ) :
    f (dyadicSelMin f) ≤ f b' := by
  have hmem : ∀ k, ∃ b ∈ dyadicCube k (dyadicEnumZ ι (dyadicIdx f k)),
      ∀ c, f b ≤ f c := fun k ↦ dyadicIdx_mem hmin k
  choose b hbC hbmin using hmem
  have hb0 : ∀ k, b k ∈ dyadicCube 0 (dyadicEnumZ ι (dyadicIdx f 0)) := fun k ↦
    dyadicIdx_antitone hmin (Nat.zero_le k) (hbC k)
  obtain ⟨b₀, -, φ, hφmono, hφtend⟩ :=
    (isCompact_dyadicCube 0 (dyadicEnumZ ι (dyadicIdx f 0))).tendsto_subseq hb0
  have hb₀min : ∀ c, f b₀ ≤ f c := fun c ↦ by
    have h1 : Tendsto (fun m ↦ f (b (φ m))) atTop (𝓝 (f b₀)) := (hf.tendsto b₀).comp hφtend
    exact le_of_tendsto h1 (Eventually.of_forall fun m ↦ hbmin (φ m) c)
  have hb₀cube : ∀ k, b₀ ∈ dyadicCube k (dyadicEnumZ ι (dyadicIdx f k)) := fun k ↦ by
    have hclosed : IsClosed (dyadicCube k (dyadicEnumZ ι (dyadicIdx f k))) :=
      (isCompact_dyadicCube _ _).isClosed
    refine hclosed.mem_of_tendsto hφtend ?_
    filter_upwards [eventually_ge_atTop k] with m hm
    exact dyadicIdx_antitone hmin (hm.trans (hφmono.id_le m)) (hbC (φ m))
  have htend : Tendsto (dyadicSelSeq f) atTop (𝓝 b₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 hpow).2 ε hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdist : dist (dyadicSelSeq f k) b₀ ≤ (1 / 2 : ℝ) ^ k := by
      rw [dist_pi_le_iff (by positivity)]
      intro j
      have hbj := hb₀cube k j (mem_univ j)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [Real.dist_eq, abs_le]
      simp only [dyadicSelSeq, dyadicCenter]
      have hhalf : (1 / 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by rw [one_div, inv_pow, one_div]
      rw [hhalf]
      constructor
      · have h1 : ((dyadicEnumZ ι (dyadicIdx f k) j : ℝ) + 1 / 2) / (2 : ℝ) ^ k - b₀ j ≥
            ((dyadicEnumZ ι (dyadicIdx f k) j : ℝ) + 1 / 2) / (2 : ℝ) ^ k -
              ((dyadicEnumZ ι (dyadicIdx f k) j : ℝ) + 1) / (2 : ℝ) ^ k := by
          linarith [hbj.2]
        have h2 : ((dyadicEnumZ ι (dyadicIdx f k) j : ℝ) + 1 / 2) / (2 : ℝ) ^ k -
            ((dyadicEnumZ ι (dyadicIdx f k) j : ℝ) + 1) / (2 : ℝ) ^ k =
            -(1 / 2) / (2 : ℝ) ^ k := by ring
        have h3 : -(1 / (2 : ℝ) ^ k) ≤ -(1 / 2) / (2 : ℝ) ^ k := by
          rw [neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right (by norm_num) h2pos.le
        linarith
      · have h1 : ((dyadicEnumZ ι (dyadicIdx f k) j : ℝ) + 1 / 2) / (2 : ℝ) ^ k - b₀ j ≤
            ((dyadicEnumZ ι (dyadicIdx f k) j : ℝ) + 1 / 2) / (2 : ℝ) ^ k -
              (dyadicEnumZ ι (dyadicIdx f k) j : ℝ) / (2 : ℝ) ^ k := by
          linarith [hbj.1]
        have h2 : ((dyadicEnumZ ι (dyadicIdx f k) j : ℝ) + 1 / 2) / (2 : ℝ) ^ k -
            (dyadicEnumZ ι (dyadicIdx f k) j : ℝ) / (2 : ℝ) ^ k =
            (1 / 2) / (2 : ℝ) ^ k := by ring
        have h3 : (1 / 2) / (2 : ℝ) ^ k ≤ 1 / (2 : ℝ) ^ k :=
          div_le_div_of_nonneg_right (by norm_num) h2pos.le
        linarith
    exact hdist.trans_lt (hN k hk)
  rw [dyadicSelMin, htend.limUnder_eq]
  exact hb₀min b'

/-- Whenever a continuous function `f` has a unique global minimizer `bh`, `dyadicSelMin f = bh`.

Status: proved. -/
theorem dyadicSelMin_eq_of_unique {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : Continuous f) {bh : ι → ℝ} (hbh : ∀ b', f bh ≤ f b')
    (huniq : ∀ b, (∀ b', f b ≤ f b') → b = bh) :
    dyadicSelMin f = bh :=
  huniq _ (dyadicSelMin_isMin hf ⟨bh, hbh⟩)

end DyadicSelection

end BayesEIVR
