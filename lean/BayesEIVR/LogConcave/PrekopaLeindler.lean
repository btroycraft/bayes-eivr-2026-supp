import Mathlib

/-!
# The Prékopa–Leindler inequality

For `0 < t < 1` and functions `f, g, h : ℝ^ι → [0, ∞]` with
`f(x)^(1-t) g(y)^t ≤ h((1-t)x + ty)` for all `x, y`,
`(∫ f)^(1-t) (∫ g)^t ≤ ∫ h` (Prékopa 1971, Leindler 1972).

Proof: one-dimensional Brunn–Minkowski for compact sets, inner regularity, the layer cake
formula, normalization by the supremum and truncation in dimension one; then induction on the
dimension by Tonelli's theorem, and transfer to a general finite index type.
-/

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace BayesEIVR

/-! ### Elementary inequalities in `ℝ≥0∞` -/

/-- Weighted AM–GM in `ℝ≥0∞`: `u^(1-t) v^t ≤ (1-t) u + t v`. -/
lemma ennreal_rpow_mul_rpow_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (u v : ℝ≥0∞) :
    u ^ (1 - t) * v ^ t ≤ ENNReal.ofReal (1 - t) * u + ENNReal.ofReal t * v := by
  have ht1' : 0 < 1 - t := by linarith
  rcases eq_or_ne u ⊤ with rfl | hu
  · rcases eq_or_ne v 0 with rfl | hv
    · simp [ENNReal.zero_rpow_of_pos ht0]
    · have : ENNReal.ofReal (1 - t) * ⊤ = ⊤ := ENNReal.mul_top (by simpa using ht1')
      simp [this]
  rcases eq_or_ne v ⊤ with rfl | hv
  · rcases eq_or_ne u 0 with rfl | hu0
    · simp [ENNReal.zero_rpow_of_pos ht1']
    · have : ENNReal.ofReal t * ⊤ = ⊤ := ENNReal.mul_top (by simpa using ht0)
      simp [this]
  lift u to NNReal using hu
  lift v to NNReal using hv
  rw [← ENNReal.ofReal_coe_nnreal (p := u), ← ENNReal.ofReal_coe_nnreal (p := v),
    ENNReal.ofReal_rpow_of_nonneg u.coe_nonneg ht1'.le,
    ENNReal.ofReal_rpow_of_nonneg v.coe_nonneg ht0.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg u.coe_nonneg _), ← ENNReal.ofReal_mul ht1'.le,
    ← ENNReal.ofReal_mul ht0.le,
    ← ENNReal.ofReal_add (mul_nonneg ht1'.le u.coe_nonneg) (mul_nonneg ht0.le v.coe_nonneg)]
  exact ENNReal.ofReal_le_ofReal
    (Real.geom_mean_le_arith_mean2_weighted ht1'.le ht0.le u.coe_nonneg v.coe_nonneg (by ring))

/-- Pulling the normalizing constants out of `(a⁻¹u)^(1-t) (b⁻¹v)^t`. -/
lemma inv_mul_rpow_mul {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {a b : ℝ≥0∞} (ha : a ≠ ⊤)
    (hb : b ≠ ⊤) (u v : ℝ≥0∞) :
    (a⁻¹ * u) ^ (1 - t) * (b⁻¹ * v) ^ t
      = (a ^ (1 - t) * b ^ t)⁻¹ * (u ^ (1 - t) * v ^ t) := by
  have ht1' : 0 ≤ 1 - t := by linarith
  rw [ENNReal.mul_rpow_of_nonneg _ _ ht1', ENNReal.mul_rpow_of_nonneg _ _ ht0.le,
    ENNReal.inv_rpow, ENNReal.inv_rpow,
    ENNReal.mul_inv (Or.inr (ENNReal.rpow_ne_top_of_nonneg ht0.le hb))
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg ht1' ha))]
  ring

/-- Passing `u_n^p v_n^q ≤ H` to the suprema of monotone sequences. -/
lemma iSup_rpow_mul_iSup_rpow_le {u v : ℕ → ℝ≥0∞} (hu : Monotone u) (hv : Monotone v)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {H : ℝ≥0∞} (h : ∀ n, u n ^ p * v n ^ q ≤ H) :
    (⨆ n, u n) ^ p * (⨆ n, v n) ^ q ≤ H := by
  have e1 : (⨆ n, u n) ^ p = ⨆ n, u n ^ p := (ENNReal.orderIsoRpow p hp).map_iSup u
  have e2 : (⨆ n, v n) ^ q = ⨆ n, v n ^ q := (ENNReal.orderIsoRpow q hq).map_iSup v
  rw [e1, e2, ENNReal.iSup_mul]
  refine iSup_le fun m => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun k => ?_
  exact (mul_le_mul' (ENNReal.rpow_le_rpow (hu (le_max_left m k)) hp.le)
    (ENNReal.rpow_le_rpow (hv (le_max_right m k)) hq.le)).trans (h _)

/-! ### One-dimensional Brunn–Minkowski -/

/-- One-dimensional Brunn–Minkowski inequality for nonempty compact sets. -/
lemma volume_add_volume_le_of_isCompact {K L : Set ℝ} (hK : IsCompact K) (hL : IsCompact L)
    (hK0 : K.Nonempty) (hL0 : L.Nonempty) : volume K + volume L ≤ volume (K + L) := by
  set a := sSup K
  set b := sInf L
  have ha : a ∈ K := hK.sSup_mem hK0
  have hb : b ∈ L := hL.sInf_mem hL0
  set K' := (fun x => x + b) '' K
  set L' := (fun y => a + y) '' L
  have hK' : volume K' = volume K := by
    simp only [K', Set.image_add_right]; exact measure_preimage_add_right _ _ _
  have hL' : volume L' = volume L := by
    simp only [L', Set.image_add_left]; exact measure_preimage_add _ _ _
  have hL'm : MeasurableSet L' := (hL.image (continuous_const_add a)).isClosed.measurableSet
  have hdisj : AEDisjoint volume K' L' := by
    refine measure_mono_null ?_ (measure_singleton (a + b))
    rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    have h1 : x ≤ a := le_csSup hK.bddAbove hx
    have h2 : b ≤ y := csInf_le hL.bddBelow hy
    simp only [Set.mem_singleton_iff]
    linarith
  have hsub : K' ∪ L' ⊆ K + L := by
    rintro z (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact Set.add_mem_add hx hb
    · exact Set.add_mem_add ha hy
  calc volume K + volume L = volume (K' ∪ L') := by
        rw [measure_union₀ hL'm.nullMeasurableSet hdisj, hK', hL']
    _ ≤ volume (K + L) := measure_mono hsub

/-- Scaled one-dimensional Brunn–Minkowski inequality for nonempty compact sets. -/
lemma volume_smul_add_smul_of_isCompact {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {K L : Set ℝ}
    (hK : IsCompact K) (hL : IsCompact L) (hK0 : K.Nonempty) (hL0 : L.Nonempty) :
    ENNReal.ofReal (1 - t) * volume K + ENNReal.ofReal t * volume L
      ≤ volume ((1 - t) • K + t • L) := by
  have hK' : IsCompact ((1 - t) • K) := hK.smul (1 - t)
  have hL' : IsCompact (t • L) := hL.smul t
  have h := volume_add_volume_le_of_isCompact hK' hL' (hK0.smul_set) (hL0.smul_set)
  rwa [Measure.addHaar_smul, Measure.addHaar_smul, Module.finrank_self, pow_one, pow_one,
    abs_of_pos (by linarith : (0 : ℝ) < 1 - t), abs_of_pos ht0] at h

/-- One-dimensional Brunn–Minkowski inequality for nonempty measurable sets, in scaled form
`(1-t)|A| + t|B| ≤ |(1-t)A + tB|` (outer measure on the right). -/
lemma volume_smul_add_smul {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hA0 : A.Nonempty) (hB0 : B.Nonempty) :
    ENNReal.ofReal (1 - t) * volume A + ENNReal.ofReal t * volume B
      ≤ volume ((1 - t) • A + t • B) := by
  obtain ⟨a0, ha0⟩ := hA0
  obtain ⟨b0, hb0⟩ := hB0
  have key : ∀ (C : Set ℝ) (c0 : ℝ), MeasurableSet C → c0 ∈ C →
      volume C = ⨆ K : {K : Set ℝ // K ⊆ C ∧ IsCompact K}, volume (K.1 ∪ {c0}) := by
    intro C c0 hC hc0
    apply le_antisymm
    · rw [hC.measure_eq_iSup_isCompact]
      refine iSup_le fun K => iSup_le fun hKC => iSup_le fun hK => ?_
      exact le_iSup_of_le (⟨K, hKC, hK⟩ : {K : Set ℝ // K ⊆ C ∧ IsCompact K})
        (measure_mono subset_union_left)
    · exact iSup_le fun K => measure_mono (union_subset K.2.1 (singleton_subset_iff.2 hc0))
  have : ∀ C : Set ℝ, Nonempty {K : Set ℝ // K ⊆ C ∧ IsCompact K} :=
    fun C => ⟨⟨∅, empty_subset _, isCompact_empty⟩⟩
  rw [key A a0 hA ha0, key B b0 hB hb0, ENNReal.mul_iSup, ENNReal.mul_iSup]
  refine ENNReal.iSup_add_iSup_le fun K L => ?_
  refine (volume_smul_add_smul_of_isCompact ht0 ht1 (K.2.2.union isCompact_singleton)
    (L.2.2.union isCompact_singleton) ⟨a0, Or.inr rfl⟩ ⟨b0, Or.inr rfl⟩).trans
    (measure_mono (Set.add_subset_add (Set.smul_set_mono ?_) (Set.smul_set_mono ?_)))
  · exact union_subset K.2.1 (singleton_subset_iff.2 ha0)
  · exact union_subset L.2.1 (singleton_subset_iff.2 hb0)

/-! ### One-dimensional Prékopa–Leindler -/

/-- Additive one-dimensional Prékopa–Leindler for functions with supremum one. -/
lemma pl_one_dim_normalized {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ x, g x ≤ 1)
    (hfs : ∀ c < 1, ∃ x, c < f x) (hgs : ∀ c < 1, ∃ x, c < g x)
    (hfgh : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    ENNReal.ofReal (1 - t) * (∫⁻ x, f x) + ENNReal.ofReal t * (∫⁻ x, g x) ≤ ∫⁻ x, h x := by
  have ht1' : 0 < 1 - t := by linarith
  have hanti : ∀ F : ℝ → ℝ≥0∞, Antitone fun s : ℝ => volume {x | ENNReal.ofReal s ≤ F x} :=
    fun F s s' hss' => measure_mono fun x hx =>
      le_trans (ENNReal.ofReal_le_ofReal hss') hx
  have ef := lintegral_eq_lintegral_measure_ofReal_le volume hf.aemeasurable
  have eg := lintegral_eq_lintegral_measure_ofReal_le volume hg.aemeasurable
  have eh := lintegral_eq_lintegral_measure_ofReal_le volume hh.aemeasurable
  rw [ef, eg, eh, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left' (((hanti f).measurable).const_mul _).aemeasurable]
  refine lintegral_mono_ae ?_
  have hne : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), s ≠ 1 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simp
  filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with s hs1 hs0
  have hs0' : (0 : ℝ) < s := hs0
  rcases lt_or_gt_of_ne hs1 with hlt | hgt
  · have hc : ENNReal.ofReal s < 1 := ENNReal.ofReal_lt_one.2 hlt
    have hA0 : {x | ENNReal.ofReal s ≤ f x}.Nonempty := by
      obtain ⟨x, hx⟩ := hfs _ hc; exact ⟨x, hx.le⟩
    have hB0 : {x | ENNReal.ofReal s ≤ g x}.Nonempty := by
      obtain ⟨x, hx⟩ := hgs _ hc; exact ⟨x, hx.le⟩
    refine (volume_smul_add_smul ht0 ht1 (measurableSet_le measurable_const hf)
      (measurableSet_le measurable_const hg) hA0 hB0).trans (measure_mono ?_)
    rintro z ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    have hx' : ENNReal.ofReal s ≤ f x := hx
    have hy' : ENNReal.ofReal s ≤ g y := hy
    show ENNReal.ofReal s ≤ h ((1 - t) • x + t • y)
    calc ENNReal.ofReal s = ENNReal.ofReal s ^ (1 - t) * ENNReal.ofReal s ^ t := by
          rw [← ENNReal.rpow_add _ _ (by simpa using hs0') ENNReal.ofReal_ne_top,
            sub_add_cancel, ENNReal.rpow_one]
      _ ≤ f x ^ (1 - t) * g y ^ t :=
          mul_le_mul' (ENNReal.rpow_le_rpow hx' ht1'.le) (ENNReal.rpow_le_rpow hy' ht0.le)
      _ ≤ _ := hfgh x y
  · have hc : 1 < ENNReal.ofReal s := ENNReal.one_lt_ofReal.2 hgt
    have hA : {x | ENNReal.ofReal s ≤ f x} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x hx => absurd ((hf1 x).trans_lt hc) (not_lt.2 hx)
    have hB : {x | ENNReal.ofReal s ≤ g x} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x hx => absurd ((hg1 x).trans_lt hc) (not_lt.2 hx)
    simp [hA, hB]

/-- One-dimensional Prékopa–Leindler for `f, g` with finite suprema. -/
lemma pl_one_dim_of_iSup_ne_top {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfgh : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y))
    (hfs : ⨆ x, f x ≠ ⊤) (hgs : ⨆ x, g x ≠ ⊤) :
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ x, g x) ^ t ≤ ∫⁻ x, h x := by
  set a := ⨆ x, f x with ha_def
  set b := ⨆ x, g x with hb_def
  have ht1' : 0 < 1 - t := by linarith
  rcases eq_or_ne a 0 with ha0 | ha0
  · have hf0 : ∀ x, f x = 0 := fun x => le_antisymm ((le_iSup f x).trans ha0.le) zero_le
    have hi : ∫⁻ x, f x = 0 := by simp [hf0]
    simp [hi, ENNReal.zero_rpow_of_pos ht1']
  rcases eq_or_ne b 0 with hb0 | hb0
  · have hg0 : ∀ x, g x = 0 := fun x => le_antisymm ((le_iSup g x).trans hb0.le) zero_le
    have hi : ∫⁻ x, g x = 0 := by simp [hg0]
    simp [hi, ENNReal.zero_rpow_of_pos ht0]
  have hle1 : ∀ (F : ℝ → ℝ≥0∞) (c : ℝ≥0∞), c = ⨆ x, F x → c ≠ 0 → c ≠ ⊤ →
      ∀ x, c⁻¹ * F x ≤ 1 := by
    intro F c hc hc0 hct x
    calc c⁻¹ * F x ≤ c⁻¹ * c := mul_le_mul_right (hc ▸ le_iSup F x) _
      _ = 1 := ENNReal.inv_mul_cancel hc0 hct
  have hsup : ∀ (F : ℝ → ℝ≥0∞) (c : ℝ≥0∞), c = ⨆ x, F x → c ≠ 0 → c ≠ ⊤ →
      ∀ d < 1, ∃ x, d < c⁻¹ * F x := by
    intro F c hc hc0 hct d hd
    have hlt : d * c < c := by simpa using ENNReal.mul_lt_mul_left hc0 hct hd
    rw [hc] at hlt
    obtain ⟨x, hx⟩ := lt_iSup_iff.1 hlt
    refine ⟨x, ?_⟩
    rw [← hc] at hx
    calc d = d * c * c⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel hc0 hct, mul_one]
      _ < F x * c⁻¹ :=
        ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.2 hct) (ENNReal.inv_ne_top.2 hc0) hx
      _ = c⁻¹ * F x := mul_comm _ _
  have key := pl_one_dim_normalized ht0 ht1 (f := fun x => a⁻¹ * f x)
    (g := fun x => b⁻¹ * g x) (h := fun x => (a ^ (1 - t) * b ^ t)⁻¹ * h x)
    (hf.const_mul _) (hg.const_mul _) (hh.const_mul _)
    (hle1 f a rfl ha0 hfs) (hle1 g b rfl hb0 hgs) (hsup f a rfl ha0 hfs) (hsup g b rfl hb0 hgs)
    (fun x y => by
      rw [inv_mul_rpow_mul ht0 ht1 hfs hgs]
      exact mul_le_mul_right (hfgh x y) _)
  have e1 : ∫⁻ x, a⁻¹ * f x = a⁻¹ * ∫⁻ x, f x := lintegral_const_mul _ hf
  have e2 : ∫⁻ x, b⁻¹ * g x = b⁻¹ * ∫⁻ x, g x := lintegral_const_mul _ hg
  have e3 : ∫⁻ x, (a ^ (1 - t) * b ^ t)⁻¹ * h x = (a ^ (1 - t) * b ^ t)⁻¹ * ∫⁻ x, h x :=
    lintegral_const_mul _ hh
  rw [e1, e2, e3] at key
  have h2 := (ennreal_rpow_mul_rpow_le ht0 ht1 _ _).trans key
  rw [inv_mul_rpow_mul ht0 ht1 hfs hgs] at h2
  have hc0 : (a ^ (1 - t) * b ^ t)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ht1'.le hfs)
      (ENNReal.rpow_ne_top_of_nonneg ht0.le hgs))
  have hct : (a ^ (1 - t) * b ^ t)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2
    (mul_ne_zero (ENNReal.rpow_pos (pos_iff_ne_zero.2 ha0) hfs).ne'
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hb0) hgs).ne')
  exact (ENNReal.mul_le_mul_iff_right hc0 hct).1 h2

/-- One-dimensional Prékopa–Leindler inequality for measurable functions. -/
theorem prekopa_leindler_one_dim {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfgh : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ x, g x) ^ t ≤ ∫⁻ x, h x := by
  have ht1' : 0 < 1 - t := by linarith
  have key : ∀ n : ℕ, (∫⁻ x, min (f x) n) ^ (1 - t) * (∫⁻ x, min (g x) n) ^ t
      ≤ ∫⁻ x, h x := by
    intro n
    refine pl_one_dim_of_iSup_ne_top ht0 ht1 (hf.min measurable_const)
      (hg.min measurable_const) hh (fun x y => ?_) ?_ ?_
    · exact (mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) ht1'.le)
        (ENNReal.rpow_le_rpow (min_le_left _ _) ht0.le)).trans (hfgh x y)
    · exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (iSup_le fun x => min_le_right _ _)
    · exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (iSup_le fun x => min_le_right _ _)
  have hmono : ∀ F : ℝ → ℝ≥0∞, Monotone fun (n : ℕ) (x : ℝ) => min (F x) (n : ℝ≥0∞) :=
    fun F m n hmn x => min_le_min_left _ (Nat.cast_le.2 hmn)
  have hlim : ∀ F : ℝ → ℝ≥0∞, Measurable F →
      ∫⁻ x, F x = ⨆ n : ℕ, ∫⁻ x, min (F x) (n : ℝ≥0∞) := by
    intro F hF
    rw [← lintegral_iSup (fun n => hF.min measurable_const) (hmono F)]
    congr 1
    funext x
    show F x = ⨆ n : ℕ, F x ⊓ (n : ℝ≥0∞)
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  rw [hlim f hf, hlim g hg]
  exact iSup_rpow_mul_iSup_rpow_le (fun m n hmn => lintegral_mono (hmono f hmn))
    (fun m n hmn => lintegral_mono (hmono g hmn)) ht1' ht0 key

/-! ### Induction on the dimension -/

/-- The Prékopa–Leindler property of a measure `μ` with weight `t`. -/
def PLProp {E : Type*} [Add E] [SMul ℝ E] [MeasurableSpace E] (μ : Measure E) (t : ℝ) :
    Prop :=
  ∀ f g h : E → ℝ≥0∞, Measurable f → Measurable g → Measurable h →
    (∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) →
    (∫⁻ x, f x ∂μ) ^ (1 - t) * (∫⁻ x, g x ∂μ) ^ t ≤ ∫⁻ x, h x ∂μ

/-- The Prékopa–Leindler property passes to products (Tonelli). -/
lemma PLProp.prod {E F : Type*} [Add E] [SMul ℝ E] [MeasurableSpace E] [Add F] [SMul ℝ F]
    [MeasurableSpace F] {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν] {t : ℝ}
    (hE : PLProp μ t) (hF : PLProp ν t) : PLProp (μ.prod ν) t := by
  intro f g h hf hg hh hfgh
  rw [lintegral_prod _ hf.aemeasurable, lintegral_prod _ hg.aemeasurable,
    lintegral_prod _ hh.aemeasurable]
  refine hE _ _ _ hf.lintegral_prod_right' hg.lintegral_prod_right' hh.lintegral_prod_right'
    fun a a' => ?_
  exact hF _ _ (fun b => h ((1 - t) • a + t • a', b)) (hf.comp measurable_prodMk_left)
    (hg.comp measurable_prodMk_left) (hh.comp measurable_prodMk_left)
    fun b b' => hfgh (a, b) (a', b')

/-- The Prékopa–Leindler property transfers along an affine-compatible measure-preserving
map. -/
lemma PLProp.map {E F : Type*} [Add E] [SMul ℝ E] [MeasurableSpace E] [Add F] [SMul ℝ F]
    [MeasurableSpace F] {μ : Measure E} {ν : Measure F} {t : ℝ} (hE : PLProp μ t)
    (e : E → F) (he : MeasurePreserving e μ ν)
    (hlin : ∀ x y, e ((1 - t) • x + t • y) = (1 - t) • e x + t • e y) : PLProp ν t := by
  intro f g h hf hg hh hfgh
  rw [← he.lintegral_comp hf, ← he.lintegral_comp hg, ← he.lintegral_comp hh]
  exact hE _ _ _ (hf.comp he.measurable) (hg.comp he.measurable) (hh.comp he.measurable)
    fun x y => by rw [hlin]; exact hfgh _ _

/-- The Prékopa–Leindler property of Lebesgue measure on `ℝ`. -/
lemma plProp_real {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : PLProp (volume : Measure ℝ) t :=
  fun _ _ _ hf hg hh hfgh => prekopa_leindler_one_dim ht0 ht1 hf hg hh hfgh

/-- The Prékopa–Leindler property of Lebesgue measure on `Fin n → ℝ`. -/
lemma plProp_fin {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ n : ℕ, PLProp (volume : Measure (Fin n → ℝ)) t
  | 0 => by
    intro f g h hf _ _ hfgh
    rw [volume_pi, Measure.pi_of_empty _ (isEmptyElim : Fin 0 → ℝ), lintegral_dirac' _ hf,
      lintegral_dirac' _ ‹Measurable g›, lintegral_dirac' _ ‹Measurable h›]
    have := hfgh (isEmptyElim : Fin 0 → ℝ) isEmptyElim
    rwa [Subsingleton.elim ((1 - t) • (isEmptyElim : Fin 0 → ℝ) + t • isEmptyElim)
      isEmptyElim] at this
  | n + 1 => by
    have e := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0
    have hprod : PLProp ((volume : Measure ℝ).prod
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ))) t :=
      (plProp_real ht0 ht1).prod (plProp_fin ht0 ht1 n)
    refine hprod.map _ (MeasurePreserving.symm _ e) ?_
    rintro ⟨a, v⟩ ⟨b, w⟩
    ext j
    refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

/-! ### Main theorems -/

/-- Prékopa–Leindler inequality (Prékopa 1971, Leindler 1972), an outside result cited in the
proof of Theorem appA:thm:nested of the paper (through Bobkov–Ledoux, Proposition 2.1).
Status: proved. -/
theorem prekopa_leindler {ι : Type*} [Fintype ι] {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfgh : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ x, g x) ^ t ≤ ∫⁻ x, h x := by
  set σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have e := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) σ
  refine (plProp_fin ht0 ht1 (Fintype.card ι)).map _ e ?_ f g h hf hg hh hfgh
  intro x y
  ext i
  obtain ⟨j, rfl⟩ := σ.surjective i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

/-- Prékopa–Leindler with arbitrary `f, g` (lower integrals) and almost everywhere measurable
`h`. -/
theorem prekopa_leindler_of_aemeasurable {ι : Type*} [Fintype ι] {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) {f g h : (ι → ℝ) → ℝ≥0∞} (hh : AEMeasurable h)
    (hfgh : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ x, g x) ^ t ≤ ∫⁻ x, h x := by
  classical
  obtain ⟨f', hf', hf'le, hfeq⟩ := exists_measurable_le_lintegral_eq volume f
  obtain ⟨g', hg', hg'le, hgeq⟩ := exists_measurable_le_lintegral_eq volume g
  set N := toMeasurable volume {x | h x ≠ hh.mk h x}
  set h' : (ι → ℝ) → ℝ≥0∞ := N.piecewise (fun _ => ⊤) (hh.mk h)
  have hh'm : Measurable h' :=
    Measurable.piecewise (measurableSet_toMeasurable _ _) measurable_const hh.measurable_mk
  have hle : ∀ x, h x ≤ h' x := by
    intro x
    by_cases hx : x ∈ N
    · simp [h', hx]
    · have hxe : h x = hh.mk h x := by
        by_contra hne
        exact hx (subset_toMeasurable _ _ hne)
      simp [h', hx, hxe]
  have hN : volume N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hh.ae_eq_mk
  have hint : ∫⁻ x, h' x = ∫⁻ x, h x := by
    rw [lintegral_congr_ae hh.ae_eq_mk]
    refine lintegral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with x hx
    simp [h', hx]
  rw [hfeq, hgeq, ← hint]
  have ht1' : 0 ≤ 1 - t := by linarith
  exact prekopa_leindler ht0 ht1 hf' hg' hh'm fun x y =>
    (mul_le_mul' (ENNReal.rpow_le_rpow (hf'le x) ht1')
      (ENNReal.rpow_le_rpow (hg'le y) ht0.le)).trans
      ((hfgh x y).trans (hle _))

/-- Prékopa–Leindler inequality for nonnegative integrable real functions (Bochner
integrals). -/
theorem prekopa_leindler_real {ι : Type*} [Fintype ι] {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : (ι → ℝ) → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
    (hfgh : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫ x, f x) ^ (1 - t) * (∫ x, g x) ^ t ≤ ∫ x, h x := by
  have ht1' : 0 ≤ 1 - t := by linarith
  have key := prekopa_leindler_of_aemeasurable ht0 ht1 (f := fun x => ENNReal.ofReal (f x))
    (g := fun x => ENNReal.ofReal (g x)) (h := fun x => ENNReal.ofReal (h x))
    hh.aemeasurable.ennreal_ofReal (fun x y => by
      rw [ENNReal.ofReal_rpow_of_nonneg (hf0 x) ht1', ENNReal.ofReal_rpow_of_nonneg (hg0 y) ht0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf0 x) _)]
      exact ENNReal.ofReal_le_ofReal (hfgh x y))
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf0),
    ← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg0),
    ← ofReal_integral_eq_lintegral_ofReal hh (ae_of_all _ hh0),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hf0) ht1',
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hg0) ht0.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg hf0) _)] at key
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hh0)).1 key

end BayesEIVR
