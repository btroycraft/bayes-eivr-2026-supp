import BayesEIVR.Det
import BayesEIVR.Gaussian

/-!
# Euclidean nets

Paper: Appendix B, Lemma `appB:lem:nets` (Lemmas 5.2-5.4 of Vershynin 2012).

A `δ`-net of the unit sphere `{sqNorm u = 1}` of `ℝ^ι` is a finite set of unit vectors within
Euclidean distance `δ` of every unit vector (`IsNet`). A separated set of maximal cardinality is a
net, and the volume argument (disjoint balls of radius `δ/2` inside the ball of radius `1 + δ/2`,
`volume_sqNorm_le` and translation invariance of Lebesgue measure) bounds its size by
`(1 + 2/δ)^d` (`exists_net`). The maxima over a net are `Finset.sup'`. For a symmetric matrix the
operator norm is `opNormSym M = sup_{‖x‖ = 1} |xᵀMx|`, proved equal to `sup_{‖x‖ = ‖y‖ = 1} |xᵀMy|`
(by polarization), to `max{|λ_min|, |λ_1|}` and to `maxᵢ |λᵢ|` (spectral decomposition).
-/

open MeasureTheory Matrix Set

namespace BayesEIVR

variable {ι : Type*} [Fintype ι]

private lemma sqNorm_neg_aux (b : ι → ℝ) : sqNorm (-b) = sqNorm b := by
  simp [sqNorm]

private lemma sqNorm_sub_comm_aux (a b : ι → ℝ) : sqNorm (a - b) = sqNorm (b - a) := by
  rw [← neg_sub, sqNorm_neg_aux]

private lemma sqrt_le_of_sqNorm_le {a : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : sqNorm a ≤ r ^ 2) :
    √(sqNorm a) ≤ r := by
  rw [← Real.sqrt_sq hr]; exact Real.sqrt_le_sqrt h

private lemma sqNorm_le_of_sqrt_le {a : ι → ℝ} {r : ℝ} (h : √(sqNorm a) ≤ r) :
    sqNorm a ≤ r ^ 2 := by
  rw [← Real.sq_sqrt (sqNorm_nonneg a)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- The triangle inequality for the Euclidean norm `‖b‖ = (sqNorm b)^{1/2}`.

Status: proved. -/
lemma sqrt_sqNorm_add_le (a b : ι → ℝ) : √(sqNorm (a + b)) ≤ √(sqNorm a) + √(sqNorm b) := by
  have ha := Real.sq_sqrt (sqNorm_nonneg a)
  have hb := Real.sq_sqrt (sqNorm_nonneg b)
  have hab := le_of_abs_le (abs_dot_le a b)
  have h : sqNorm (a + b) = sqNorm a + 2 * (a ⬝ᵥ b) + sqNorm b := by
    have := sqNorm_add_smul a b 1
    rwa [one_smul, mul_one, one_pow, one_mul] at this
  refine sqrt_le_of_sqNorm_le (by positivity) ?_
  rw [h]; nlinarith

/-- `‖a - b‖ ≤ ‖a‖ + ‖b‖`.

Status: proved. -/
lemma sqrt_sqNorm_sub_le (a b : ι → ℝ) : √(sqNorm (a - b)) ≤ √(sqNorm a) + √(sqNorm b) := by
  have := sqrt_sqNorm_add_le a (-b)
  rwa [← sub_eq_add_neg, sqNorm_neg_aux] at this

/-- A `δ`-net of the unit sphere `{sqNorm u = 1}` of `ℝ^ι` (Lemma `appB:lem:nets`): a finite set
of unit vectors such that every unit vector lies within Euclidean distance `δ` of one of them. -/
def IsNet (δ : ℝ) (N : Finset (ι → ℝ)) : Prop :=
  (∀ u ∈ N, sqNorm u = 1) ∧ ∀ x : ι → ℝ, sqNorm x = 1 → ∃ u ∈ N, sqNorm (x - u) ≤ δ ^ 2

/-- A net of the sphere of a nonempty index type is nonempty.

Status: proved. -/
lemma IsNet.nonempty [Nonempty ι] {δ : ℝ} {N : Finset (ι → ℝ)} (h : IsNet δ N) : N.Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hx : sqNorm (Pi.single i 1 : ι → ℝ) = 1 := by
    simp [sqNorm, Pi.single_apply]
  obtain ⟨u, hu, -⟩ := h.2 _ hx
  exact ⟨u, hu⟩

/-- A `δ`-separated set of unit vectors: distinct points are at distance more than `δ`. -/
private def IsSep (δ : ℝ) (N : Finset (ι → ℝ)) : Prop :=
  (∀ u ∈ N, sqNorm u = 1) ∧ ∀ u ∈ N, ∀ v ∈ N, u ≠ v → δ ^ 2 < sqNorm (u - v)

/-- The volume bound: a `δ`-separated set of unit vectors has at most `(1 + 2/δ)^d` points, since
the balls of radius `δ/2` about its points are disjoint and lie in the ball of radius `1 + δ/2`. -/
private lemma card_le_of_sep {δ : ℝ} (hδ : 0 < δ) {N : Finset (ι → ℝ)} (hN : IsSep δ N) :
    (N.card : ℝ) ≤ (1 + 2 / δ) ^ Fintype.card ι := by
  set r := δ / 2 with hr_def
  set d := Fintype.card ι
  have hr : 0 < r := by positivity
  let B : (ι → ℝ) → Set (ι → ℝ) := fun u ↦ {y | sqNorm (y - u) ≤ r ^ 2}
  have hmeas : ∀ u, MeasurableSet (B u) := fun u ↦
    measurableSet_le (continuous_sqNorm.measurable.comp (measurable_id.sub_const u))
      measurable_const
  have hvol : ∀ u, volume (B u) = ENNReal.ofReal (ballVol d * r ^ d) := by
    intro u
    have : B u = (fun y ↦ y + (-u)) ⁻¹' {y | sqNorm y ≤ r ^ 2} := by
      ext y; simp [B, sub_eq_add_neg]
    rw [this, measure_preimage_add_right, volume_sqNorm_le hr.le]
  have hdisj : (N : Set (ι → ℝ)).PairwiseDisjoint B := by
    intro u hu v hv huv
    rw [Function.onFun, Set.disjoint_left]
    intro y hyu hyv
    have h := hN.2 u hu v hv huv
    have h1 := sqrt_sqNorm_sub_le (y - v) (y - u)
    rw [show (y - v) - (y - u) = u - v by abel] at h1
    have h2 := h1.trans (add_le_add (sqrt_le_of_sqNorm_le hr.le hyv)
      (sqrt_le_of_sqNorm_le hr.le hyu))
    have h3 := sqNorm_le_of_sqrt_le h2
    rw [show r + r = δ by rw [hr_def]; ring] at h3
    linarith
  have hsub : (⋃ u ∈ N, B u) ⊆ {y | sqNorm y ≤ (1 + r) ^ 2} := by
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨u, hu, hyu⟩ := hy
    have h1 := sqrt_sqNorm_add_le (y - u) u
    rw [sub_add_cancel, hN.1 u hu, Real.sqrt_one] at h1
    exact sqNorm_le_of_sqrt_le (h1.trans (by linarith [sqrt_le_of_sqNorm_le hr.le hyu]))
  have hmono := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdisj (fun u _ ↦ hmeas u), volume_sqNorm_le (by positivity)] at hmono
  simp_rw [hvol] at hmono
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by have := ballVol_pos d; positivity)] at hmono
  have hc := ballVol_pos d
  have h1 : (N.card : ℝ) * r ^ d ≤ (1 + r) ^ d := by
    have : ballVol d * ((N.card : ℝ) * r ^ d) ≤ ballVol d * (1 + r) ^ d := by linarith
    exact le_of_mul_le_mul_left this hc
  rw [show 1 + 2 / δ = (1 + r) / r by rw [hr_def]; field_simp; ring, div_pow,
    le_div_iff₀ (by positivity)]
  exact h1

/-- Lemma `appB:lem:nets`, first claim [Vershynin 2012, Lemma 5.2]: for `δ > 0` the unit sphere
of `ℝ^d`, `d = card ι`, has a `δ`-net with at most `(1 + 2/δ)^d` points. A separated set of
maximal cardinality (the cardinalities are bounded by the volume bound) is a net.

Status: proved. -/
theorem exists_net {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset (ι → ℝ), IsNet δ N ∧ (N.card : ℝ) ≤ (1 + 2 / δ) ^ Fintype.card ι := by
  classical
  let S : Set ℕ := {k | ∃ N : Finset (ι → ℝ), IsSep δ N ∧ N.card = k}
  have hne : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  have hbdd : BddAbove S := ⟨⌊(1 + 2 / δ) ^ Fintype.card ι⌋₊, by
    rintro k ⟨N, hN, rfl⟩; exact Nat.le_floor (card_le_of_sep hδ hN)⟩
  obtain ⟨N, hN, hcard⟩ := Nat.sSup_mem hne hbdd
  refine ⟨N, ⟨hN.1, fun x hx ↦ ?_⟩, card_le_of_sep hδ hN⟩
  by_contra h
  simp only [not_exists, not_and, not_le] at h
  have hxN : x ∉ N := fun hx' ↦ by
    have := h x hx'
    rw [sub_self, show sqNorm (0 : ι → ℝ) = 0 by simp [sqNorm]] at this
    nlinarith
  have hsep : IsSep δ (insert x N) := by
    refine ⟨fun u hu ↦ ?_, fun u hu v hv huv ↦ ?_⟩
    · rcases Finset.mem_insert.1 hu with rfl | hu
      exacts [hx, hN.1 u hu]
    · rcases Finset.mem_insert.1 hu with rfl | hu' <;>
        rcases Finset.mem_insert.1 hv with rfl | hv'
      · exact absurd rfl huv
      · exact h v hv'
      · rw [sqNorm_sub_comm_aux]; exact h u hu'
      · exact hN.2 u hu' v hv' huv
  have hle := le_csSup hbdd (show (insert x N).card ∈ S from ⟨_, hsep, rfl⟩)
  rw [Finset.card_insert_of_notMem hxN, hcard] at hle
  omega

/-- The unit vector `‖z‖⁻¹ z` of a nonzero `z`. -/
private lemma sqNorm_normalize {z : ι → ℝ} (hz : z ≠ 0) :
    sqNorm ((√(sqNorm z))⁻¹ • z) = 1 := by
  rw [sqNorm_smul, inv_pow, Real.sq_sqrt (sqNorm_nonneg z)]
  exact inv_mul_cancel₀ (sqNorm_pos hz).ne'

/-- Lemma `appB:lem:nets`, second claim [Vershynin 2012, Lemma 5.3]: if `𝒩` is a `½`-net of the
unit sphere, then `‖z‖ ≤ 2 max_{u ∈ 𝒩} |uᵀz|` for every `z`.

Status: proved. -/
theorem sqrt_sqNorm_le_two_mul_sup' {N : Finset (ι → ℝ)} (hnet : IsNet (1 / 2) N)
    (hN : N.Nonempty) (z : ι → ℝ) :
    √(sqNorm z) ≤ 2 * N.sup' hN (fun u ↦ |u ⬝ᵥ z|) := by
  have hm0 : 0 ≤ N.sup' hN (fun u ↦ |u ⬝ᵥ z|) :=
    (abs_nonneg _).trans (Finset.le_sup' (fun u ↦ |u ⬝ᵥ z|) hN.choose_spec)
  by_cases hz : z = 0
  · subst hz
    rw [show sqNorm (0 : ι → ℝ) = 0 by simp [sqNorm], Real.sqrt_zero]
    linarith
  set a := √(sqNorm z)
  have ha : 0 < a := Real.sqrt_pos.2 (sqNorm_pos hz)
  obtain ⟨u, hu, hxu⟩ := hnet.2 _ (sqNorm_normalize hz)
  set x := a⁻¹ • z
  have h1 : x ⬝ᵥ z = a := by
    rw [smul_dotProduct, ← sqNorm_eq_dot, smul_eq_mul,
      show sqNorm z = a ^ 2 from (Real.sq_sqrt (sqNorm_nonneg z)).symm]
    field_simp
  have h2 : |(x - u) ⬝ᵥ z| ≤ 1 / 2 * a :=
    (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right
      (sqrt_le_of_sqNorm_le (by norm_num) hxu) ha.le)
  have h3 : u ⬝ᵥ z = a - (x - u) ⬝ᵥ z := by rw [sub_dotProduct, h1]; ring
  have h4 : a / 2 ≤ |u ⬝ᵥ z| := by
    rw [h3]; refine le_trans ?_ (le_abs_self _); linarith [le_abs_self ((x - u) ⬝ᵥ z)]
  have h5 : |u ⬝ᵥ z| ≤ N.sup' hN (fun u ↦ |u ⬝ᵥ z|) := Finset.le_sup' (fun u ↦ |u ⬝ᵥ z|) hu
  linarith

/-- The operator norm of a symmetric matrix, `‖M‖_op = sup_{‖x‖ = 1} |xᵀMx|` (Lemma
`appB:lem:nets`); `opNormSym_eq_iSup_bilin` proves it equals `sup_{‖x‖ = ‖y‖ = 1} |xᵀMy|`, and
`opNormSym_eq_max_lam` that it equals `max{|λ_min(M)|, |λ_1(M)|}`. It is `0` when `ι` is empty. -/
noncomputable def opNormSym (M : Matrix ι ι ℝ) : ℝ :=
  ⨆ x : {x : ι → ℝ // sqNorm x = 1}, |x.1 ⬝ᵥ (M *ᵥ x.1)|

lemma bddAbove_abs_quad_unit (M : Matrix ι ι ℝ) :
    BddAbove (Set.range fun x : {x : ι → ℝ // sqNorm x = 1} ↦ |x.1 ⬝ᵥ (M *ᵥ x.1)|) :=
  ⟨∑ i, ∑ j, |M i j|, by
    rintro _ ⟨x, rfl⟩; have := abs_quad_le M x.1; rwa [x.2, mul_one] at this⟩

lemma opNormSym_nonneg (M : Matrix ι ι ℝ) : 0 ≤ opNormSym M :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

lemma abs_quad_unit_le_opNormSym (M : Matrix ι ι ℝ) {x : ι → ℝ} (hx : sqNorm x = 1) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ opNormSym M :=
  le_ciSup (bddAbove_abs_quad_unit M) (⟨x, hx⟩ : {x : ι → ℝ // sqNorm x = 1})

private lemma quad_smul (M : Matrix ι ι ℝ) (c : ℝ) (x y : ι → ℝ) :
    (c • x) ⬝ᵥ (M *ᵥ (c • y)) = c ^ 2 * (x ⬝ᵥ (M *ᵥ y)) := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

/-- `|xᵀMx| ≤ ‖M‖_op ‖x‖²`.

Status: proved. -/
theorem abs_quad_le_opNormSym (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ opNormSym M * sqNorm x := by
  by_cases hx : x = 0
  · subst hx; simp [sqNorm]
  have hp := sqNorm_pos hx
  have h := abs_quad_unit_le_opNormSym M (sqNorm_normalize hx)
  rw [quad_smul, inv_pow, Real.sq_sqrt hp.le, abs_mul, abs_inv, abs_of_pos hp, inv_mul_le_iff₀ hp,
    mul_comm] at h
  exact h

private lemma dot_mulVec_symm {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (x y : ι → ℝ) :
    y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
  have : y ᵥ* M = M *ᵥ y := by
    conv_lhs => rw [← hM]
    exact vecMul_transpose M y
  rw [dotProduct_mulVec, this, dotProduct_comm]

/-- Polarization: for a symmetric `M`, `|xᵀMy| ≤ ‖M‖_op (‖x‖² + ‖y‖²)/2`. -/
private lemma abs_bilin_le_half {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (x y : ι → ℝ) :
    |x ⬝ᵥ (M *ᵥ y)| ≤ opNormSym M * (sqNorm x + sqNorm y) / 2 := by
  have e : 4 * (x ⬝ᵥ (M *ᵥ y)) =
      (x + y) ⬝ᵥ (M *ᵥ (x + y)) - (x - y) ⬝ᵥ (M *ᵥ (x - y)) := by
    simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
      dotProduct_sub, dot_mulVec_symm hM x y]
    ring
  have hpar : sqNorm (x + y) + sqNorm (x - y) = 2 * sqNorm x + 2 * sqNorm y := by
    have := sqNorm_add_smul x y 1
    rw [one_smul, mul_one, one_pow, one_mul] at this
    rw [this, sqNorm_sub]; ring
  have h1 := abs_quad_le_opNormSym M (x + y)
  have h2 := abs_quad_le_opNormSym M (x - y)
  have h3 : |4 * (x ⬝ᵥ (M *ᵥ y))| ≤ opNormSym M * (sqNorm (x + y) + sqNorm (x - y)) := by
    rw [e]; refine (abs_sub _ _).trans ?_; linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), hpar] at h3
  linarith

/-- For a symmetric `M`, `|xᵀMy| ≤ ‖M‖_op ‖x‖ ‖y‖`.

Status: proved. -/
theorem abs_bilin_le_opNormSym {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (x y : ι → ℝ) :
    |x ⬝ᵥ (M *ᵥ y)| ≤ opNormSym M * √(sqNorm x) * √(sqNorm y) := by
  by_cases hx : x = 0
  · subst hx; simp [sqNorm]
  by_cases hy : y = 0
  · subst hy; simp [sqNorm]
  have ha := Real.sqrt_pos.2 (sqNorm_pos hx)
  have hb := Real.sqrt_pos.2 (sqNorm_pos hy)
  have h := abs_bilin_le_half hM ((√(sqNorm x))⁻¹ • x) ((√(sqNorm y))⁻¹ • y)
  rw [sqNorm_normalize hx, sqNorm_normalize hy, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, abs_inv, abs_inv, abs_of_pos ha,
    abs_of_pos hb] at h
  rw [show opNormSym M * (1 + 1) / 2 = opNormSym M by ring, inv_mul_le_iff₀ ha,
    inv_mul_le_iff₀ hb] at h
  linarith

/-- For a symmetric `M`, `‖M‖_op = sup_{‖x‖ = ‖y‖ = 1} |xᵀMy|`, the operator norm.

Status: proved. -/
theorem opNormSym_eq_iSup_bilin {M : Matrix ι ι ℝ} (hM : Mᵀ = M) :
    opNormSym M = ⨆ p : {x : ι → ℝ // sqNorm x = 1} × {y : ι → ℝ // sqNorm y = 1},
      |p.1.1 ⬝ᵥ (M *ᵥ p.2.1)| := by
  rcases isEmpty_or_nonempty {x : ι → ℝ // sqNorm x = 1} with h | h
  · rw [opNormSym, Real.iSup_of_isEmpty, Real.iSup_of_isEmpty]
  have hb : ∀ p : {x : ι → ℝ // sqNorm x = 1} × {y : ι → ℝ // sqNorm y = 1},
      |p.1.1 ⬝ᵥ (M *ᵥ p.2.1)| ≤ opNormSym M := fun p ↦ by
    have := abs_bilin_le_opNormSym hM p.1.1 p.2.1
    rwa [p.1.2, p.2.2, Real.sqrt_one, mul_one, mul_one] at this
  refine le_antisymm (ciSup_le fun x ↦ ?_) (ciSup_le hb)
  exact le_ciSup (f := fun p : {x : ι → ℝ // sqNorm x = 1} × {y : ι → ℝ // sqNorm y = 1} ↦
    |p.1.1 ⬝ᵥ (M *ᵥ p.2.1)|) ⟨opNormSym M, by rintro _ ⟨p, rfl⟩; exact hb p⟩ (x, x)

/-- `‖M‖_op = max{|λ_min(M)|, |λ_1(M)|}` (for a nonempty index type; `λ_min`, `λ_1` are the
Rayleigh-quotient extremes `lamMin`, `lamMax`, the extreme eigenvalues of a symmetric `M`).

Status: proved. -/
theorem opNormSym_eq_max_lam [Nonempty ι] (M : Matrix ι ι ℝ) :
    opNormSym M = max |lamMin M| |lamMax M| := by
  have hK0 := opNormSym_nonneg M
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hne : (fun _ ↦ 1 : ι → ℝ) ≠ 0 := fun h ↦ by have := congrFun h i; simp at this
  have : Nonempty {x : ι → ℝ // sqNorm x = 1} := ⟨⟨_, sqNorm_normalize hne⟩⟩
  refine le_antisymm (ciSup_le fun x ↦ ?_) (max_le ?_ ?_)
  · have h1 := lamMin_mul_le_quad M x.1
    have h2 := quad_le_lamMax_mul M x.1
    rw [x.2, mul_one] at h1 h2
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [neg_abs_le (lamMin M), le_max_left |lamMin M| |lamMax M|]
    · linarith [le_abs_self (lamMax M), le_max_right |lamMin M| |lamMax M|]
  all_goals
    have hlo : -opNormSym M ≤ lamMin M := le_lamMin fun x ↦ by
      have := abs_quad_le_opNormSym M x; rw [neg_mul]; exact neg_le_of_abs_le this
    have hhi : lamMax M ≤ opNormSym M := lamMax_le fun x ↦ le_of_abs_le (abs_quad_le_opNormSym M x)
    have := lamMin_le_lamMax M
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Every eigenvalue of a symmetric `M` satisfies `|λ_i| ≤ ‖M‖_op`.

Status: proved. -/
theorem abs_eigenvalue_le_opNormSym [DecidableEq ι] {M : Matrix ι ι ℝ} (hA : M.IsHermitian)
    (i : ι) : |hA.eigenvalues i| ≤ opNormSym M := by
  rw [← eigenvalue_quad hA i]
  exact abs_quad_unit_le_opNormSym M (sqNorm_eigenvector hA i)

/-- The eigenvector expansion `x = ∑ᵢ (vᵢᵀx) vᵢ` of a symmetric matrix's orthonormal eigenbasis. -/
private lemma eigen_expand [DecidableEq ι] {M : Matrix ι ι ℝ} (hA : M.IsHermitian) (x : ι → ℝ) :
    x = ∑ i, ((⇑(hA.eigenvectorBasis i) : ι → ℝ) ⬝ᵥ x) • (⇑(hA.eigenvectorBasis i) : ι → ℝ) := by
  have h := congrArg WithLp.ofLp ((hA.eigenvectorBasis).sum_repr' (WithLp.toLp 2 x))
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at h
  conv_lhs => rw [← h]
  congr; ext i
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

/-- `|xᵀMx| ≤ (maxᵢ |λᵢ|) ‖x‖²` for a symmetric `M`, by the spectral decomposition
`xᵀMx = ∑ᵢ λᵢ (vᵢᵀx)²`, `‖x‖² = ∑ᵢ (vᵢᵀx)²`.

Status: proved. -/
theorem abs_quad_le_sup_eigenvalues [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι ℝ}
    (hA : M.IsHermitian) (x : ι → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hA.eigenvalues i|) * sqNorm x := by
  set Λ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hA.eigenvalues i|)
  set v : ι → ι → ℝ := fun i ↦ (⇑(hA.eigenvectorBasis i) : ι → ℝ)
  have hx : x = ∑ i, (v i ⬝ᵥ x) • v i := eigen_expand hA x
  have hMx : M *ᵥ x = ∑ i, ((v i ⬝ᵥ x) * hA.eigenvalues i) • v i := by
    conv_lhs => rw [hx]
    rw [mulVec_sum]
    congr 1; ext1 i
    rw [mulVec_smul, hA.mulVec_eigenvectorBasis, smul_smul]
  have hq : x ⬝ᵥ (M *ᵥ x) = ∑ i, hA.eigenvalues i * (v i ⬝ᵥ x) ^ 2 := by
    rw [hMx, dotProduct_sum]
    congr 1; ext1 i
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm x (v i)]; ring
  have hs : sqNorm x = ∑ i, (v i ⬝ᵥ x) ^ 2 := by
    have : x ⬝ᵥ x = x ⬝ᵥ ∑ i, (v i ⬝ᵥ x) • v i := by rw [← hx]
    rw [sqNorm_eq_dot, this, dotProduct_sum]
    congr 1; ext1 i
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm x (v i)]; ring
  rw [hq, hs, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg (v i ⬝ᵥ x))]
  exact mul_le_mul_of_nonneg_right
    (Finset.le_sup' (fun i ↦ |hA.eigenvalues i|) (Finset.mem_univ i)) (sq_nonneg _)

/-- `‖M‖_op = maxᵢ |λᵢ|` for a symmetric `M` (nonempty index type).

Status: proved. -/
theorem opNormSym_eq_sup_eigenvalues [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι ℝ}
    (hA : M.IsHermitian) :
    opNormSym M = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hA.eigenvalues i|) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have : Nonempty {x : ι → ℝ // sqNorm x = 1} := ⟨⟨_, sqNorm_eigenvector hA i⟩⟩
  refine le_antisymm (ciSup_le fun x ↦ ?_)
    (Finset.sup'_le _ _ fun j _ ↦ abs_eigenvalue_le_opNormSym hA j)
  have := abs_quad_le_sup_eigenvalues hA x.1
  rwa [x.2, mul_one] at this

/-- Lemma `appB:lem:nets`, third claim [Vershynin 2012, Lemma 5.4]: if `𝒩` is a `¼`-net of the
unit sphere and `M` is symmetric, then `‖M‖_op ≤ 2 max_{u ∈ 𝒩} |uᵀMu|`. For a unit `w` and
`u ∈ 𝒩` with `‖w - u‖ ≤ ¼`, `|wᵀMw - uᵀMu| = |(w - u)ᵀMw + uᵀM(w - u)| ≤ ½ ‖M‖_op`.

Status: proved. -/
theorem opNormSym_le_two_mul_sup' {M : Matrix ι ι ℝ} (hM : Mᵀ = M) {N : Finset (ι → ℝ)}
    (hnet : IsNet (1 / 4) N) (hN : N.Nonempty) :
    opNormSym M ≤ 2 * N.sup' hN (fun u ↦ |u ⬝ᵥ (M *ᵥ u)|) := by
  set m := N.sup' hN (fun u ↦ |u ⬝ᵥ (M *ᵥ u)|)
  obtain ⟨u0, hu0⟩ := hN
  have : Nonempty {x : ι → ℝ // sqNorm x = 1} := ⟨⟨u0, hnet.1 u0 hu0⟩⟩
  have hK : opNormSym M ≤ m + opNormSym M / 2 := by
    refine ciSup_le fun w ↦ ?_
    obtain ⟨u, hu, hwu⟩ := hnet.2 w.1 w.2
    have hd : √(sqNorm (w.1 - u)) ≤ 1 / 4 := sqrt_le_of_sqNorm_le (by norm_num) hwu
    have e : w.1 ⬝ᵥ (M *ᵥ w.1) =
        u ⬝ᵥ (M *ᵥ u) + (w.1 - u) ⬝ᵥ (M *ᵥ w.1) + u ⬝ᵥ (M *ᵥ (w.1 - u)) := by
      simp only [sub_dotProduct, mulVec_sub, dotProduct_sub]; ring
    have hK0 := opNormSym_nonneg M
    have b1 := abs_bilin_le_opNormSym hM (w.1 - u) w.1
    have b2 := abs_bilin_le_opNormSym hM u (w.1 - u)
    rw [w.2, Real.sqrt_one, mul_one] at b1
    rw [hnet.1 u hu, Real.sqrt_one, mul_one] at b2
    have b1' : |(w.1 - u) ⬝ᵥ (M *ᵥ w.1)| ≤ opNormSym M / 4 := by nlinarith
    have b2' : |u ⬝ᵥ (M *ᵥ (w.1 - u))| ≤ opNormSym M / 4 := by nlinarith
    have hm : |u ⬝ᵥ (M *ᵥ u)| ≤ m := Finset.le_sup' (fun u ↦ |u ⬝ᵥ (M *ᵥ u)|) hu
    rw [e]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    linarith
  linarith

end BayesEIVR
