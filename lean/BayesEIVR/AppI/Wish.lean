import BayesEIVR.AppI.Norms
import BayesEIVR.AppB.Nets

/-!
# Appendix I: Sparse Wishart deviations

Paper: Appendix I, Lemma `appI:lem:wish` (Sparse Wishart deviations).

For a matrix `V ∈ ℝ^{n × P}` with i.i.d. `N(0, 1)` entries, `n ≥ 1`, `1 ≤ k ≤ P`, `x > 0` and
`y = x + log{2 · 9^k · binom(P, k)}`, outside probability at most `e^{-x}` every column subset
`U ⊆ Fin P` of cardinality at most `k` satisfies
`‖V_Uᵀ V_U / n - I_{|U|}‖_op ≤ 4{(y/n)^{1/2} + y/n}`, and moreover
`y ≤ x + 0.7 + k{log(e P / k) + 2.2}`.

## Main results

* `colSubmatrix`: column submatrix `V_U : Matrix (Fin n) U ℝ`.
* `wishartLevel`: `y = x + log(2 · 9^k · binom(P, k))`.
* `wishartLevel_le`: `y ≤ x + 0.7 + k{log(e P / k) + 2.2}`.
* `sparse_wishart`, `sparse_wishart_ennreal`: Lemma `appI:lem:wish`, carrying `(hG : GordonBounds)`.

## Departures

* `0 < n` is an explicit hypothesis (when `n = 0`, `V_Uᵀ V_U / 0 - I = -I` has operator norm `1`
  for nonempty `U` while `y / 0 = 0`).
-/

open MeasureTheory ProbabilityTheory Real Set Matrix

namespace BayesEIVR.AppI

/-- The column submatrix `V_U ∈ ℝ^{n × U}` of `V ∈ ℝ^{n × P}`. -/
def colSubmatrix {n P : ℕ} (V : Matrix (Fin n) (Fin P) ℝ) (U : Finset (Fin P)) :
    Matrix (Fin n) U ℝ :=
  V.submatrix id Subtype.val

/-- The level `y = x + log{2 · 9^k · binom(P, k)}` of Lemma `appI:lem:wish`. -/
noncomputable def wishartLevel (P k : ℕ) (x : ℝ) : ℝ :=
  x + Real.log (2 * (9 : ℝ) ^ k * (P.choose k : ℝ))

/-! ### Numerical and combinatorial bounds -/

section CombBounds

lemma log_two_le_seven_tenths : Real.log 2 ≤ 0.7 := by
  linarith [Real.log_two_lt_d9]

lemma log_nine_le_two_point_two : Real.log 9 ≤ 2.2 := by
  have he : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 : (9 : ℝ) ^ 5 < (2.71828 : ℝ) ^ 11 := by norm_num
  have h2 : (2.71828 : ℝ) ^ 11 < Real.exp 1 ^ 11 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have h3 : (9 : ℝ) ^ 5 < Real.exp 11 := by
    rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact h1.trans h2
  have hlog := Real.log_lt_log (by positivity) h3
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

lemma two_le_four_mul_log_nine : (2 : ℝ) ≤ 4 * Real.log 9 := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h1 : Real.exp 1 ^ 2 < (3 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ he (Real.exp_pos 1).le two_ne_zero
  have h2 : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos 2) h2
  rw [Real.log_exp] at hlog
  linarith

/-- Binomial upper bound: `binom(P, k) ≤ (e P / k)^k` for `1 ≤ k`. -/
lemma choose_le_exp_mul_div_pow {P k : ℕ} (hk : 1 ≤ k) :
    (P.choose k : ℝ) ≤ (Real.exp 1 * P / k) ^ k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hfac_pos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hdesc : (P.choose k : ℝ) * k.factorial ≤ (P : ℝ) ^ k := by
    have h1 : P.descFactorial k = k.factorial * P.choose k :=
      Nat.descFactorial_eq_factorial_mul_choose P k
    have h2 : P.descFactorial k ≤ P ^ k := Nat.descFactorial_le_pow P k
    have h3 : P.choose k * k.factorial ≤ P ^ k := by linarith [mul_comm k.factorial (P.choose k)]
    exact_mod_cast h3
  have hexp : (k : ℝ) ^ k / k.factorial ≤ Real.exp k := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    exact (Finset.single_le_sum (f := fun i ↦ (k : ℝ) ^ i / i.factorial)
      (fun i _ ↦ by positivity) hmem).trans hsum
  have hpow : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  calc (P.choose k : ℝ)
      ≤ (P : ℝ) ^ k / k.factorial := (le_div_iff₀ hfac_pos).mpr hdesc
    _ = ((k : ℝ) ^ k / k.factorial) * ((P : ℝ) / k) ^ k := by
        rw [div_pow]; field_simp
    _ ≤ Real.exp 1 ^ k * ((P : ℝ) / k) ^ k := by
        rw [← hpow]
        exact mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = (Real.exp 1 * P / k) ^ k := by
        rw [← mul_pow]; congr 1; ring

/-- `log binom(P, k) ≤ k log(e P / k)` for `1 ≤ k ≤ P`. -/
lemma log_choose_le {P k : ℕ} (hk : 1 ≤ k) (hkP : k ≤ P) :
    Real.log (P.choose k : ℝ) ≤ k * Real.log (Real.exp 1 * P / k) := by
  have hch_pos : (0 : ℝ) < P.choose k := by exact_mod_cast Nat.choose_pos hkP
  calc Real.log (P.choose k : ℝ)
      ≤ Real.log ((Real.exp 1 * P / k) ^ k) :=
        Real.log_le_log hch_pos (choose_le_exp_mul_div_pow hk)
    _ = k * Real.log (Real.exp 1 * P / k) := Real.log_pow _ k

/-- Second claim of Lemma `appI:lem:wish`: `y ≤ x + 0.7 + k{log(e P / k) + 2.2}` for `1 ≤ k ≤ P`.

Status: proved. -/
theorem wishartLevel_le {P k : ℕ} (hk : 1 ≤ k) (hkP : k ≤ P) (x : ℝ) :
    wishartLevel P k x ≤ x + 0.7 + k * (Real.log (Real.exp 1 * P / k) + 2.2) := by
  have hch_pos : (0 : ℝ) < P.choose k := by exact_mod_cast Nat.choose_pos hkP
  have h1 : Real.log (2 * (9 : ℝ) ^ k * (P.choose k : ℝ)) =
      Real.log 2 + k * Real.log 9 + Real.log (P.choose k : ℝ) := by
    rw [Real.log_mul (by positivity) hch_pos.ne',
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hlog2 := log_two_le_seven_tenths
  have hlog9 := log_nine_le_two_point_two
  have hlogc := log_choose_le hk hkP
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk9 : (k : ℝ) * Real.log 9 ≤ k * 2.2 := mul_le_mul_of_nonneg_left hlog9 hk0
  unfold wishartLevel
  rw [h1]
  linarith

end CombBounds

/-! ### Measure-preserving column projection and subblock monotonicity -/

section SubmatrixHelpers

variable {n P : ℕ}

/-- Extracting the columns in `U` from an i.i.d. `N(0, 1)` matrix preserves the law
`gaussMatLaw`. -/
lemma measurePreserving_colSubmatrix (U : Finset (Fin P)) :
    MeasurePreserving (fun V : Matrix (Fin n) (Fin P) ℝ ↦ colSubmatrix V U)
      (GaussConc.gaussMatLaw (Fin n) (Fin P)) (GaussConc.gaussMatLaw (Fin n) U) := by
  classical
  set pred : Fin n × Fin P → Prop := fun q ↦ q.2 ∈ U
  let eSub : {q : Fin n × Fin P // pred q} ≃ Fin n × U :=
    { toFun := fun q ↦ (q.1.1, ⟨q.1.2, q.2⟩)
      invFun := fun r ↦ ⟨(r.1, r.2.1), r.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have h1 := GaussConc.measurePreserving_matUncurry (Fin n) (Fin P)
  have h2 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n × Fin P ↦ gaussianReal 0 1) pred
  have h3 := MeasurePreserving.comp measurePreserving_fst h2
  have h4 := measurePreserving_piCongrLeft (fun _ : Fin n × U ↦ gaussianReal 0 1) eSub
  have h5 := (GaussConc.measurePreserving_matUncurry (Fin n) U).symm
    (GaussConc.matUncurryEquiv (Fin n) U)
  have hcomp := h5.comp (h4.comp (h3.comp h1))
  convert hcomp using 1
  ext V i j
  change V i j.1 =
    (Equiv.piCongrLeft (fun _ ↦ ℝ) eSub
      (fun q : {q : Fin n × Fin P // pred q} ↦ V q.1.1 q.1.2)) (i, j)
  rw [show (i, j) = eSub ⟨(i, j.1), j.2⟩ by rfl]
  simp only [Equiv.piCongrLeft_apply_apply]

/-- Principal-block monotonicity: if `U ⊆ W`, then
`‖V_Uᵀ V_U / n - I‖_op ≤ ‖V_Wᵀ V_W / n - I‖_op`. -/
lemma opNormSym_colSubmatrix_mono (V : Matrix (Fin n) (Fin P) ℝ) {U W : Finset (Fin P)}
    (hUW : U ⊆ W) :
    opNormSym ((1 / (n : ℝ)) • ((colSubmatrix V U)ᵀ * colSubmatrix V U) - 1) ≤
      opNormSym ((1 / (n : ℝ)) • ((colSubmatrix V W)ᵀ * colSubmatrix V W) - 1) := by
  refine Real.iSup_le (fun u ↦ ?_) (opNormSym_nonneg _)
  let w : W → ℝ := fun j ↦ if h : (j : Fin P) ∈ U then u.1 ⟨j.1, h⟩ else 0
  have hsum_eq : ∀ (f : Fin P → ℝ → ℝ), (∀ j, f j 0 = 0) →
      ∑ j : W, f j.1 (w j) = ∑ j : U, f j.1 (u.1 j) := by
    intro f hf0
    let emb : U ↪ W :=
      ⟨fun j ↦ ⟨j.1, hUW j.2⟩, fun a b h ↦ Subtype.ext (by simpa using h)⟩
    have h1 := Finset.sum_subset_zero_on_sdiff (s₁ := Finset.univ.map emb) (s₂ := Finset.univ)
      (f := fun j : W ↦ f j.1 (w j)) (Finset.subset_univ _) (fun j hj ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, true_and, not_exists] at hj
        have hnot : (j : Fin P) ∉ U := fun h ↦ hj ⟨j.1, h⟩ (Subtype.ext rfl)
        simp [w, hnot, hf0]) (fun _ _ ↦ rfl)
    rw [← h1, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change f j.1 (if h : (j : Fin P) ∈ U then u.1 ⟨j.1, h⟩ else 0) = f j.1 (u.1 j)
    simp [j.2]
  have hw_norm : sqNorm w = 1 := by
    rw [← u.2]
    exact hsum_eq (fun _ x ↦ x ^ 2) (fun _ ↦ by norm_num)
  have hmul : colSubmatrix V W *ᵥ w = colSubmatrix V U *ᵥ u.1 := by
    ext i
    simp only [mulVec, dotProduct, colSubmatrix, submatrix_apply, id_eq]
    exact hsum_eq (fun j x ↦ V i j * x) (fun _ ↦ mul_zero _)
  have hquad_eq :
      u.1 ⬝ᵥ (((1 / (n : ℝ)) • ((colSubmatrix V U)ᵀ * colSubmatrix V U) - 1) *ᵥ u.1) =
      w ⬝ᵥ (((1 / (n : ℝ)) • ((colSubmatrix V W)ᵀ * colSubmatrix V W) - 1) *ᵥ w) := by
    have hq : ∀ (S : Finset (Fin P)) (v : S → ℝ),
        v ⬝ᵥ (((1 / (n : ℝ)) • ((colSubmatrix V S)ᵀ * colSubmatrix V S) - 1) *ᵥ v) =
          (1 / (n : ℝ)) * sqNorm (colSubmatrix V S *ᵥ v) - sqNorm v := by
      intro S v
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
        ← sqNorm_eq_dot, ← sqNorm_eq_dot]
    rw [hq U u.1, hq W w, hmul, hw_norm, u.2]
  rw [hquad_eq]
  exact abs_quad_unit_le_opNormSym _ hw_norm

/-- Deterministic singular-value-to-Wishart bound: if `s_min(A) ≥ √n (1 - a)` and
`‖A‖_op ≤ √n (1 + a)` (`a ≥ 0`, `n ≥ 1`), then `‖Aᵀ A / n - I‖_op ≤ 2a + a²`. -/
lemma opNormSym_wishart_le_of_sv {β : Type*} [Fintype β] [DecidableEq β]
    {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) β ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hup : GaussConc.matOpNorm A ≤ √(n : ℝ) * (1 + a))
    (hlo : √(n : ℝ) * (1 - a) ≤ GaussConc.matSMin A) :
    opNormSym ((1 / (n : ℝ)) • (Aᵀ * A) - 1) ≤ 2 * a + a ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have h2a : 0 ≤ 2 * a + a ^ 2 := by positivity
  refine Real.iSup_le (fun u ↦ ?_) h2a
  have hq : u.1 ⬝ᵥ (((1 / (n : ℝ)) • (Aᵀ * A) - 1) *ᵥ u.1) =
      sqNorm (A *ᵥ u.1) / n - 1 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
      ← sqNorm_eq_dot, ← sqNorm_eq_dot, u.2]
    ring
  rw [hq, abs_le]
  have hnorm_up : √(sqNorm (A *ᵥ u.1)) ≤ √(n : ℝ) * (1 + a) :=
    (le_ciSup (GaussConc.bddAbove_matMulVec_unit A) u).trans hup
  have hsq_up : sqNorm (A *ᵥ u.1) ≤ n * (1 + a) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_up 2
    rw [Real.sq_sqrt (sqNorm_nonneg _), mul_pow, Real.sq_sqrt hn'.le] at h1
    exact h1
  have hnorm_lo : √(n : ℝ) * (1 - a) ≤ √(sqNorm (A *ᵥ u.1)) :=
    hlo.trans (ciInf_le (GaussConc.bddBelow_matMulVec_unit A) u)
  constructor
  · -- `-(2a + a²) ≤ ‖A u‖² / n - 1`
    rcases le_or_gt a 1 with ha1 | ha1
    · have h1 : n * (1 - a) ^ 2 ≤ sqNorm (A *ᵥ u.1) := by
        have h := pow_le_pow_left₀ (by nlinarith : 0 ≤ √(n : ℝ) * (1 - a)) hnorm_lo 2
        rw [Real.sq_sqrt (sqNorm_nonneg _), mul_pow, Real.sq_sqrt hn'.le] at h
        exact h
      have h2 : (1 - a) ^ 2 ≤ sqNorm (A *ᵥ u.1) / n :=
        (le_div_iff₀ hn').mpr (by linarith)
      nlinarith
    · have h0 : 0 ≤ sqNorm (A *ᵥ u.1) / n := div_nonneg (sqNorm_nonneg _) hn'.le
      nlinarith
  · -- `‖A u‖² / n - 1 ≤ 2a + a²`
    have h2 : sqNorm (A *ᵥ u.1) / n ≤ (1 + a) ^ 2 :=
      (div_le_iff₀ hn').mpr (by linarith)
    linarith

end SubmatrixHelpers

/-! ### Lemma `appI:lem:wish` (Sparse Wishart deviations) -/

/-- Lemma `appI:lem:wish` (Sparse Wishart deviations), `ENNReal` form: for `V ∈ ℝ^{n × P}` with
i.i.d. `N(0, 1)` entries, `n ≥ 1`, `1 ≤ k ≤ P`, `x > 0` and `y = x + log{2 · 9^k · binom(P, k)}`,
the bad event that some `U ⊆ Fin P` with `|U| ≤ k` violates
`‖V_Uᵀ V_U / n - I_{|U|}‖_op ≤ 4{(y/n)^{1/2} + y/n}` has measure at most `e^{-x}`.

Status: proved. -/
theorem sparse_wishart_ennreal (hG : GordonBounds) {n P k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hkP : k ≤ P) {x : ℝ} (hx : 0 < x) :
    let y := wishartLevel P k x
    GaussConc.gaussMatLaw (Fin n) (Fin P)
      {V | ∃ U : Finset (Fin P), U.card ≤ k ∧
        4 * (√(y / n) + y / n) <
          opNormSym ((1 / (n : ℝ)) • ((colSubmatrix V U)ᵀ * colSubmatrix V U) - 1)} ≤
      ENNReal.ofReal (Real.exp (-x)) := by
  intro y
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have hch_pos_nat : 0 < P.choose k := Nat.choose_pos hkP
  have hch_pos : (0 : ℝ) < P.choose k := by exact_mod_cast hch_pos_nat
  have hch_ge1 : (1 : ℝ) ≤ P.choose k := by exact_mod_cast hch_pos_nat
  have h2ch : (2 : ℝ) ≤ 2 * (P.choose k : ℝ) := by linarith
  have hlog2ch : 0 < Real.log (2 * (P.choose k : ℝ)) :=
    Real.log_pos (by linarith)
  set z : ℝ := x + Real.log (2 * (P.choose k : ℝ)) with hz_def
  have hz_pos : 0 < z := by linarith
  set t : ℝ := √(2 * z) with ht_def
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 2 * z := Real.sq_sqrt (by positivity)
  set a : ℝ := (√(k : ℝ) + t) / √(n : ℝ) with ha_def
  have ha0 : 0 ≤ a := by positivity
  -- Compare `y` with `z` and `k`: `y = z + k log 9`, so `(√k + t)² ≤ 4y`, `a ≤ 2√(y/n)`.
  have hy_eq : y = z + k * Real.log 9 := by
    simp only [y, wishartLevel, hz_def]
    rw [show 2 * (9 : ℝ) ^ k * (P.choose k : ℝ) = (2 * (P.choose k : ℝ)) * (9 : ℝ) ^ k by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  have hy_nonneg : 0 ≤ y := by
    have hlog9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
    rw [hy_eq]; positivity
  have ha_le : a ≤ 2 * √(y / n) := by
    have hlog9 := two_le_four_mul_log_nine
    have hsq : (√(k : ℝ) + t) ^ 2 ≤ 4 * y := by
      have hyoung : (√(k : ℝ) + t) ^ 2 ≤ 2 * √(k : ℝ) ^ 2 + 2 * t ^ 2 := by
        nlinarith [sq_nonneg (√(k : ℝ) - t)]
      rw [Real.sq_sqrt (Nat.cast_nonneg k), ht2] at hyoung
      rw [hy_eq]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hsqrt : √(k : ℝ) + t ≤ 2 * √y := by
      calc √(k : ℝ) + t = √((√(k : ℝ) + t) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ √(4 * y) := Real.sqrt_le_sqrt hsq
        _ = 2 * √y := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    rw [ha_def, Real.sqrt_div hy_nonneg, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsqrt hsn.le
  have h2a_le : 2 * a + a ^ 2 ≤ 4 * (√(y / n) + y / n) := by
    have ha2 : a ^ 2 ≤ 4 * (y / n) := by
      have h := pow_le_pow_left₀ ha0 ha_le 2
      rw [mul_pow, Real.sq_sqrt (div_nonneg hy_nonneg hn'.le)] at h
      linarith
    linarith
  -- Bad set for a single `k`-subset `U`
  let badU : Finset (Fin P) → Set (Matrix (Fin n) (Fin P) ℝ) := fun U ↦
    {V | 4 * (√(y / n) + y / n) <
      opNormSym ((1 / (n : ℝ)) • ((colSubmatrix V U)ᵀ * colSubmatrix V U) - 1)}
  -- Every bad `V` lies in `⋃ U ∈ powersetCard k univ, badU U`
  have hsub :
      {V : Matrix (Fin n) (Fin P) ℝ | ∃ U : Finset (Fin P), U.card ≤ k ∧
        4 * (√(y / n) + y / n) <
          opNormSym ((1 / (n : ℝ)) • ((colSubmatrix V U)ᵀ * colSubmatrix V U) - 1)} ⊆
      ⋃ U ∈ Finset.powersetCard k (Finset.univ : Finset (Fin P)), badU U := by
    intro V ⟨U, hUk, hlt⟩
    obtain ⟨W, hUW, hWcard⟩ := Finset.exists_superset_card_eq hUk (by simpa using hkP)
    refine Set.mem_iUnion₂.mpr ⟨W, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ W, hWcard⟩, ?_⟩
    exact hlt.trans_le (opNormSym_colSubmatrix_mono V hUW)
  -- Per-set probability bound for `|U| = k`
  have hbadU : ∀ U ∈ Finset.powersetCard k (Finset.univ : Finset (Fin P)),
      GaussConc.gaussMatLaw (Fin n) (Fin P) (badU U) ≤
        ENNReal.ofReal (Real.exp (-x) / (P.choose k : ℝ)) := by
    intro U hU
    have hUcard : U.card = k := (Finset.mem_powersetCard.mp hU).2
    have hcard_eq : Fintype.card U = k := by rw [Fintype.card_coe, hUcard]
    set S₁ : Set (Matrix (Fin n) U ℝ) :=
      {A | √(Fintype.card (Fin n) : ℝ) + √(Fintype.card U : ℝ) + √(2 * z) <
        GaussConc.matOpNorm A}
    set S₂ : Set (Matrix (Fin n) U ℝ) :=
      {A | GaussConc.matSMin A <
        √(Fintype.card (Fin n) : ℝ) - √(Fintype.card U : ℝ) - √(2 * z)}
    have hS₁m : MeasurableSet S₁ := measurableSet_lt measurable_const measurable_matOpNorm
    have hS₂m : MeasurableSet S₂ := measurableSet_lt measurable_matSMin measurable_const
    have hbad_sub : badU U ⊆ (fun V ↦ colSubmatrix V U) ⁻¹' (S₁ ∪ S₂) := by
      intro V hV
      by_contra hnot
      simp only [mem_preimage, mem_union, not_or, S₁, S₂, mem_ofPred_eq, not_lt,
        Fintype.card_fin, hcard_eq] at hnot
      have hup : GaussConc.matOpNorm (colSubmatrix V U) ≤ √(n : ℝ) * (1 + a) := by
        have e : √(n : ℝ) * (1 + a) = √(n : ℝ) + √(k : ℝ) + t := by
          rw [ha_def]; field_simp; ring
        rw [e]; exact hnot.1
      have hlo : √(n : ℝ) * (1 - a) ≤ GaussConc.matSMin (colSubmatrix V U) := by
        have e : √(n : ℝ) * (1 - a) = √(n : ℝ) - √(k : ℝ) - t := by
          rw [ha_def]; field_simp; ring
        rw [e]; exact hnot.2
      have hdet := opNormSym_wishart_le_of_sv hn (colSubmatrix V U) ha0 hup hlo
      have hV' : 4 * (√(y / n) + y / n) <
          opNormSym ((1 / (n : ℝ)) • ((colSubmatrix V U)ᵀ * colSubmatrix V U) - 1) := hV
      linarith
    have hmp := measurePreserving_colSubmatrix (n := n) U
    have h1 : (GaussConc.gaussMatLaw (Fin n) U S₁).toReal ≤ Real.exp (-z) :=
      gaussMat_opNorm_tail_fintype hG (Fin n) U hz_pos.le
    have h2 : (GaussConc.gaussMatLaw (Fin n) U S₂).toReal ≤ Real.exp (-z) :=
      gaussMat_sMin_tail_fintype hG (Fin n) U (by omega) hz_pos.le
    have h1e : GaussConc.gaussMatLaw (Fin n) U S₁ ≤ ENNReal.ofReal (Real.exp (-z)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal h1
    have h2e : GaussConc.gaussMatLaw (Fin n) U S₂ ≤ ENNReal.ofReal (Real.exp (-z)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal h2
    have hexp_eq : 2 * Real.exp (-z) = Real.exp (-x) / (P.choose k : ℝ) := by
      rw [hz_def, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
    calc GaussConc.gaussMatLaw (Fin n) (Fin P) (badU U)
        ≤ GaussConc.gaussMatLaw (Fin n) (Fin P) ((fun V ↦ colSubmatrix V U) ⁻¹' (S₁ ∪ S₂)) :=
          measure_mono hbad_sub
      _ = GaussConc.gaussMatLaw (Fin n) U (S₁ ∪ S₂) :=
          hmp.measure_preimage (hS₁m.union hS₂m).nullMeasurableSet
      _ ≤ GaussConc.gaussMatLaw (Fin n) U S₁ + GaussConc.gaussMatLaw (Fin n) U S₂ :=
          measure_union_le S₁ S₂
      _ ≤ ENNReal.ofReal (Real.exp (-z)) + ENNReal.ofReal (Real.exp (-z)) :=
          add_le_add h1e h2e
      _ = ENNReal.ofReal (2 * Real.exp (-z)) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]
      _ = ENNReal.ofReal (Real.exp (-x) / (P.choose k : ℝ)) := by rw [hexp_eq]
  -- Union bound over all `binom(P, k)` subsets of size `k`
  calc GaussConc.gaussMatLaw (Fin n) (Fin P)
        {V | ∃ U : Finset (Fin P), U.card ≤ k ∧
          4 * (√(y / n) + y / n) <
            opNormSym ((1 / (n : ℝ)) • ((colSubmatrix V U)ᵀ * colSubmatrix V U) - 1)}
      ≤ GaussConc.gaussMatLaw (Fin n) (Fin P)
          (⋃ U ∈ Finset.powersetCard k (Finset.univ : Finset (Fin P)), badU U) :=
        measure_mono hsub
    _ ≤ ∑ U ∈ Finset.powersetCard k (Finset.univ : Finset (Fin P)),
          GaussConc.gaussMatLaw (Fin n) (Fin P) (badU U) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _U ∈ Finset.powersetCard k (Finset.univ : Finset (Fin P)),
          ENNReal.ofReal (Real.exp (-x) / (P.choose k : ℝ)) :=
        Finset.sum_le_sum hbadU
    _ = (P.choose k : ℕ) • ENNReal.ofReal (Real.exp (-x) / (P.choose k : ℝ)) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ = ENNReal.ofReal (Real.exp (-x)) := by
        rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hch_pos.ne']

/-- Lemma `appI:lem:wish` (Sparse Wishart deviations): for `V ∈ ℝ^{n × P}` with i.i.d. `N(0, 1)`
entries, `n ≥ 1`, `1 ≤ k ≤ P`, `x > 0` and `y = x + log{2 · 9^k · binom(P, k)}`, with probability
at least `1 - e^{-x}` every `U ⊆ Fin P` with `|U| ≤ k` satisfies
`‖V_Uᵀ V_U / n - I_{|U|}‖_op ≤ 4{(y/n)^{1/2} + y/n}`, and
`y ≤ x + 0.7 + k{log(e P / k) + 2.2}`.

Status: proved. -/
theorem sparse_wishart (hG : GordonBounds) {n P k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (hkP : k ≤ P)
    {x : ℝ} (hx : 0 < x) :
    let y := wishartLevel P k x
    (GaussConc.gaussMatLaw (Fin n) (Fin P)
      {V | ∃ U : Finset (Fin P), U.card ≤ k ∧
        4 * (√(y / n) + y / n) <
          opNormSym ((1 / (n : ℝ)) • ((colSubmatrix V U)ᵀ * colSubmatrix V U) - 1)}).toReal ≤
      Real.exp (-x) ∧
    y ≤ x + 0.7 + k * (Real.log (Real.exp 1 * P / k) + 2.2) := by
  refine ⟨?_, wishartLevel_le hk hkP x⟩
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
    (sparse_wishart_ennreal hG hn hk hkP hx)

end BayesEIVR.AppI
