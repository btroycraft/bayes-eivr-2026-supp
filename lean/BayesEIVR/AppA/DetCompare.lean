import BayesEIVR.AppA.Nested
import BayesEIVR.Det

/-!
# The nested determinant comparison

Paper: Appendix A, Lemma `appA:lem:det` (Nested determinant comparison), display `appA:eq:detcomp`.

For `∅ ≠ S' ⊆ S` (the paper takes `S' ⊊ S`; the identity holds also for `S' = S`, where `D` is empty), with
`A_S = H_S + κ_S(b̂_S) I ≻ 0` and `A_{S'} = H_{S'} + κ_{S'}(b̂_{S'}) I ≻ 0`, the Laplace values of the two supports differ
by a determinant ratio, expressed through the Schur complement of the `S'S'` block of `A_S`. The coordinates
`D = S \ S'` are indexed by `Blk S' S`, and the `S'S'` block by the subtype `{j : S // j ∈ S'}`, identified with
`S'` through `restrictEquiv`.
-/

open Matrix

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p) {S' S : Finset (Fin p)}

/-- The predicate "`j ∈ S'`" on the coordinates of `S`. -/
abbrev inS' (S' S : Finset (Fin p)) : S → Prop := fun j ↦ (j : Fin p) ∈ S'

lemma Hk_blk₁₁ (h : S' ⊆ S) (k : ℝ) :
    blk₁₁ (inS' S' S) (s.Hk D S k) = (s.Hk D S' k).submatrix (restrictEquiv h) (restrictEquiv h) := by
  ext i j
  simp only [blk₁₁, submatrix_apply, Hk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    H_apply, restrictEquiv, Equiv.coe_fn_mk]
  rw [one_apply_sub i.1 j.1 i.2 j.2]

lemma det_Hk_blk₁₁ (h : S' ⊆ S) (k : ℝ) :
    (blk₁₁ (inS' S' S) (s.Hk D S k)).det = (s.Hk D S' k).det := by
  rw [Hk_blk₁₁ s D h, det_submatrix_equiv_self]

lemma card_Blk (h : S' ⊆ S) : Fintype.card (Blk S' S) = S.card - S'.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_congr (restrictEquiv h),
    Fintype.card_coe]

/-- `a_S ≥ 0` when `H_S + κ_S(b̂) I ≻ 0`. -/
lemma aS_nonneg (hn : 0 < n) {S : Finset (Fin p)} {bh : S → ℝ}
    (hpd : (s.Hk D S (s.κ D S bh)).PosDef) : 0 ≤ s.aS D S bh := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos bh
  set A := s.Hk D S (s.κ D S bh)
  have hA : IsUnit A.det := (isUnit_iff_isUnit_det _).mp (Matrix.PosDef.isUnit hpd)
  set u := A⁻¹ *ᵥ bh
  have hAu : A *ᵥ u = bh := by simp [u, mulVec_mulVec, mul_nonsing_inv _ hA]
  have hq : 0 ≤ bh ⬝ᵥ u := by
    have := (posSemidef_iff_quad (s.Hk_transpose D S _)).mp hpd.posSemidef u
    rwa [hAu, dotProduct_comm] at this
  unfold aS
  positivity

/-- The logarithm of the Laplace value, from `appA:eq:hessdet`:
`log Ñ_S = (|S|/2) log(2π v(b̂)/n) - ½ log det(H_S + κ I) - ½ log(1 + a_S)`. -/
lemma log_Ntilde (hn : 0 < n) {S : Finset (Fin p)} [Nonempty S] {bh : S → ℝ}
    (hbh : s.IsMinimizer D S bh) (hpd : (s.Hk D S (s.κ D S bh)).PosDef) :
    Real.log (s.Ntilde D S bh) = S.card / 2 * Real.log (2 * Real.pi * s.v bh / n)
      - Real.log (s.Hk D S (s.κ D S bh)).det / 2 - Real.log (1 + s.aS D S bh) / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos bh
  have hdet : 0 < (s.Hk D S (s.κ D S bh)).det := hpd.det_pos
  have ha := s.aS_nonneg D hn hpd
  have hx : 0 < 2 * Real.pi * s.v bh / n := by positivity
  rw [s.Ntilde_eq D S hn hbh hpd, Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_sqrt hx.le,
    Real.log_sqrt hdet.le, Real.log_sqrt (by linarith)]
  ring

/-- `appA:lem:det`, display `appA:eq:detcomp`, together with the two bounds stated after it. Here
`Sch = [({H_S + κ_S I}⁻¹)_{DD}]⁻¹ = H_{DD} + κ_S I - H_{DS'}(H_{S'} + κ_S I)⁻¹H_{S'D}` (the Schur complement of the
`S'S'` block of `A_S = H_S + κ_S(b̂_S) I`).

Status: proved. -/
theorem detcomp (hn : 0 < n) (h : S' ⊆ S) [Nonempty S'] [Nonempty S]
    {bS : S → ℝ} {b' : S' → ℝ} (hbS : s.IsMinimizer D S bS) (hb' : s.IsMinimizer D S' b')
    (hpdS : (s.Hk D S (s.κ D S bS)).PosDef) (hpd' : (s.Hk D S' (s.κ D S' b')).PosDef) :
    -- the Schur complement is `[(A_S⁻¹)_{DD}]⁻¹`
    (blk₂₂ (inS' S' S) (s.Hk D S (s.κ D S bS))⁻¹)⁻¹ = schur (inS' S' S) (s.Hk D S (s.κ D S bS)) ∧
    -- display `appA:eq:detcomp`
    Real.log (s.Ntilde D S bS) - Real.log (s.Ntilde D S' b') =
      -((S.card - S'.card : ℕ) : ℝ) / 2 * Real.log (n / (2 * Real.pi))
      - Real.log (schur (inS' S' S) (s.Hk D S (s.κ D S bS))).det / 2
      + ((S.card - S'.card : ℕ) : ℝ) / 2 * Real.log (s.v bS)
      + S'.card / 2 * Real.log (s.v bS / s.v b')
      + Real.log ((s.Hk D S' (s.κ D S' b')).det / (s.Hk D S' (s.κ D S bS)).det) / 2
      + Real.log ((1 + s.aS D S' b') / (1 + s.aS D S bS)) / 2 ∧
    -- Loewner bounds on the Schur complement
    (∀ z : Blk S' S → ℝ, (lamMin (s.H D S) + s.κ D S bS) * sqNorm z ≤
      z ⬝ᵥ (schur (inS' S' S) (s.Hk D S (s.κ D S bS)) *ᵥ z)) ∧
    (∀ z : Blk S' S → ℝ, z ⬝ᵥ (schur (inS' S' S) (s.Hk D S (s.κ D S bS)) *ᵥ z) ≤
      z ⬝ᵥ (blk₂₂ (inS' S' S) (s.Hk D S (s.κ D S bS)) *ᵥ z)) ∧
    -- the determinant bound and the bound on the last term
    -Real.log (schur (inS' S' S) (s.Hk D S (s.κ D S bS))).det / 2 ≤
      -((S.card - S'.card : ℕ) : ℝ) / 2 * Real.log (lamMin (s.H D S) + s.κ D S bS) ∧
    Real.log ((1 + s.aS D S' b') / (1 + s.aS D S bS)) / 2 ≤ Real.log (1 + s.aS D S' b') / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hvS := s.v_pos bS; have hv' := s.v_pos b'
  set P := inS' S' S
  set A := s.Hk D S (s.κ D S bS)
  have hsym : Aᵀ = A := s.Hk_transpose D S _
  have hAu : IsUnit A.det := (isUnit_iff_isUnit_det _).mp (Matrix.PosDef.isUnit hpdS)
  -- `A ⪰ μ I` with `μ = λ_min(H_S) + κ_S > 0`
  set μ := lamMin (s.H D S) + s.κ D S bS
  have hAμ : ∀ x : S → ℝ, μ * sqNorm x ≤ x ⬝ᵥ (A *ᵥ x) := by
    intro x
    have := lamMin_mul_le_quad A x
    rwa [show A = s.H D S + s.κ D S bS • (1 : Matrix S S ℝ) from rfl,
      lamMin_add_smul_one] at this
  have hμ : 0 < μ := by
    obtain ⟨m, hm, hmq⟩ := exists_pos_mul_le_quad_of_posDef hpdS
    have h1 : m ≤ lamMin A := le_lamMin hmq
    have h2 : lamMin A = μ := by
      simp only [A, μ, Hk, lamMin_add_smul_one]
    linarith
  -- the `11` block is `H_{S'} + κ_S I`, positive definite
  have h11q : ∀ u : {j : S // P j} → ℝ, μ * sqNorm u ≤ u ⬝ᵥ (blk₁₁ P A *ᵥ u) := by
    intro u
    have := hAμ (joinP P u 0)
    rw [quad_joinP, sqNorm_joinP] at this
    simp only [mulVec_zero, dotProduct_zero, zero_dotProduct, add_zero] at this
    have h0 : sqNorm (0 : Blk S' S → ℝ) = 0 := by simp [sqNorm]
    rw [h0, add_zero] at this
    exact this
  have h11sym : (blk₁₁ P A)ᵀ = blk₁₁ P A := blk₁₁_transpose P hsym
  have h11pos : 0 < (blk₁₁ P A).det := det_pos_of_quad h11sym hμ h11q
  have h11u : IsUnit (blk₁₁ P A).det := isUnit_iff_ne_zero.mpr h11pos.ne'
  have hdet11 : (blk₁₁ P A).det = (s.Hk D S' (s.κ D S bS)).det := s.det_Hk_blk₁₁ D h _
  -- Schur complement facts
  have hschur_ge : ∀ z : Blk S' S → ℝ, μ * sqNorm z ≤ z ⬝ᵥ (schur P A *ᵥ z) :=
    schur_ge P hsym h11u hμ.le hAμ
  have hschur_le : ∀ z : Blk S' S → ℝ, z ⬝ᵥ (schur P A *ᵥ z) ≤ z ⬝ᵥ (blk₂₂ P A *ᵥ z) :=
    schur_le P hsym h11u (fun u ↦ le_trans (mul_nonneg hμ.le (sqNorm_nonneg u)) (h11q u))
  have hschur_sym : (schur P A)ᵀ = schur P A := schur_transpose P hsym
  have hschur_pow : μ ^ Fintype.card (Blk S' S) ≤ (schur P A).det :=
    pow_le_det hschur_sym hμ.le hschur_ge
  have hschur_pos : 0 < (schur P A).det := lt_of_lt_of_le (pow_pos hμ _) hschur_pow
  have hcard : Fintype.card (Blk S' S) = S.card - S'.card := card_Blk h
  have hdetA : A.det = (s.Hk D S' (s.κ D S bS)).det * (schur P A).det := by
    rw [det_eq_mul_det_schur P A h11u, hdet11]
  have hdet' : 0 < (s.Hk D S' (s.κ D S' b')).det := hpd'.det_pos
  have hdetk : 0 < (s.Hk D S' (s.κ D S bS)).det := hdet11 ▸ h11pos
  have haS := s.aS_nonneg D hn hpdS
  have ha' := s.aS_nonneg D hn hpd'
  have hcardle : S'.card ≤ S.card := Finset.card_le_card h
  refine ⟨?_, ?_, hschur_ge, hschur_le, ?_, ?_⟩
  · rw [blk₂₂_inv P A hAu h11u, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hschur_pos.ne')]
  · have hpi : 0 < 2 * Real.pi := by positivity
    have L1 : Real.log (2 * Real.pi * s.v bS / n) =
        Real.log (2 * Real.pi) + Real.log (s.v bS) - Real.log n := by
      rw [Real.log_div (by positivity) hn'.ne', Real.log_mul hpi.ne' hvS.ne']
    have L2 : Real.log (2 * Real.pi * s.v b' / n) =
        Real.log (2 * Real.pi) + Real.log (s.v b') - Real.log n := by
      rw [Real.log_div (by positivity) hn'.ne', Real.log_mul hpi.ne' hv'.ne']
    have L3 : Real.log (n / (2 * Real.pi)) = Real.log n - Real.log (2 * Real.pi) :=
      Real.log_div hn'.ne' hpi.ne'
    have L5 : Real.log (s.v bS / s.v b') = Real.log (s.v bS) - Real.log (s.v b') :=
      Real.log_div hvS.ne' hv'.ne'
    have L6 : Real.log ((s.Hk D S' (s.κ D S' b')).det / (s.Hk D S' (s.κ D S bS)).det) =
        Real.log (s.Hk D S' (s.κ D S' b')).det - Real.log (s.Hk D S' (s.κ D S bS)).det :=
      Real.log_div hdet'.ne' hdetk.ne'
    have L7 : Real.log ((1 + s.aS D S' b') / (1 + s.aS D S bS)) =
        Real.log (1 + s.aS D S' b') - Real.log (1 + s.aS D S bS) :=
      Real.log_div (by linarith) (by linarith)
    have L8 : Real.log ((s.Hk D S' (s.κ D S bS)).det * (schur P A).det) =
        Real.log (s.Hk D S' (s.κ D S bS)).det + Real.log (schur P A).det :=
      Real.log_mul hdetk.ne' hschur_pos.ne'
    rw [s.log_Ntilde D hn hbS hpdS, s.log_Ntilde D hn hb' hpd', hdetA, L8, L1, L2, L3, L5, L6, L7,
      Nat.cast_sub hcardle]
    ring
  · have hlog : ((S.card - S'.card : ℕ) : ℝ) * Real.log μ ≤ Real.log (schur P A).det := by
      rw [← hcard, ← Real.log_pow]
      exact Real.log_le_log (pow_pos hμ _) hschur_pow
    linarith
  · have h1 : (1 + s.aS D S' b') / (1 + s.aS D S bS) ≤ 1 + s.aS D S' b' :=
      div_le_self (by linarith) (by linarith)
    have := Real.log_le_log (div_pos (by linarith) (by linarith)) h1
    linarith

end Scales

end BayesEIVR
