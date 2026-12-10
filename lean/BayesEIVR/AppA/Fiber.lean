import BayesEIVR.AppA.Expansion

/-!
# Nested slices and the fiber identity

Paper: Appendix A, Lemma `appA:lem:fiber` (Nested slices and the fiber identity) and Lemma `appA:lem:compare`
(Comparison identity), display `appA:eq:compare`.

For `S' ⊆ S` a coefficient vector on `S` is split as `b = (b', d)`, with `b'` on `S'` and `d` on the remaining
coordinates `D = S \ S'`. We index `D` by the subtype `{j : S // j ∉ S'}`. The map `join` reassembles `b` from
`(b', d)`, and `pad b' = join b' 0` pads with zeros. Lebesgue measure on `S → ℝ` is the product of the measures
on the two blocks, so integrals split by Fubini–Tonelli.
-/

open MeasureTheory Matrix

namespace BayesEIVR

variable {p : ℕ} {S' S : Finset (Fin p)}

/-- The coordinates of `S` lying in `S'`, identified with `S'`. -/
def restrictEquiv (h : S' ⊆ S) : {j : S // (j : Fin p) ∈ S'} ≃ S' where
  toFun j := ⟨j.1.1, j.2⟩
  invFun i := ⟨⟨i.1, h i.2⟩, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The block `D = S \ S'`, as a type. -/
abbrev Blk (S' S : Finset (Fin p)) := {j : S // (j : Fin p) ∉ S'}

/-- Reassemble `b = (b', d)` on `S` from `b'` on `S'` and `d` on `D = S \ S'`. -/
def join (b' : S' → ℝ) (d : Blk S' S → ℝ) : S → ℝ :=
  fun j ↦ if hj : (j : Fin p) ∈ S' then b' ⟨j, hj⟩ else d ⟨j, hj⟩

/-- Padding with zeros: `pad b' = (b', 0_D)`. -/
def pad (S : Finset (Fin p)) (b' : S' → ℝ) : S → ℝ := join b' 0

/-- The extension of `b'` by zero to all of `Fin p`. -/
def extZero (b' : S' → ℝ) : Fin p → ℝ := fun x ↦ if hx : x ∈ S' then b' ⟨x, hx⟩ else 0

lemma pad_apply (b' : S' → ℝ) (j : S) : pad S b' j = extZero b' j := by
  unfold pad join extZero
  split_ifs <;> rfl

/-- `∑_{j ∈ S} f(j) (b', 0)_j = ∑_{j ∈ S'} f(j) b'_j` for `S' ⊆ S`. -/
lemma sum_pad (h : S' ⊆ S) (f : Fin p → ℝ) (b' : S' → ℝ) :
    ∑ j : S, f j * pad S b' j = ∑ j : S', f j * b' j := by
  simp only [pad_apply]
  rw [Finset.sum_coe_sort S (fun x ↦ f x * extZero b' x),
    ← Finset.sum_subset h (fun x _ hx ↦ by simp [extZero, hx]),
    ← Finset.sum_coe_sort S' (fun x ↦ f x * extZero b' x)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [extZero, j.2]

lemma sqNorm_pad (h : S' ⊆ S) (b' : S' → ℝ) : sqNorm (pad S b') = sqNorm b' := by
  unfold sqNorm
  have := sum_pad h (fun x ↦ extZero b' x) b'
  simp only [pad_apply] at this ⊢
  convert this using 1
  · exact Finset.sum_congr rfl fun j _ ↦ by ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [extZero, j.2, sq]

namespace Scales

variable (s : Scales) {n : ℕ} (D : Data n p)

lemma resid_pad (h : S' ⊆ S) (b' : S' → ℝ) : s.resid D S (pad S b') = s.resid D S' b' := by
  ext i
  simp only [resid]
  rw [sum_pad h (fun j ↦ D.Z i j) b']

lemma v_pad (h : S' ⊆ S) (b' : S' → ℝ) : s.v (pad S b') = s.v b' := by
  simp only [v, sqNorm_pad h]

/-- `appA:lem:fiber`(a): `J_S(b', 0_D) = J_{S'}(b')`.

Status: proved. -/
theorem J_pad (h : S' ⊆ S) (b' : S' → ℝ) : s.J D S (pad S b') = s.J D S' b' := by
  simp only [J, v_pad s h, resid_pad s D h, sqNorm_pad h]

/-- `appA:lem:fiber`(a): `inf J_S ≤ inf J_{S'}`.

Status: proved. -/
theorem minJ_le (h : S' ⊆ S) : s.minJ D S ≤ s.minJ D S' := by
  have hbdd : BddBelow (Set.range (s.J D S)) := ⟨0, by rintro _ ⟨b, rfl⟩; exact s.J_nonneg D S b⟩
  refine le_ciInf fun b' ↦ ?_
  rw [← s.J_pad D h b']
  exact ciInf_le hbdd _

lemma integrable_exp_neg_J (hn : 0 < n) (S : Finset (Fin p)) :
    Integrable fun b : S → ℝ ↦ Real.exp (-(n * s.J D S b)) := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos
  set c : ℝ := 1 / (2 * s.σ ^ 2 * s.τβ ^ 2) with hc_def
  have hc : 0 < c := by positivity
  have hg := integrable_exp_neg_mul_sqNorm (ι := S) hc
  refine hg.mono' (s.measurable_exp_neg_J D S).aestronglyMeasurable (ae_of_all _ fun b ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have := s.sqNorm_div_le_n_mul_J D S hn b
  have : -c * sqNorm b = -(sqNorm b / (2 * s.σ ^ 2 * s.τβ ^ 2)) := by rw [hc_def]; ring
  linarith

end Scales

/-- Fubini–Tonelli for the split `b = (b', d)`: for integrable `f` on `S → ℝ`,
`∫ f(b) db = ∫ (∫ f(b', d) dd) db'`. -/
theorem integral_split (h : S' ⊆ S) {f : (S → ℝ) → ℝ} (hf : Integrable f) :
    ∫ b, f b = ∫ b' : S' → ℝ, ∫ d : Blk S' S → ℝ, f (join b' d) := by
  classical
  set p' : S → Prop := fun j ↦ (j : Fin p) ∈ S'
  have e1 := volume_preserving_piEquivPiSubtypeProd (fun _ : S ↦ ℝ) p'
  have e2 := volume_measurePreserving_piCongrLeft (fun _ : S' ↦ ℝ) (restrictEquiv h)
  set E1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S ↦ ℝ) p'
  set E2 := MeasurableEquiv.piCongrLeft (fun _ : S' ↦ ℝ) (restrictEquiv h)
  have hjoin : ∀ b' d, E1.symm (E2.symm b', d) = join b' d := by
    intro b' d
    funext j
    simp only [E1, E2, join, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    split_ifs with hj
    · simp only [MeasurableEquiv.piCongrLeft, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
        Equiv.piCongrLeft_symm_apply]
      rfl
    · rfl
  -- transfer through `E1`
  have step1 : ∫ b, f b = ∫ x : ({j : S // p' j} → ℝ) × (Blk S' S → ℝ), f (E1.symm x) := by
    rw [← e1.symm.integral_comp E1.symm.measurableEmbedding]
  have hint : Integrable (fun x : ({j : S // p' j} → ℝ) × (Blk S' S → ℝ) ↦ f (E1.symm x))
      (volume.prod volume) := by
    have := e1.symm
    exact (this.integrable_comp_emb E1.symm.measurableEmbedding).mpr hf
  rw [step1, show (volume : Measure (({j : S // p' j} → ℝ) × (Blk S' S → ℝ)))
    = volume.prod volume from rfl, integral_prod _ hint]
  -- transfer the outer variable through `E2`
  rw [← e2.symm.integral_comp E2.symm.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun b' ↦ ?_)
  simp only [hjoin]

namespace Scales

variable (s : Scales) {n : ℕ} (D : Data n p)

/-- `appA:lem:fiber`(b), the fiber identity in unnormalized form:
`m_S = ∫ e^{-n J_{S'}(b')} {∫ exp(-n[J_S(b', d) - J_{S'}(b')]) dd} db'`; dividing by `m_{S'} ∈ (0, ∞)` gives
`m_S/m_{S'} = E_{Π_{S'}}[∫ exp(-n[J_S(b', d) - J_{S'}(b')]) dd]`.

Status: proved. -/
theorem fiber (hn : 0 < n) (h : S' ⊆ S) :
    s.m D S = ∫ b' : S' → ℝ, Real.exp (-(n * s.J D S' b')) *
      ∫ d : Blk S' S → ℝ, Real.exp (-(n * (s.J D S (join b' d) - s.J D S' b'))) := by
  unfold m
  rw [integral_split h (s.integrable_exp_neg_J D hn S)]
  refine integral_congr_ae (ae_of_all _ fun b' ↦ ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun d ↦ ?_)
  simp only
  rw [← Real.exp_add]
  congr 1
  ring

/-- `appA:lem:fiber`(b), normalized form: `m_S / m_{S'} = E_{Π_{S'}}[∫ exp(-n[J_S(b',d) - J_{S'}(b')]) dd]`,
where `Π_{S'}(db') = e^{-n J_{S'}(b')} db' / m_{S'}`.

Status: proved. -/
theorem fiber_ratio (hn : 0 < n) (h : S' ⊆ S) :
    s.m D S / s.m D S' = ∫ b' : S' → ℝ, (Real.exp (-(n * s.J D S' b')) / s.m D S') *
      ∫ d : Blk S' S → ℝ, Real.exp (-(n * (s.J D S (join b' d) - s.J D S' b'))) := by
  rw [s.fiber D hn h, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun b' ↦ ?_)
  simp only
  ring

/-- `appA:lem:compare`, display `appA:eq:compare`: for any two supports, either possibly empty,
`log Π(S)/Π(S') = (|S'| - |S|)Λ - n(min J_S - min J_{S'}) + log(e^{n min J_S} m_S) - log(e^{n min J_{S'}} m_{S'})`.

Status: proved. -/
theorem compare (hn : 0 < n) (πn : ℝ) {𝒞 : Finset (Finset (Fin p))} {S T : Finset (Fin p)}
    (hS : S ∈ 𝒞) (hT : T ∈ 𝒞) :
    Real.log (s.posterior D πn 𝒞 S / s.posterior D πn 𝒞 T) =
      ((T.card : ℝ) - S.card) * s.Λ πn - n * (s.minJ D S - s.minJ D T)
        + Real.log (Real.exp (n * s.minJ D S) * s.m D S)
        - Real.log (Real.exp (n * s.minJ D T) * s.m D T) := by
  have hmS := (s.m_pos_and_le D S hn).1
  have hmT := (s.m_pos_and_le D T hn).1
  rw [s.posterior_odds D hn πn hS hT, Real.log_mul (Real.exp_pos _).ne'
    (div_pos hmS hmT).ne', Real.log_exp, Real.log_div hmS.ne' hmT.ne',
    Real.log_mul (Real.exp_pos _).ne' hmS.ne', Real.log_mul (Real.exp_pos _).ne' hmT.ne',
    Real.log_exp, Real.log_exp]
  ring

end Scales

end BayesEIVR
