import BayesEIVR.AppE.DecompAux3

/-!
# The Gaussian part of the true-model fit: exact laws

Paper: Appendix E, Lemma `appE:lem:decomp`(b) and its proof.

Notation: `μ_G = N(0, (1 + αω‖β⋆‖²) I_n)` is `decLawG` (the product of `n` copies of
`N(0, 1 + αω‖β⋆‖²)`), `μ_Z = N(0, I_{S₀})` is `stdLaw` (the product of standard normals), and
`F = decF` with `FFᵀ = Σ⋆`.

Results.
- `map_decPhi`: the rotated noise `(e⋆, h)` has law `μ_G ⊗ N(0, I)`.
- `map_decT`: for `μ_G`-almost every `g`, `hᵀa(g) ∼ N(0, I_{S₀})`, hence
  `(g, hᵀa(g)) ∼ μ_G ⊗ μ_Z`; and `map_decRed`: `(g, F hᵀa(g)) ∼ μ_G ⊗ F_♯μ_Z`.
- `law_pair` (`appE:lem:decomp`(b), joint form): `(e⋆, 𝐚) ∼ μ_G ⊗ F_♯μ_Z`; `law_eStar`:
  `e⋆ ∼ μ_G`; `law_abold`: `𝐚 ∼ F_♯μ_Z` and `isCentGauss_abold`: `𝐚 ∼ N(0, Σ⋆)`;
  `indep_eStar_abold`: `e⋆` and `𝐚` are independent.
- `law_lin_xiG`, `isCentGauss_xiG`: `ξ^G ∼ N(0, v(β⋆)²Ψ⋆)`; `law_lin_uG`, `isCentGauss_uG`:
  `𝐮^G ∼ N(0, H⁻¹Ψ⋆H⁻¹)`, `H = ∇²E₀[J_{S₀}](β⋆)`.

Departures. `N(0, Σ)` on `ℝ^k` is `IsCentGauss` (every linear functional `tᵀx` has law
`N(0, tᵀΣt)`, which determines the law, `IsCentGauss.ext`); for `𝐚` the law is also given in the
explicit form `F_♯N(0, I)` with `FFᵀ = Σ⋆`. The paper conditions on `e⋆` ("given `e⋆`, `𝐚 ∼
N(0, Σ⋆)`"); here this is a Tonelli argument after the measure-preserving rotation of the noise.
All statements assume `n ≥ 1` (the event `{𝐞 = 0}` is null only then).

Status: proved.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace BayesEIVR

/-- The standard Gaussian law `N(0, I)` on `ℝ^ι`. -/
noncomputable abbrev stdLaw (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ gaussianReal 0 1

namespace Scales

variable (s : Scales) {n p : ℕ} (θ : Truth n p)

/-- `μ_G = N(0, (1 + αω‖β⋆‖²) I_n)`, the law of `e⋆`. -/
noncomputable def decLawG : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 (s.decVar θ).toNNReal

instance : IsProbabilityMeasure (s.decLawG θ) := by unfold decLawG; infer_instance

/-! ### Measurability -/

lemma measurable_decA : Measurable (s.decA θ) := by
  unfold decA
  refine measurable_pi_iff.2 fun i ↦ ?_
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sqNorm]
  fun_prop

lemma measurable_decT :
    Measurable fun x : (Fin n → ℝ) × (Fin n × θ.supp → ℝ) ↦
      (x.1, fun j : θ.supp ↦ ∑ i, s.decA θ x.1 i * x.2 (i, j)) := by
  have hA := s.measurable_decA θ
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun j ↦ ?_)
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact ((measurable_pi_apply i).comp (hA.comp measurable_fst)).mul
    ((measurable_pi_apply (i, j)).comp measurable_snd)

lemma measurable_mulVec {ι : Type*} [Fintype ι] (F : Matrix ι ι ℝ) :
    Measurable (F *ᵥ · : (ι → ℝ) → ι → ℝ) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  simp only [mulVec, dotProduct]
  exact Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).const_mul _

lemma measurable_decRed : Measurable (s.decRed θ) := by
  have h := (measurable_id.prodMap (measurable_mulVec (s.decF θ))).comp (s.measurable_decT θ)
  exact h

lemma measurable_decPsi :
    Measurable fun ω : Noise n p ↦ fun k ↦ ∑ m, s.decW θ k m * noiseCoord m ω :=
  measurable_pi_iff.2 fun k ↦ measurable_lin (s.decW θ k)

lemma measurable_decPhi : Measurable (s.decPhi θ) :=
  (MeasurableEquiv.sumPiEquivProdPi _).measurable.comp (s.measurable_decPsi θ)

lemma measurable_pair : Measurable fun ω : Noise n p ↦ (s.eStar θ ω, s.abold θ ω) := by
  have : (fun ω : Noise n p ↦ (s.eStar θ ω, s.abold θ ω)) = s.decRed θ ∘ s.decPhi θ := by
    funext ω; exact s.pair_eq_decRed θ ω
  rw [this]
  exact (s.measurable_decRed θ).comp (s.measurable_decPhi θ)

lemma measurable_eStar : Measurable (s.eStar θ (n := n) (p := p)) :=
  measurable_fst.comp (s.measurable_pair θ)

lemma measurable_abold : Measurable (s.abold θ (n := n) (p := p)) :=
  measurable_snd.comp (s.measurable_pair θ)

lemma measurable_xiG : Measurable (s.xiG θ (n := n) (p := p)) := by
  have he := s.measurable_eStar θ
  have ha := s.measurable_abold θ
  refine measurable_pi_iff.2 fun j ↦ ?_
  have h1 : Measurable fun ω : Noise n p ↦ decXt θ (s.eStar θ ω) j := by
    have : Measurable fun g : Fin n → ℝ ↦ ∑ i, θ.X0 i j * g i :=
      Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_mul _
    exact this.comp he
  simp only [xiG, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (h1.const_mul _).add (((measurable_pi_apply j).comp ha).const_mul _)

lemma measurable_uG : Measurable (s.uG θ (n := n) (p := p)) := by
  unfold uG
  exact Measurable.const_smul ((measurable_mulVec _).comp (s.measurable_xiG θ))
    (-(s.v (s.betaStar θ))⁻¹ : ℝ)

/-! ### The rotated noise -/

/-- The rotated noise `(e⋆, h)` has law `μ_G ⊗ N(0, I)`.

Status: proved. -/
theorem map_decPhi :
    (noiseLaw n p).map (s.decPhi θ) = (s.decLawG θ).prod (stdLaw (Fin n × θ.supp)) := by
  have h1 := map_orthRows_noise (s.decW θ) (s.decD θ) (s.decW_orth θ)
  have h2 := (measurePreserving_sumPiEquivProdPi
    (fun k : Fin n ⊕ (Fin n × θ.supp) ↦ gaussianReal 0 (s.decD θ k).toNNReal)).map_eq
  have e : s.decPhi θ = (MeasurableEquiv.sumPiEquivProdPi fun _ ↦ ℝ) ∘
      (fun ω : Noise n p ↦ fun k ↦ ∑ m, s.decW θ k m * noiseCoord m ω) := rfl
  rw [e, ← Measure.map_map (MeasurableEquiv.sumPiEquivProdPi _).measurable
    (s.measurable_decPsi θ), h1, h2]
  simp [decD, decLawG, stdLaw]

lemma sqNorm_decA {g : Fin n → ℝ} (hg : g ≠ s.decM θ) : sqNorm (s.decA θ g) = 1 := by
  have hpos : 0 < sqNorm (g - s.decM θ) := by
    rcases (sqNorm_nonneg (g - s.decM θ)).lt_or_eq with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 ((sqNorm_eq_zero_iff _).1 h.symm)) hg
  rw [decA, sqNorm_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- For `g ≠ decM`, `hᵀa(g) ∼ N(0, I_{S₀})` under `h ∼ N(0, I)`. -/
lemma map_decTsnd {g : Fin n → ℝ} (hg : g ≠ s.decM θ) :
    (stdLaw (Fin n × θ.supp)).map (fun h j ↦ ∑ i, s.decA θ g i * h (i, j)) =
      stdLaw θ.supp := by
  classical
  set a := s.decA θ g
  have ha := s.sqNorm_decA θ hg
  set W : θ.supp → Fin n × θ.supp → ℝ := fun j q ↦ if q.2 = j then a q.1 else 0
  have hW : ∀ j j', ∑ q, W j q * W j' q = if j = j' then (1 : ℝ) else 0 := by
    intro j j'
    simp only [W, Fintype.sum_prod_type, mul_ite, ite_mul, mul_zero, zero_mul]
    by_cases h : j = j'
    · subst h
      simp only [ite_true, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← ha, sqNorm]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · simp only [h, ite_false]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j'' _ ↦ ?_
      split_ifs with h1 h2 <;> first | exact absurd (h2.symm.trans h1) h | rfl
  have hform : (fun h : Fin n × θ.supp → ℝ ↦ fun j ↦ ∑ i, a i * h (i, j)) =
      fun h j ↦ ∑ q, W j q * h q := by
    funext h j
    simp only [W, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  rw [hform, map_orthRows_pi W (fun _ ↦ 1) hW]
  simp [stdLaw]

lemma decLawG_singleton (hn : 0 < n) : s.decLawG θ {s.decM θ} = 0 := by
  have hv : (s.decVar θ).toNNReal ≠ 0 := by
    simp [Real.toNNReal_eq_zero, not_le, s.decVar_pos θ]
  have hsub : ({s.decM θ} : Set (Fin n → ℝ)) ⊆ Set.pi Set.univ fun i ↦ {s.decM θ i} := by
    intro x hx; rw [Set.mem_singleton_iff.1 hx]; simp
  refine measure_mono_null hsub ?_
  rw [decLawG, Measure.pi_pi]
  refine Finset.prod_eq_zero (i := ⟨0, hn⟩) (Finset.mem_univ _) ?_
  exact (gaussianReal_absolutelyContinuous 0 hv) (Real.volume_singleton)

/-- `(g, hᵀa(g)) ∼ μ_G ⊗ μ_Z`.

Status: proved. -/
theorem map_decT (hn : 0 < n) :
    ((s.decLawG θ).prod (stdLaw (Fin n × θ.supp))).map
        (fun x ↦ (x.1, fun j : θ.supp ↦ ∑ i, s.decA θ x.1 i * x.2 (i, j))) =
      (s.decLawG θ).prod (stdLaw θ.supp) := by
  symm
  refine Measure.prod_eq fun A B hA hB ↦ ?_
  rw [Measure.map_apply (s.measurable_decT θ) (hA.prod hB),
    Measure.prod_apply ((s.measurable_decT θ) (hA.prod hB))]
  have hae : ∀ᵐ g ∂(s.decLawG θ),
      stdLaw (Fin n × θ.supp) (Prod.mk g ⁻¹'
          ((fun x : (Fin n → ℝ) × (Fin n × θ.supp → ℝ) ↦
            (x.1, fun j : θ.supp ↦ ∑ i, s.decA θ x.1 i * x.2 (i, j))) ⁻¹' A ×ˢ B)) =
        A.indicator (fun _ ↦ stdLaw θ.supp B) g := by
    have hnull : ∀ᵐ g ∂(s.decLawG θ), g ≠ s.decM θ := by
      rw [ae_iff]
      simpa using s.decLawG_singleton θ hn
    filter_upwards [hnull] with g hg
    by_cases hgA : g ∈ A
    · rw [Set.indicator_of_mem hgA]
      have hm : Measurable fun h : Fin n × θ.supp → ℝ ↦ fun j : θ.supp ↦
          ∑ i, s.decA θ g i * h (i, j) :=
        measurable_pi_iff.2 fun j ↦ Finset.measurable_sum _ fun i _ ↦
          (measurable_pi_apply (i, j)).const_mul _
      have e : Prod.mk g ⁻¹' ((fun x : (Fin n → ℝ) × (Fin n × θ.supp → ℝ) ↦
            (x.1, fun j : θ.supp ↦ ∑ i, s.decA θ x.1 i * x.2 (i, j))) ⁻¹' A ×ˢ B) =
          (fun h : Fin n × θ.supp → ℝ ↦ fun j : θ.supp ↦ ∑ i, s.decA θ g i * h (i, j)) ⁻¹' B := by
        ext h; simp [hgA]
      rw [e, ← Measure.map_apply hm hB, s.map_decTsnd θ hg]
    · rw [Set.indicator_of_notMem hgA]
      have e : Prod.mk g ⁻¹' ((fun x : (Fin n → ℝ) × (Fin n × θ.supp → ℝ) ↦
            (x.1, fun j : θ.supp ↦ ∑ i, s.decA θ x.1 i * x.2 (i, j))) ⁻¹' A ×ˢ B) = ∅ := by
        ext h; simp [hgA]
      rw [e, measure_empty]
  rw [lintegral_congr_ae hae, lintegral_indicator_const hA, mul_comm]

/-- `(g, F hᵀa(g)) ∼ μ_G ⊗ F_♯μ_Z`.

Status: proved. -/
theorem map_decRed (hn : 0 < n) :
    ((s.decLawG θ).prod (stdLaw (Fin n × θ.supp))).map (s.decRed θ) =
      (s.decLawG θ).prod ((stdLaw θ.supp).map (s.decF θ *ᵥ ·)) := by
  have e : s.decRed θ = Prod.map id (s.decF θ *ᵥ ·) ∘
      (fun x : (Fin n → ℝ) × (Fin n × θ.supp → ℝ) ↦
        (x.1, fun j : θ.supp ↦ ∑ i, s.decA θ x.1 i * x.2 (i, j))) := rfl
  rw [e, ← Measure.map_map (measurable_id.prodMap (measurable_mulVec _)) (s.measurable_decT θ),
    s.map_decT θ hn, ← Measure.map_prod_map _ _ measurable_id (measurable_mulVec _),
    Measure.map_id]

/-! ### The laws of `appE:lem:decomp`(b) -/

/-- Lemma `appE:lem:decomp`(b), joint form: `(e⋆, 𝐚) ∼ N(0, (1+αω‖β⋆‖²)I_n) ⊗ F_♯N(0, I)`, with
`FFᵀ = Σ⋆` (`decF_mul_transpose`).

Status: proved. -/
theorem law_pair (hn : 0 < n) :
    (noiseLaw n p).map (fun ω ↦ (s.eStar θ ω, s.abold θ ω)) =
      (s.decLawG θ).prod ((stdLaw θ.supp).map (s.decF θ *ᵥ ·)) := by
  have : (fun ω : Noise n p ↦ (s.eStar θ ω, s.abold θ ω)) = s.decRed θ ∘ s.decPhi θ := by
    funext ω; exact s.pair_eq_decRed θ ω
  rw [this, ← Measure.map_map (s.measurable_decRed θ) (s.measurable_decPhi θ), s.map_decPhi θ,
    s.map_decRed θ hn]

/-- Lemma `appE:lem:decomp`(b): `e⋆ ∼ N(0, (1 + αω‖β⋆‖²) I_n)`.

Status: proved. -/
theorem law_eStar (hn : 0 < n) : (noiseLaw n p).map (s.eStar θ) = s.decLawG θ := by
  have h := congrArg (Measure.map Prod.fst) (s.law_pair θ hn)
  rw [Measure.map_map measurable_fst (s.measurable_pair θ), Measure.map_fst_prod,
    measure_univ, one_smul] at h
  exact h

/-- Lemma `appE:lem:decomp`(b): `𝐚 ∼ F_♯N(0, I)`.

Status: proved. -/
theorem law_abold (hn : 0 < n) :
    (noiseLaw n p).map (s.abold θ) = (stdLaw θ.supp).map (s.decF θ *ᵥ ·) := by
  have h := congrArg (Measure.map Prod.snd) (s.law_pair θ hn)
  rw [Measure.map_map measurable_snd (s.measurable_pair θ), Measure.map_snd_prod,
    measure_univ, one_smul] at h
  exact h

/-- Lemma `appE:lem:decomp`(b): `𝐚 ∼ N(0, Σ⋆)`.

Status: proved. -/
theorem isCentGauss_abold (hn : 0 < n) :
    IsCentGauss ((noiseLaw n p).map (s.abold θ)) (s.SigmaStar θ) := by
  rw [s.law_abold θ hn, ← s.decF_mul_transpose θ]
  exact isCentGauss_map_mulVec _

/-- Lemma `appE:lem:decomp`(b): `𝐚` is independent of `e⋆`.

Status: proved. -/
theorem indep_eStar_abold (hn : 0 < n) : IndepFun (s.eStar θ) (s.abold θ) (noiseLaw n p) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (s.measurable_eStar θ).aemeasurable
    (s.measurable_abold θ).aemeasurable, s.law_pair θ hn, s.law_eStar θ hn, s.law_abold θ hn]

/-- `‖X_{0,S₀}y‖²/(nσ²) = yᵀG_{S₀}y`. -/
lemma sqNorm_X0_supp (y : θ.supp → ℝ) :
    sqNorm (θ.X0 *ᵥ extZero y) / (n * s.σ ^ 2) = y ⬝ᵥ (θ.Gblk s θ.supp θ.supp *ᵥ y) := by
  rw [← Truth.dot_G_eq, extZero_dotProduct]
  congr 1
  funext j
  rw [Truth.Gblk, submatrix_mulVec]
  rfl

/-- `yᵀX_{0,S₀}ᵀg = (X_{0,S₀}y)ᵀg`. -/
lemma dot_decXt (y : θ.supp → ℝ) (g : Fin n → ℝ) :
    y ⬝ᵥ decXt θ g = (θ.X0 *ᵥ extZero y) ⬝ᵥ g := by
  have : decXt θ g = restr θ.supp (θ.X0ᵀ *ᵥ g) := by
    funext j; simp [decXt, restr, mulVec, dotProduct, transpose_apply]
  rw [this, ← extZero_dotProduct, dotProduct_mulVec, vecMul_transpose]

/-- The law of a linear functional of `ξ^G`: `yᵀξ^G ∼ N(0, v(β⋆)² yᵀΨ⋆y)` (`appE:lem:decomp`(b)).

Status: proved. -/
theorem law_lin_xiG (hn : 0 < n) (y : θ.supp → ℝ) :
    (noiseLaw n p).map (fun ω ↦ y ⬝ᵥ s.xiG θ ω) =
      gaussianReal 0 (s.v (s.betaStar θ) ^ 2 * (y ⬝ᵥ (s.PsiStar θ *ᵥ y))).toNNReal := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := s.σ_pos
  set f : Fin n → ℝ := (s.α / (√(n : ℝ) * s.σ)) • (θ.X0 *ᵥ extZero y)
  set c : ℝ := s.α * s.τz * √(s.rStar θ)
  set coef : Fin n ⊕ θ.supp → ℝ := Sum.elim f (c • (s.decF θ *ᵥ y))
  set d : Fin n ⊕ θ.supp → ℝ≥0 :=
    Sum.elim (fun _ ↦ (s.decVar θ).toNNReal) (fun _ ↦ (1 : ℝ≥0))
  set L : (Fin n → ℝ) × (θ.supp → ℝ) → ℝ := fun x ↦ ∑ i, f i * x.1 i + c * (y ⬝ᵥ x.2)
  have hL : Measurable L := by
    simp only [L, dotProduct]
    fun_prop
  have hpt : (fun ω ↦ y ⬝ᵥ s.xiG θ ω) = L ∘ fun ω ↦ (s.eStar θ ω, s.abold θ ω) := by
    funext ω
    simp only [L, f, c, Function.comp, xiG, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dot_decXt]
    congr 1
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hpt, ← Measure.map_map hL (s.measurable_pair θ), s.law_pair θ hn,
    ← Measure.map_id (μ := s.decLawG θ), Measure.map_prod_map _ _ measurable_id
      (measurable_mulVec _), Measure.map_map hL (measurable_id.prodMap (measurable_mulVec _))]
  have hprod : (s.decLawG θ).prod (stdLaw θ.supp) =
      (Measure.pi fun k ↦ gaussianReal 0 (d k)).map
        (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ θ.supp ↦ ℝ) := by
    rw [(measurePreserving_sumPiEquivProdPi (fun k ↦ gaussianReal 0 (d k))).map_eq]
    rfl
  rw [hprod, Measure.map_map (hL.comp (measurable_id.prodMap (measurable_mulVec _)))
    (MeasurableEquiv.measurable _)]
  have hcomp : (L ∘ Prod.map id (s.decF θ *ᵥ ·)) ∘
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ θ.supp ↦ ℝ) =
      fun x ↦ ∑ k, coef k * x k := by
    funext x
    simp only [Function.comp, L, coef, Prod.map, id, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
    simp only [MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [dotProduct_mulVec, ← mulVec_transpose, s.decF_transpose θ, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomp, map_lin_pi]
  congr 2
  -- the variance
  have hv : s.v (s.betaStar θ) ≠ 0 := (s.v_pos _).ne'
  have hc0 : 0 ≤ s.decVar θ := (s.decVar_pos θ).le
  simp only [coef, d, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Real.coe_toNNReal _ hc0,
    NNReal.coe_one, mul_one, Pi.smul_apply, smul_eq_mul]
  have hF : ∑ j, (c * (s.decF θ *ᵥ y) j) ^ 2 = c ^ 2 * (y ⬝ᵥ (s.SigmaStar θ *ᵥ y)) := by
    rw [← s.decF_mul_transpose θ, s.decF_transpose θ, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, s.decF_transpose θ, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hf : ∑ i, f i ^ 2 * s.decVar θ =
      s.α ^ 2 * s.decVar θ * (y ⬝ᵥ (θ.Gblk s θ.supp θ.supp *ᵥ y)) := by
    rw [← s.sqNorm_X0_supp θ y, sqNorm, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [f, Pi.smul_apply, smul_eq_mul]
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hn'.le]
    field_simp
  rw [hf, hF, PsiStar_quad]
  have hS : y ⬝ᵥ (s.SigmaStar θ *ᵥ y) = sqNorm y -
      s.α * s.ω / (1 + s.α * s.ω * sqNorm (s.betaStar θ)) * (s.betaStar θ ⬝ᵥ y) ^ 2 := by
    simp only [SigmaStar, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec',
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sqNorm_eq_dot, decVar]
    rw [dotProduct_comm y (s.betaStar θ)]
    ring
  have hcc : c ^ 2 = s.α * s.ω * s.rStar θ := by
    simp only [c]
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_trans zero_le_one (s.one_le_rStar θ hn)),
      ← s.identities.2.1]
  rw [hS, hcc, rStar]
  simp only [decVar]
  field_simp

/-- Lemma `appE:lem:decomp`(b): `ξ^G ∼ N(0, v(β⋆)²Ψ⋆)`.

Status: proved. -/
theorem isCentGauss_xiG (hn : 0 < n) :
    IsCentGauss ((noiseLaw n p).map (s.xiG θ)) (s.v (s.betaStar θ) ^ 2 • s.PsiStar θ) := by
  intro y
  rw [Measure.map_map (by fun_prop) (s.measurable_xiG θ), smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  exact s.law_lin_xiG θ hn y

/-- Lemma `appE:lem:decomp`(b): for every `t`, `tᵀ𝐮^G ∼ N(0, tᵀH⁻¹Ψ⋆H⁻¹t)` with
`H = ∇²E₀[J_{S₀}](β⋆)` (`popHess`); the sandwich `H⁻¹Ψ⋆H⁻¹` is `sandwich`.

Status: proved. -/
theorem law_lin_uG (hn : 0 < n) (t : θ.supp → ℝ) :
    (noiseLaw n p).map (fun ω ↦ t ⬝ᵥ s.uG θ ω) =
      gaussianReal 0 (t ⬝ᵥ (s.sandwich θ *ᵥ t)).toNNReal := by
  set H := s.popHess θ θ.supp (s.betaStar θ)
  have hH : Hᵀ = H := s.popHess_transpose θ θ.supp (s.betaStar θ)
  have hv : s.v (s.betaStar θ) ≠ 0 := (s.v_pos _).ne'
  set y := -(s.v (s.betaStar θ))⁻¹ • (H⁻¹ *ᵥ t)
  have hpt : (fun ω ↦ t ⬝ᵥ s.uG θ ω) = fun ω ↦ y ⬝ᵥ s.xiG θ ω := by
    funext ω
    simp only [uG, y, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    congr 1
    rw [dotProduct_mulVec, ← mulVec_transpose, inv_transpose_of_symm hH]
  rw [hpt, s.law_lin_xiG θ hn y]
  congr 2
  simp only [sandwich]
  rw [quad_conj_inv hH, show H = s.popHess θ θ.supp (s.betaStar θ) from rfl]
  simp only [y, dotProduct_smul, smul_dotProduct, smul_eq_mul, mulVec_smul,
    neg_smul, mulVec_neg, dotProduct_neg, neg_dotProduct]
  field_simp
  rfl

/-- Lemma `appE:lem:decomp`(b): `𝐮^G ∼ N(0, H⁻¹Ψ⋆H⁻¹)`.

Status: proved. -/
theorem isCentGauss_uG (hn : 0 < n) :
    IsCentGauss ((noiseLaw n p).map (s.uG θ)) (s.sandwich θ) := by
  intro t
  rw [Measure.map_map (by fun_prop) (s.measurable_uG θ)]
  exact s.law_lin_uG θ hn t

end Scales

end BayesEIVR
