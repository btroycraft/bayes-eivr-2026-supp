import BayesEIVR.Criterion
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The data-generating law and its moments

Paper: Section 2, display `eq:data`, the Gram matrix `G = X₀ᵀX₀/(nσ²)` (Appendix B), and the moments
behind `appB:eq:means`.

The latent design `X₀ ∈ ℝ^{n×p}` and the coefficient `β₀ ∈ ℝ^p` are deterministic (`Truth`).
The noise is `(ε, E)` with `ε ∼ N_n(0, I_n)` and the entries of `E ∈ ℝ^{n×p}` independent
standard normals, independent of `ε`; its law `noiseLaw` is the product of standard normal laws.
The data are `Y = X₀β₀ + σε` and `Z = X₀ + τ_z σ E` (`Scales.data`), and
`E₀[f] = ∫ f(Y, Z) d(noiseLaw)` (`Scales.E0`).

The `n + np` noise coordinates are indexed by `NIdx n p = Fin n ⊕ (Fin n × Fin p)`
(`noiseCoord`). They are centred, have unit second moments, are pairwise uncorrelated, and lie
in `L²`. Consequently every affine form `a + ∑ₖ wₖ xₖ` in the coordinates (`aff`) lies in `L²`,
and `E[(a + ∑ wₖ xₖ)(a' + ∑ w'ₖ xₖ)] = a a' + ∑ wₖ w'ₖ` (`integral_aff_mul`). The entries of `Y`
and `Z` are such affine forms (`Y_eq_aff`, `Z_eq_aff`).
-/

open MeasureTheory ProbabilityTheory Matrix

namespace BayesEIVR

/-- The deterministic truth of `eq:data`: the latent design `X₀` and the coefficient vector `β₀`. -/
structure Truth (n p : ℕ) where
  /-- The latent design `X₀ ∈ ℝ^{n×p}`. -/
  X0 : Matrix (Fin n) (Fin p) ℝ
  /-- The true coefficient vector `β₀ ∈ ℝ^p`. -/
  β0 : Fin p → ℝ

namespace Truth

variable {n p : ℕ}

/-- The true support `S₀ = {j : β₀ⱼ ≠ 0}`. -/
noncomputable def supp (θ : Truth n p) : Finset (Fin p) := Finset.univ.filter (θ.β0 · ≠ 0)

lemma β0_eq_zero_of_not_mem (θ : Truth n p) {j : Fin p} (hj : j ∉ θ.supp) : θ.β0 j = 0 := by
  simpa [supp] using hj

/-- The scaled Gram matrix `G = X₀ᵀX₀/(nσ²)` of the latent design. -/
noncomputable def G (s : Scales) (θ : Truth n p) : Matrix (Fin p) (Fin p) ℝ :=
  (1 / (n * s.σ ^ 2)) • (θ.X0ᵀ * θ.X0)

/-- The block `G_{U,V}` of `G`. -/
noncomputable def Gblk (s : Scales) (θ : Truth n p) (U V : Finset (Fin p)) : Matrix U V ℝ :=
  (θ.G s).submatrix Subtype.val Subtype.val

lemma G_transpose (s : Scales) (θ : Truth n p) : (θ.G s)ᵀ = θ.G s := by
  simp [G, transpose_mul]

/-- `xᵀ G x = ‖X₀ x‖²/(nσ²)`. -/
lemma dot_G_eq (s : Scales) (θ : Truth n p) (x : Fin p → ℝ) :
    x ⬝ᵥ (θ.G s *ᵥ x) = sqNorm (θ.X0 *ᵥ x) / (n * s.σ ^ 2) := by
  rw [G, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, transpose_transpose, smul_eq_mul]
  unfold sqNorm dotProduct
  simp only [sq]
  ring

/-- `G ⪰ 0`. -/
lemma dot_G_nonneg (s : Scales) (θ : Truth n p) (x : Fin p → ℝ) : 0 ≤ x ⬝ᵥ (θ.G s *ᵥ x) := by
  rw [dot_G_eq]
  have := s.σ_pos
  exact div_nonneg (sqNorm_nonneg _) (by positivity)

end Truth

/-- The noise `(ε, E)`, with `ε ∈ ℝⁿ` and `E ∈ ℝ^{n×p}`. -/
abbrev Noise (n p : ℕ) := (Fin n → ℝ) × (Fin n → Fin p → ℝ)

/-- The law of the noise: `ε ∼ N_n(0, I_n)`, the entries of `E` independent standard normals,
and `ε` independent of `E` (`eq:data`). -/
noncomputable def noiseLaw (n p : ℕ) : Measure (Noise n p) :=
  (Measure.pi fun _ ↦ gaussianReal 0 1).prod
    (Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1)

instance (n p : ℕ) : IsProbabilityMeasure (noiseLaw n p) := by
  unfold noiseLaw; infer_instance

namespace Scales

variable (s : Scales) {n p : ℕ}

/-- The data `Y = X₀β₀ + σε`, `Z = X₀ + τ_z σ E` of `eq:data`, as a function of the noise. -/
def data (θ : Truth n p) (ω : Noise n p) : Data n p where
  Y i := (θ.X0 *ᵥ θ.β0) i + s.σ * ω.1 i
  Z i j := θ.X0 i j + s.τz * s.σ * ω.2 i j

/-- The expectation `E₀[f(Y, Z)]` under the data-generating law `eq:data`. -/
noncomputable def E0 (θ : Truth n p) (f : Data n p → ℝ) : ℝ :=
  ∫ ω, f (s.data θ ω) ∂noiseLaw n p

end Scales

/-! ### Moments of products of independent coordinates -/

section PiMoments

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]

/-- For coordinates of a product of probability measures,
`∫ f(xᵢ) g(xⱼ) = ∫ f g` if `i = j` and `(∫ f)(∫ g)` otherwise. -/
lemma integral_pi_mul (μ : Measure E) [IsProbabilityMeasure μ] (f g : E → ℝ) (i j : ι) :
    ∫ x, f (x i) * g (x j) ∂Measure.pi (fun _ ↦ μ) =
      if i = j then ∫ y, f y * g y ∂μ else (∫ y, f y ∂μ) * ∫ y, g y ∂μ := by
  set F : ι → E → ℝ := fun k y ↦ (if k = i then f y else 1) * (if k = j then g y else 1)
  have key : ∀ x : ι → E, f (x i) * g (x j) = ∏ k, F k (x k) := by
    intro x
    simp only [F, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [key]
  rw [integral_fintype_prod_eq_prod]
  split_ifs with hij
  · subst hij
    rw [Finset.prod_eq_single i]
    · simp [F]
    · intro k _ hk; simp [F, hk]
    · simp
  · rw [Finset.prod_eq_mul i j hij]
    · simp [F, hij, Ne.symm hij]
    · intro k _ hk; simp [F, hk.1, hk.2]
    · simp
    · simp

lemma integral_pi_eval (μ : Measure E) [IsProbabilityMeasure μ] (f : E → ℝ) (i : ι) :
    ∫ x, f (x i) ∂Measure.pi (fun _ ↦ μ) = ∫ y, f y ∂μ := by
  have := integral_pi_mul μ f (fun _ ↦ 1) i i
  simpa using this

end PiMoments

/-- `E[ξ] = 0` for `ξ ∼ N(0, 1)`. -/
lemma integral_id_std : ∫ x, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal

/-- `E[ξ²] = 1` for `ξ ∼ N(0, 1)`. -/
lemma integral_mul_self_std : ∫ x, x * x ∂gaussianReal 0 1 = 1 := by
  have := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at this
  simpa [integral_id_gaussianReal, sq] using this

/-- Coordinates of `N_m(0, I_m)`: `∫ xᵢ xⱼ = δᵢⱼ`. -/
lemma integral_pi_std_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∫ x, x i * x j ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1) = if i = j then 1 else 0 := by
  have h := integral_pi_mul (gaussianReal 0 1) id id i j
  simp only [id] at h
  rw [h]
  simp [integral_mul_self_std]

/-- Coordinates of `N_m(0, I_m)` are centred. -/
lemma integral_pi_std {ι : Type*} [Fintype ι] (i : ι) :
    ∫ x, x i ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  classical
  have h := integral_pi_eval (gaussianReal 0 1) id i
  simp only [id] at h
  rw [h]
  exact integral_id_std

/-! ### The noise coordinates -/

/-- Index set of the noise coordinates: `inl i` is `εᵢ`, `inr (i, j)` is `E_{ij}`. -/
abbrev NIdx (n p : ℕ) := Fin n ⊕ (Fin n × Fin p)

/-- The noise coordinates `εᵢ` and `E_{ij}`. -/
def noiseCoord {n p : ℕ} : NIdx n p → Noise n p → ℝ
  | .inl i, ω => ω.1 i
  | .inr q, ω => ω.2 q.1 q.2

variable {n p : ℕ}

/-- `E[εᵢ] = 0` and `E[E_{ij}] = 0`. Status: proved. -/
theorem integral_noiseCoord (k : NIdx n p) : ∫ ω, noiseCoord k ω ∂noiseLaw n p = 0 := by
  rcases k with i | ⟨i, j⟩
  · simp only [noiseCoord, noiseLaw]
    rw [integral_fun_fst (fun x : Fin n → ℝ ↦ x i), integral_pi_std]
    simp
  · simp only [noiseCoord, noiseLaw]
    rw [integral_fun_snd (fun y : Fin n → Fin p → ℝ ↦ y i j),
      integral_pi_eval _ (fun z : Fin p → ℝ ↦ z j) i, integral_pi_std]
    simp

/-- `E[εᵢ εₖ] = δᵢₖ`, `E[E_{ij} E_{kl}] = δ_{(i,j),(k,l)}` and `E[εᵢ E_{kl}] = 0`.

Status: proved. -/
theorem integral_noiseCoord_mul (k l : NIdx n p) :
    ∫ ω, noiseCoord k ω * noiseCoord l ω ∂noiseLaw n p = if k = l then 1 else 0 := by
  rcases k with i | ⟨i, j⟩ <;> rcases l with i' | ⟨i', j'⟩
  · simp only [noiseCoord, noiseLaw]
    rw [integral_fun_fst (fun x : Fin n → ℝ ↦ x i * x i'), integral_pi_std_mul]
    simp
  · simp only [noiseCoord, noiseLaw]
    rw [integral_prod_mul (fun x : Fin n → ℝ ↦ x i) (fun y : Fin n → Fin p → ℝ ↦ y i' j'),
      integral_pi_std]
    simp
  · simp only [noiseCoord, noiseLaw]
    conv_lhs => arg 2; ext ω; rw [mul_comm]
    rw [integral_prod_mul (fun x : Fin n → ℝ ↦ x i') (fun y : Fin n → Fin p → ℝ ↦ y i j),
      integral_pi_std]
    simp
  · simp only [noiseCoord, noiseLaw]
    rw [integral_fun_snd (fun y : Fin n → Fin p → ℝ ↦ y i j * y i' j'),
      integral_pi_mul _ (fun z : Fin p → ℝ ↦ z j) (fun z : Fin p → ℝ ↦ z j') i i']
    simp only [integral_pi_std_mul, integral_pi_std, mul_zero]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

/-- Each noise coordinate lies in `L²`. -/
lemma memLp_noiseCoord (k : NIdx n p) : MemLp (noiseCoord k) 2 (noiseLaw n p) := by
  have hg : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
  rcases k with i | ⟨i, j⟩
  · have hm : MeasurePreserving (fun ω : Noise n p ↦ ω.1 i) (noiseLaw n p) (gaussianReal 0 1) :=
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).comp measurePreserving_fst
    exact hg.comp_measurePreserving hm
  · have hm : MeasurePreserving (fun ω : Noise n p ↦ ω.2 i j) (noiseLaw n p) (gaussianReal 0 1) :=
      (measurePreserving_eval (fun _ : Fin p ↦ gaussianReal 0 1) j).comp
        ((measurePreserving_eval (fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)
          i).comp measurePreserving_snd)
    exact hg.comp_measurePreserving hm

/-! ### Affine forms in the noise -/

/-- The affine form `a + ∑ₖ wₖ xₖ` in the noise coordinates. -/
def aff (a : ℝ) (w : NIdx n p → ℝ) (ω : Noise n p) : ℝ := a + ∑ k, w k * noiseCoord k ω

lemma memLp_aff (a : ℝ) (w : NIdx n p → ℝ) : MemLp (aff a w) 2 (noiseLaw n p) := by
  unfold aff
  refine (memLp_const a).add ?_
  have := memLp_finsetSum' (s := Finset.univ)
    (f := fun k ω ↦ w k * noiseCoord k ω) fun k _ ↦ (memLp_noiseCoord k).const_mul (w k)
  convert this using 1
  ext ω; simp

lemma integrable_aff (a : ℝ) (w : NIdx n p → ℝ) : Integrable (aff a w) (noiseLaw n p) :=
  (memLp_aff a w).integrable (by norm_num)

/-- Products of two affine forms are integrable. Status: proved. -/
theorem integrable_aff_mul (a a' : ℝ) (w w' : NIdx n p → ℝ) :
    Integrable (fun ω ↦ aff a w ω * aff a' w' ω) (noiseLaw n p) :=
  (memLp_aff a w).integrable_mul (memLp_aff a' w')

/-- `E[a + ∑ wₖ xₖ] = a`. Status: proved. -/
theorem integral_aff (a : ℝ) (w : NIdx n p → ℝ) : ∫ ω, aff a w ω ∂noiseLaw n p = a := by
  have hI : Integrable (fun ω ↦ ∑ k, w k * noiseCoord k ω) (noiseLaw n p) :=
    integrable_finsetSum _ fun k _ ↦
      ((memLp_noiseCoord k).integrable (by norm_num)).const_mul (w k)
  unfold aff
  rw [integral_add (integrable_const a) hI, integral_finsetSum]
  · simp [integral_const_mul, integral_noiseCoord]
  · intro k _; exact ((memLp_noiseCoord k).integrable (by norm_num)).const_mul (w k)

/-- `E[(a + ∑ wₖ xₖ)(a' + ∑ w'ₖ xₖ)] = a a' + ∑ wₖ w'ₖ`. Status: proved. -/
theorem integral_aff_mul (a a' : ℝ) (w w' : NIdx n p → ℝ) :
    ∫ ω, aff a w ω * aff a' w' ω ∂noiseLaw n p = a * a' + ∑ k, w k * w' k := by
  have hc : ∀ k, Integrable (noiseCoord k) (noiseLaw n p) :=
    fun k ↦ (memLp_noiseCoord k).integrable (by norm_num)
  have hcc : ∀ k l, Integrable (fun ω ↦ noiseCoord k ω * noiseCoord l ω) (noiseLaw n p) :=
    fun k l ↦ (memLp_noiseCoord k).integrable_mul (memLp_noiseCoord l)
  have hpt : ∀ ω, aff a w ω * aff a' w' ω =
      a * a' + ∑ k, (a * w' k + a' * w k) * noiseCoord k ω
        + ∑ k, ∑ l, (w k * w' l) * (noiseCoord k ω * noiseCoord l ω) := by
    intro ω
    simp only [aff, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun k l ↦ w l * noiseCoord l ω * (w' k * noiseCoord k ω))]
    have h1 : ∀ k, a' * w k * noiseCoord k ω = w k * noiseCoord k ω * a' := fun k ↦ by ring
    have h2 : ∀ k, a * w' k * noiseCoord k ω = a * (w' k * noiseCoord k ω) := fun k ↦ by ring
    have h3 : ∀ k l, w l * w' k * (noiseCoord l ω * noiseCoord k ω) =
        w l * noiseCoord l ω * (w' k * noiseCoord k ω) := fun k l ↦ by ring
    simp only [h1, h2, h3]
    ring
  simp_rw [hpt]
  have hI1 : Integrable (fun ω ↦ ∑ k, (a * w' k + a' * w k) * noiseCoord k ω) (noiseLaw n p) :=
    integrable_finsetSum _ fun k _ ↦ (hc k).const_mul _
  have hI2 : Integrable (fun ω ↦ ∑ k, ∑ l, (w k * w' l) * (noiseCoord k ω * noiseCoord l ω))
      (noiseLaw n p) :=
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (hcc k l).const_mul _
  have hI0 : Integrable (fun ω ↦ a * a' + ∑ k, (a * w' k + a' * w k) * noiseCoord k ω)
      (noiseLaw n p) := (integrable_const _).add hI1
  rw [integral_add hI0 hI2, integral_add (integrable_const _) hI1,
    integral_finsetSum _ fun k _ ↦ (hc k).const_mul _,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (hcc k l).const_mul _]
  simp_rw [integral_finsetSum _ fun l _ ↦ (hcc _ l).const_mul _, integral_const_mul,
    integral_noiseCoord, integral_noiseCoord_mul]
  simp

/-! ### The data as affine forms -/

namespace Scales

variable (s : Scales)

/-- `Yᵢ = (X₀β₀)ᵢ + σ εᵢ`. -/
lemma Y_eq_aff (θ : Truth n p) (ω : Noise n p) (i : Fin n) :
    (s.data θ ω).Y i = aff ((θ.X0 *ᵥ θ.β0) i) (Pi.single (.inl i) s.σ) ω := by
  simp only [data, aff]
  rw [Fintype.sum_eq_single (.inl i) (fun k hk ↦ by simp [hk])]
  simp [noiseCoord]

/-- `Z_{ij} = X₀_{ij} + τ_z σ E_{ij}`. -/
lemma Z_eq_aff (θ : Truth n p) (ω : Noise n p) (i : Fin n) (j : Fin p) :
    (s.data θ ω).Z i j = aff (θ.X0 i j) (Pi.single (.inr (i, j)) (s.τz * s.σ)) ω := by
  simp only [data, aff]
  rw [Fintype.sum_eq_single (.inr (i, j)) (fun k hk ↦ by simp [hk])]
  simp [noiseCoord]

/-- `E₀[Yᵢ Z_{kj}] = (X₀β₀)ᵢ X₀_{kj}` (independence of `ε` and `E`). Status: proved. -/
theorem E0_Y_mul_Z (θ : Truth n p) (i k : Fin n) (j : Fin p) :
    s.E0 θ (fun D ↦ D.Y i * D.Z k j) = (θ.X0 *ᵥ θ.β0) i * θ.X0 k j := by
  unfold E0
  simp_rw [Y_eq_aff, Z_eq_aff, integral_aff_mul]
  simp [Pi.single_apply]

/-- `E₀[Z_{ij} Z_{kl}] = X₀_{ij} X₀_{kl} + τ_z² σ² δ_{(i,j),(k,l)}`. Status: proved. -/
theorem E0_Z_mul_Z (θ : Truth n p) (i k : Fin n) (j l : Fin p) :
    s.E0 θ (fun D ↦ D.Z i j * D.Z k l) =
      θ.X0 i j * θ.X0 k l + if i = k ∧ j = l then (s.τz * s.σ) ^ 2 else 0 := by
  unfold E0
  simp_rw [Z_eq_aff, integral_aff_mul]
  congr 1
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := h
    rw [Fintype.sum_eq_single (.inr (i, j)) (fun q hq ↦ by simp [hq])]
    simp [sq]
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hq : q = .inr (i, j)
    · subst hq
      have : (Sum.inr (i, j) : NIdx n p) ≠ .inr (k, l) := by
        intro he; simp only [Sum.inr.injEq, Prod.mk.injEq] at he; exact h he
      simp [this]
    · simp [Pi.single_apply, hq]

end Scales

end BayesEIVR
