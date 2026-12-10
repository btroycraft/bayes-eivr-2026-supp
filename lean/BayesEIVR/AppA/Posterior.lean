import BayesEIVR.AppA.Working

/-!
# The exact working posterior

Paper: Appendix A, Lemma `appA:lem:posterior`(c).

The working model `eq:hierarchy` has a Bernoulli(`π_n`) support prior, a slab `N(0, σ²τ_β²)` on each active
coefficient, a latent design with independent `N(0, σ²τ_x²)` entries, `Z = X + τ_z σ E`, and `Y = X_S β_S + σ ε`.
We define the joint density of `(Y, Z)` given `S`, with the latent design and the coefficients integrated out
(`marginal`), and the support posterior by Bayes' formula over a finite class of supports (`bayesPosterior`), and
prove that it is the posterior `∝ e^{-Λ|S|} m_S` of `eq:posterior`.
-/

open MeasureTheory Real

namespace BayesEIVR

lemma integral_gpdf {v : ℝ} (hv : 0 < v) (μ : ℝ) : ∫ x, gpdf μ v x = 1 := by
  unfold gpdf
  rw [integral_const_mul]
  have h1 : ∫ x : ℝ, Real.exp (-(x - μ) ^ 2 / (2 * v)) = Real.sqrt (π / (1 / (2 * v))) := by
    rw [integral_sub_right_eq_self (fun x ↦ Real.exp (-x ^ 2 / (2 * v))) μ]
    rw [← integral_gaussian]
    congr 1; ext x; congr 1; field_simp
  rw [h1, show π / (1 / (2 * v)) = 2 * π * v by field_simp]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'

lemma measure_pi_congr_fintype {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (inst1 inst2 : Fintype ι) (μ : ∀ i, Measure (α i)) :
    @Measure.pi ι α inst1 _ μ = @Measure.pi ι α inst2 _ μ := by
  cases Subsingleton.elim inst1 inst2; rfl

namespace Scales

variable (s : Scales) {n p : ℕ}

/-- One row of the latent design: integrating `X_{i·}` against its prior, the measurement density of `Z_{i·}` and
the regression density of `Y_i` (`appA:lem:posterior`(a)-(b) combined). -/
theorem row_integral (S : Finset (Fin p)) (β : S → ℝ) (z : Fin p → ℝ) (y : ℝ) :
    ∫ x : Fin p → ℝ, (∏ j, gpdf 0 (s.σ ^ 2 * s.τx ^ 2) (x j) * gpdf 0 (s.σ ^ 2 * s.τz ^ 2) (z j - x j))
        * gpdf (∑ j : S, x j * β j) (s.σ ^ 2) y =
      (∏ j, gpdf 0 (s.σ ^ 2 * (s.τx ^ 2 + s.τz ^ 2)) (z j))
        * gpdf (s.α * ∑ j : S, z j * β j) (s.σ ^ 2 * s.v β) y := by
  classical
  have hσ := s.σ_pos; have hω := s.ω_pos
  simp_rw [s.latent_factor, Finset.prod_mul_distrib]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  congr 1
  have hsplit : ∀ f : Fin p → ℝ, ∏ j, f j = (∏ j : S, f j) * ∏ j : {j : Fin p // j ∉ S}, f j := by
    intro f
    rw [← Finset.prod_mul_prod_compl S f, Finset.prod_coe_sort S f]
    congr 1
    exact Finset.prod_subtype Sᶜ (fun x ↦ Finset.mem_compl) f
  have e1 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin p ↦ ℝ) (fun j : Fin p ↦ j ∈ S)
  set E1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin p ↦ ℝ) (fun j : Fin p ↦ j ∈ S)
  have hF : ∀ uw : (S → ℝ) × ({j : Fin p // ¬ j ∈ S} → ℝ),
      (∏ j, gpdf (s.α * z j) (s.ω * s.σ ^ 2) (E1.symm uw j)) * gpdf (∑ j : S, E1.symm uw j * β j) (s.σ ^ 2) y =
        ((∏ j : S, gpdf (s.α * z j) (s.ω * s.σ ^ 2) (uw.1 j)) * gpdf (uw.1 ⬝ᵥ β) (s.σ ^ 2) y) *
          ∏ j : {j : Fin p // ¬ j ∈ S}, gpdf (s.α * z j) (s.ω * s.σ ^ 2) (uw.2 j) := by
    intro uw
    rw [hsplit]
    have h1 : ∀ j : S, E1.symm uw j = uw.1 j := fun j ↦ by
      simp [E1, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, j.2]
    have h2 : ∀ j : {j : Fin p // ¬ j ∈ S}, E1.symm uw j = uw.2 j := fun j ↦ by
      simp [E1, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, j.2]
    simp only [h1, h2, dotProduct]
    ring
  rw [← e1.symm.integral_comp E1.symm.measurableEmbedding, Measure.volume_eq_prod]
  simp_rw [hF]
  rw [integral_prod_mul (fun u : S → ℝ ↦ (∏ j : S, gpdf (s.α * z j) (s.ω * s.σ ^ 2) (u j)) * gpdf (u ⬝ᵥ β) (s.σ ^ 2) y)
    (fun w : {j : Fin p // ¬ j ∈ S} → ℝ ↦ ∏ j : {j : Fin p // ¬ j ∈ S}, gpdf (s.α * z j) (s.ω * s.σ ^ 2) (w j))]
  have hrow : (∫ x : S → ℝ, (∏ j : S, gpdf (s.α * z j) (s.ω * s.σ ^ 2) (x j))
      * gpdf (x ⬝ᵥ β) (s.σ ^ 2) y) = gpdf (s.α * ∑ j : S, z j * β j) (s.σ ^ 2 * s.v β) y :=
    s.latent_row β (fun j : S ↦ z j) y
  rw [integral_fintype_prod_volume_eq_prod (fun (j : {j : Fin p // ¬ j ∈ S}) x ↦ gpdf (s.α * z j) (s.ω * s.σ ^ 2) x)]
  simp only [integral_gpdf (by positivity : (0 : ℝ) < s.ω * s.σ ^ 2), Finset.prod_const_one,
    mul_one]
  convert hrow using 2
  simp only [volume_pi]
  exact measure_pi_congr_fintype _ _ _

/-- The latent design integrated out: for fixed `β_S`, the density of `(Y, Z)` is
`∏_{ij} φ_{σ²(τ_x²+τ_z²)}(Z_{ij}) · ∏_i φ_{σ²v(β)}(Y_i - α Z_{i,S} β_S)` (`appA:lem:posterior`(a)-(b)). -/
theorem latent_integral (S : Finset (Fin p)) (β : S → ℝ) (D : Data n p) :
    ∫ X : Fin n → Fin p → ℝ, ∏ i, ((∏ j, gpdf 0 (s.σ ^ 2 * s.τx ^ 2) (X i j)
        * gpdf 0 (s.σ ^ 2 * s.τz ^ 2) (D.Z i j - X i j)) * gpdf (∑ j : S, X i j * β j) (s.σ ^ 2) (D.Y i)) =
      ∏ i, ((∏ j, gpdf 0 (s.σ ^ 2 * (s.τx ^ 2 + s.τz ^ 2)) (D.Z i j))
        * gpdf (s.α * ∑ j : S, D.Z i j * β j) (s.σ ^ 2 * s.v β) (D.Y i)) := by
  rw [integral_fintype_prod_volume_eq_prod (fun i (x : Fin p → ℝ) ↦
    (∏ j, gpdf 0 (s.σ ^ 2 * s.τx ^ 2) (x j) * gpdf 0 (s.σ ^ 2 * s.τz ^ 2) (D.Z i j - x j))
      * gpdf (∑ j : S, x j * β j) (s.σ ^ 2) (D.Y i))]
  exact Finset.prod_congr rfl fun i _ ↦ s.row_integral S β (D.Z i) (D.Y i)

/-- The working density of `(Y, Z)` given the support `S`, with the latent design `X` and the coefficients `β_S`
integrated out. -/
noncomputable def marginal (D : Data n p) (S : Finset (Fin p)) : ℝ :=
  ∫ β : S → ℝ, (∏ j, gpdf 0 (s.σ ^ 2 * s.τβ ^ 2) (β j)) *
    ∫ X : Fin n → Fin p → ℝ, ∏ i, ((∏ j, gpdf 0 (s.σ ^ 2 * s.τx ^ 2) (X i j)
        * gpdf 0 (s.σ ^ 2 * s.τz ^ 2) (D.Z i j - X i j)) * gpdf (∑ j : S, X i j * β j) (s.σ ^ 2) (D.Y i))

/-- The marginal density of `Z` under the working model; it does not depend on the support. -/
noncomputable def densZ (D : Data n p) : ℝ := ∏ i, ∏ j, gpdf 0 (s.σ ^ 2 * (s.τx ^ 2 + s.τz ^ 2)) (D.Z i j)

/-- `appA:lem:posterior`(c), the integral over the coefficients: the working density of `(Y, Z)` given `S` is
`p(Z) (2πσ²)^{-n/2} (2πσ²τ_β²)^{-|S|/2} m_S`.

Status: proved. -/
theorem marginal_eq (hn : 0 < n) (D : Data n p) (S : Finset (Fin p)) :
    s.marginal D S = s.densZ D * (Real.sqrt (2 * π * s.σ ^ 2))⁻¹ ^ n *
      (Real.sqrt (2 * π * (s.σ ^ 2 * s.τβ ^ 2)))⁻¹ ^ S.card * s.m D S := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold marginal m
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun β ↦ ?_)
  simp only
  rw [s.latent_integral S β D, Finset.prod_mul_distrib]
  have hv := s.v_pos β
  -- the product of the slab densities
  have hslab : ∏ j, gpdf 0 (s.σ ^ 2 * s.τβ ^ 2) (β j) =
      (Real.sqrt (2 * π * (s.σ ^ 2 * s.τβ ^ 2)))⁻¹ ^ S.card *
        Real.exp (-(sqNorm β) / (2 * (s.σ ^ 2 * s.τβ ^ 2))) := by
    simp only [gpdf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, ← Real.exp_sum, sub_zero]
    congr 2
    simp only [sqNorm, neg_div, Finset.sum_neg_distrib, Finset.sum_div]
  -- the product of the response densities
  have hresp : ∏ i, gpdf (s.α * ∑ j : S, D.Z i j * β j) (s.σ ^ 2 * s.v β) (D.Y i) =
      (Real.sqrt (2 * π * s.σ ^ 2))⁻¹ ^ n * Real.exp (-(n / 2 * Real.log (s.v β))) *
        Real.exp (-(sqNorm (s.resid D S β)) / (2 * (s.σ ^ 2 * s.v β))) := by
    simp only [gpdf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.exp_sum]
    have e1 : (Real.sqrt (2 * π * (s.σ ^ 2 * s.v β)))⁻¹ ^ n =
        (Real.sqrt (2 * π * s.σ ^ 2))⁻¹ ^ n * Real.exp (-(n / 2 * Real.log (s.v β))) := by
      rw [← mul_assoc, Real.sqrt_mul (by positivity), mul_inv, mul_pow]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), Real.rpow_def_of_pos hv]
      congr 1; ring
    rw [e1]
    congr 2
    simp only [sqNorm, neg_div, Finset.sum_neg_distrib, Finset.sum_div, resid]
  rw [hslab, hresp]
  unfold densZ J
  have hnJ : -(n * (Real.log (s.v β) / 2 + sqNorm (s.resid D S β) / (2 * n * s.σ ^ 2 * s.v β)
      + sqNorm β / (2 * n * s.σ ^ 2 * s.τβ ^ 2))) =
      -(n / 2 * Real.log (s.v β)) + -(sqNorm (s.resid D S β)) / (2 * (s.σ ^ 2 * s.v β))
        + -(sqNorm β) / (2 * (s.σ ^ 2 * s.τβ ^ 2)) := by
    field_simp; ring
  rw [hnJ, Real.exp_add, Real.exp_add]
  ring

/-- The support prior `Π(S) = π_n^{|S|} (1 - π_n)^{p - |S|}` (independent Bernoulli inclusion). -/
noncomputable def priorS (πn : ℝ) (S : Finset (Fin p)) : ℝ := πn ^ S.card * (1 - πn) ^ (p - S.card)

/-- The support posterior by Bayes' formula over a finite class `𝒞` of supports:
`Π(S ∣ Y, Z) = Π(S) p(Y, Z ∣ S) / ∑_{T ∈ 𝒞} Π(T) p(Y, Z ∣ T)`. -/
noncomputable def bayesPosterior (D : Data n p) (πn : ℝ) (𝒞 : Finset (Finset (Fin p)))
    (S : Finset (Fin p)) : ℝ :=
  if S ∈ 𝒞 then priorS πn S * s.marginal D S / ∑ T ∈ 𝒞, priorS πn T * s.marginal D T else 0

/-- `appA:lem:posterior`(c): `Π(S ∣ Y, Z) ∝ e^{-Λ|S|} m_S` with `Λ = log{(1 - π_n)/π_n} + log(√(2π) σ τ_β)`; that is,
the posterior of the working model given by Bayes' formula is `posterior` of `eq:posterior`.

Status: proved. -/
theorem bayesPosterior_eq (hn : 0 < n) (D : Data n p) {πn : ℝ} (hπ0 : 0 < πn) (hπ1 : πn < 1)
    (𝒞 : Finset (Finset (Fin p))) (S : Finset (Fin p)) :
    s.bayesPosterior D πn 𝒞 S = s.posterior D πn 𝒞 S := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos
  -- `Π(S) p(Y, Z ∣ S) = K · e^{-Λ|S|} m_S` with `K` free of `S`
  set K := (1 - πn) ^ p * s.densZ D * (Real.sqrt (2 * π * s.σ ^ 2))⁻¹ ^ n
  have hkey : ∀ T : Finset (Fin p), priorS πn T * s.marginal D T = K * s.weight D πn T := by
    intro T
    have hcard : T.card ≤ p := by simpa using Finset.card_le_univ T
    rw [s.marginal_eq hn D T, priorS, weight, Λ]
    have h1π : 0 < 1 - πn := by linarith
    have hsq : 0 < Real.sqrt (2 * π) * s.σ * s.τβ := by positivity
    have e1 : Real.exp (-((Real.log ((1 - πn) / πn) + Real.log (Real.sqrt (2 * π) * s.σ * s.τβ))
        * T.card)) = (πn / (1 - πn)) ^ T.card * (Real.sqrt (2 * π) * s.σ * s.τβ)⁻¹ ^ T.card := by
      rw [← Real.log_mul (div_pos h1π hπ0).ne' hsq.ne', Real.exp_neg,
        ← Real.rpow_def_of_pos (by positivity), Real.rpow_natCast, ← inv_pow, ← mul_pow]
      congr 1
      field_simp
    rw [e1]
    have e2 : Real.sqrt (2 * π * (s.σ ^ 2 * s.τβ ^ 2)) = Real.sqrt (2 * π) * s.σ * s.τβ := by
      rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hσ.le, Real.sqrt_sq hτ.le, mul_assoc]
    rw [e2]
    have e3 : (1 - πn) ^ (p - T.card) = (1 - πn) ^ p / (1 - πn) ^ T.card := by
      rw [eq_div_iff (pow_ne_zero _ h1π.ne'), ← pow_add, Nat.sub_add_cancel hcard]
    rw [e3, div_pow]
    simp only [K]
    field_simp
  unfold bayesPosterior posterior
  split_ifs with hS
  · simp_rw [hkey]
    rw [← Finset.mul_sum, mul_div_mul_left _ _]
    have : 0 < K := by
      have : 0 < s.densZ D := Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦
        gpdf_pos (by have := s.denom_pos; positivity) _ _
      have h1π : 0 < 1 - πn := by linarith
      positivity
    exact this.ne'
  · rfl

end Scales

end BayesEIVR
