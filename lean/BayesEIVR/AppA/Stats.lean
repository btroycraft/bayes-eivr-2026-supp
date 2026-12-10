import BayesEIVR.Criterion

/-!
# Statistics of the criterion, and its derivatives along lines

Paper: Appendix A, displays `appA:eq:stats` and `appA:eq:kappa`; Lemma `appA:lem:expansion`(i) (gradient) and
Lemma `appA:lem:hess`(i) (Hessian, display `appA:eq:hessgen`).

For a support `S` the statistics are `g_S = α Z_Sᵀ Y / (n σ²)`, `H_S = α² Z_Sᵀ Z_S / (n σ²)` and
`r_S(b) = ‖Y - α Z_S b‖² / (n σ²)`, and `κ_S(b) = ω (1 - r_S(b) / v(b)) + v(b) / (n σ² τ_β²)`.

Derivatives are taken along lines: for `b, h` the function `u ↦ J_S(b + u h)` is a real function of one
variable. The gradient and the Hessian are the explicit vector and matrix of the paper; we prove that they give the
first and second derivatives along every line. (A function on `S → ℝ` is smooth, and its Fréchet derivatives are
determined by these directional derivatives; the paper uses them only through directional derivatives, Taylor's
formula along segments, and the matrix of second derivatives.)
-/

open Matrix

namespace BayesEIVR

section Euclid

variable {ι : Type*} [Fintype ι]

lemma sqNorm_eq_dot (b : ι → ℝ) : sqNorm b = b ⬝ᵥ b := by
  unfold sqNorm dotProduct; congr 1; ext i; ring

lemma sqNorm_add_smul (b h : ι → ℝ) (u : ℝ) :
    sqNorm (b + u • h) = sqNorm b + 2 * u * (b ⬝ᵥ h) + u ^ 2 * sqNorm h := by
  simp only [sqNorm_eq_dot, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm h b]
  ring

lemma sqNorm_sub (b c : ι → ℝ) :
    sqNorm (b - c) = sqNorm b - 2 * (b ⬝ᵥ c) + sqNorm c := by
  simp only [sqNorm_eq_dot, sub_dotProduct, dotProduct_sub, dotProduct_comm c b]
  ring

lemma sqNorm_smul (u : ℝ) (b : ι → ℝ) : sqNorm (u • b) = u ^ 2 * sqNorm b := by
  simp only [sqNorm_eq_dot, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

lemma sqNorm_eq_zero_iff (b : ι → ℝ) : sqNorm b = 0 ↔ b = 0 := by
  unfold sqNorm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (b i))]
  simp [funext_iff]

end Euclid

namespace Data

variable {n p : ℕ} (D : Data n p) (S : Finset (Fin p))

/-- The columns `Z_S` of the observed design. -/
def ZS : Matrix (Fin n) S ℝ := fun i j ↦ D.Z i j

end Data

namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p) (S : Finset (Fin p))

/-- `g_S = α Z_Sᵀ Y / (n σ²)` (`appA:eq:stats`). -/
noncomputable def g : S → ℝ := (s.α / (n * s.σ ^ 2)) • ((D.ZS S)ᵀ *ᵥ D.Y)

/-- `H_S = α² Z_Sᵀ Z_S / (n σ²)` (`appA:eq:stats`). -/
noncomputable def H : Matrix S S ℝ := (s.α ^ 2 / (n * s.σ ^ 2)) • ((D.ZS S)ᵀ * D.ZS S)

/-- `r_S(b) = ‖Y - α Z_S b‖² / (n σ²)` (`appA:eq:stats`). -/
noncomputable def r (b : S → ℝ) : ℝ := sqNorm (s.resid D S b) / (n * s.σ ^ 2)

/-- `κ_S(b) = ω (1 - r_S(b) / v(b)) + v(b) / (n σ² τ_β²)` (`appA:eq:kappa`). -/
noncomputable def κ (b : S → ℝ) : ℝ :=
  s.ω * (1 - s.r D S b / s.v b) + s.v b / (n * s.σ ^ 2 * s.τβ ^ 2)

/-- The gradient `∇J_S(b) = ({H_S + κ_S(b) I} b - g_S) / v(b)` (`appA:lem:expansion`(i)). -/
noncomputable def grad (b : S → ℝ) : S → ℝ :=
  (s.v b)⁻¹ • (s.H D S *ᵥ b - s.g D S + s.κ D S b • b)

/-- The Hessian matrix of `appA:eq:hessgen`, with `w = H_S b - g_S`:
`(H_S + κ I)/v - (2ω/v²)(b wᵀ + w bᵀ) + (2ω²/v²)(2r/v - 1) b bᵀ`. -/
noncomputable def hess (b : S → ℝ) : Matrix S S ℝ :=
  (s.v b)⁻¹ • (s.H D S + s.κ D S b • (1 : Matrix S S ℝ))
    - (2 * s.ω / s.v b ^ 2) • (vecMulVec b (s.H D S *ᵥ b - s.g D S)
        + vecMulVec (s.H D S *ᵥ b - s.g D S) b)
    + (2 * s.ω ^ 2 / s.v b ^ 2 * (2 * s.r D S b / s.v b - 1)) • vecMulVec b b

lemma resid_eq (b : S → ℝ) : s.resid D S b = D.Y - s.α • (D.ZS S *ᵥ b) := by
  ext i; simp [resid, Data.ZS, mulVec, dotProduct]

lemma H_transpose : (s.H D S)ᵀ = s.H D S := by
  simp [H, transpose_mul]

lemma dot_H_comm (b h : S → ℝ) : b ⬝ᵥ (s.H D S *ᵥ h) = h ⬝ᵥ (s.H D S *ᵥ b) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, H_transpose, dotProduct_comm]

lemma dot_H_comm' (b h : S → ℝ) : b ⬝ᵥ (s.H D S *ᵥ h) = (s.H D S *ᵥ b) ⬝ᵥ h := by
  rw [dot_H_comm, dotProduct_comm]

lemma dot_H_eq (b : S → ℝ) :
    b ⬝ᵥ (s.H D S *ᵥ b) = s.α ^ 2 / (n * s.σ ^ 2) * sqNorm (D.ZS S *ᵥ b) := by
  rw [H, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, transpose_transpose, sqNorm_eq_dot, smul_eq_mul]

lemma dot_H_nonneg (b : S → ℝ) : 0 ≤ b ⬝ᵥ (s.H D S *ᵥ b) := by
  rw [dot_H_eq]
  have := s.σ_pos
  exact mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (sqNorm_nonneg _)

/-- `r_S(b) = ‖Y‖²/(nσ²) - 2 g_Sᵀ b + bᵀ H_S b` (`appA:eq:stats`). -/
lemma r_eq (b : S → ℝ) :
    s.r D S b = sqNorm D.Y / (n * s.σ ^ 2) - 2 * (s.g D S ⬝ᵥ b) + b ⬝ᵥ (s.H D S *ᵥ b) := by
  have hYZ : D.Y ⬝ᵥ (D.ZS S *ᵥ b) = ((D.ZS S)ᵀ *ᵥ D.Y) ⬝ᵥ b := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  rw [r, resid_eq, sqNorm_sub, sqNorm_smul, dot_H_eq, g, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, hYZ]
  ring

lemma r_nonneg (b : S → ℝ) : 0 ≤ s.r D S b := by
  have := s.σ_pos
  exact div_nonneg (sqNorm_nonneg _) (by positivity)

/-- The criterion in terms of the statistics: `J_S(b) = ½ log v(b) + r_S(b)/(2 v(b)) + ‖b‖²/(2nσ²τ_β²)`. -/
lemma J_eq (b : S → ℝ) :
    s.J D S b = Real.log (s.v b) / 2 + s.r D S b / (2 * s.v b)
      + sqNorm b / (2 * n * s.σ ^ 2 * s.τβ ^ 2) := by
  rw [J, r, div_div]; congr 2; ring

/-- `‖b‖² = (v(b) - 1)/ω`. -/
lemma sqNorm_eq_v (b : S → ℝ) : sqNorm b = (s.v b - 1) / s.ω := by
  have := s.ω_pos.ne'
  rw [v]; field_simp; ring

/-! ### Values along a line -/

lemma v_line (b h : S → ℝ) (u : ℝ) :
    s.v (b + u • h) = s.v b + 2 * s.ω * u * (b ⬝ᵥ h) + s.ω * u ^ 2 * sqNorm h := by
  simp only [v, sqNorm_add_smul]; ring

lemma r_line (b h : S → ℝ) (u : ℝ) :
    s.r D S (b + u • h) = s.r D S b + 2 * u * ((s.H D S *ᵥ b - s.g D S) ⬝ᵥ h)
      + u ^ 2 * (h ⬝ᵥ (s.H D S *ᵥ h)) := by
  simp only [r_eq, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, sub_dotProduct]
  rw [dot_H_comm' s D S b h, dotProduct_comm h (s.H D S *ᵥ b), dotProduct_comm (s.g D S) h]
  ring

/-- `J_S` along the line `u ↦ b + u h`, in terms of the three quadratics `v`, `r` and `‖·‖²`. -/
lemma J_line (b h : S → ℝ) (u : ℝ) :
    s.J D S (b + u • h) =
      Real.log (s.v b + 2 * s.ω * u * (b ⬝ᵥ h) + s.ω * u ^ 2 * sqNorm h) / 2
      + (s.r D S b + 2 * u * ((s.H D S *ᵥ b - s.g D S) ⬝ᵥ h) + u ^ 2 * (h ⬝ᵥ (s.H D S *ᵥ h)))
        / (2 * (s.v b + 2 * s.ω * u * (b ⬝ᵥ h) + s.ω * u ^ 2 * sqNorm h))
      + (sqNorm b + 2 * u * (b ⬝ᵥ h) + u ^ 2 * sqNorm h) / (2 * n * s.σ ^ 2 * s.τβ ^ 2) := by
  rw [J_eq, v_line, r_line, sqNorm_add_smul]

/-! ### First derivative -/

lemma grad_dot (b h : S → ℝ) :
    s.grad D S b ⬝ᵥ h =
      ((s.H D S *ᵥ b - s.g D S) ⬝ᵥ h + s.κ D S b * (b ⬝ᵥ h)) / s.v b := by
  simp only [grad, smul_dotProduct, add_dotProduct, smul_eq_mul]
  rw [div_eq_inv_mul]

/-- `appA:lem:expansion`(i), derivative form: along every line the derivative of `J_S` is `∇J_S(b)ᵀ h`, with
`v(b) ∇J_S(b) = {H_S + κ_S(b) I} b - g_S`.

Status: proved. -/
theorem hasDerivAt_J_line_zero (hn : 0 < n) (b h : S → ℝ) :
    HasDerivAt (fun u : ℝ ↦ s.J D S (b + u • h)) (s.grad D S b ⬝ᵥ h) 0 := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos b
  set w := (s.H D S *ᵥ b - s.g D S) ⬝ᵥ h
  set c := b ⬝ᵥ h
  set q := h ⬝ᵥ (s.H D S *ᵥ h)
  set m := sqNorm h
  set N := 2 * (n : ℝ) * s.σ ^ 2 * s.τβ ^ 2
  have hfun : (fun u : ℝ ↦ s.J D S (b + u • h)) = fun u ↦
      Real.log (s.v b + 2 * s.ω * u * c + s.ω * u ^ 2 * m) / 2
      + (s.r D S b + 2 * u * w + u ^ 2 * q) / (2 * (s.v b + 2 * s.ω * u * c + s.ω * u ^ 2 * m))
      + (sqNorm b + 2 * u * c + u ^ 2 * m) / N := by
    funext u; exact s.J_line D S b h u
  rw [show (fun u : ℝ ↦ s.J D S (b + u • h)) = _ from hfun]
  have hP : HasDerivAt (fun u : ℝ ↦ s.v b + 2 * s.ω * u * c + s.ω * u ^ 2 * m)
      (2 * s.ω * c) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * s.ω * c)).add
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (s.ω * m)))
    convert (this.const_add (s.v b)) using 1
    · funext u; simp; ring
    · simp
  have hR : HasDerivAt (fun u : ℝ ↦ s.r D S b + 2 * u * w + u ^ 2 * q) (2 * w) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * w)).add
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul q))
    convert (this.const_add (s.r D S b)) using 1
    · funext u; simp; ring
    · simp
  have hQ : HasDerivAt (fun u : ℝ ↦ sqNorm b + 2 * u * c + u ^ 2 * m) (2 * c) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * c)).add
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul m))
    convert (this.const_add (sqNorm b)) using 1
    · funext u; simp; ring
    · simp
  have hP0 : s.v b + 2 * s.ω * 0 * c + s.ω * 0 ^ 2 * m = s.v b := by ring
  have h1 := (hP.log (by rw [hP0]; exact hv.ne')).div_const 2
  have h2 := hR.div (hP.const_mul 2) (by rw [hP0]; positivity)
  have h3 := hQ.div_const N
  convert (h1.add h2).add h3 using 1
  simp only [grad_dot, κ, w, c, q, m, N, mul_zero, zero_mul, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  field_simp
  ring

/-- `appA:lem:expansion`(i): the derivative of `J_S` along a line at every point.

Status: proved. -/
theorem hasDerivAt_J_line (hn : 0 < n) (b h : S → ℝ) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ s.J D S (b + t • h)) (s.grad D S (b + u • h) ⬝ᵥ h) u := by
  have h0 := s.hasDerivAt_J_line_zero D S hn (b + u • h) h
  have := HasDerivAt.comp_sub_const u u (by simpa using h0)
  convert this using 1
  funext t
  simp only [sub_smul, add_assoc, add_sub_cancel]

/-- The first derivative along a line, as a function of the line parameter. -/
lemma grad_line_dot (b h : S → ℝ) (u : ℝ) :
    s.grad D S (b + u • h) ⬝ᵥ h =
      (((s.H D S *ᵥ b - s.g D S) ⬝ᵥ h + u * (h ⬝ᵥ (s.H D S *ᵥ h)))
        + (s.ω * (1 - (s.r D S b + 2 * u * ((s.H D S *ᵥ b - s.g D S) ⬝ᵥ h)
              + u ^ 2 * (h ⬝ᵥ (s.H D S *ᵥ h)))
            / (s.v b + 2 * s.ω * u * (b ⬝ᵥ h) + s.ω * u ^ 2 * sqNorm h))
          + (s.v b + 2 * s.ω * u * (b ⬝ᵥ h) + s.ω * u ^ 2 * sqNorm h)
            / (n * s.σ ^ 2 * s.τβ ^ 2))
          * (b ⬝ᵥ h + u * sqNorm h))
        / (s.v b + 2 * s.ω * u * (b ⬝ᵥ h) + s.ω * u ^ 2 * sqNorm h) := by
  rw [grad_dot, κ, v_line, r_line]
  congr 2
  · simp only [mulVec_add, mulVec_smul, add_sub_right_comm, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    rw [dotProduct_comm (s.H D S *ᵥ h) h]
  · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, sqNorm_eq_dot]

/-! ### Second derivative -/

lemma dot_vecMulVec (x y h : S → ℝ) : h ⬝ᵥ (vecMulVec x y *ᵥ h) = (h ⬝ᵥ x) * (y ⬝ᵥ h) := by
  simp only [dotProduct, mulVec, vecMulVec, of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma hess_quad (b h : S → ℝ) :
    h ⬝ᵥ (s.hess D S b *ᵥ h) =
      (h ⬝ᵥ (s.H D S *ᵥ h) + s.κ D S b * sqNorm h) / s.v b
        - 4 * s.ω / s.v b ^ 2 * (b ⬝ᵥ h) * ((s.H D S *ᵥ b - s.g D S) ⬝ᵥ h)
        + 2 * s.ω ^ 2 / s.v b ^ 2 * (2 * s.r D S b / s.v b - 1) * (b ⬝ᵥ h) ^ 2 := by
  simp only [hess, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_eq_mul, dot_vecMulVec, sqNorm_eq_dot]
  rw [dotProduct_comm h b, dotProduct_comm h (s.H D S *ᵥ b), dotProduct_comm h (s.g D S)]
  field_simp
  ring

/-- `appA:lem:hess`(i), display `appA:eq:hessgen`: along every line the second derivative of `J_S` at `b` is
`hᵀ ∇²J_S(b) h` with the matrix `hess`.

Status: proved. -/
theorem hasDerivAt_grad_line_zero (hn : 0 < n) (b h : S → ℝ) :
    HasDerivAt (fun u : ℝ ↦ s.grad D S (b + u • h) ⬝ᵥ h) (h ⬝ᵥ (s.hess D S b *ᵥ h)) 0 := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos b
  set w := (s.H D S *ᵥ b - s.g D S) ⬝ᵥ h
  set c := b ⬝ᵥ h
  set q := h ⬝ᵥ (s.H D S *ᵥ h)
  set m := sqNorm h
  set N := (n : ℝ) * s.σ ^ 2 * s.τβ ^ 2
  have hfun : (fun u : ℝ ↦ s.grad D S (b + u • h) ⬝ᵥ h) = fun u ↦
      ((w + u * q) + (s.ω * (1 - (s.r D S b + 2 * u * w + u ^ 2 * q)
            / (s.v b + 2 * s.ω * u * c + s.ω * u ^ 2 * m))
          + (s.v b + 2 * s.ω * u * c + s.ω * u ^ 2 * m) / N) * (c + u * m))
        / (s.v b + 2 * s.ω * u * c + s.ω * u ^ 2 * m) := by
    funext u; exact s.grad_line_dot D S b h u
  rw [show (fun u : ℝ ↦ s.grad D S (b + u • h) ⬝ᵥ h) = _ from hfun]
  have hP : HasDerivAt (fun u : ℝ ↦ s.v b + 2 * s.ω * u * c + s.ω * u ^ 2 * m)
      (2 * s.ω * c) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * s.ω * c)).add
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (s.ω * m)))
    convert (this.const_add (s.v b)) using 1
    · funext u; simp; ring
    · simp
  have hR : HasDerivAt (fun u : ℝ ↦ s.r D S b + 2 * u * w + u ^ 2 * q) (2 * w) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * w)).add
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul q))
    convert (this.const_add (s.r D S b)) using 1
    · funext u; simp; ring
    · simp
  have hL1 : HasDerivAt (fun u : ℝ ↦ w + u * q) q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q).const_add w
  have hL2 : HasDerivAt (fun u : ℝ ↦ c + u * m) m 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const m).const_add c
  have hP0 : s.v b + 2 * s.ω * 0 * c + s.ω * 0 ^ 2 * m = s.v b := by ring
  have hPne : s.v b + 2 * s.ω * 0 * c + s.ω * 0 ^ 2 * m ≠ 0 := by rw [hP0]; exact hv.ne'
  have hK := ((((hR.div hP hPne).const_sub 1).const_mul s.ω).add (hP.div_const N)).mul hL2
  have hnum := hL1.add hK
  convert hnum.div hP hPne using 1
  rw [hess_quad]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply]
  simp only [κ, w, c, q, m, N, mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  field_simp
  ring

end Scales

end BayesEIVR
