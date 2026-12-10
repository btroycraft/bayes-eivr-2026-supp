import BayesEIVR.AppA.Nested

/-!
# Third and fourth derivatives of the criterion

Paper: Appendix A, Lemma `appA:lem:derivs` (Third and fourth derivatives), displays `appA:eq:third` and
`appA:eq:M4`.

Along a line `u ↦ x + u h` the variance factor and the residual are quadratics
`P(u) = v(x + u h)`, `R(u) = r_S(x + u h)`, and `J_S(x + u h) = ½ log P + R/(2P) + (P - 1)/(2nωσ²τ_β²)`. We
write the second, third and fourth derivatives of `½ log P + R/(2P)` for general quadratics (`F2q`, `F3q`, `F4q`)
and prove the derivative relations; the line derivatives of `J_S` follow.
-/

open Matrix

namespace BayesEIVR

section Generic

variable (c0 c1 c2 d0 d1 d2 : ℝ)

/-- A quadratic `c0 + c1 u + c2 u²`. -/
def Pq (c0 c1 c2 u : ℝ) : ℝ := c0 + c1 * u + c2 * u ^ 2

/-- Its derivative `c1 + 2 c2 u`. -/
def dPq (c1 c2 u : ℝ) : ℝ := c1 + 2 * c2 * u

lemma hasDerivAt_Pq (u : ℝ) : HasDerivAt (fun u ↦ Pq c0 c1 c2 u) (dPq c1 c2 u) u := by
  have := (((hasDerivAt_id u).const_mul c1).add ((hasDerivAt_pow 2 u).const_mul c2)).const_add c0
  convert this using 1
  · funext t; simp [Pq]; ring
  · simp [dPq]; ring

lemma hasDerivAt_dPq (u : ℝ) : HasDerivAt (fun u ↦ dPq c1 c2 u) (2 * c2) u := by
  have := ((hasDerivAt_id u).const_mul (2 * c2)).const_add c1
  convert this using 1
  · funext t; simp [dPq]
  · simp

/-- Second derivative of `½ log P + R/(2P)`. -/
noncomputable def F2q (u : ℝ) : ℝ :=
  (1 / 2) * (2 * c2 / Pq c0 c1 c2 u - dPq c1 c2 u ^ 2 / Pq c0 c1 c2 u ^ 2)
  + (1 / 2) * (2 * d2 / Pq c0 c1 c2 u - 2 * dPq d1 d2 u * dPq c1 c2 u / Pq c0 c1 c2 u ^ 2
    + Pq d0 d1 d2 u * (2 * dPq c1 c2 u ^ 2 / Pq c0 c1 c2 u ^ 3 - 2 * c2 / Pq c0 c1 c2 u ^ 2))

/-- Third derivative of `½ log P + R/(2P)`. -/
noncomputable def F3q (u : ℝ) : ℝ :=
  (1 / 2) * (2 * dPq c1 c2 u ^ 3 / Pq c0 c1 c2 u ^ 3 - 6 * c2 * dPq c1 c2 u / Pq c0 c1 c2 u ^ 2)
  + (1 / 2) * (-6 * d2 * dPq c1 c2 u / Pq c0 c1 c2 u ^ 2
    + 3 * dPq d1 d2 u * (2 * dPq c1 c2 u ^ 2 / Pq c0 c1 c2 u ^ 3 - 2 * c2 / Pq c0 c1 c2 u ^ 2)
    + Pq d0 d1 d2 u * (-6 * dPq c1 c2 u ^ 3 / Pq c0 c1 c2 u ^ 4
      + 12 * c2 * dPq c1 c2 u / Pq c0 c1 c2 u ^ 3))

/-- Fourth derivative of `½ log P + R/(2P)`. -/
noncomputable def F4q (u : ℝ) : ℝ :=
  (1 / 2) * (-6 * dPq c1 c2 u ^ 4 / Pq c0 c1 c2 u ^ 4 + 24 * c2 * dPq c1 c2 u ^ 2 / Pq c0 c1 c2 u ^ 3
    - 12 * c2 ^ 2 / Pq c0 c1 c2 u ^ 2)
  + (1 / 2) * (12 * d2 * (2 * dPq c1 c2 u ^ 2 / Pq c0 c1 c2 u ^ 3 - 2 * c2 / Pq c0 c1 c2 u ^ 2)
    + 4 * dPq d1 d2 u * (-6 * dPq c1 c2 u ^ 3 / Pq c0 c1 c2 u ^ 4
      + 12 * c2 * dPq c1 c2 u / Pq c0 c1 c2 u ^ 3)
    + Pq d0 d1 d2 u * (24 * dPq c1 c2 u ^ 4 / Pq c0 c1 c2 u ^ 5
      - 72 * c2 * dPq c1 c2 u ^ 2 / Pq c0 c1 c2 u ^ 4 + 24 * c2 ^ 2 / Pq c0 c1 c2 u ^ 3))

variable {c0 c1 c2 d0 d1 d2}

theorem hasDerivAt_F2q {u : ℝ} (hP : Pq c0 c1 c2 u ≠ 0) :
    HasDerivAt (F2q c0 c1 c2 d0 d1 d2) (F3q c0 c1 c2 d0 d1 d2 u) u := by
  have hP' := hasDerivAt_Pq c0 c1 c2 u
  have hP1 := hasDerivAt_dPq c1 c2 u
  have hR' := hasDerivAt_Pq d0 d1 d2 u
  have hR1 := hasDerivAt_dPq d1 d2 u
  have h2 := hP'.pow 2
  have h3 := hP'.pow 3
  have hne2 : Pq c0 c1 c2 u ^ 2 ≠ 0 := pow_ne_zero 2 hP
  have hne3 : Pq c0 c1 c2 u ^ 3 ≠ 0 := pow_ne_zero 3 hP
  have t1 := ((hasDerivAt_const u (2 * c2)).div hP' hP).sub ((hP1.pow 2).div h2 hne2)
  have t2 := (((hasDerivAt_const u (2 * d2)).div hP' hP).sub
    (((hR1.const_mul 2).mul hP1).div h2 hne2)).add
    (hR'.mul ((((hP1.pow 2).const_mul 2).div h3 hne3).sub
      ((hasDerivAt_const u (2 * c2)).div h2 hne2)))
  have := (t1.const_mul (1 / 2)).add (t2.const_mul (1 / 2))
  convert this using 1
  · funext t; simp only [F2q, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  · simp only [F3q, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl, show (4 : ℕ) - 1 = 3 from rfl, pow_one, Nat.cast_ofNat]
    field_simp
    ring

theorem hasDerivAt_F3q {u : ℝ} (hP : Pq c0 c1 c2 u ≠ 0) :
    HasDerivAt (F3q c0 c1 c2 d0 d1 d2) (F4q c0 c1 c2 d0 d1 d2 u) u := by
  have hP' := hasDerivAt_Pq c0 c1 c2 u
  have hP1 := hasDerivAt_dPq c1 c2 u
  have hR' := hasDerivAt_Pq d0 d1 d2 u
  have hR1 := hasDerivAt_dPq d1 d2 u
  have h2 := hP'.pow 2
  have h3 := hP'.pow 3
  have h4 := hP'.pow 4
  have hne2 : Pq c0 c1 c2 u ^ 2 ≠ 0 := pow_ne_zero 2 hP
  have hne3 : Pq c0 c1 c2 u ^ 3 ≠ 0 := pow_ne_zero 3 hP
  have hne4 : Pq c0 c1 c2 u ^ 4 ≠ 0 := pow_ne_zero 4 hP
  have t1 := (((hP1.pow 3).const_mul 2).div h3 hne3).sub
    (((hP1.const_mul (6 * c2))).div h2 hne2)
  have t2 := ((((hP1.const_mul (-6 * d2))).div h2 hne2).add
    ((hR1.const_mul 3).mul ((((hP1.pow 2).const_mul 2).div h3 hne3).sub
      ((hasDerivAt_const u (2 * c2)).div h2 hne2)))).add
    (hR'.mul ((((hP1.pow 3).const_mul (-6)).div h4 hne4).add
      ((hP1.const_mul (12 * c2)).div h3 hne3)))
  have := (t1.const_mul (1 / 2)).add (t2.const_mul (1 / 2))
  convert this using 1
  · funext t; simp only [F3q, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  · simp only [F4q, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl, show (4 : ℕ) - 1 = 3 from rfl, pow_one, Nat.cast_ofNat]
    field_simp
    ring

end Generic


namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p) (S : Finset (Fin p))

/-- The coefficients of the line quadratics `P(u) = v(x + u h)` and `R(u) = r_S(x + u h)`, and the line
derivatives of `J_S` of orders three and four, `D³J_S(x)[h,h,h]` and `D⁴J_S(x + u h)[h,h,h,h]`. -/
noncomputable def d3J (x h : S → ℝ) : ℝ :=
  F3q (s.v x) (2 * s.ω * (x ⬝ᵥ h)) (s.ω * sqNorm h) (s.r D S x)
    (2 * ((s.H D S *ᵥ x - s.g D S) ⬝ᵥ h)) (h ⬝ᵥ (s.H D S *ᵥ h)) 0

noncomputable def d4J (x h : S → ℝ) (u : ℝ) : ℝ :=
  F4q (s.v x) (2 * s.ω * (x ⬝ᵥ h)) (s.ω * sqNorm h) (s.r D S x)
    (2 * ((s.H D S *ᵥ x - s.g D S) ⬝ᵥ h)) (h ⬝ᵥ (s.H D S *ᵥ h)) u

lemma Pq_v (x h : S → ℝ) (u : ℝ) :
    Pq (s.v x) (2 * s.ω * (x ⬝ᵥ h)) (s.ω * sqNorm h) u = s.v (x + u • h) := by
  rw [v_line]; simp only [Pq]; ring

lemma Pq_r (x h : S → ℝ) (u : ℝ) :
    Pq (s.r D S x) (2 * ((s.H D S *ᵥ x - s.g D S) ⬝ᵥ h)) (h ⬝ᵥ (s.H D S *ᵥ h)) u
      = s.r D S (x + u • h) := by
  rw [r_line]; simp only [Pq]; ring

/-- The Hessian quadratic form along a line, in terms of the line quadratics. -/
theorem hess_line_eq (hn : 0 < n) (x h : S → ℝ) (u : ℝ) :
    h ⬝ᵥ (s.hess D S (x + u • h) *ᵥ h) =
      F2q (s.v x) (2 * s.ω * (x ⬝ᵥ h)) (s.ω * sqNorm h) (s.r D S x)
        (2 * ((s.H D S *ᵥ x - s.g D S) ⬝ᵥ h)) (h ⬝ᵥ (s.H D S *ᵥ h)) u
      + sqNorm h / (n * s.σ ^ 2 * s.τβ ^ 2) := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos (x + u • h)
  rw [hess_quad]
  have hxh : (x + u • h) ⬝ᵥ h = x ⬝ᵥ h + u * sqNorm h := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, sqNorm_eq_dot]
  have hwh : (s.H D S *ᵥ (x + u • h) - s.g D S) ⬝ᵥ h =
      (s.H D S *ᵥ x - s.g D S) ⬝ᵥ h + u * (h ⬝ᵥ (s.H D S *ᵥ h)) := by
    rw [mulVec_add, mulVec_smul, add_sub_right_comm, add_dotProduct, smul_dotProduct,
      smul_eq_mul, dotProduct_comm (s.H D S *ᵥ h) h]
  have hP : Pq (s.v x) (2 * s.ω * (x ⬝ᵥ h)) (s.ω * sqNorm h) u ≠ 0 := by
    rw [s.Pq_v S x h u]; exact hv.ne'
  rw [hxh, hwh, κ, ← s.Pq_v S x h u, ← s.Pq_r D S x h u]
  simp only [F2q, dPq]
  generalize Pq (s.v x) (2 * s.ω * (x ⬝ᵥ h)) (s.ω * sqNorm h) u = P at hP ⊢
  generalize Pq (s.r D S x) (2 * ((s.H D S *ᵥ x - s.g D S) ⬝ᵥ h)) (h ⬝ᵥ (s.H D S *ᵥ h)) u = R
  field_simp
  ring

/-- The third line derivative: `u ↦ hᵀ ∇²J_S(x + u h) h` has derivative `D³J_S(x + uh)[h,h,h]`, written through the
line quadratics based at `x`. -/
theorem hasDerivAt_hess_line (hn : 0 < n) (x h : S → ℝ) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ h ⬝ᵥ (s.hess D S (x + t • h) *ᵥ h))
      (F3q (s.v x) (2 * s.ω * (x ⬝ᵥ h)) (s.ω * sqNorm h) (s.r D S x)
        (2 * ((s.H D S *ᵥ x - s.g D S) ⬝ᵥ h)) (h ⬝ᵥ (s.H D S *ᵥ h)) u) u := by
  have hP : Pq (s.v x) (2 * s.ω * (x ⬝ᵥ h)) (s.ω * sqNorm h) u ≠ 0 := by
    rw [s.Pq_v S x h u]; exact (s.v_pos _).ne'
  have := (hasDerivAt_F2q (d0 := s.r D S x) (d1 := 2 * ((s.H D S *ᵥ x - s.g D S) ⬝ᵥ h))
    (d2 := h ⬝ᵥ (s.H D S *ᵥ h)) hP).add_const (sqNorm h / (n * s.σ ^ 2 * s.τβ ^ 2))
  convert this using 1
  funext t
  exact s.hess_line_eq D S hn x h t

/-- The fourth line derivative. -/
theorem hasDerivAt_d3_line (x h : S → ℝ) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ F3q (s.v x) (2 * s.ω * (x ⬝ᵥ h)) (s.ω * sqNorm h) (s.r D S x)
        (2 * ((s.H D S *ᵥ x - s.g D S) ⬝ᵥ h)) (h ⬝ᵥ (s.H D S *ᵥ h)) t) (s.d4J D S x h u) u := by
  have hP : Pq (s.v x) (2 * s.ω * (x ⬝ᵥ h)) (s.ω * sqNorm h) u ≠ 0 := by
    rw [s.Pq_v S x h u]; exact (s.v_pos _).ne'
  exact hasDerivAt_F3q hP

/-- The matrix `Q₃(x)` of `appA:lem:derivs`:
`(2ω/v²)[(3ω - 3κ + 6v/(nσ²τ_β²)) I - 3H_S - (8ω²/v + 12ω/(nσ²τ_β²)) x xᵀ]`. -/
noncomputable def Q3 (x : S → ℝ) : Matrix S S ℝ :=
  (2 * s.ω / s.v x ^ 2) • ((3 * s.ω - 3 * s.κ D S x + 6 * s.v x / (n * s.σ ^ 2 * s.τβ ^ 2)) •
    (1 : Matrix S S ℝ) - (3 : ℝ) • s.H D S
    - (8 * s.ω ^ 2 / s.v x + 12 * s.ω / (n * s.σ ^ 2 * s.τβ ^ 2)) • vecMulVec x x)

lemma quad_Q3 (x h k : S → ℝ) :
    h ⬝ᵥ (s.Q3 D S x *ᵥ k) = 2 * s.ω / s.v x ^ 2 *
      ((3 * s.ω - 3 * s.κ D S x + 6 * s.v x / (n * s.σ ^ 2 * s.τβ ^ 2)) * (h ⬝ᵥ k)
        - 3 * (h ⬝ᵥ (s.H D S *ᵥ k))
        - (8 * s.ω ^ 2 / s.v x + 12 * s.ω / (n * s.σ ^ 2 * s.τβ ^ 2)) * (h ⬝ᵥ x) * (x ⬝ᵥ k)) := by
  simp only [Q3, smul_mulVec, sub_mulVec, one_mulVec, dotProduct_smul, dotProduct_sub,
    smul_eq_mul, mulVec_smul]
  rw [show h ⬝ᵥ (vecMulVec x x *ᵥ k) = (h ⬝ᵥ x) * (x ⬝ᵥ k) by
    simp only [dotProduct, mulVec, vecMulVec, of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
  ring

/-- `appA:lem:derivs`(i), first identity of `appA:eq:third`: at a global minimizer,
`D³J_S(b̂)[h,h,h] = (b̂ᵀh) hᵀQ₃h`.

Status: proved. -/
theorem d3J_at_min (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh) (h : S → ℝ) :
    s.d3J D S bh h = (bh ⬝ᵥ h) * (h ⬝ᵥ (s.Q3 D S bh *ᵥ h)) := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos bh
  have hst := s.stationary_of_isMinimizer D S hn hbh
  have hw : (s.H D S *ᵥ bh - s.g D S) ⬝ᵥ h = -(s.κ D S bh * (bh ⬝ᵥ h)) := by
    have : s.H D S *ᵥ bh - s.g D S = -(s.κ D S bh • bh) := by rw [← hst, Hk_mulVec]; abel
    rw [this, neg_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [d3J, quad_Q3, hw, dotProduct_comm h bh, ← sqNorm_eq_dot h]
  simp only [F3q, Pq, dPq, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  unfold κ
  field_simp
  ring

/-- `appA:lem:derivs`(i), second identity of `appA:eq:third`: at a global minimizer, the derivative of the Hessian
quadratic form `hᵀ∇²J_S(b̂ + u k)h` at `u = 0` is `D³J_S(b̂)[h,h,k] = ⅓{(hᵀQ₃h) b̂ + 2(b̂ᵀh) Q₃h}ᵀk`.

Status: proved. -/
theorem hasDerivAt_hess_dir_at_min (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh)
    (h k : S → ℝ) :
    HasDerivAt (fun u : ℝ ↦ h ⬝ᵥ (s.hess D S (bh + u • k) *ᵥ h))
      ((1 / 3) * ((h ⬝ᵥ (s.Q3 D S bh *ᵥ h)) * (bh ⬝ᵥ k)
        + 2 * (bh ⬝ᵥ h) * (h ⬝ᵥ (s.Q3 D S bh *ᵥ k)))) 0 := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos bh
  have hst := s.stationary_of_isMinimizer D S hn hbh
  have hgκ : s.H D S *ᵥ bh - s.g D S = -(s.κ D S bh • bh) := by
    rw [← hst, Hk_mulVec]; abel
  set N := (n : ℝ) * s.σ ^ 2 * s.τβ ^ 2
  set m := sqNorm h
  set q := h ⬝ᵥ (s.H D S *ᵥ h)
  -- the line quadratics in the direction `k`
  set V : ℝ → ℝ := fun u ↦ Pq (s.v bh) (2 * s.ω * (bh ⬝ᵥ k)) (s.ω * sqNorm k) u
  set R : ℝ → ℝ := fun u ↦ Pq (s.r D S bh) (2 * ((s.H D S *ᵥ bh - s.g D S) ⬝ᵥ k))
    (k ⬝ᵥ (s.H D S *ᵥ k)) u
  set A : ℝ → ℝ := fun u ↦ bh ⬝ᵥ h + u * (k ⬝ᵥ h)
  set W : ℝ → ℝ := fun u ↦ (s.H D S *ᵥ bh - s.g D S) ⬝ᵥ h + u * (h ⬝ᵥ (s.H D S *ᵥ k))
  have hG : (fun u : ℝ ↦ h ⬝ᵥ (s.hess D S (bh + u • k) *ᵥ h)) = fun u ↦
      (q + (s.ω * (1 - R u / V u) + V u / N) * m) / V u - 4 * s.ω / V u ^ 2 * A u * W u
        + 2 * s.ω ^ 2 / V u ^ 2 * (2 * R u / V u - 1) * A u ^ 2 := by
    funext u
    rw [hess_quad, κ]
    have e1 : s.v (bh + u • k) = V u := (s.Pq_v S bh k u).symm
    have e2 : s.r D S (bh + u • k) = R u := (s.Pq_r D S bh k u).symm
    have e3 : (bh + u • k) ⬝ᵥ h = A u := by
      simp only [A, add_dotProduct, smul_dotProduct, smul_eq_mul]
    have e4 : (s.H D S *ᵥ (bh + u • k) - s.g D S) ⬝ᵥ h = W u := by
      simp only [W, mulVec_add, mulVec_smul, add_sub_right_comm, add_dotProduct, smul_dotProduct,
        smul_eq_mul, dotProduct_comm (s.H D S *ᵥ k) h]
    rw [e1, e2, e3, e4]
  rw [hG]
  have hV := hasDerivAt_Pq (s.v bh) (2 * s.ω * (bh ⬝ᵥ k)) (s.ω * sqNorm k) 0
  have hR := hasDerivAt_Pq (s.r D S bh) (2 * ((s.H D S *ᵥ bh - s.g D S) ⬝ᵥ k))
    (k ⬝ᵥ (s.H D S *ᵥ k)) 0
  have hA : HasDerivAt A (k ⬝ᵥ h) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (k ⬝ᵥ h)).const_add (bh ⬝ᵥ h)
    rw [one_mul] at this
    exact this
  have hW : HasDerivAt W (h ⬝ᵥ (s.H D S *ᵥ k)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (h ⬝ᵥ (s.H D S *ᵥ k))).const_add
      ((s.H D S *ᵥ bh - s.g D S) ⬝ᵥ h)
    rw [one_mul] at this
    exact this
  have hV0 : V 0 = s.v bh := by simp [V, Pq]
  have hR0 : R 0 = s.r D S bh := by simp [R, Pq]
  have hA0 : A 0 = bh ⬝ᵥ h := by simp [A]
  have hW0 : W 0 = (s.H D S *ᵥ bh - s.g D S) ⬝ᵥ h := by simp [W]
  have hVne : V 0 ≠ 0 := by rw [hV0]; exact hv.ne'
  have hV2 : V 0 ^ 2 ≠ 0 := pow_ne_zero 2 hVne
  have t1 := ((((((hR.div hV hVne).const_sub 1).const_mul s.ω).add (hV.div_const N)).mul_const
    m).const_add q).div hV hVne
  have t2 := (((hasDerivAt_const (0 : ℝ) (4 * s.ω)).div (hV.pow 2) hV2).mul hA).mul hW
  have t3 := ((((hasDerivAt_const (0 : ℝ) (2 * s.ω ^ 2)).div (hV.pow 2) hV2).mul
    ((((hR.const_mul 2).div hV hVne).sub_const 1))).mul (hA.pow 2))
  have := (t1.sub t2).add t3
  convert this using 1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply,
    hA0, hW0, dPq, Pq, m, q, N, mul_zero, add_zero, Nat.cast_ofNat,
    show (2 : ℕ) - 1 = 1 from rfl, pow_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  rw [quad_Q3, quad_Q3, hgκ, neg_dotProduct, neg_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, ← sqNorm_eq_dot h, dotProduct_comm h bh,
    dot_H_comm' s D S h k, dotProduct_comm (s.H D S *ᵥ h) k, dot_H_comm s D S k h]
  simp only [dotProduct_comm k h]
  unfold κ
  field_simp
  ring

/-- The fourth line derivative at `x` in a unit direction, in closed form: with `a = xᵀh`, `ξ = 4ωa²/v`,
`g_h = ∇J_S(x)ᵀh` and `q = hᵀH_S h`,
`D⁴J_S(x)[h,h,h,h] = (ω/v²)[ω(-3ξ² + 12ξ - 6) + 12q(ξ - 1) + (8ω a g_h - 2κξ)(12 - 6ξ)
  + (ω - κ + v/(nσ²τ_β²))(12ξ² - 36ξ + 12)]`. -/
lemma d4J_zero_eq (hn : 0 < n) (x h : S → ℝ) (hh : sqNorm h = 1) :
    s.d4J D S x h 0 = s.ω / s.v x ^ 2 *
      (s.ω * (-3 * (4 * s.ω * (x ⬝ᵥ h) ^ 2 / s.v x) ^ 2 + 12 * (4 * s.ω * (x ⬝ᵥ h) ^ 2 / s.v x) - 6)
       + 12 * (h ⬝ᵥ (s.H D S *ᵥ h)) * (4 * s.ω * (x ⬝ᵥ h) ^ 2 / s.v x - 1)
       + (8 * s.ω * (x ⬝ᵥ h) * (s.grad D S x ⬝ᵥ h)
          - 2 * s.κ D S x * (4 * s.ω * (x ⬝ᵥ h) ^ 2 / s.v x))
         * (12 - 6 * (4 * s.ω * (x ⬝ᵥ h) ^ 2 / s.v x))
       + (s.ω - s.κ D S x + s.v x / (n * s.σ ^ 2 * s.τβ ^ 2))
         * (12 * (4 * s.ω * (x ⬝ᵥ h) ^ 2 / s.v x) ^ 2
           - 36 * (4 * s.ω * (x ⬝ᵥ h) ^ 2 / s.v x) + 12)) := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos x
  have hw : (s.H D S *ᵥ x - s.g D S) ⬝ᵥ h = s.v x * (s.grad D S x ⬝ᵥ h) - s.κ D S x * (x ⬝ᵥ h) := by
    rw [grad_dot]; field_simp; ring
  rw [d4J, hw, hh]
  simp only [F4q, Pq, dPq, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_one]
  unfold κ
  field_simp
  ring

/-- `appA:lem:derivs`(ii), display `appA:eq:M4`, with the absolute constant `c₁ = 200`: for every unit `h`,
`|D⁴J_S(x)[h,h,h,h]| ≤ (c₁ω/v²){ω + λ_1(H_S) + |κ| + v/(nσ²τ_β²) + ω‖x‖ ‖∇J_S(x)‖}`.

Status: proved. -/
theorem abs_d4J_le (hn : 0 < n) (x h : S → ℝ) (hh : sqNorm h = 1) :
    |s.d4J D S x h 0| ≤ 200 * s.ω / s.v x ^ 2 *
      (s.ω + lamMax (s.H D S) + |s.κ D S x| + s.v x / (n * s.σ ^ 2 * s.τβ ^ 2)
        + s.ω * Real.sqrt (sqNorm x) * Real.sqrt (sqNorm (s.grad D S x))) := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos x
  rw [s.d4J_zero_eq D S hn x h hh]
  set a := x ⬝ᵥ h
  set ξ := 4 * s.ω * a ^ 2 / s.v x
  set gh := s.grad D S x ⬝ᵥ h
  set q := h ⬝ᵥ (s.H D S *ᵥ h)
  set κ := s.κ D S x
  set N := (n : ℝ) * s.σ ^ 2 * s.τβ ^ 2
  -- ranges
  have ha2 : a ^ 2 ≤ sqNorm x := by
    have := dot_sq_le x h; rw [hh, mul_one] at this; exact this
  have hξ0 : 0 ≤ ξ := by positivity
  have hξ4 : ξ ≤ 4 := by
    rw [div_le_iff₀ hv]
    have : s.v x = 1 + s.ω * sqNorm x := rfl
    nlinarith [mul_le_mul_of_nonneg_left ha2 hω.le]
  have hq0 : 0 ≤ q := s.dot_H_nonneg D S h
  have hq1 : q ≤ lamMax (s.H D S) := by
    have := quad_le_lamMax_mul (s.H D S) h; rwa [hh, mul_one] at this
  have hagh : |a * gh| ≤ Real.sqrt (sqNorm x) * Real.sqrt (sqNorm (s.grad D S x)) := by
    rw [abs_mul]
    have h1 := abs_dot_le x h
    have h2 := abs_dot_le (s.grad D S x) h
    rw [hh, Real.sqrt_one, mul_one] at h1 h2
    exact mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)
  have hN : 0 < N := by positivity
  have hvN : 0 ≤ s.v x / N := by positivity
  -- polynomial bounds on `[0, 4]`
  have p1 : |-3 * ξ ^ 2 + 12 * ξ - 6| ≤ 6 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (ξ - 2), mul_nonneg hξ0 (sub_nonneg.mpr hξ4)]
  have p2 : |ξ - 1| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  have p3 : |12 - 6 * ξ| ≤ 12 := by rw [abs_le]; constructor <;> linarith
  have p4 : |12 * ξ ^ 2 - 36 * ξ + 12| ≤ 60 := by
    rw [abs_le]; constructor <;>
      nlinarith [sq_nonneg (ξ - 3 / 2), mul_nonneg (sub_nonneg.mpr hξ4) (by linarith : (0:ℝ) ≤ ξ + 1)]
  have hE : |s.ω * (-3 * ξ ^ 2 + 12 * ξ - 6) + 12 * q * (ξ - 1)
      + (8 * s.ω * a * gh - 2 * κ * ξ) * (12 - 6 * ξ)
      + (s.ω - κ + s.v x / N) * (12 * ξ ^ 2 - 36 * ξ + 12)| ≤
      200 * (s.ω + lamMax (s.H D S) + |κ| + s.v x / N
        + s.ω * (Real.sqrt (sqNorm x) * Real.sqrt (sqNorm (s.grad D S x)))) := by
    have e1 : |s.ω * (-3 * ξ ^ 2 + 12 * ξ - 6)| ≤ 6 * s.ω := by
      rw [abs_mul, abs_of_pos hω]; nlinarith
    have e2 : |12 * q * (ξ - 1)| ≤ 36 * lamMax (s.H D S) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 12), abs_of_nonneg hq0]
      nlinarith [abs_nonneg (ξ - 1)]
    have e3 : |(8 * s.ω * a * gh - 2 * κ * ξ) * (12 - 6 * ξ)| ≤
        (8 * s.ω * (Real.sqrt (sqNorm x) * Real.sqrt (sqNorm (s.grad D S x)))
          + 8 * |κ|) * 12 := by
      rw [abs_mul]
      have : |8 * s.ω * a * gh - 2 * κ * ξ| ≤
          8 * s.ω * (Real.sqrt (sqNorm x) * Real.sqrt (sqNorm (s.grad D S x))) + 8 * |κ| := by
        calc |8 * s.ω * a * gh - 2 * κ * ξ| ≤ |8 * s.ω * (a * gh)| + |2 * κ * ξ| := by
              rw [show 8 * s.ω * a * gh = 8 * s.ω * (a * gh) by ring]; exact abs_sub _ _
          _ ≤ 8 * s.ω * (Real.sqrt (sqNorm x) * Real.sqrt (sqNorm (s.grad D S x)))
              + 8 * |κ| := by
            gcongr
            · rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 8 * s.ω)]
              exact mul_le_mul_of_nonneg_left hagh (by positivity)
            · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonneg hξ0]
              nlinarith [abs_nonneg κ]
      exact mul_le_mul this p3 (abs_nonneg _) (by positivity)
    have e4 : |(s.ω - κ + s.v x / N) * (12 * ξ ^ 2 - 36 * ξ + 12)| ≤
        60 * (s.ω + |κ| + s.v x / N) := by
      rw [abs_mul]
      have : |s.ω - κ + s.v x / N| ≤ s.ω + |κ| + s.v x / N := by
        calc |s.ω - κ + s.v x / N| ≤ |s.ω - κ| + |s.v x / N| := abs_add_le _ _
          _ ≤ |s.ω| + |κ| + |s.v x / N| := by gcongr; exact abs_sub _ _
          _ = s.ω + |κ| + s.v x / N := by rw [abs_of_pos hω, abs_of_nonneg hvN]
      nlinarith [abs_nonneg (s.ω - κ + s.v x / N), abs_nonneg (12 * ξ ^ 2 - 36 * ξ + 12)]
    have hlam : 0 ≤ lamMax (s.H D S) := le_trans hq0 hq1
    have hprod : 0 ≤ Real.sqrt (sqNorm x) * Real.sqrt (sqNorm (s.grad D S x)) := by positivity
    calc _ ≤ |s.ω * (-3 * ξ ^ 2 + 12 * ξ - 6)| + |12 * q * (ξ - 1)|
          + |(8 * s.ω * a * gh - 2 * κ * ξ) * (12 - 6 * ξ)|
          + |(s.ω - κ + s.v x / N) * (12 * ξ ^ 2 - 36 * ξ + 12)| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_add_le _ _
      _ ≤ _ := by nlinarith [abs_nonneg κ]
  rw [abs_mul, abs_of_pos (by positivity : 0 < s.ω / s.v x ^ 2)]
  calc s.ω / s.v x ^ 2 * |_| ≤ s.ω / s.v x ^ 2 * (200 * (s.ω + lamMax (s.H D S) + |κ| + s.v x / N
        + s.ω * (Real.sqrt (sqNorm x) * Real.sqrt (sqNorm (s.grad D S x))))) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by ring

end Scales

end BayesEIVR
