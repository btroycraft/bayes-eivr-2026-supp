import BayesEIVR.AppA.Hessian
import BayesEIVR.AppA.Fiber
import BayesEIVR.Gaussian
import BayesEIVR.Det
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Upper bounds on the normalized integral

Paper: Appendix A, Lemma `appA:lem:split` (Rank-free split bound, display `appA:eq:split`) and
Lemma `appA:lem:layered-rate` (Layered-shell upper bound, displays `appA:eq:layered-rate` and
`appA:eq:grid-sum`).

The normalized integral is `e^{n min J_S} m_S = ∫ exp(-n{J_S(b) - min J_S}) db`, written
`Real.exp (n * s.minJ D S) * s.m D S`. The split bound uses no curvature: inside the ball
`‖b‖² ≤ (v_R - 1)/ω` the integrand is at most `1`, outside it `r_S ≥ 0` leaves the variance and slab
factors. The layered bound covers the coefficient space by the variance shells
`θ_{k-1} v(b̂) < v(b) ≤ θ_k v(b̂)` (`θ_k = 1 + k/√n`, capped at `2`), the annulus
`{v(b) > 2 v(b̂), ‖b‖ ≤ R_∞}` and the far tail `{‖b‖ > R_∞}`, and bounds the normalized integrand
pointwise by the sum of a Gaussian per shell, the annulus indicator and a far-tail Gaussian. For the
shell with inner edge `1 + j/√n` (`j ≥ 0`) we use the variance weight `exp(-j²/16)` that the paper
obtains for `Ξ_{j+1}` after dropping the slab term, and the outer scale `1 + (j+1)/√n ≥ θ_{j+1}`,
which is exactly the bound the paper uses for `θ_{j+1}^{|S|/2}`. The integer sum of the Gaussian
bump is compared with its integral through unimodality.
-/

open MeasureTheory Matrix

namespace BayesEIVR

/-! ### Elementary inequalities -/

/-- `t + t²/2 ≤ -log(1 - t)` for `0 ≤ t < 1`. -/
lemma add_sq_div_two_le_neg_log_one_sub {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    t + t ^ 2 / 2 ≤ -Real.log (1 - t) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg h0]; exact h1)
  have := sum_le_hasSum (Finset.range 2) (fun i _ ↦ by positivity) hs
  norm_num [Finset.sum_range_succ] at this
  linarith

/-- `(1 - 1/u)²/2 ≤ log u + 1/u - 1` for `u ≥ 1`. -/
lemma half_sq_le_log_add_inv {u : ℝ} (hu : 1 ≤ u) :
    (1 - u⁻¹) ^ 2 / 2 ≤ Real.log u + u⁻¹ - 1 := by
  have hu0 : 0 < u := by linarith
  have ht0 : 0 ≤ 1 - u⁻¹ := by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hu
  have ht1 : 1 - u⁻¹ < 1 := by have := inv_pos.mpr hu0; linarith
  have h := add_sq_div_two_le_neg_log_one_sub ht0 ht1
  rw [sub_sub_cancel, Real.log_inv, neg_neg] at h
  linarith

/-- For `0 ≤ x ≤ 1` and `u ≥ 1 + x`: `x²/8 ≤ log u + 1/u - 1`. -/
lemma sq_div_eight_le_log_add_inv {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hu : 1 + x ≤ u) :
    x ^ 2 / 8 ≤ Real.log u + u⁻¹ - 1 := by
  have hu0 : 0 < u := by linarith
  have h := half_sq_le_log_add_inv (show 1 ≤ u by linarith)
  have hx2 : x / 2 ≤ 1 - u⁻¹ := by
    have h1 : u⁻¹ ≤ (1 + x)⁻¹ := inv_anti₀ (by linarith) hu
    have h2 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith
  have hx3 : x ^ 2 / 4 ≤ (1 - u⁻¹) ^ 2 := by
    have := pow_le_pow_left₀ (by linarith) hx2 2
    linarith [show (x / 2) ^ 2 = x ^ 2 / 4 by ring]
  linarith

/-- For `u ≥ 2`: `log 2 - 1/2 ≤ log u + 1/u - 1`. -/
lemma log_two_sub_half_le {u : ℝ} (hu : 2 ≤ u) :
    Real.log 2 - 1 / 2 ≤ Real.log u + u⁻¹ - 1 := by
  have hu0 : 0 < u := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < u / 2 by linarith)
  rw [Real.log_div hu0.ne' two_ne_zero, inv_div] at h
  have : u⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hu0 (by norm_num)]; linarith
  have h2 : 2 / u = 2 * u⁻¹ := by ring
  linarith

/-- `log(2 + 4√π) < 2.21`. -/
lemma log_two_add_four_sqrt_pi_lt : Real.log (2 + 4 * Real.sqrt Real.pi) < 2.21 := by
  have hpi : Real.sqrt Real.pi ≤ 1.7725 := by
    rw [show (1.7725 : ℝ) = Real.sqrt (1.7725 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by have := Real.pi_lt_d4; norm_num at this ⊢; linarith)
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.21 by norm_num)
  have hexp : Real.exp 2.21 = Real.exp 1 * Real.exp 1 * Real.exp 0.21 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [Real.log_lt_iff_lt_exp (by positivity), hexp]
  have h1 : (2.7182818283 : ℝ) * 2.7182818283 < Real.exp 1 * Real.exp 1 := by
    have : (0 : ℝ) < 2.7182818283 := by norm_num
    nlinarith
  have h2 : 9.09 < Real.exp 1 * Real.exp 1 * Real.exp 0.21 := by
    have : 0 < Real.exp 1 * Real.exp 1 := by positivity
    nlinarith
  linarith

/-- The integer sum of the Gaussian bump `x ↦ exp(-(x - μ)²/16)`, `μ ≥ 0`, over `0 ≤ j < K` is at
most `1 + ∫_ℝ exp(-(x - μ)²/16) dx = 1 + 4√π`: the bump is unimodal with maximum `1`. -/
lemma sum_range_exp_neg_sq_le {μ : ℝ} (hμ : 0 ≤ μ) (K : ℕ) :
    ∑ j ∈ Finset.range K, Real.exp (-((j : ℝ) - μ) ^ 2 / 16) ≤ 1 + 4 * Real.sqrt Real.pi := by
  set g : ℝ → ℝ := fun x ↦ Real.exp (-(x - μ) ^ 2 / 16) with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ (Real.exp_pos _).le
  have hg1 : ∀ x, g x ≤ 1 := fun x ↦ by
    rw [hg, Real.exp_le_one_iff]; nlinarith [sq_nonneg (x - μ)]
  have hgi : Integrable g := by
    have := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 16 by norm_num)).comp_sub_right μ
    refine this.congr (ae_of_all _ fun x ↦ ?_)
    simp only [hg]; ring_nf
  have hgint : ∫ x, g x = 4 * Real.sqrt Real.pi := by
    have h := integral_sub_right_eq_self (μ := volume)
      (fun x : ℝ ↦ Real.exp (-(1 / 16) * x ^ 2)) μ
    have h2 : (fun x ↦ g x) = fun x ↦ Real.exp (-(1 / 16) * (x - μ) ^ 2) := by
      funext x; simp only [hg]; ring_nf
    rw [h2, h, integral_gaussian]
    rw [show Real.pi / (1 / 16) = 4 ^ 2 * Real.pi by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hmono : MonotoneOn g (Set.Iic μ) := by
    intro x hx y hy hxy
    simp only [hg, Set.mem_Iic] at hx hy ⊢
    apply Real.exp_le_exp.mpr
    nlinarith
  have hanti : AntitoneOn g (Set.Ici μ) := by
    intro x hx y hy hxy
    simp only [hg, Set.mem_Ici] at hx hy ⊢
    apply Real.exp_le_exp.mpr
    nlinarith
  have hII : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦ hgi.intervalIntegrable
  have hle_full : ∀ a b : ℝ, a ≤ b → ∫ x in a..b, g x ≤ 4 * Real.sqrt Real.pi := by
    intro a b hab
    rw [intervalIntegral.integral_of_le hab, ← hgint]
    exact setIntegral_le_integral hgi (ae_of_all _ hg0)
  set m := ⌊μ⌋₊ with hm
  have hm1 : (m : ℝ) ≤ μ := Nat.floor_le hμ
  have hm2 : μ < m + 1 := Nat.lt_floor_add_one μ
  -- enlarge the range
  have h1 : ∑ j ∈ Finset.range K, g j ≤ ∑ j ∈ Finset.range (m + (K + 2)), g j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun j _ _ ↦ hg0 _)
  rw [Finset.sum_range_add, Finset.sum_range_succ', Finset.sum_range_succ'] at h1
  -- increasing part
  have hinc : ∑ j ∈ Finset.range m, g j ≤ ∫ x in (0 : ℝ)..0 + m, g x := by
    have := MonotoneOn.sum_le_integral (x₀ := 0) (a := m) (f := g)
      (hmono.mono fun x hx ↦ by simp only [Set.mem_Icc, Set.mem_Iic] at hx ⊢; linarith [hx.2])
    simpa using this
  -- decreasing part
  have hdec : ∑ i ∈ Finset.range K, g ((m + 1 : ℝ) + ((i + 1 : ℕ) : ℝ)) ≤
      ∫ x in (m + 1 : ℝ)..(m + 1) + K, g x :=
    AntitoneOn.sum_le_integral
      (hanti.mono fun x hx ↦ by simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢; linarith [hx.1])
  -- the middle pair
  have hmid : g m + g (m + 1) ≤ 1 + ∫ x in (m : ℝ)..m + 1, g x := by
    have hmin : ∀ x ∈ Set.Icc (m : ℝ) (m + 1), min (g m) (g (m + 1)) ≤ g x := by
      intro x hx
      rcases le_or_gt x μ with h | h
      · exact (min_le_left _ _).trans (hmono (by simp [hm1]) (by simpa using h) hx.1)
      · exact (min_le_right _ _).trans (hanti (by simp; linarith) (by simp; linarith) hx.2)
    have := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hII _ _) hmin
    rw [intervalIntegral.integral_const, smul_eq_mul, show (m : ℝ) + 1 - m = 1 by ring,
      one_mul] at this
    have := min_add_max (g m) (g (m + 1))
    have := max_le (hg1 (m : ℝ)) (hg1 ((m : ℝ) + 1))
    linarith
  have hsum : (∫ x in (0 : ℝ)..0 + m, g x) + (∫ x in (m : ℝ)..m + 1, g x)
      + (∫ x in (m + 1 : ℝ)..(m + 1) + K, g x) = ∫ x in (0 : ℝ)..(m + 1) + K, g x := by
    have a1 := intervalIntegral.integral_add_adjacent_intervals (hII 0 m) (hII m (m + 1))
    have a2 := intervalIntegral.integral_add_adjacent_intervals (hII 0 (m + 1))
      (hII (m + 1) ((m + 1) + K))
    rw [zero_add, a1, a2]
  have hfull := hle_full 0 ((m + 1 : ℝ) + K) (by positivity)
  have e1 : ∀ i : ℕ, g ((m + (i + 1 + 1) : ℕ) : ℝ) = g ((m + 1 : ℝ) + ((i + 1 : ℕ) : ℝ)) := by
    intro i; push_cast; ring_nf
  have e2 : g ((m + (0 + 1) : ℕ) : ℝ) = g ((m : ℝ) + 1) := by push_cast; ring_nf
  have e3 : g ((m + 0 : ℕ) : ℝ) = g (m : ℝ) := by simp
  simp only [e1, e2, e3] at h1
  show ∑ j ∈ Finset.range K, g j ≤ _
  linarith

/-- Display `appA:eq:grid-sum` (with `d = |S|`; the proof uses `μ = 4d/√n`):
`1 + ∑_{0 ≤ j < ⌈√n⌉} e^{-j²/16} (1 + (j+1)/√n)^{d/2} ≤ e^{d/(2√n) + d²/n} (2 + 4√π)`.

Status: proved. -/
lemma grid_sum {n : ℕ} (hn : 0 < n) (d : ℕ) :
    1 + ∑ j ∈ Finset.range ⌈Real.sqrt n⌉₊,
        Real.exp (-(j : ℝ) ^ 2 / 16) * Real.sqrt (1 + (j + 1) / Real.sqrt n) ^ d ≤
      Real.exp ((d : ℝ) ^ 2 / n + d / (2 * Real.sqrt n)) * (2 + 4 * Real.sqrt Real.pi) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set sn := Real.sqrt n with hsn
  have hsn0 : 0 < sn := Real.sqrt_pos.mpr hn'
  have hsn2 : sn ^ 2 = n := Real.sq_sqrt hn'.le
  set c0 := (d : ℝ) ^ 2 / n + d / (2 * sn) with hc0
  set μ := 4 * (d : ℝ) / sn with hμ
  have hterm : ∀ j : ℕ, Real.exp (-(j : ℝ) ^ 2 / 16) * Real.sqrt (1 + (j + 1) / sn) ^ d ≤
      Real.exp c0 * Real.exp (-((j : ℝ) - μ) ^ 2 / 16) := by
    intro j
    set y := ((j : ℝ) + 1) / sn with hy_def
    have hy : 0 ≤ y := by positivity
    have h1 : Real.sqrt (1 + y) ≤ Real.exp (y / 2) := by
      rw [show Real.exp (y / 2) = Real.sqrt (Real.exp (y / 2) ^ 2) by
        rw [Real.sqrt_sq (Real.exp_pos _).le]]
      apply Real.sqrt_le_sqrt
      rw [← Real.exp_nat_mul]; push_cast
      rw [show (2 : ℝ) * (y / 2) = y by ring]
      linarith [Real.add_one_le_exp y]
    have h2 : Real.sqrt (1 + y) ^ d ≤ Real.exp (d * (y / 2)) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 d
    calc Real.exp (-(j : ℝ) ^ 2 / 16) * Real.sqrt (1 + y) ^ d
        ≤ Real.exp (-(j : ℝ) ^ 2 / 16) * Real.exp (d * (y / 2)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp c0 * Real.exp (-((j : ℝ) - μ) ^ 2 / 16) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hc0, hμ, hy_def, ← hsn2]
          field_simp
          ring
  have hμ0 : 0 ≤ μ := by positivity
  have hS := sum_range_exp_neg_sq_le hμ0 ⌈sn⌉₊
  have hc00 : 0 ≤ c0 := by positivity
  have he : 1 ≤ Real.exp c0 := Real.one_le_exp hc00
  calc 1 + ∑ j ∈ Finset.range ⌈sn⌉₊,
        Real.exp (-(j : ℝ) ^ 2 / 16) * Real.sqrt (1 + (j + 1) / sn) ^ d
      ≤ 1 + ∑ j ∈ Finset.range ⌈sn⌉₊, Real.exp c0 * Real.exp (-((j : ℝ) - μ) ^ 2 / 16) := by
        have := Finset.sum_le_sum fun j (_ : j ∈ Finset.range ⌈sn⌉₊) ↦ hterm j
        linarith
    _ = 1 + Real.exp c0 * ∑ j ∈ Finset.range ⌈sn⌉₊, Real.exp (-((j : ℝ) - μ) ^ 2 / 16) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp c0 + Real.exp c0 * (1 + 4 * Real.sqrt Real.pi) := by
        gcongr
    _ = Real.exp c0 * (2 + 4 * Real.sqrt Real.pi) := by ring

/-! ### The models -/

namespace Scales

variable (s : Scales) {n p : ℕ} (D : Data n p) (S : Finset (Fin p))

/-- `(n/2) log v(b) + ‖b‖²/(2σ²τ_β²) ≤ n J_S(b)`, from `r_S ≥ 0`. -/
lemma log_v_add_slab_le (hn : 0 < n) (b : S → ℝ) :
    n * Real.log (s.v b) / 2 + sqNorm b / (2 * (s.σ ^ 2 * s.τβ ^ 2)) ≤ n * s.J D S b := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 ≤ s.r D S b / (2 * s.v b) := div_nonneg (s.r_nonneg D S b) (by linarith [s.v_pos b])
  have hslab : (n : ℝ) * (sqNorm b / (2 * n * s.σ ^ 2 * s.τβ ^ 2)) =
      sqNorm b / (2 * (s.σ ^ 2 * s.τβ ^ 2)) := by field_simp
  rw [J_eq, mul_add, mul_add, hslab]
  nlinarith [mul_nonneg hn'.le hr]

/-- The normalized integrand: `exp(n min J_S) exp(-n J_S(b)) = exp(-n{J_S(b) - min J_S}) ≤ 1`. -/
lemma exp_minJ_mul_le_one (b : S → ℝ) :
    Real.exp (n * s.minJ D S) * Real.exp (-(n * s.J D S b)) ≤ 1 := by
  rw [← Real.exp_add, Real.exp_le_one_iff]
  have hbdd : BddBelow (Set.range (s.J D S)) := ⟨0, by rintro _ ⟨b, rfl⟩; exact s.J_nonneg D S b⟩
  have : s.minJ D S ≤ s.J D S b := ciInf_le hbdd b
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- The normalized integrand is integrable. -/
lemma integrable_normalized (hn : 0 < n) :
    Integrable fun b : S → ℝ ↦ Real.exp (n * s.minJ D S) * Real.exp (-(n * s.J D S b)) :=
  (s.integrable_exp_neg_J D hn S).const_mul _

/-- `e^{n min J_S} m_S = ∫ exp(n min J_S) exp(-n J_S(b)) db`. -/
lemma normalized_eq :
    Real.exp (n * s.minJ D S) * s.m D S =
      ∫ b : S → ℝ, Real.exp (n * s.minJ D S) * Real.exp (-(n * s.J D S b)) := by
  rw [m, integral_const_mul]

/-- Lemma `appA:lem:split` (Rank-free split bound), display `appA:eq:split`: for every `v_R ≥ 1`,
with no relation between `n` and `|S|` and no condition on `H_S + κ_S(b̂_S) I`,
`e^{n min J_S} m_S ≤ |B_{|S|}| ((v_R - 1)/ω)^{|S|/2}
  + (e^{2 min J_S}/v_R)^{n/2} (2πσ²τ_β²)^{|S|/2} χ²_{|S|}((v_R - 1)/(ωσ²τ_β²))`.

Status: proved. -/
theorem split_bound (hn : 0 < n) {vR : ℝ} (hvR : 1 ≤ vR) :
    Real.exp (n * s.minJ D S) * s.m D S ≤
      ballVol S.card * Real.sqrt ((vR - 1) / s.ω) ^ S.card
      + Real.sqrt (Real.exp (2 * s.minJ D S) / vR) ^ n
        * Real.sqrt (2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2) ^ S.card
        * chiSqTail S.card ((vR - 1) / (s.ω * s.σ ^ 2 * s.τβ ^ 2)) := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hvR0 : 0 < vR := by linarith
  set c : ℝ := s.σ ^ 2 * s.τβ ^ 2 with hc_def
  have hc : 0 < c := by positivity
  set R2 : ℝ := (vR - 1) / s.ω with hR2
  have hR2n : 0 ≤ R2 := div_nonneg (by linarith) hω.le
  set B : Set (S → ℝ) := {b | sqNorm b ≤ R2} with hB
  have hBm : MeasurableSet B := measurableSet_le continuous_sqNorm.measurable measurable_const
  have hBc : Bᶜ = {b : S → ℝ | R2 < sqNorm b} := by ext b; simp [hB]
  set f : (S → ℝ) → ℝ := fun b ↦ Real.exp (n * s.minJ D S) * Real.exp (-(n * s.J D S b))
  have hf : Integrable f := s.integrable_normalized D S hn
  -- the volume of the ball
  have hvolB : volume B = ENNReal.ofReal (ballVol S.card * Real.sqrt R2 ^ S.card) := by
    have := volume_sqNorm_le (ι := S) (Real.sqrt_nonneg R2)
    rwa [Real.sq_sqrt hR2n, Fintype.card_coe] at this
  have hBfin : volume B ≠ ⊤ := by rw [hvolB]; exact ENNReal.ofReal_ne_top
  have hin : ∫ b in B, f b ≤ ballVol S.card * Real.sqrt R2 ^ S.card := by
    calc ∫ b in B, f b ≤ ∫ b in B, (1 : ℝ) :=
          setIntegral_mono_on hf.integrableOn (integrableOn_const hBfin) hBm
            fun b _ ↦ s.exp_minJ_mul_le_one D S b
      _ = ballVol S.card * Real.sqrt R2 ^ S.card := by
          rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hvolB,
            ENNReal.toReal_ofReal (by have := ballVol_pos S.card; positivity)]
  -- outside the ball
  set C : ℝ := Real.sqrt (Real.exp (2 * s.minJ D S) / vR) ^ n with hC
  have hCeq : C = Real.exp (n * s.minJ D S - n * Real.log vR / 2) := by
    have h1 : Real.exp (2 * s.minJ D S) / vR =
        Real.exp (s.minJ D S - Real.log vR / 2) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_log hvR0]
      rw [← Real.exp_sub, Real.log_exp]; congr 1; push_cast; ring
    rw [hC, h1, Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 1; ring
  have hout : ∫ b in Bᶜ, f b ≤ C * (Real.sqrt (2 * Real.pi * c) ^ S.card
      * chiSqTail S.card (R2 / c)) := by
    have hg := integrable_exp_neg_sqNorm_div (ι := S) hc
    calc ∫ b in Bᶜ, f b ≤ ∫ b in Bᶜ, C * Real.exp (-(sqNorm b) / (2 * c)) := by
          refine setIntegral_mono_on hf.integrableOn (hg.const_mul C).integrableOn hBm.compl ?_
          intro b hb
          rw [hBc] at hb
          have hb' : R2 < sqNorm b := hb
          have hv : vR < s.v b := by
            unfold v; rw [hR2, div_lt_iff₀ hω] at hb'; linarith
          have hlog : Real.log vR ≤ Real.log (s.v b) := Real.log_le_log hvR0 hv.le
          have hJ := s.log_v_add_slab_le D S hn b
          simp only [f]
          rw [hCeq, ← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have : sqNorm b / (2 * c) = -(-(sqNorm b) / (2 * c)) := by ring
          nlinarith [mul_le_mul_of_nonneg_left hlog hn'.le]
      _ = C * (Real.sqrt (2 * Real.pi * c) ^ S.card * chiSqTail S.card (R2 / c)) := by
          rw [integral_const_mul, hBc, setIntegral_exp_neg_sqNorm_div hc, Fintype.card_coe]
  have htot := integral_add_compl hBm hf
  rw [normalized_eq, ← htot]
  have e1 : R2 / c = (vR - 1) / (s.ω * s.σ ^ 2 * s.τβ ^ 2) := by
    rw [hR2, hc_def, div_div]; ring_nf
  have e2 : 2 * Real.pi * c = 2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2 := by rw [hc_def]; ring
  rw [e1, e2] at hout
  calc _ ≤ ballVol S.card * Real.sqrt R2 ^ S.card
        + C * (Real.sqrt (2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2) ^ S.card
          * chiSqTail S.card ((vR - 1) / (s.ω * s.σ ^ 2 * s.τβ ^ 2))) := add_le_add hin hout
    _ = _ := by ring

/-- `J_S(0) = ‖Y‖²/(2nσ²)`. -/
lemma J_zero : s.J D S 0 = sqNorm D.Y / (2 * n * s.σ ^ 2) := by
  simp [J, v, resid, sqNorm]

/-- `R_∞ = [{exp(2‖Y‖²/(nσ²) + 4) - 1}/ω]^{1/2}`, the radius of the far tail. -/
noncomputable def Rinf : ℝ :=
  Real.sqrt ((Real.exp (2 * sqNorm D.Y / (n * s.σ ^ 2) + 4) - 1) / s.ω)

/-- `R_∞² = {exp(2‖Y‖²/(nσ²) + 4) - 1}/ω`. -/
lemma Rinf_sq : s.Rinf D ^ 2 = (Real.exp (2 * sqNorm D.Y / (n * s.σ ^ 2) + 4) - 1) / s.ω := by
  have hσ := s.σ_pos
  have h : 0 ≤ 2 * sqNorm D.Y / (n * s.σ ^ 2) + 4 := by
    have := sqNorm_nonneg D.Y; positivity
  exact Real.sq_sqrt (div_nonneg (by linarith [Real.one_le_exp h]) s.ω_pos.le)

/-- The shell Gaussian `exp[-n hᵀ{H_S + κ_S(b̂) I}h/(2θ v(b̂))]`, `h = b - b̂`. -/
noncomputable def shellG (bh : S → ℝ) (θ : ℝ) (b : S → ℝ) : ℝ :=
  Real.exp (-(n * ((b - bh) ⬝ᵥ (s.Hk D S (s.κ D S bh) *ᵥ (b - bh)))) / (2 * θ * s.v bh))

/-- The Gaussian integral of a variance shell: for `θ > 0` and `H_S + κ_S(b̂) I ≻ 0`,
`∫ exp[-n hᵀ{H_S + κ I}h/(2θ v(b̂))] db = θ^{|S|/2} (2π v(b̂)/n)^{|S|/2} det(H_S + κ I)^{-1/2}`,
`h = b - b̂`. -/
lemma integral_shell (hn : 0 < n) {bh : S → ℝ} (hpd : (s.Hk D S (s.κ D S bh)).PosDef) {θ : ℝ}
    (hθ : 0 < θ) :
    Integrable (s.shellG D S bh θ) ∧
      ∫ b, s.shellG D S bh θ b = Real.sqrt θ ^ S.card *
        (Real.sqrt (2 * Real.pi * s.v bh / n) ^ S.card
          / Real.sqrt (s.Hk D S (s.κ D S bh)).det) := by
  unfold shellG
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos bh
  set M := s.Hk D S (s.κ D S bh) with hM
  set k : ℝ := n / (θ * s.v bh) with hk
  have hk0 : 0 < k := by positivity
  have hA : (k • M).PosDef := hpd.smul hk0
  set F : (S → ℝ) → ℝ := fun x ↦ Real.exp (-(x ⬝ᵥ ((k • M) *ᵥ x)) / 2 + 0 ⬝ᵥ x)
  have hpt : ∀ b : S → ℝ, Real.exp (-(n * ((b - bh) ⬝ᵥ (M *ᵥ (b - bh)))) / (2 * θ * s.v bh))
      = F (b - bh) := by
    intro b
    simp only [F, smul_mulVec, dotProduct_smul, smul_eq_mul, zero_dotProduct, add_zero, hk]
    congr 1; field_simp
  simp_rw [hpt]
  refine ⟨(integrable_exp_quad_add_linear (k • M) hA 0).comp_sub_right bh, ?_⟩
  rw [integral_sub_right_eq_self F bh, integral_exp_quad_add_linear (k • M) hA 0]
  simp only [mulVec_zero, dotProduct_zero, zero_div, Real.exp_zero, mul_one]
  have hdet : 0 < M.det := hpd.det_pos
  rw [det_smul, Fintype.card_coe, Real.sqrt_mul (pow_nonneg hk0.le _) M.det, sqrt_pow_eq hk0.le]
  have hkey : Real.sqrt θ * Real.sqrt (2 * Real.pi * s.v bh / n) * Real.sqrt k
      = Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul hθ.le, ← Real.sqrt_mul (by positivity), hk]
    congr 1; field_simp
  rw [← hkey, mul_pow, mul_pow]
  have : 0 < Real.sqrt k ^ S.card := by positivity
  have : 0 < Real.sqrt M.det := Real.sqrt_pos.mpr hdet
  field_simp

/-- The annulus `{v(b) > 2 v(b̂), ‖b‖ ≤ R_∞}`, written as a difference of two balls. -/
noncomputable def annulus (bh : S → ℝ) : Set (S → ℝ) :=
  {b | sqNorm b ≤ s.Rinf D ^ 2} \ {b | sqNorm b ≤ Real.sqrt ((2 * s.v bh - 1) / s.ω) ^ 2}

/-- The pointwise layered bound: the normalized integrand is at most the sum of the shell Gaussians
weighted by the variance terms at the inner edges, the annulus indicator and the far-tail
Gaussian. -/
lemma pointwise_layer (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh) (b : S → ℝ) :
    Real.exp (n * s.minJ D S) * Real.exp (-(n * s.J D S b)) ≤
      s.shellG D S bh 1 b
      + ∑ j ∈ Finset.range ⌈Real.sqrt n⌉₊,
          Real.exp (-(j : ℝ) ^ 2 / 16) * s.shellG D S bh (1 + (j + 1) / Real.sqrt n) b
      + (s.annulus D S bh).indicator (fun _ ↦ Real.exp (-(n / 2 * (Real.log 2 - 1 / 2)))) b
      + Real.exp (-(2 * n)) * Real.exp (-(sqNorm b) / (2 * (s.σ ^ 2 * s.τβ ^ 2))) := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos bh; have hvb := s.v_pos b
  have hv1 := s.one_le_v bh
  set q := (b - bh) ⬝ᵥ (s.Hk D S (s.κ D S bh) *ᵥ (b - bh)) with hq
  have hq0 : 0 ≤ q := s.quad_nonneg_of_isMinimizer D S hn hbh _
  have hexp := s.expansion_min D S hn hbh b
  have htail := s.expansion_tail_nonneg (n := n) S (bh := bh) b
  set E1 := (Real.log (s.v b / s.v bh) + s.v bh / s.v b - 1) / 2 with hE1
  set E2 := (s.v b - s.v bh) ^ 2 / (2 * n * s.ω * s.σ ^ 2 * s.τβ ^ 2 * s.v b) with hE2
  have hE2 : 0 ≤ E2 := div_nonneg (sq_nonneg _) (by positivity)
  set u := s.v b / s.v bh with hu
  have hE1u : E1 = (Real.log u + u⁻¹ - 1) / 2 := by rw [hE1, hu, inv_div]
  have hLHS : Real.exp (n * s.minJ D S) * Real.exp (-(n * s.J D S b)) =
      Real.exp (-(n * (s.J D S b - s.minJ D S))) := by
    rw [← Real.exp_add]; ring_nf
  have h0G : ∀ θ, 0 ≤ s.shellG D S bh θ b := fun θ ↦ (Real.exp_pos _).le
  have h0sum : 0 ≤ ∑ j ∈ Finset.range ⌈Real.sqrt n⌉₊,
      Real.exp (-(j : ℝ) ^ 2 / 16) * s.shellG D S bh (1 + (j + 1) / Real.sqrt n) b :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.exp_pos _).le (h0G _)
  have h0ind : 0 ≤ (s.annulus D S bh).indicator
      (fun _ ↦ Real.exp (-(n / 2 * (Real.log 2 - 1 / 2)))) b :=
    Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) b
  have h0tail : 0 ≤ Real.exp (-(2 * n)) * Real.exp (-(sqNorm b) / (2 * (s.σ ^ 2 * s.τβ ^ 2))) := by
    positivity
  have hsqb : sqNorm b = (s.v b - 1) / s.ω := sqNorm_eq_v s S b
  have h0G1 := h0G 1
  by_cases hD : s.Rinf D ^ 2 < sqNorm b
  · -- the far tail
    suffices h : Real.exp (-(n * (s.J D S b - s.minJ D S))) ≤
        Real.exp (-(2 * n)) * Real.exp (-(sqNorm b) / (2 * (s.σ ^ 2 * s.τβ ^ 2))) by
      rw [hLHS]; linarith
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    set L := 2 * sqNorm D.Y / (n * s.σ ^ 2) + 4 with hL
    have hvL : Real.exp L < s.v b := by
      rw [Rinf_sq, div_lt_iff₀ hω] at hD
      unfold v; linarith
    have hlog : L < Real.log (s.v b) := (Real.lt_log_iff_exp_lt hvb).mpr hvL
    have hJ := s.log_v_add_slab_le D S hn b
    have hmin : s.minJ D S ≤ s.J D S 0 := by
      rw [← (s.isMinimizer_iff D S bh).mp hbh]; exact hbh 0
    rw [J_zero] at hmin
    have hnL : n * L / 2 = sqNorm D.Y / s.σ ^ 2 + 2 * n := by rw [hL]; field_simp; ring
    have hnJ0 : n * (sqNorm D.Y / (2 * n * s.σ ^ 2)) = sqNorm D.Y / (2 * s.σ ^ 2) := by
      field_simp
    have hY : 0 ≤ sqNorm D.Y / (2 * s.σ ^ 2) := div_nonneg (sqNorm_nonneg _) (by positivity)
    have hY2 : sqNorm D.Y / s.σ ^ 2 = 2 * (sqNorm D.Y / (2 * s.σ ^ 2)) := by field_simp
    have h1 := mul_le_mul_of_nonneg_left hmin hn'.le
    have h2 := mul_lt_mul_of_pos_left hlog hn'
    have : sqNorm b / (2 * (s.σ ^ 2 * s.τβ ^ 2)) =
        -(-(sqNorm b) / (2 * (s.σ ^ 2 * s.τβ ^ 2))) := by ring
    nlinarith
  by_cases hA : s.v b ≤ s.v bh
  · -- the central shell
    suffices h : Real.exp (-(n * (s.J D S b - s.minJ D S))) ≤ s.shellG D S bh 1 b by
      rw [hLHS]; linarith
    unfold shellG
    apply Real.exp_le_exp.mpr
    have h1 : q / (2 * s.v bh) ≤ q / (2 * s.v b) :=
      div_le_div_of_nonneg_left hq0 (by positivity) (by linarith)
    have h2 : q / (2 * s.v bh) ≤ s.J D S b - s.minJ D S := by
      rw [hexp]; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hn'.le
    have : -(n * q) / (2 * 1 * s.v bh) = -(n * (q / (2 * s.v bh))) := by ring
    rw [this]; linarith
  by_cases hB : s.v b ≤ 2 * s.v bh
  · -- a shell `θ_{k-1} v(b̂) < v(b) ≤ θ_k v(b̂)`
    have hu1 : 1 < u := by rw [hu, one_lt_div hv]; linarith
    have hu2 : u ≤ 2 := by rw [hu, div_le_iff₀ hv]; linarith
    set sn := Real.sqrt n with hsn
    have hsn0 : 0 < sn := Real.sqrt_pos.mpr hn'
    have hsn2 : sn ^ 2 = n := Real.sq_sqrt hn'.le
    set x0 := (u - 1) * sn with hx0
    have hx00 : 0 < x0 := mul_pos (by linarith) hsn0
    have hx0n : x0 ≤ sn := by rw [hx0]; nlinarith
    set c0 := ⌈x0⌉₊ with hc0
    have hc00 : 0 < c0 := Nat.ceil_pos.mpr hx00
    set j := c0 - 1 with hj
    have hj1 : ((j : ℕ) : ℝ) + 1 = c0 := by
      have : j + 1 = c0 := Nat.sub_add_cancel hc00
      exact_mod_cast this
    have hjlt : (j : ℝ) < x0 := by
      have := Nat.ceil_lt_add_one hx00.le; rw [← hc0] at this; linarith
    have hjle : x0 ≤ (j : ℝ) + 1 := by rw [hj1]; exact Nat.le_ceil x0
    have hjK : j ∈ Finset.range ⌈Real.sqrt n⌉₊ := by
      have : c0 ≤ ⌈Real.sqrt n⌉₊ := Nat.ceil_mono hx0n
      rw [Finset.mem_range]; omega
    set θ := 1 + ((j : ℝ) + 1) / sn with hθ
    have huθ : u ≤ θ := by
      rw [hθ, ← sub_le_iff_le_add', le_div_iff₀ hsn0]; linarith
    set x := (j : ℝ) / sn with hx
    have hx0' : 0 ≤ x := by positivity
    have hx1 : 1 + x ≤ u := by
      rw [hx, ← le_sub_iff_add_le', div_le_iff₀ hsn0]; linarith
    have hlogb := sq_div_eight_le_log_add_inv hx0' (by linarith) hx1
    have hnx : n * (x ^ 2 / 16) = (j : ℝ) ^ 2 / 16 := by
      rw [hx, ← hsn2]; field_simp
    have hθ0 : 0 < θ := by positivity
    have hvθ : s.v b ≤ θ * s.v bh := by
      have : s.v b = u * s.v bh := by rw [hu]; field_simp
      rw [this]; exact mul_le_mul_of_nonneg_right huθ hv.le
    have h1 : q / (2 * θ * s.v bh) ≤ q / (2 * s.v b) :=
      div_le_div_of_nonneg_left hq0 (by positivity) (by linarith)
    have h2 : q / (2 * θ * s.v bh) + x ^ 2 / 16 ≤ s.J D S b - s.minJ D S := by
      rw [hexp]; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hn'.le
    suffices h : Real.exp (-(n * (s.J D S b - s.minJ D S))) ≤
        Real.exp (-(j : ℝ) ^ 2 / 16) * s.shellG D S bh θ b by
      have hle := Finset.single_le_sum (f := fun j : ℕ ↦
        Real.exp (-(j : ℝ) ^ 2 / 16) * s.shellG D S bh (1 + (j + 1) / Real.sqrt n) b)
        (fun j _ ↦ mul_nonneg (Real.exp_pos _).le (h0G _)) hjK
      rw [hLHS]; linarith
    unfold shellG
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : -(n * q) / (2 * θ * s.v bh) = -(n * (q / (2 * θ * s.v bh))) := by ring
    rw [mul_add, hnx] at h3
    rw [this]; linarith
  · -- the annulus
    have hu2 : 2 ≤ u := by rw [hu, le_div_iff₀ hv]; linarith
    have hlog2 := log_two_sub_half_le hu2
    have hmem : b ∈ s.annulus D S bh := by
      refine ⟨not_lt.mp hD, ?_⟩
      simp only [Set.mem_ofPred_eq, not_le]
      rw [Real.sq_sqrt (div_nonneg (by linarith) hω.le), hsqb]
      exact div_lt_div_of_pos_right (by linarith) hω
    rw [Set.indicator_of_mem hmem]
    suffices h : Real.exp (-(n * (s.J D S b - s.minJ D S))) ≤
        Real.exp (-(n / 2 * (Real.log 2 - 1 / 2))) by
      rw [hLHS]; linarith
    apply Real.exp_le_exp.mpr
    have h1 : 0 ≤ q / (2 * s.v b) := div_nonneg hq0 (by positivity)
    have h2 : (Real.log 2 - 1 / 2) / 2 ≤ s.J D S b - s.minJ D S := by
      rw [hexp]; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hn'.le
    linarith

/-- `a_S ≥ 0` when `H_S + κ_S(b̂) I ≻ 0`. -/
lemma aS_nonneg_of_posDef (hn : 0 < n) {bh : S → ℝ} (hpd : (s.Hk D S (s.κ D S bh)).PosDef) :
    0 ≤ s.aS D S bh := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv := s.v_pos bh
  have h := hpd.inv.posSemidef.dotProduct_mulVec_nonneg bh
  simp only [star_trivial] at h
  unfold aS
  exact mul_nonneg (by positivity) h

/-- The volume of the annulus: `vol{v(b) > 2v(b̂), ‖b‖ ≤ R_∞} ≤
|B_{|S|}| (R_∞^{|S|} - {(2v(b̂) - 1)/ω}^{|S|/2})_+`. -/
lemma measureReal_annulus_le (bh : S → ℝ) :
    volume.real (s.annulus D S bh) ≤ ballVol S.card *
      max 0 (s.Rinf D ^ S.card - Real.sqrt ((2 * s.v bh - 1) / s.ω) ^ S.card) := by
  set R := s.Rinf D with hRdef
  set ρ := Real.sqrt ((2 * s.v bh - 1) / s.ω) with hρdef
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hB0 := (ballVol_pos S.card).le
  have hball : ∀ r : ℝ, 0 ≤ r →
      volume.real {b : S → ℝ | sqNorm b ≤ r ^ 2} = ballVol S.card * r ^ S.card := by
    intro r hr
    rw [measureReal_def, volume_sqNorm_le hr, Fintype.card_coe,
      ENNReal.toReal_ofReal (by positivity)]
  have hfin : ∀ r : ℝ, 0 ≤ r → volume {b : S → ℝ | sqNorm b ≤ r ^ 2} ≠ ⊤ := by
    intro r hr; rw [volume_sqNorm_le hr]; exact ENNReal.ofReal_ne_top
  rcases le_or_gt ρ R with h | h
  · have hsub : {b : S → ℝ | sqNorm b ≤ ρ ^ 2} ⊆ {b | sqNorm b ≤ R ^ 2} :=
      fun b hb ↦ le_trans hb (pow_le_pow_left₀ hρ h 2)
    rw [annulus, measureReal_sdiff hsub
      (measurableSet_le continuous_sqNorm.measurable measurable_const) (hfin R hR),
      hball R hR, hball ρ hρ, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hB0
  · have : s.annulus D S bh = ∅ :=
      Set.sdiff_eq_empty.mpr fun b hb ↦ le_trans hb (pow_le_pow_left₀ hR h.le 2)
    rw [this, measureReal_empty]
    exact mul_nonneg hB0 (le_max_left _ _)

/-- Integrating the pointwise layered bound: with `L = (2π v(b̂)/n)^{|S|/2} det(H_S + κ I)^{-1/2}`,
`e^{n min J_S} m_S ≤ L (1 + ∑_{0 ≤ j < ⌈√n⌉} e^{-j²/16} (1 + (j+1)/√n)^{|S|/2}) + Ñ_S T^{lay}_S`. -/
lemma normalized_le_layers (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh)
    (hpd : (s.Hk D S (s.κ D S bh)).PosDef) :
    Real.exp (n * s.minJ D S) * s.m D S ≤
      Real.sqrt (2 * Real.pi * s.v bh / n) ^ S.card / Real.sqrt (s.Hk D S (s.κ D S bh)).det *
        (1 + ∑ j ∈ Finset.range ⌈Real.sqrt n⌉₊,
          Real.exp (-(j : ℝ) ^ 2 / 16) * Real.sqrt (1 + (j + 1) / Real.sqrt n) ^ S.card)
      + (Real.exp (-(n / 2 * (Real.log 2 - 1 / 2))) * ballVol S.card
          * max 0 (s.Rinf D ^ S.card - Real.sqrt ((2 * s.v bh - 1) / s.ω) ^ S.card)
        + Real.exp (-(n : ℝ)) * Real.sqrt (2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2) ^ S.card) := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  set c : ℝ := s.σ ^ 2 * s.τβ ^ 2 with hc_def
  have hc : 0 < c := by positivity
  set L := Real.sqrt (2 * Real.pi * s.v bh / n) ^ S.card / Real.sqrt (s.Hk D S (s.κ D S bh)).det
  set e1 := Real.exp (-(n / 2 * (Real.log 2 - 1 / 2)))
  set K := ⌈Real.sqrt n⌉₊
  set θ : ℕ → ℝ := fun j ↦ 1 + (j + 1) / Real.sqrt n with hθ
  have hθ0 : ∀ j, 0 < θ j := fun j ↦ by simp only [hθ]; positivity
  have hG := fun t (ht : 0 < t) ↦ s.integral_shell D S hn hpd ht
  have hAm : MeasurableSet (s.annulus D S bh) :=
    (measurableSet_le continuous_sqNorm.measurable measurable_const).diff
      (measurableSet_le continuous_sqNorm.measurable measurable_const)
  have hAfin : volume (s.annulus D S bh) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.sdiff_subset)
    rw [volume_sqNorm_le (show 0 ≤ s.Rinf D from Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hgs := integrable_exp_neg_sqNorm_div (ι := S) hc
  have i1 := (hG 1 one_pos).1
  have i2 : Integrable fun b ↦ ∑ j ∈ Finset.range K,
      Real.exp (-(j : ℝ) ^ 2 / 16) * s.shellG D S bh (θ j) b :=
    integrable_finsetSum _ fun j _ ↦ (hG _ (hθ0 j)).1.const_mul _
  have i3 : Integrable ((s.annulus D S bh).indicator fun _ ↦ e1) :=
    (integrableOn_const hAfin).integrable_indicator hAm
  have i4 : Integrable fun b : S → ℝ ↦ Real.exp (-(2 * n)) * Real.exp (-(sqNorm b) / (2 * c)) :=
    hgs.const_mul _
  have hle := integral_mono (s.integrable_normalized D S hn) (((i1.add i2).add i3).add i4)
    fun b ↦ s.pointwise_layer D S hn hbh b
  rw [← normalized_eq] at hle
  rw [integral_add' ((i1.add i2).add i3) i4, integral_add' (i1.add i2) i3, integral_add' i1 i2,
    integral_finsetSum _ fun j _ ↦ (hG _ (hθ0 j)).1.const_mul _, (hG 1 one_pos).2,
    integral_indicator_const _ hAm, integral_const_mul, integral_exp_neg_sqNorm_div hc,
    Fintype.card_coe] at hle
  have hsum : ∑ j ∈ Finset.range K, ∫ b, Real.exp (-(j : ℝ) ^ 2 / 16) * s.shellG D S bh (θ j) b
      = L * ∑ j ∈ Finset.range K, Real.exp (-(j : ℝ) ^ 2 / 16) * Real.sqrt (θ j) ^ S.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, (hG _ (hθ0 j)).2]; ring
  rw [hsum, Real.sqrt_one, one_pow, one_mul, smul_eq_mul] at hle
  have hvol := s.measureReal_annulus_le D S bh
  have he1 : 0 ≤ e1 := (Real.exp_pos _).le
  have hexp : Real.exp (-(2 * (n : ℝ))) ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hpow : 0 ≤ Real.sqrt (2 * Real.pi * c) ^ S.card := by positivity
  have hc2 : 2 * Real.pi * c = 2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2 := by rw [hc_def]; ring
  rw [hc2] at hle hpow
  have h1 := mul_le_mul_of_nonneg_left hvol he1
  have h2 := mul_le_mul_of_nonneg_right hexp hpow
  calc _ ≤ _ := hle
    _ ≤ _ := by simp only [θ]; nlinarith

/-- The tail ratio `T^{lay}_S = Ñ_S^{-1}[e^{-(n/2)(log 2 - 1/2)} |B_{|S|}|
(R_∞^{|S|} - {(2v(b̂) - 1)/ω}^{|S|/2})_+ + e^{-n} (2πσ²τ_β²)^{|S|/2}]`
of `appA:lem:layered-rate`. -/
noncomputable def Tlay (bh : S → ℝ) : ℝ :=
  (Real.exp (-(n / 2 * (Real.log 2 - 1 / 2))) * ballVol S.card
      * max 0 (s.Rinf D ^ S.card - Real.sqrt ((2 * s.v bh - 1) / s.ω) ^ S.card)
    + Real.exp (-(n : ℝ)) * Real.sqrt (2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2) ^ S.card)
    / s.Ntilde D S bh

variable [Nonempty S]

/-- `Ñ_S > 0` when `H_S + κ_S(b̂) I ≻ 0`. -/
lemma Ntilde_pos (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh)
    (hpd : (s.Hk D S (s.κ D S bh)).PosDef) : 0 < s.Ntilde D S bh := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hdet := (s.hess_posDef_and_lamMin D S hn hbh hpd).1.det_pos
  unfold Ntilde
  have : 0 < Real.sqrt (2 * Real.pi / n) := Real.sqrt_pos.mpr (by positivity)
  exact div_pos (pow_pos this _) (Real.sqrt_pos.mpr hdet)

/-- Lemma `appA:lem:layered-rate` (Layered-shell upper bound), display `appA:eq:layered-rate`: for
nonempty `S` with `H_S + κ_S(b̂) I ≻ 0` at a global minimizer `b̂`,
`log(e^{n min J_S} m_S / Ñ_S) ≤ ½ log(1 + a_S) + |S|²/n + |S|/(2√n) + 2.21 + log(1 + T^{lay}_S)`.

Status: proved. -/
theorem layered_rate (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh)
    (hpd : (s.Hk D S (s.κ D S bh)).PosDef) :
    Real.log (Real.exp (n * s.minJ D S) * s.m D S / s.Ntilde D S bh) ≤
      Real.log (1 + s.aS D S bh) / 2 + (S.card : ℝ) ^ 2 / n + S.card / (2 * Real.sqrt n) + 2.21
        + Real.log (1 + s.Tlay D S bh) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set L := Real.sqrt (2 * Real.pi * s.v bh / n) ^ S.card / Real.sqrt (s.Hk D S (s.κ D S bh)).det
  set N := s.Ntilde D S bh with hN
  set a := s.aS D S bh with ha_def
  have ha : 0 ≤ a := s.aS_nonneg_of_posDef D S hn hpd
  have hN0 : 0 < N := s.Ntilde_pos D S hn hbh hpd
  have hs1 : 1 ≤ Real.sqrt (1 + a) := Real.one_le_sqrt.mpr (by linarith)
  have hL : L = N * Real.sqrt (1 + a) := by
    rw [hN, s.Ntilde_eq D S hn hbh hpd, ← ha_def]
    have : 0 < Real.sqrt (1 + a) := by linarith
    field_simp
    rfl
  set c0 := (S.card : ℝ) ^ 2 / n + S.card / (2 * Real.sqrt n) with hc0
  set X := Real.exp c0 * (2 + 4 * Real.sqrt Real.pi) with hX
  have hX1 : 1 ≤ X := by
    have : 1 ≤ Real.exp c0 := Real.one_le_exp (by positivity)
    have : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
    nlinarith
  have hgrid := grid_sum hn S.card
  rw [← hc0, ← hX] at hgrid
  set T := s.Tlay D S bh with hT
  set num := Real.exp (-(n / 2 * (Real.log 2 - 1 / 2))) * ballVol S.card
      * max 0 (s.Rinf D ^ S.card - Real.sqrt ((2 * s.v bh - 1) / s.ω) ^ S.card)
    + Real.exp (-(n : ℝ)) * Real.sqrt (2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2) ^ S.card with hnum
  have hnum0 : 0 ≤ num := by
    have := ballVol_pos S.card
    have : 0 ≤ max 0 (s.Rinf D ^ S.card - Real.sqrt ((2 * s.v bh - 1) / s.ω) ^ S.card) :=
      le_max_left _ _
    positivity
  have hNT : N * T = num := by rw [hT, Tlay, ← hnum, ← hN]; field_simp
  have hT0 : 0 ≤ T := by rw [hT, Tlay]; exact div_nonneg hnum0 hN0.le
  have hmain := s.normalized_le_layers D S hn hbh hpd
  rw [← hnum] at hmain
  set M := Real.exp (n * s.minJ D S) * s.m D S with hM
  have hM0 : 0 < M := mul_pos (Real.exp_pos _) (s.m_pos_and_le D S hn).1
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have h1 : M ≤ N * (Real.sqrt (1 + a) * X) + N * T := by
    calc M ≤ _ := hmain
      _ ≤ L * X + num := by gcongr
      _ = _ := by rw [hL, hNT]; ring
  have h2 : M / N ≤ Real.sqrt (1 + a) * X * (1 + T) := by
    rw [div_le_iff₀ hN0]
    have : T ≤ Real.sqrt (1 + a) * X * T := by
      have : 1 ≤ Real.sqrt (1 + a) * X := by nlinarith
      nlinarith
    nlinarith
  have h3 := Real.log_le_log (div_pos hM0 hN0) h2
  have hsq0 : 0 < Real.sqrt (1 + a) := by linarith
  have hX0 : 0 < X := by linarith
  rw [Real.log_mul (by positivity) (by linarith), Real.log_mul hsq0.ne' hX0.ne',
    Real.log_sqrt (by linarith), hX, Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_exp] at h3
  have := log_two_add_four_sqrt_pi_lt
  linarith

/-- Lemma `appA:lem:layered-rate`, bound on the tail ratio: since
`Ñ_S^{-1} ≤ (n λ_1{∇²J_S(b̂)}/(2π))^{|S|/2}`,
`T^{lay}_S ≤ |B_{|S|}| (n λ_1 R_∞²/(2π))^{|S|/2} e^{-(n/2)(log 2 - 1/2)}
  + (n λ_1 σ²τ_β²)^{|S|/2} e^{-n}`, with `λ_1 = λ_1{∇²J_S(b̂)}`.

Status: proved. -/
theorem Tlay_le (hn : 0 < n) {bh : S → ℝ} (hbh : s.IsMinimizer D S bh)
    (hpd : (s.Hk D S (s.κ D S bh)).PosDef) :
    s.Tlay D S bh ≤
      ballVol S.card * Real.sqrt (n * lamMax (s.hess D S bh) * s.Rinf D ^ 2 / (2 * Real.pi))
          ^ S.card * Real.exp (-(n / 2 * (Real.log 2 - 1 / 2)))
        + Real.sqrt (n * lamMax (s.hess D S bh) * (s.σ ^ 2 * s.τβ ^ 2)) ^ S.card
          * Real.exp (-(n : ℝ)) := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set M := s.hess D S bh with hMdef
  set lam := lamMax M with hlam
  have hpdM := (s.hess_posDef_and_lamMin D S hn hbh hpd).1
  have hquad : ∀ x : S → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x) := fun x ↦ by
    have := hpdM.posSemidef.dotProduct_mulVec_nonneg x
    simpa only [star_trivial] using this
  have hdet_le : M.det ≤ lam ^ S.card := by
    have := det_le_pow (s.hess_transpose D S bh) hquad (quad_le_lamMax_mul M)
    rwa [Fintype.card_coe] at this
  have hlam0 : 0 < lam := by
    obtain ⟨m, hm, hmq⟩ := exists_pos_mul_le_quad_of_posDef hpdM
    exact lt_of_lt_of_le hm ((le_lamMin hmq).trans (lamMin_le_lamMax M))
  have hdet0 : 0 < M.det := hpdM.det_pos
  -- `Ñ⁻¹ ≤ (n λ_1/(2π))^{|S|/2}`
  have hinv : 1 / s.Ntilde D S bh ≤ Real.sqrt (n * lam / (2 * Real.pi)) ^ S.card := by
    unfold Ntilde
    rw [← hMdef, one_div_div]
    have hA : 0 < Real.sqrt (2 * Real.pi / n) ^ S.card := by positivity
    rw [div_le_iff₀ hA, ← mul_pow, ← Real.sqrt_mul (by positivity)]
    have : n * lam / (2 * Real.pi) * (2 * Real.pi / n) = lam := by field_simp
    rw [this, ← sqrt_pow_eq hlam0.le]
    exact Real.sqrt_le_sqrt hdet_le
  set R := s.Rinf D
  set ρ := Real.sqrt ((2 * s.v bh - 1) / s.ω)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hmax : max 0 (R ^ S.card - ρ ^ S.card) ≤ R ^ S.card :=
    max_le (by positivity) (by linarith [pow_nonneg hρ S.card])
  set e1 := Real.exp (-(n / 2 * (Real.log 2 - 1 / 2)))
  set g := Real.sqrt (n * lam / (2 * Real.pi)) ^ S.card
  have hB := (ballVol_pos S.card).le
  have hnum : e1 * ballVol S.card * max 0 (R ^ S.card - ρ ^ S.card)
      + Real.exp (-(n : ℝ)) * Real.sqrt (2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2) ^ S.card ≤
      e1 * ballVol S.card * R ^ S.card
      + Real.exp (-(n : ℝ)) * Real.sqrt (2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2) ^ S.card := by
    gcongr
  have hnum0 : 0 ≤ e1 * ballVol S.card * max 0 (R ^ S.card - ρ ^ S.card)
      + Real.exp (-(n : ℝ)) * Real.sqrt (2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2) ^ S.card := by
    have := le_max_left 0 (R ^ S.card - ρ ^ S.card)
    positivity
  have hg1 : g * R ^ S.card =
      Real.sqrt (n * lam * R ^ 2 / (2 * Real.pi)) ^ S.card := by
    rw [← mul_pow, show n * lam * R ^ 2 / (2 * Real.pi) = n * lam / (2 * Real.pi) * R ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hR]
  have hg2 : g * Real.sqrt (2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2) ^ S.card =
      Real.sqrt (n * lam * (s.σ ^ 2 * s.τβ ^ 2)) ^ S.card := by
    rw [← mul_pow, ← Real.sqrt_mul (by positivity)]
    congr 2; field_simp
  calc s.Tlay D S bh
      = (e1 * ballVol S.card * max 0 (R ^ S.card - ρ ^ S.card)
          + Real.exp (-(n : ℝ)) * Real.sqrt (2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2) ^ S.card)
        * (1 / s.Ntilde D S bh) := by rw [Tlay]; ring
    _ ≤ (e1 * ballVol S.card * R ^ S.card
          + Real.exp (-(n : ℝ)) * Real.sqrt (2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2) ^ S.card) * g := by
        have h1 : 0 ≤ 1 / s.Ntilde D S bh := by
          have := s.Ntilde_pos D S hn hbh hpd; positivity
        calc _ ≤ (e1 * ballVol S.card * R ^ S.card
              + Real.exp (-(n : ℝ)) * Real.sqrt (2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2) ^ S.card)
              * (1 / s.Ntilde D S bh) := mul_le_mul_of_nonneg_right hnum h1
          _ ≤ _ := mul_le_mul_of_nonneg_left hinv (le_trans hnum0 hnum)
    _ = ballVol S.card * (g * R ^ S.card) * e1
        + g * Real.sqrt (2 * Real.pi * s.σ ^ 2 * s.τβ ^ 2) ^ S.card * Real.exp (-(n : ℝ)) := by
        ring
    _ = _ := by rw [hg1, hg2]

end Scales

end BayesEIVR
