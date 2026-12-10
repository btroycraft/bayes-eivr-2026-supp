import BayesEIVR.AppA.OmitAux4

/-!
# Tools for the omission comparison, V: variances and three scalars

Paper: Appendix A, proof of Theorem `appA:thm:omit`, the step "The next step bounds variances and
three scalars" (parts (a)-(c)).

On the ball `‖x - b̂_U‖ ≤ r/2`: `‖x‖ ≤ B_r`, `1 ≤ v ≤ v_r`, `0 ≤ r_U/v ≤ C_y + λ₊r²/4`,
`|κ_U| ≤ C₁₆` (`ball_bounds`) and `v ι ≤ C₇` (`iota_bounds`). For the conditional measure at a
point of the profile path: the scalars `s_θ = n E[θ/v_x]`, `s_T = n E[v⋆/v_x - 1]` and
`s_κ = n E[Υ]` are at most `C₈|S|`, `C₉|S|`, `C₁₀|S|` in absolute value and `E[v⋆/v_x] ≥ 1/v_r`
(`slice_scalars`); the gradients of `Υ` and `v⋆/v_x` are bounded by `C₁₂` and `C₁₃` on `K`
(`slice_grad_ups`, `slice_grad_v`), which gives the covariance bounds `slice_cov_ups` and
`slice_cov_v` through the Brascamp–Lieb inequality.

The constants are explicit (`omC7`, …, `omC17`); they are those of the paper up to the changes
`‖h‖ ≤ 2` (in place of `3r₀/2`) and `v⋆ι⋆ ≤ C₇` (in place of `v_r C₇`).
-/

open MeasureTheory Set Matrix

namespace BayesEIVR

/-! ### Scalar lemmas -/

lemma abs_two_theta_add_le {θ q ρ B : ℝ} (hθ : |θ| ≤ B * ρ) (hq : q = ρ ^ 2) (hρ0 : 0 ≤ ρ)
    (hρ2 : ρ ≤ 2) : |2 * θ + q| ≤ (2 * B + 2) * ρ := by
  obtain ⟨h1, h2⟩ := abs_le.mp hθ
  have h3 : ρ ^ 2 ≤ 2 * ρ := by nlinarith
  have h4 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  rw [abs_le, hq]
  constructor <;> linarith

/-- `|θ/v_x - θ/v⋆| ≤ ωB(2B + 2)‖h‖²` when `v_x - v⋆ = ω(2θ + ‖h‖²)`, `|θ| ≤ B‖h‖`, `‖h‖ ≤ 2`. -/
lemma theta_over_v {ω vx vs θ q ρ B : ℝ} (hω : 0 < ω) (hvs : 1 ≤ vs) (hvx : 1 ≤ vx)
    (hv : vx = vs + ω * (2 * θ + q)) (hB : 0 ≤ B) (hθ : |θ| ≤ B * ρ) (hq : q = ρ ^ 2)
    (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2) :
    |θ / vx - 1 / vs * θ| ≤ ω * B * (2 * B + 2) * q := by
  have hΔ : |2 * θ + q| ≤ (2 * B + 2) * ρ := abs_two_theta_add_le hθ hq hρ0 hρ2
  have hvv : 0 < vx * vs := by positivity
  have e : θ / vx - 1 / vs * θ = -(θ * (ω * (2 * θ + q))) / (vx * vs) := by
    have hd : ω * (2 * θ + q) = vx - vs := by rw [hv]; ring
    rw [hd]; field_simp; ring
  rw [e, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos hω, abs_of_pos hvv, div_le_iff₀ hvv]
  have h1 : |θ| * (ω * |2 * θ + q|) ≤ (B * ρ) * (ω * ((2 * B + 2) * ρ)) :=
    mul_le_mul hθ (mul_le_mul_of_nonneg_left hΔ hω.le) (by positivity) (by positivity)
  have h2 : 1 ≤ vx * vs := by nlinarith
  have h3 : 0 ≤ ω * B * (2 * B + 2) * q := by rw [hq]; positivity
  calc _ ≤ (B * ρ) * (ω * ((2 * B + 2) * ρ)) := h1
    _ = ω * B * (2 * B + 2) * q := by rw [hq]; ring
    _ ≤ ω * B * (2 * B + 2) * q * (vx * vs) := le_mul_of_one_le_right h3 h2

/-- Part (c) of the scalar bounds in the proof of `appA:thm:omit`, pointwise:
`Υ = c θ + R` with `c = 2P₁(v⋆)`, `|c| ≤ 2C₁₇` and `|R| ≤ C ‖h‖²`. -/
lemma upsilon_lin {ω N τi vx vs rx rs κs θ q Q ρ B C16 ρb lp : ℝ} (hω : 0 < ω) (hN : 0 < N)
    (hNτ : 1 / N ≤ τi) (hvs : 1 ≤ vs) (hvx : 1 ≤ vx)
    (hv : vx = vs + ω * (2 * θ + q)) (hr : rx = rs - 2 * κs * θ + Q)
    (hκs : κs = ω * (1 - rs / vs) + vs / N) (hκb : |κs| ≤ C16) (hρs0 : 0 ≤ rs / vs)
    (hρs : rs / vs ≤ ρb) (hQ : |Q| ≤ lp * q) (hB : 0 ≤ B) (hθ : |θ| ≤ B * ρ)
    (hq : q = ρ ^ 2) (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2) :
    |2 * (ω * κs / vs ^ 2 + ω ^ 2 * (rs / vs) / vs ^ 2 + ω / (N * vs))|
        ≤ 2 * (ω * C16 + ω ^ 2 * ρb + ω * τi) ∧
    |(ω * (1 - rx / vx) + vx / N - κs) / vx
        - 2 * (ω * κs / vs ^ 2 + ω ^ 2 * (rs / vs) / vs ^ 2 + ω / (N * vs)) * θ|
      ≤ (4 * (ω * C16 + ω ^ 2 * ρb + ω * τi) * ω * B * (2 * B + 2) + ω * lp + ω ^ 2 * ρb
          + ω * τi) * q := by
  have hvx0 : 0 < vx := by linarith
  have hvs0 : 0 < vs := by linarith
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hC16 : 0 ≤ C16 := (abs_nonneg _).trans hκb
  have hρb : 0 ≤ ρb := hρs0.trans hρs
  have hτi : 0 ≤ τi := le_trans (by positivity) hNτ
  set A := ω * κs + ω ^ 2 * (rs / vs) with hA
  set Bc := ω / N with hBc
  set iv := 1 / vx with hiv
  set is := 1 / vs with his
  have hiv0 : 0 < iv := by rw [hiv]; positivity
  have his0 : 0 < is := by rw [his]; positivity
  have hiv1 : iv ≤ 1 := by rw [hiv, div_le_one hvx0]; exact hvx
  have his1 : is ≤ 1 := by rw [his, div_le_one hvs0]; exact hvs
  have hAb : |A| ≤ ω * C16 + ω ^ 2 * ρb := by
    rw [hA]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hω]; exact mul_le_mul_of_nonneg_left hκb hω.le
    · rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hρs (by positivity)
  have hBc0 : 0 ≤ Bc := by rw [hBc]; positivity
  have hBcb : Bc ≤ ω * τi := by
    rw [hBc, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hNτ hω.le
  set C17 := ω * C16 + ω ^ 2 * ρb + ω * τi with hC17
  have hC170 : 0 ≤ C17 := by rw [hC17]; positivity
  have hP1s : ω * κs / vs ^ 2 + ω ^ 2 * (rs / vs) / vs ^ 2 + ω / (N * vs)
      = A * is ^ 2 + Bc * is := by
    rw [hA, hBc, his]; field_simp
  have hP1x : ω * κs / vx ^ 2 + ω ^ 2 * (rs / vs) / vx ^ 2 + ω / (N * vx)
      = A * iv ^ 2 + Bc * iv := by
    rw [hA, hBc, hiv]; field_simp
  have hP1sb : |A * is ^ 2 + Bc * is| ≤ C17 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hBc0, abs_of_pos his0, abs_of_nonneg (sq_nonneg is)]
    have h1 : is ^ 2 ≤ 1 := pow_le_one₀ his0.le his1
    have h2 : |A| * is ^ 2 ≤ |A| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h3 : Bc * is ≤ Bc * 1 := mul_le_mul_of_nonneg_left his1 hBc0
    rw [hC17]; linarith
  refine ⟨?_, ?_⟩
  · rw [hP1s, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · rw [Scales.upsilon_decomp hvx0 hvs0 hv hr hκs, hP1s, hP1x]
    -- the increment of `P₁`
    have hΔ : |2 * θ + q| ≤ (2 * B + 2) * ρ := abs_two_theta_add_le hθ hq hρ0 hρ2
    have hd : iv - is = -(ω * (2 * θ + q)) * (iv * is) := by
      have hd' : ω * (2 * θ + q) = vx - vs := by rw [hv]; ring
      rw [hd', hiv, his]; field_simp; ring
    have hivis : iv * is ≤ 1 := by
      simpa using mul_le_mul hiv1 his1 his0.le zero_le_one
    have hdb : |iv - is| ≤ ω * ((2 * B + 2) * ρ) := by
      rw [hd, abs_mul, abs_neg, abs_mul, abs_of_pos hω, abs_of_pos (mul_pos hiv0 his0)]
      have h1 : ω * |2 * θ + q| ≤ ω * ((2 * B + 2) * ρ) := mul_le_mul_of_nonneg_left hΔ hω.le
      have h2 : 0 ≤ ω * |2 * θ + q| := by positivity
      calc ω * |2 * θ + q| * (iv * is) ≤ ω * |2 * θ + q| * 1 :=
            mul_le_mul_of_nonneg_left hivis h2
        _ ≤ _ := by rw [mul_one]; exact h1
    have hd2 : |iv ^ 2 - is ^ 2| ≤ 2 * (ω * ((2 * B + 2) * ρ)) := by
      have e : iv ^ 2 - is ^ 2 = (iv - is) * (iv + is) := by ring
      rw [e, abs_mul, abs_of_pos (by linarith : 0 < iv + is)]
      calc |iv - is| * (iv + is) ≤ ω * ((2 * B + 2) * ρ) * 2 :=
            mul_le_mul hdb (by linarith) (by linarith) (by positivity)
        _ = _ := by ring
    have hinc : |(A * iv ^ 2 + Bc * iv) - (A * is ^ 2 + Bc * is)|
        ≤ 2 * C17 * (ω * ((2 * B + 2) * ρ)) := by
      have e : (A * iv ^ 2 + Bc * iv) - (A * is ^ 2 + Bc * is)
          = A * (iv ^ 2 - is ^ 2) + Bc * (iv - is) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hBc0]
      have h1 : |A| * |iv ^ 2 - is ^ 2| ≤ (ω * C16 + ω ^ 2 * ρb) * (2 * (ω * ((2 * B + 2) * ρ))) :=
        mul_le_mul hAb hd2 (abs_nonneg _) (by positivity)
      have h2 : Bc * |iv - is| ≤ (ω * τi) * (ω * ((2 * B + 2) * ρ)) :=
        mul_le_mul hBcb hdb (abs_nonneg _) (by positivity)
      have h3 : 0 ≤ (ω * τi) * (ω * ((2 * B + 2) * ρ)) := by positivity
      rw [hC17]; linarith
    -- the remainder `P₂`
    have hP2 : |-(ω * Q) / vx ^ 2 + ω ^ 2 * (rs / vs) * q / vx ^ 2 + ω * q / (N * vx)|
        ≤ (ω * lp + ω ^ 2 * ρb + ω * τi) * q := by
      have e : -(ω * Q) / vx ^ 2 + ω ^ 2 * (rs / vs) * q / vx ^ 2 + ω * q / (N * vx)
          = -(ω * Q) * iv ^ 2 + ω ^ 2 * (rs / vs) * q * iv ^ 2 + Bc * q * iv := by
        rw [hBc, hiv]; field_simp
      rw [e]
      refine (abs_add_three _ _ _).trans ?_
      have hiv2 : iv ^ 2 ≤ 1 := pow_le_one₀ hiv0.le hiv1
      have hiv20 : 0 ≤ iv ^ 2 := sq_nonneg iv
      have t1 : |-(ω * Q) * iv ^ 2| ≤ ω * lp * q := by
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos hω, abs_of_nonneg hiv20]
        have h1 : ω * |Q| ≤ ω * (lp * q) := mul_le_mul_of_nonneg_left hQ hω.le
        have h2 : 0 ≤ ω * |Q| := by positivity
        calc ω * |Q| * iv ^ 2 ≤ ω * |Q| * 1 := mul_le_mul_of_nonneg_left hiv2 h2
          _ ≤ _ := by rw [mul_one]; linarith
      have t2 : |ω ^ 2 * (rs / vs) * q * iv ^ 2| ≤ ω ^ 2 * ρb * q := by
        rw [abs_of_nonneg (by positivity)]
        have h1 : ω ^ 2 * (rs / vs) * q ≤ ω ^ 2 * ρb * q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρs (by positivity)) hq0
        have h2 : 0 ≤ ω ^ 2 * (rs / vs) * q := by positivity
        calc ω ^ 2 * (rs / vs) * q * iv ^ 2 ≤ ω ^ 2 * (rs / vs) * q * 1 :=
              mul_le_mul_of_nonneg_left hiv2 h2
          _ ≤ _ := by rw [mul_one]; exact h1
      have t3 : |Bc * q * iv| ≤ ω * τi * q := by
        rw [abs_of_nonneg (by positivity)]
        have h1 : Bc * q ≤ ω * τi * q := mul_le_mul_of_nonneg_right hBcb hq0
        have h2 : 0 ≤ Bc * q := by positivity
        calc Bc * q * iv ≤ Bc * q * 1 := mul_le_mul_of_nonneg_left hiv1 h2
          _ ≤ _ := by rw [mul_one]; exact h1
      linarith
    have e : 2 * θ * (A * iv ^ 2 + Bc * iv)
          + (-(ω * Q) / vx ^ 2 + ω ^ 2 * (rs / vs) * q / vx ^ 2 + ω * q / (N * vx))
          - 2 * (A * is ^ 2 + Bc * is) * θ
        = 2 * θ * ((A * iv ^ 2 + Bc * iv) - (A * is ^ 2 + Bc * is))
          + (-(ω * Q) / vx ^ 2 + ω ^ 2 * (rs / vs) * q / vx ^ 2 + ω * q / (N * vx)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have t4 : |2 * θ * ((A * iv ^ 2 + Bc * iv) - (A * is ^ 2 + Bc * is))|
        ≤ 4 * C17 * ω * B * (2 * B + 2) * q := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : 2 * |θ| * |(A * iv ^ 2 + Bc * iv) - (A * is ^ 2 + Bc * is)|
          ≤ 2 * (B * ρ) * (2 * C17 * (ω * ((2 * B + 2) * ρ))) :=
        mul_le_mul (by linarith) hinc (abs_nonneg _) (by positivity)
      have e2 : 2 * (B * ρ) * (2 * C17 * (ω * ((2 * B + 2) * ρ)))
          = 4 * C17 * ω * B * (2 * B + 2) * q := by rw [hq]; ring
      linarith
    linarith

section Mean

variable {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} {V : (ι → ℝ) → ℝ}

/-- If `F = c L + R` with `L = yᵀ(x - b₀)` and `|R| ≤ C‖x - b₀‖²` on `K`, then
`|E F| ≤ |c| |E L| + C E‖x - b₀‖²`. -/
lemma abs_lcMean_le_lin (hK : IsCompact K) (hK0 : 0 < volume K) (hV : Continuous V)
    {F : (ι → ℝ) → ℝ} (hF : Continuous F) (y b₀ : ι → ℝ) {cF CR : ℝ}
    (h : ∀ x ∈ K, |F x - cF * (y ⬝ᵥ (x - b₀))| ≤ CR * sqNorm (x - b₀)) :
    |lcMean K V F| ≤ |cF| * |lcMean K V (fun x ↦ y ⬝ᵥ (x - b₀))|
      + CR * lcMean K V (fun x ↦ sqNorm (x - b₀)) := by
  have hL : Continuous fun x : ι → ℝ ↦ y ⬝ᵥ (x - b₀) := by fun_prop
  have hq : Continuous fun x : ι → ℝ ↦ sqNorm (x - b₀) := by fun_prop
  have e : F = fun x ↦ (F x - cF * (y ⬝ᵥ (x - b₀)))
      + (0 + cF * (y ⬝ᵥ (x - b₀)) + 0 * (y ⬝ᵥ (x - b₀))) := by
    funext x; ring
  have h1 := lcMean_abs_le hK hV (f := fun x ↦ F x - cF * (y ⬝ᵥ (x - b₀)))
    (g := fun x ↦ 0 + CR * sqNorm (x - b₀) + 0 * sqNorm (x - b₀))
    (hF.sub (continuous_const.mul hL)) (by fun_prop) fun x hx ↦ by
      have := h x hx; linarith
  rw [lcMean_lin hK hK0 hV hq hq] at h1
  have h2 : lcMean K V F = lcMean K V (fun x ↦ F x - cF * (y ⬝ᵥ (x - b₀)))
      + cF * lcMean K V (fun x ↦ y ⬝ᵥ (x - b₀)) := by
    conv_lhs => rw [e]
    rw [lcMean_add hK hK0 hV (f := fun x ↦ F x - cF * (y ⬝ᵥ (x - b₀)))
      (g := fun x ↦ 0 + cF * (y ⬝ᵥ (x - b₀)) + 0 * (y ⬝ᵥ (x - b₀)))
      (hF.sub (continuous_const.mul hL)) (by fun_prop), lcMean_lin hK hK0 hV hL hL]
    ring
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith

end Mean

namespace Scales

/-! ### The constants -/

/-- `B_r = B̄ + r/2`. -/
noncomputable def omBr (r Bbar : ℝ) : ℝ := Bbar + r / 2

/-- `v_r = 1 + ωB_r²`. -/
noncomputable def omVr (s : Scales) (r Bbar : ℝ) : ℝ := 1 + s.ω * omBr r Bbar ^ 2

/-- The bound `C_y + λ₊r²/4` on `r_U/v`. -/
noncomputable def omRho (r lp Cy : ℝ) : ℝ := Cy + lp * r ^ 2 / 4

/-- `C₇ = 2ω{ω + 2/(σ²τ_β²)}`, the bound on `ι⋆` (and on `v⋆ι⋆`). -/
noncomputable def omC7 (s : Scales) : ℝ := 2 * s.ω * (s.ω + 2 / (s.σ ^ 2 * s.τβ ^ 2))

/-- `C₁₆ = ω(1 + C_y + λ₊r²/4) + v_r/(σ²τ_β²)`, the bound on `|κ_U|`. -/
noncomputable def omC16 (s : Scales) (r lp Bbar Cy : ℝ) : ℝ :=
  s.ω * (1 + omRho r lp Cy) + omVr s r Bbar / (s.σ ^ 2 * s.τβ ^ 2)

/-- `C₁₇ = ωC₁₆ + ω²(C_y + λ₊r²/4) + ω/(σ²τ_β²)`, the bound on `P₁`. -/
noncomputable def omC17 (s : Scales) (r lp Bbar Cy : ℝ) : ℝ :=
  s.ω * omC16 s r lp Bbar Cy + s.ω ^ 2 * omRho r lp Cy + s.ω * (1 / (s.σ ^ 2 * s.τβ ^ 2))

/-- The coefficient of `‖h‖²` in the remainder of `Υ`. -/
noncomputable def omCq (s : Scales) (r lp Bbar Cy : ℝ) : ℝ :=
  4 * omC17 s r lp Bbar Cy * s.ω * omBr r Bbar * (2 * omBr r Bbar + 2) + s.ω * lp
    + s.ω ^ 2 * omRho r lp Cy + s.ω * (1 / (s.σ ^ 2 * s.τβ ^ 2))

/-- `C₄ = (2/λ₋)(1 + M₃/λ₋)`: `n‖μ_t‖ ≤ C₄|S|`. -/
noncomputable def omC4 (lm M3 : ℝ) : ℝ := 2 / lm * (1 + M3 / lm)

/-- `C₅ = 2/λ₋ + 2C₄²`: `n E‖h‖² ≤ C₅|S|`. -/
noncomputable def omC5 (lm M3 : ℝ) : ℝ := 2 / lm + 2 * omC4 lm M3 ^ 2

/-- `C₈`: `|s_θ| ≤ C₈|S|`. -/
noncomputable def omC8 (s : Scales) (r lm M3 Bbar : ℝ) : ℝ :=
  omBr r Bbar * omC4 lm M3 + s.ω * omBr r Bbar * (2 * omBr r Bbar + 2) * omC5 lm M3

/-- `C₉`: `|s_T| ≤ C₉|S|`. -/
noncomputable def omC9 (s : Scales) (r lm M3 Bbar : ℝ) : ℝ :=
  2 * s.ω * omC8 s r lm M3 Bbar + s.ω * omC5 lm M3

/-- `C₁₀`: `|s_κ| ≤ C₁₀|S|`. -/
noncomputable def omC10 (s : Scales) (r lm lp M3 Bbar Cy : ℝ) : ℝ :=
  2 * omC17 s r lp Bbar Cy * (omBr r Bbar * omC4 lm M3) + omCq s r lp Bbar Cy * omC5 lm M3

/-- `C₁₂`, the bound on `‖∇_b Υ‖` on `K`. -/
noncomputable def omC12 (s : Scales) (r lp Bbar Cy : ℝ) : ℝ :=
  s.ω * lp * r + omC7 s * omBr r Bbar + 4 * s.ω * omC16 s r lp Bbar Cy * omBr r Bbar

/-- `C₁₃`, the bound on `‖∇_b(v⋆/v_x)‖` on `K`. -/
noncomputable def omC13 (s : Scales) (r Bbar : ℝ) : ℝ := 2 * s.ω * omVr s r Bbar * omBr r Bbar

/-- The coefficient `2P₁(v⋆)` of `θ` in `Υ`. -/
noncomputable def omCU (s : Scales) {n p : ℕ} (D : Data n p) (U : Finset (Fin p))
    (x : U → ℝ) : ℝ :=
  2 * (s.ω * s.κ D U x / s.v x ^ 2 + s.ω ^ 2 * (s.r D U x / s.v x) / s.v x ^ 2
    + s.ω / ((n : ℝ) * s.σ ^ 2 * s.τβ ^ 2 * s.v x))

variable {s : Scales} {n p : ℕ} {D : Data n p} {S U : Finset (Fin p)}
  {c : U → ℝ} {r lm lp M3 Bbar Cy Θ : ℝ} {bhU : U → ℝ}

/-- `0 ≤ ι ≤ C₇` and `v ι ≤ C₇`. -/
lemma iota_bounds (hn : 0 < n) (x : U → ℝ) :
    0 ≤ s.rankOneCoef n x ∧ s.rankOneCoef n x ≤ omC7 s ∧
      s.v x * s.rankOneCoef n x ≤ omC7 s := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hv := s.one_le_v x
  have hv0 : 0 < s.v x := by linarith
  have hστ : (0 : ℝ) < s.σ ^ 2 * s.τβ ^ 2 := by positivity
  have h0 := (s.rankOneCoef_pos U hn x).le
  have e : s.v x * s.rankOneCoef n x
      = 2 * s.ω * (s.ω / s.v x + 2 / ((n : ℝ) * s.σ ^ 2 * s.τβ ^ 2)) := by
    rw [rankOneCoef]; field_simp
  have h1 : s.ω / s.v x ≤ s.ω := div_le_self hω.le hv
  have h2 : 2 / ((n : ℝ) * s.σ ^ 2 * s.τβ ^ 2) ≤ 2 / (s.σ ^ 2 * s.τβ ^ 2) := by
    apply div_le_div_of_nonneg_left (by norm_num) hστ
    nlinarith
  have h3 : s.v x * s.rankOneCoef n x ≤ omC7 s := by
    rw [e, omC7]
    exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
  refine ⟨h0, ?_, h3⟩
  have : s.rankOneCoef n x ≤ s.v x * s.rankOneCoef n x := le_mul_of_one_le_left h0 hv
  linarith

lemma omC7_nonneg (s : Scales) : 0 ≤ omC7 s := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  unfold omC7; positivity

namespace OmitHyp

variable (H : s.OmitHyp D U c r lm lp M3 Bbar Cy Θ bhU)
include H

lemma omBr_nonneg (hr : 0 < r) : 0 ≤ omBr r Bbar := by
  have := H.Bbar_nonneg
  unfold omBr; positivity

/-- Bounds on the ball `‖x - b̂_U‖ ≤ r/2` (part (b) of the variance bounds in the proof of
`appA:thm:omit`): `‖x‖ ≤ B_r`, `v(x) ≤ v_r`, `0 ≤ r_U(x)/v(x) ≤ C_y + λ₊r²/4`, `|κ_U(x)| ≤ C₁₆`. -/
lemma ball_bounds (hn : 0 < n) (hr : 0 < r) (hlp : 0 < lp) {x : U → ℝ}
    (hx : √(sqNorm (x - bhU)) ≤ r / 2) :
    √(sqNorm x) ≤ omBr r Bbar ∧ s.v x ≤ omVr s r Bbar ∧ 0 ≤ s.r D U x / s.v x ∧
      s.r D U x / s.v x ≤ omRho r lp Cy ∧ |s.κ D U x| ≤ omC16 s r lp Bbar Cy := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hstτ : (0 : ℝ) < s.σ ^ 2 * s.τβ ^ 2 := by positivity
  have hB0 := H.omBr_nonneg hr
  have hv1 := s.one_le_v x
  have hv0 : 0 < s.v x := by linarith
  have h1 : √(sqNorm x) ≤ omBr r Bbar := by
    have := sqrt_sqNorm_le_add_sub x bhU
    unfold omBr
    linarith [H.o1_norm]
  have h2 : s.v x ≤ omVr s r Bbar := by
    have : sqNorm x ≤ omBr r Bbar ^ 2 := (sqNorm_le_sq_iff hB0).mpr h1
    unfold omVr Scales.v
    nlinarith
  have h3 : 0 ≤ s.r D U x / s.v x := div_nonneg (s.r_nonneg D U x) hv0.le
  have h4 : s.r D U x / s.v x ≤ omRho r lp Cy := by
    have hJ := s.J_eq D U x
    have hlog : 0 ≤ Real.log (s.v x) := Real.log_nonneg hv1
    have hslab : 0 ≤ sqNorm x / (2 * n * s.σ ^ 2 * s.τβ ^ 2) :=
      div_nonneg (sqNorm_nonneg _) (by positivity)
    have hup := H.sc_upper hn hr (H.mem_ball hx)
    have hmin := H.minJ_le_Cy hn
    have hsq : sqNorm (x - bhU) ≤ (r / 2) ^ 2 := (sqNorm_le_sq_iff (by linarith)).mpr hx
    have e : s.r D U x / (2 * s.v x) = s.r D U x / s.v x / 2 := by field_simp
    rw [e] at hJ
    unfold omRho
    nlinarith
  refine ⟨h1, h2, h3, h4, ?_⟩
  have hρ0 : 0 ≤ omRho r lp Cy := h3.trans h4
  have h5 : 0 ≤ s.v x / ((n : ℝ) * s.σ ^ 2 * s.τβ ^ 2) := by positivity
  have h6 : s.v x / ((n : ℝ) * s.σ ^ 2 * s.τβ ^ 2) ≤ omVr s r Bbar / (s.σ ^ 2 * s.τβ ^ 2) := by
    have h7 : s.v x / ((n : ℝ) * s.σ ^ 2 * s.τβ ^ 2) ≤ s.v x / (s.σ ^ 2 * s.τβ ^ 2) := by
      apply div_le_div_of_nonneg_left hv0.le hstτ
      nlinarith
    exact h7.trans (div_le_div_of_nonneg_right h2 hstτ.le)
  have hκ : s.κ D U x = s.ω * (1 - s.r D U x / s.v x)
      + s.v x / ((n : ℝ) * s.σ ^ 2 * s.τβ ^ 2) := rfl
  rw [hκ, abs_le]
  unfold omC16
  constructor <;> nlinarith

section Slice

variable (hn : 0 < n) (hr : 0 < r) (h : S ⊆ U) {r0 : ℝ} (hr0 : 0 < r0) (hr08 : r0 ≤ r / 8)
  {d : Blk S U → ℝ} {bs : S → ℝ} (P : s.OmitPt D h bhU r0 d bs)
include hr hr0 hr08 P

/-- The slice over the ball of radius `3r₀/2` lies within `r/2` of `b̂_U`. -/
lemma slice_near {b : S → ℝ} (hb : b ∈ eball (rS h bhU) (3 * r0 / 2)) :
    √(sqNorm (join b d - bhU)) ≤ r / 2 := by
  have hd2 : sqNorm (d - rD S bhU) ≤ (r0 / 4) ^ 2 :=
    (sqNorm_le_sq_iff (by linarith)).mpr P.d_near
  exact H.join_near hr h hb hd2 (by nlinarith)

include hn in
/-- Pointwise bounds on the slice (parts (b) and (c) of the variance and scalar bounds in the
proof of `appA:thm:omit`): for `b ∈ K`, `|θ| ≤ B_r‖h‖`, `|θ/v_x - θ/v⋆| ≤ ωB_r(2B_r + 2)‖h‖²`,
`|Υ - 2P₁(v⋆)θ| ≤ C‖h‖²`, `|2P₁(v⋆)| ≤ 2C₁₇`, and `1 ≤ v_x ≤ v_r`. -/
lemma slice_pt (hlp : 0 < lp) (hr01 : r0 ≤ 1) {b : S → ℝ} (hb : b ∈ eball (rS h bhU) r0) :
    |bs ⬝ᵥ (b - bs) / s.v (join b d) - 1 / s.v (join bs d) * (bs ⬝ᵥ (b - bs))|
        ≤ s.ω * omBr r Bbar * (2 * omBr r Bbar + 2) * sqNorm (b - bs) ∧
    |(s.κ D U (join b d) - s.κ D U (join bs d)) / s.v (join b d)
        - omCU s D U (join bs d) * (bs ⬝ᵥ (b - bs))|
        ≤ omCq s r lp Bbar Cy * sqNorm (b - bs) ∧
    |omCU s D U (join bs d)| ≤ 2 * omC17 s r lp Bbar Cy ∧
    s.v (join b d) ≤ omVr s r Bbar ∧ √(sqNorm bs) ≤ omBr r Bbar := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hstτ : (0 : ℝ) < s.σ ^ 2 * s.τβ ^ 2 := by positivity
  have hB0 := H.omBr_nonneg hr
  have hxn := H.slice_near hr h hr0 hr08 P (K_subset h hr0 hb)
  have hsn := H.slice_near hr h hr0 hr08 P (bs_mem h hr0 P)
  obtain ⟨-, hvxr, -, -, -⟩ := H.ball_bounds hn hr hlp hxn
  obtain ⟨hxsB, -, hρs0, hρs, hκs⟩ := H.ball_bounds hn hr hlp hsn
  obtain ⟨hv, hrr⟩ := s.v_r_slice h P.stat b
  have hvx1 := s.one_le_v (join b d)
  have hvs1 := s.one_le_v (join bs d)
  set θ := bs ⬝ᵥ (b - bs) with hθ
  set q := sqNorm (b - bs) with hq
  set ρ := √q with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hqρ : q = ρ ^ 2 := (Real.sq_sqrt (sqNorm_nonneg _)).symm
  have hρ2 : ρ ≤ 2 := by
    have := K_dist h hr0 P hb
    linarith
  have hbsB : √(sqNorm bs) ≤ omBr r Bbar := by
    refine (Real.sqrt_le_sqrt ?_).trans hxsB
    rw [sqNorm_join h]; linarith [sqNorm_nonneg d]
  have hθb : |θ| ≤ omBr r Bbar * ρ :=
    (abs_dot_le bs (b - bs)).trans (mul_le_mul_of_nonneg_right hbsB hρ0)
  have hQ : |pad U (b - bs) ⬝ᵥ (s.H D U *ᵥ pad U (b - bs))| ≤ lp * q := by
    rw [abs_of_nonneg (s.dot_H_nonneg D U _)]
    have := H.o3_H (pad U (b - bs))
    rwa [sqNorm_pad h] at this
  have hN : (0 : ℝ) < (n : ℝ) * s.σ ^ 2 * s.τβ ^ 2 := by positivity
  have hNτ : 1 / ((n : ℝ) * s.σ ^ 2 * s.τβ ^ 2) ≤ 1 / (s.σ ^ 2 * s.τβ ^ 2) := by
    apply div_le_div_of_nonneg_left (by norm_num) hstτ
    nlinarith
  have hκx : s.κ D U (join b d) = s.ω * (1 - s.r D U (join b d) / s.v (join b d))
      + s.v (join b d) / ((n : ℝ) * s.σ ^ 2 * s.τβ ^ 2) := rfl
  have hκs' : s.κ D U (join bs d) = s.ω * (1 - s.r D U (join bs d) / s.v (join bs d))
      + s.v (join bs d) / ((n : ℝ) * s.σ ^ 2 * s.τβ ^ 2) := rfl
  obtain ⟨hc, hR⟩ := upsilon_lin hω hN hNτ hvs1 hvx1 hv hrr hκs' hκs hρs0 hρs hQ hB0 hθb hqρ
    hρ0 hρ2
  refine ⟨theta_over_v hω hvs1 hvx1 hv hB0 hθb hqρ hρ0 hρ2, ?_, ?_, hvxr, hbsB⟩
  · rw [hκx]
    unfold omCU omCq omC17
    exact hR
  · unfold omCU omC17
    exact hc

include hn in
/-- Part (c) of the scalar bounds in the proof of `appA:thm:omit`: `|s_θ| ≤ C₈|S|`,
`|s_T| ≤ C₉|S|`, `|s_κ| ≤ C₁₀|S|` and `E[v⋆/v_x] ≥ 1/v_r` (part (b)). -/
lemma slice_scalars (hlm : 0 < lm) (hlp : 0 < lp) (hM3 : 0 ≤ M3) (hr01 : r0 ≤ 1)
    (hS : 1 ≤ S.card) (hSn : S.card ≤ n) (hε : M3 * r0 ≤ lm / 3)
    (hχ : 16 * (S.card : ℝ) ≤ n * lp * r0 ^ 2)
    (hT : NestedHyp.Tbd n S.card (lm / 4) lp r0 ≤ 1) :
    |n * lcMean (eball (rS h bhU) r0) (s.Vs D U d)
        (fun b ↦ bs ⬝ᵥ (b - bs) / s.v (join b d))| ≤ omC8 s r lm M3 Bbar * S.card ∧
    |n * lcMean (eball (rS h bhU) r0) (s.Vs D U d)
        (fun b ↦ s.v (join bs d) / s.v (join b d) - 1)| ≤ omC9 s r lm M3 Bbar * S.card ∧
    |n * lcMean (eball (rS h bhU) r0) (s.Vs D U d)
        (fun b ↦ (s.κ D U (join b d) - s.κ D U (join bs d)) / s.v (join b d))|
      ≤ omC10 s r lm lp M3 Bbar Cy * S.card ∧
    1 / omVr s r Bbar ≤ lcMean (eball (rS h bhU) r0) (s.Vs D U d)
        (fun b ↦ s.v (join bs d) / s.v (join b d)) := by
  have hσ := s.σ_pos; have hτ := s.τβ_pos; have hω := s.ω_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ S.card := by exact_mod_cast hS
  have hB0 := H.omBr_nonneg hr
  set K := eball (rS h bhU) r0 with hKdef
  set V := s.Vs D U d with hVdef
  have hK : IsCompact K := isCompact_eball _ _
  have hK0 : 0 < volume K := volume_eball_pos _ hr0
  have hVc : Continuous V := s.continuous_Vs D hn d
  -- continuity of the integrands
  have hvc : Continuous fun b : S → ℝ ↦ s.v (join b d) :=
    (s.contDiff_v U).continuous.comp (continuous_join_left d)
  have hκc : Continuous fun b : S → ℝ ↦ s.κ D U (join b d) :=
    (s.contDiff_κ D U).continuous.comp (continuous_join_left d)
  have hvne : ∀ b : S → ℝ, s.v (join b d) ≠ 0 := fun b ↦ (s.v_pos _).ne'
  have hθc : Continuous fun b : S → ℝ ↦ bs ⬝ᵥ (b - bs) := by fun_prop
  have hqc : Continuous fun b : S → ℝ ↦ sqNorm (b - bs) := by fun_prop
  have hF1 : Continuous fun b : S → ℝ ↦ bs ⬝ᵥ (b - bs) / s.v (join b d) := hθc.div hvc hvne
  have hF3 : Continuous fun b : S → ℝ ↦
      (s.κ D U (join b d) - s.κ D U (join bs d)) / s.v (join b d) :=
    (hκc.sub continuous_const).div hvc hvne
  have hF4 : Continuous fun b : S → ℝ ↦ sqNorm (b - bs) / s.v (join b d) := hqc.div hvc hvne
  -- the moments
  have hμ := H.slice_mean hn hr h hr0 hr08 P hlm hlp hM3 hS hε hχ
  have hm2 := H.slice_m2 hn hr h hr0 hr08 P hlm hlp hM3 hS hε hχ
  obtain ⟨hμ0, hμo, hm2o⟩ := omMuBar_orders (M3 := M3) hS hSn hlm hM3 hr0.le hT
  have hμ' : √(sqNorm (lcMeanVec K V - bs)) ≤ omC4 lm M3 * ((S.card : ℝ) / n) := hμ.trans hμo
  have hm2' : lcMean K V (fun b ↦ sqNorm (b - bs)) ≤ omC5 lm M3 * ((S.card : ℝ) / n) :=
    hm2.trans hm2o
  have hm20 : 0 ≤ lcMean K V (fun b ↦ sqNorm (b - bs)) :=
    lcMean_nonneg hK hK0 hVc hqc fun x _ ↦ sqNorm_nonneg _
  have hpt := fun b hb ↦ H.slice_pt hn hr h hr0 hr08 P hlp hr01 (b := b) hb
  have hbU : rS h bhU ∈ eball (rS h bhU) r0 := by
    rw [mem_eball, sub_self]
    have : sqNorm (0 : S → ℝ) = 0 := by simp [sqNorm]
    rw [this]; positivity
  have hbsB : √(sqNorm bs) ≤ omBr r Bbar := (hpt _ hbU).2.2.2.2
  have hLμ : |lcMean K V (fun b ↦ bs ⬝ᵥ (b - bs))|
      ≤ omBr r Bbar * (omC4 lm M3 * ((S.card : ℝ) / n)) := by
    rw [slice_mean_dot hn h hr0]
    exact (abs_dot_le _ _).trans (mul_le_mul hbsB hμ' (Real.sqrt_nonneg _) hB0)
  have hkn : (n : ℝ) * ((S.card : ℝ) / n) = S.card := by field_simp
  have hvs1 := s.one_le_v (join bs d)
  have hvs0 : 0 < s.v (join bs d) := by linarith
  -- `s_θ`
  have h1 := abs_lcMean_le_lin hK hK0 hVc hF1 bs bs (cF := 1 / s.v (join bs d))
    (CR := s.ω * omBr r Bbar * (2 * omBr r Bbar + 2)) fun b hb ↦ (hpt b hb).1
  have h1c : |1 / s.v (join bs d)| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one hvs0]; exact hvs1
  have hCR0 : 0 ≤ s.ω * omBr r Bbar * (2 * omBr r Bbar + 2) := by positivity
  have hsθ : |lcMean K V (fun b ↦ bs ⬝ᵥ (b - bs) / s.v (join b d))|
      ≤ omC8 s r lm M3 Bbar * ((S.card : ℝ) / n) := by
    have t1 : |1 / s.v (join bs d)| * |lcMean K V (fun b ↦ bs ⬝ᵥ (b - bs))|
        ≤ 1 * (omBr r Bbar * (omC4 lm M3 * ((S.card : ℝ) / n))) :=
      mul_le_mul h1c hLμ (abs_nonneg _) zero_le_one
    have t2 := mul_le_mul_of_nonneg_left hm2' hCR0
    unfold omC8
    linarith
  have hC80 : 0 ≤ omC8 s r lm M3 Bbar * ((S.card : ℝ) / n) := (abs_nonneg _).trans hsθ
  -- `s_κ`
  have h3 := abs_lcMean_le_lin hK hK0 hVc hF3 bs bs (cF := omCU s D U (join bs d))
    (CR := omCq s r lp Bbar Cy) fun b hb ↦ (hpt b hb).2.1
  have h3c : |omCU s D U (join bs d)| ≤ 2 * omC17 s r lp Bbar Cy := (hpt _ hbU).2.2.1
  have hCq0 : 0 ≤ omCq s r lp Bbar Cy := by
    have h17 : 0 ≤ omC17 s r lp Bbar Cy := by linarith [abs_nonneg (omCU s D U (join bs d))]
    have hρ0 : 0 ≤ omRho r lp Cy := by
      unfold omRho
      have := H.Cy_nonneg hn
      positivity
    unfold omCq
    positivity
  have hsκ : |lcMean K V (fun b ↦ (s.κ D U (join b d) - s.κ D U (join bs d))
      / s.v (join b d))| ≤ omC10 s r lm lp M3 Bbar Cy * ((S.card : ℝ) / n) := by
    have t1 : |omCU s D U (join bs d)| * |lcMean K V (fun b ↦ bs ⬝ᵥ (b - bs))|
        ≤ 2 * omC17 s r lp Bbar Cy * (omBr r Bbar * (omC4 lm M3 * ((S.card : ℝ) / n))) :=
      mul_le_mul h3c hLμ (abs_nonneg _) ((abs_nonneg _).trans h3c)
    have t2 := mul_le_mul_of_nonneg_left hm2' hCq0
    unfold omC10
    linarith
  -- `s_T`
  have hTid : (fun b : S → ℝ ↦ s.v (join bs d) / s.v (join b d) - 1)
      = fun b ↦ 0 + (-(2 * s.ω)) * (bs ⬝ᵥ (b - bs) / s.v (join b d))
        + (-s.ω) * (sqNorm (b - bs) / s.v (join b d)) := by
    funext b
    have hv := (s.v_r_slice h P.stat b).1
    have hvb := s.v_pos (join b d)
    have hv' : s.v (join bs d)
        = s.v (join b d) - s.ω * (2 * (bs ⬝ᵥ (b - bs)) + sqNorm (b - bs)) := by linarith
    rw [eq_comm, ← sub_eq_zero]
    field_simp
    linarith
  have h4 : |lcMean K V (fun b ↦ sqNorm (b - bs) / s.v (join b d))|
      ≤ lcMean K V (fun b ↦ sqNorm (b - bs)) :=
    lcMean_abs_le hK hVc hF4 hqc fun b _ ↦ by
      have hvb := s.one_le_v (join b d)
      rw [abs_of_nonneg (div_nonneg (sqNorm_nonneg _) (by linarith))]
      exact div_le_self (sqNorm_nonneg _) hvb
  have hsT : |lcMean K V (fun b ↦ s.v (join bs d) / s.v (join b d) - 1)|
      ≤ omC9 s r lm M3 Bbar * ((S.card : ℝ) / n) := by
    rw [hTid, lcMean_lin hK hK0 hVc hF1 hF4, zero_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_of_pos hω,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * s.ω)]
    have t1 := mul_le_mul_of_nonneg_left hsθ (by positivity : (0 : ℝ) ≤ 2 * s.ω)
    have t2 := mul_le_mul_of_nonneg_left (h4.trans hm2') hω.le
    unfold omC9
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hn']
    calc _ ≤ (n : ℝ) * (omC8 s r lm M3 Bbar * ((S.card : ℝ) / n)) :=
          mul_le_mul_of_nonneg_left hsθ hn'.le
      _ = _ := by rw [mul_left_comm, hkn]
  · rw [abs_mul, abs_of_pos hn']
    calc _ ≤ (n : ℝ) * (omC9 s r lm M3 Bbar * ((S.card : ℝ) / n)) :=
          mul_le_mul_of_nonneg_left hsT hn'.le
      _ = _ := by rw [mul_left_comm, hkn]
  · rw [abs_mul, abs_of_pos hn']
    calc _ ≤ (n : ℝ) * (omC10 s r lm lp M3 Bbar Cy * ((S.card : ℝ) / n)) :=
          mul_le_mul_of_nonneg_left hsκ hn'.le
      _ = _ := by rw [mul_left_comm, hkn]
  · have hVr0 : 0 < omVr s r Bbar := by unfold omVr; positivity
    have := lcMean_mono hK hVc (f := fun _ ↦ 1 / omVr s r Bbar)
      (g := fun b ↦ s.v (join bs d) / s.v (join b d)) continuous_const
      (continuous_const.div hvc hvne) fun b hb ↦ by
        have hvb := (hpt b hb).2.2.2.1
        have hvb0 := s.v_pos (join b d)
        rw [div_le_div_iff₀ hVr0 hvb0]
        nlinarith
    rwa [lcMean_const hK hK0 hVc] at this

/-! ### Gradients on `K` and covariances -/

omit hr hr0 hr08 P H in
lemma contDiff_join_left (d : Blk S U → ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun b : S → ℝ ↦ join b d) := by
  have e : (fun b : S → ℝ ↦ join b d) = fun b ↦ padL S U b + padD S d :=
    funext fun b ↦ join_eq b d
  rw [e]
  exact (padL S U).contDiff.add contDiff_const

omit hr hr0 hr08 P H in
lemma contDiff_slice_v (d : Blk S U → ℝ) (bs : S → ℝ) :
    ContDiff ℝ 2 (fun b : S → ℝ ↦ s.v (join bs d) / s.v (join b d)) :=
  (contDiff_const.div ((s.contDiff_v U).comp (contDiff_join_left d))
    fun _ ↦ (s.v_pos _).ne').of_le le_top

omit hr hr0 hr08 P H in
lemma contDiff_slice_ups (d : Blk S U → ℝ) (bs : S → ℝ) :
    ContDiff ℝ 2 (fun b : S → ℝ ↦
      (s.κ D U (join b d) - s.κ D U (join bs d)) / s.v (join b d)) :=
  ((((s.contDiff_κ D U).comp (contDiff_join_left d)).sub contDiff_const).div
    ((s.contDiff_v U).comp (contDiff_join_left d)) fun _ ↦ (s.v_pos _).ne').of_le le_top

include hn in
/-- Part (b) of the variance bounds in the proof of `appA:thm:omit`: `‖∇_b(v⋆/v_x)‖ ≤ C₁₃` on
`K`. -/
lemma slice_grad_v (hlp : 0 < lp) {b : S → ℝ} (hb : b ∈ eball (rS h bhU) r0) (e : S → ℝ) :
    |fderiv ℝ (fun b : S → ℝ ↦ s.v (join bs d) / s.v (join b d)) b e|
      ≤ omC13 s r Bbar * √(sqNorm e) := by
  have hω := s.ω_pos
  have hB0 := H.omBr_nonneg hr
  have hxn := H.slice_near hr h hr0 hr08 P (K_subset h hr0 hb)
  have hsn := H.slice_near hr h hr0 hr08 P (bs_mem h hr0 P)
  obtain ⟨hxB, -, -, -, -⟩ := H.ball_bounds hn hr hlp hxn
  obtain ⟨-, hvsr, -, -, -⟩ := H.ball_bounds hn hr hlp hsn
  have hvx1 := s.one_le_v (join b d)
  have hvx0 : 0 < s.v (join b d) := by linarith
  have hvs0 := s.v_pos (join bs d)
  have hline : ∀ u : ℝ, join (b + u • e) d = join b d + u • pad U e := fun u ↦ by
    rw [join_add_pad, pad_smul]
  have hder : HasDerivAt (fun u : ℝ ↦ s.v (join bs d) / s.v (join (b + u • e) d))
      (-(s.v (join bs d) * (2 * s.ω * (join b d ⬝ᵥ pad U e))) / s.v (join b d) ^ 2) 0 := by
    simp_rw [hline]
    have h1 := s.hasDerivAt_v_line_zero U (join b d) (pad U e)
    have h2 := (hasDerivAt_const (0 : ℝ) (s.v (join bs d))).div h1
      (by rw [zero_smul, add_zero]; exact hvx0.ne')
    convert h2 using 1
    rw [zero_smul, add_zero]; ring
  rw [fderiv_eq_of_line (contDiff_slice_v d bs) b e hder, abs_div, abs_neg, abs_mul, abs_mul,
    abs_mul, abs_of_pos hvs0, abs_of_pos hω, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by positivity : (0 : ℝ) < s.v (join b d) ^ 2), div_le_iff₀ (by positivity)]
  have h3 : |join b d ⬝ᵥ pad U e| ≤ omBr r Bbar * √(sqNorm e) := by
    have := abs_dot_le (join b d) (pad U e)
    rw [sqNorm_pad h] at this
    exact this.trans (mul_le_mul_of_nonneg_right hxB (Real.sqrt_nonneg _))
  have h4 : s.v (join bs d) * (2 * s.ω * |join b d ⬝ᵥ pad U e|)
      ≤ omVr s r Bbar * (2 * s.ω * (omBr r Bbar * √(sqNorm e))) :=
    mul_le_mul hvsr (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
      (le_trans hvs0.le hvsr)
  have h5 : (1 : ℝ) ≤ s.v (join b d) ^ 2 := by nlinarith
  have h6 : 0 ≤ omC13 s r Bbar * √(sqNorm e) := by
    unfold omC13
    have : 0 ≤ omVr s r Bbar := le_trans hvs0.le hvsr
    positivity
  calc _ ≤ omVr s r Bbar * (2 * s.ω * (omBr r Bbar * √(sqNorm e))) := h4
    _ = omC13 s r Bbar * √(sqNorm e) := by unfold omC13; ring
    _ ≤ _ := le_mul_of_one_le_right h6 h5

include hn in
/-- Part (b) of the variance bounds in the proof of `appA:thm:omit`: `‖∇_b Υ‖ ≤ C₁₂` on `K`. -/
lemma slice_grad_ups (hlm : 0 < lm) (hlp : 0 < lp) {b : S → ℝ}
    (hb : b ∈ eball (rS h bhU) r0) (e : S → ℝ) :
    |fderiv ℝ (fun b : S → ℝ ↦ (s.κ D U (join b d) - s.κ D U (join bs d)) / s.v (join b d))
        b e| ≤ omC12 s r lp Bbar Cy * √(sqNorm e) := by
  have hω := s.ω_pos
  have hB0 := H.omBr_nonneg hr
  have hxn := H.slice_near hr h hr0 hr08 P (K_subset h hr0 hb)
  have hsn := H.slice_near hr h hr0 hr08 P (bs_mem h hr0 P)
  obtain ⟨hxB, -, -, -, hκx⟩ := H.ball_bounds hn hr hlp hxn
  obtain ⟨-, -, -, -, hκs⟩ := H.ball_bounds hn hr hlp hsn
  obtain ⟨-, -, hvι⟩ := iota_bounds (s := s) hn (join b d)
  have hvx1 := s.one_le_v (join b d)
  have hvx0 : 0 < s.v (join b d) := by linarith
  have hC160 : 0 ≤ omC16 s r lp Bbar Cy := (abs_nonneg _).trans hκx
  have hline : ∀ u : ℝ, join (b + u • e) d = join b d + u • pad U e := fun u ↦ by
    rw [join_add_pad, pad_smul]
  set g := s.grad D U (join b d) ⬝ᵥ pad U e with hg
  set xe := join b d ⬝ᵥ pad U e with hxe
  set vx := s.v (join b d) with hvx
  set ιx := s.rankOneCoef n (join b d) with hιx
  set Δκ := s.κ D U (join b d) - s.κ D U (join bs d) with hΔκ
  have hder : HasDerivAt (fun u : ℝ ↦
      (s.κ D U (join (b + u • e) d) - s.κ D U (join bs d)) / s.v (join (b + u • e) d))
      (((-(2 * s.ω * g) + vx * ιx * xe) * vx - Δκ * (2 * s.ω * xe)) / vx ^ 2) 0 := by
    simp_rw [hline]
    have h1 := s.hasDerivAt_v_line_zero U (join b d) (pad U e)
    have h2 := (s.hasDerivAt_κ_line_zero D U hn (join b d) (pad U e)).sub_const
      (s.κ D U (join bs d))
    have h3 := h2.div h1 (by rw [zero_smul, add_zero]; exact hvx0.ne')
    convert h3 using 1
    rw [zero_smul, add_zero]
  rw [fderiv_eq_of_line (contDiff_slice_ups d bs) b e hder]
  have hxeb : |xe| ≤ omBr r Bbar * √(sqNorm e) := by
    have := abs_dot_le (join b d) (pad U e)
    rw [sqNorm_pad h] at this
    exact this.trans (mul_le_mul_of_nonneg_right hxB (Real.sqrt_nonneg _))
  have hgb : |g| ≤ lp * (r / 2) * √(sqNorm e) := by
    have := H.abs_grad_le hn hr hlm (H.mem_ball hxn) (pad U e)
    rw [sqNorm_pad h] at this
    refine this.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxn (Real.sqrt_nonneg _)) hlp.le
  have hΔb : |Δκ| ≤ 2 * omC16 s r lp Bbar Cy := by
    rw [hΔκ]; exact (abs_sub _ _).trans (by linarith)
  have hιx0 : 0 ≤ vx * ιx := mul_nonneg hvx0.le (iota_bounds (s := s) hn (join b d)).1
  have hse0 := Real.sqrt_nonneg (sqNorm e)
  have e1 : ((-(2 * s.ω * g) + vx * ιx * xe) * vx - Δκ * (2 * s.ω * xe)) / vx ^ 2
      = (-(2 * s.ω * g) + vx * ιx * xe) * (1 / vx) - Δκ * (2 * s.ω * xe) * (1 / vx ^ 2) := by
    field_simp
  have hi1 : 0 < 1 / vx := by positivity
  have hi1' : 1 / vx ≤ 1 := by rw [div_le_one hvx0]; exact hvx1
  have hi2 : 0 < 1 / vx ^ 2 := by positivity
  have hi2' : 1 / vx ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  rw [e1]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hi1, abs_of_pos hi2]
  have t1 : |-(2 * s.ω * g) + vx * ιx * xe|
      ≤ 2 * s.ω * (lp * (r / 2) * √(sqNorm e)) + omC7 s * (omBr r Bbar * √(sqNorm e)) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * s.ω)]
      exact mul_le_mul_of_nonneg_left hgb (by positivity)
    · rw [abs_mul, abs_of_nonneg hιx0]
      exact mul_le_mul hvι hxeb (abs_nonneg _) (omC7_nonneg s)
  have t2 : |Δκ * (2 * s.ω * xe)|
      ≤ 2 * omC16 s r lp Bbar Cy * (2 * s.ω * (omBr r Bbar * √(sqNorm e))) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * s.ω)]
    exact mul_le_mul hΔb (mul_le_mul_of_nonneg_left hxeb (by positivity)) (by positivity)
      (by positivity)
  have t3 : |-(2 * s.ω * g) + vx * ιx * xe| * (1 / vx)
      ≤ |-(2 * s.ω * g) + vx * ιx * xe| * 1 := mul_le_mul_of_nonneg_left hi1' (abs_nonneg _)
  have t4 : |Δκ * (2 * s.ω * xe)| * (1 / vx ^ 2) ≤ |Δκ * (2 * s.ω * xe)| * 1 :=
    mul_le_mul_of_nonneg_left hi2' (abs_nonneg _)
  have e2 : omC12 s r lp Bbar Cy * √(sqNorm e)
      = 2 * s.ω * (lp * (r / 2) * √(sqNorm e)) + omC7 s * (omBr r Bbar * √(sqNorm e))
        + 2 * omC16 s r lp Bbar Cy * (2 * s.ω * (omBr r Bbar * √(sqNorm e))) := by
    unfold omC12; ring
  rw [e2]
  linarith

include hn in
/-- The covariance of `v⋆/v_x` with a linear functional of `h` (parts (a) and (b) of the variance
bounds in the proof of `appA:thm:omit`). -/
lemma slice_cov_v (hlm : 0 < lm) (hlp : 0 < lp) (y : S → ℝ) :
    |lcMean (eball (rS h bhU) r0) (s.Vs D U d)
          (fun b ↦ s.v (join bs d) / s.v (join b d) * (y ⬝ᵥ (b - bs)))
        - lcMean (eball (rS h bhU) r0) (s.Vs D U d)
            (fun b ↦ s.v (join bs d) / s.v (join b d))
          * (y ⬝ᵥ (lcMeanVec (eball (rS h bhU) r0) (s.Vs D U d) - bs))|
      ≤ omC13 s r Bbar * √(sqNorm y) / (n * lm) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hω := s.ω_pos
  have hB0 := H.omBr_nonneg hr
  have hC0 : 0 ≤ omC13 s r Bbar := by unfold omC13 omVr; positivity
  have := lc_cov_le (isCompact_eball (rS h bhU) r0) (convex_eball _ _)
    (volume_eball_pos _ hr0) ((s.contDiff_Vs D hn d).of_le le_top)
    (by positivity : (0 : ℝ) < n * lm) (fun b hb e ↦ H.slice_lc hn hr h hr0 hr08 P hb e)
    (contDiff_slice_v d bs) hC0 (fun b hb e ↦ H.slice_grad_v hn hr h hr0 hr08 P hlp hb e) y bs
  rwa [slice_mean_dot hn h hr0] at this

include hn in
/-- The covariance of `Υ` with a linear functional of `h` (parts (a) and (b) of the variance
bounds in the proof of `appA:thm:omit`). -/
lemma slice_cov_ups (hlm : 0 < lm) (hlp : 0 < lp) (y : S → ℝ) :
    |lcMean (eball (rS h bhU) r0) (s.Vs D U d)
          (fun b ↦ (s.κ D U (join b d) - s.κ D U (join bs d)) / s.v (join b d)
            * (y ⬝ᵥ (b - bs)))
        - lcMean (eball (rS h bhU) r0) (s.Vs D U d)
            (fun b ↦ (s.κ D U (join b d) - s.κ D U (join bs d)) / s.v (join b d))
          * (y ⬝ᵥ (lcMeanVec (eball (rS h bhU) r0) (s.Vs D U d) - bs))|
      ≤ omC12 s r lp Bbar Cy * √(sqNorm y) / (n * lm) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hω := s.ω_pos
  have hB0 := H.omBr_nonneg hr
  have hsn := H.slice_near hr h hr0 hr08 P (bs_mem h hr0 P)
  obtain ⟨-, -, -, -, hκs⟩ := H.ball_bounds hn hr hlp hsn
  have hC160 : 0 ≤ omC16 s r lp Bbar Cy := (abs_nonneg _).trans hκs
  have hC0 : 0 ≤ omC12 s r lp Bbar Cy := by
    have := omC7_nonneg s
    unfold omC12; positivity
  have := lc_cov_le (isCompact_eball (rS h bhU) r0) (convex_eball _ _)
    (volume_eball_pos _ hr0) ((s.contDiff_Vs D hn d).of_le le_top)
    (by positivity : (0 : ℝ) < n * lm) (fun b hb e ↦ H.slice_lc hn hr h hr0 hr08 P hb e)
    (contDiff_slice_ups d bs) hC0
    (fun b hb e ↦ H.slice_grad_ups hn hr h hr0 hr08 P hlm hlp hb e) y bs
  rwa [slice_mean_dot hn h hr0] at this

end Slice

end OmitHyp

end Scales

end BayesEIVR
