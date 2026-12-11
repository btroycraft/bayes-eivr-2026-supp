import BayesEIVR.AppE.SumAux4

/-!
# The omission part of the capped sum: the envelope bounds and the local log-odds

Paper: Appendix E, proof of Proposition `appE:prop:sum` (main.tex 5273-5682): the envelope bounds
`appE:eq:env-bounds` on `‖L̃_O‖` and `‖H_{OS}‖_op`, and the local log-odds bound
`appE:eq:local-odds` obtained from Theorem `appA:thm:omit` and the odds identity
`appA:eq:odds` (through `appE:eq:local` and Young's inequality `appE:eq:local-young`).

Constants. With `λ₋, λ₊, M₃`, `B̄ = B + r`, `C_y = 2 + (τ_x² + κ)B²`, `Θ_min = ½ε₀Δᵐ`, the
constants `c₁, …, c₇` of Theorem `appA:thm:omit` are `osumc1`, …, `osumc7` (the explicit
`omitC1`, …, `omitC7`). `ϑ' = α²ϑ + ωε` is `osumThp`; `ι = 2ω(ω + 2/(σ²τ_β²))` bounds the
rank-one coefficient of `∇²J_S(b̂_S)` (`osumIota`); `B_h = B + r + r/2` bounds `‖b̂_S‖`.

Departures. The envelopes are explicit:
`‖H_{OS}‖_op ≤ |O|^{1/2}a₂`, `a₂ = α²ϑ₀ + ωe₀ + ϑ'` (`osumA2`), and
`‖L̃_O‖ ≤ |O|^{1/2}a₁ + K_L‖d̂_S‖` with
`a₁ = (α²ϑ₀ + ωe₀)B_h/λ₋ + ϑ'K₁(2γ_max/λ₋)^{1/2} + ϑ'²B_h/λ₋²` (`osumA1`),
`K₁ = (1 + ιB_h²/λ₋)/λ₋` (`osumK1`), `K_L = (α²(τ_x² + κ) + 1)K₁(λ₊/λ₋)^{1/2}` (`osumKL`);
`e₀ = e₀(log n)`. These are the paper's `a₁, a₂` up to constants (`ωe₀ ≲ ((|S₀| + log n)/n)^{1/2}`,
`ωε ≲ ρ^{1/2}`, `γ_max ≲ ρ`). The vector `h_A` is bounded through the `A`-rows of
`∇²J_S(b̂_S)h = b̂_S` instead of the block-inverse formula. The local bound is
`log{Π(S)/Π(S ∪ S₀)} ≤ |O|(W + ½log₊λ₊ + e^{om}) - (1 - ε^{om})nΘ_S + Υ^{om}` with
`e^{om}, Υ^{om}` as in the paper (`osumEom`, `osumUps`), for any `ε^{om} > 0` with
`8(c₃ + c₄K_L)s̄ ≤ ε^{om}λ₋n`.
-/

open MeasureTheory Matrix Filter Topology Set

namespace BayesEIVR

namespace Scales

variable (s : Scales)

/-! ### Constants -/

/-- `C_y = 2 + (τ_x² + κ)B²`. -/
noncomputable def osumCy (B κ : ℝ) : ℝ := 2 + (s.τx ^ 2 + κ) * B ^ 2

/-- `Θ_min = ½ε₀Δᵐ`. -/
noncomputable def osumTm (B ε₀ r : ℝ) : ℝ := ε₀ * s.DeltaM B r / 2

/-- `c₁` of Theorem `appA:thm:omit` at the constants of the proof. -/
noncomputable def osumc1 (B κ ε₀ r : ℝ) : ℝ :=
  omitC1 r (s.lamMinus ε₀ B) (s.lamPlus B κ) (s.M3 B κ) (s.osumTm B ε₀ r)

/-- `c₂` of Theorem `appA:thm:omit` at the constants of the proof. -/
noncomputable def osumc2 (B κ ε₀ r : ℝ) : ℝ :=
  omitC2 s r (s.lamMinus ε₀ B) (s.lamPlus B κ) (s.M3 B κ) (B + r) (s.osumCy B κ)

/-- `c₃` of Theorem `appA:thm:omit` at the constants of the proof. -/
noncomputable def osumc3 (B κ ε₀ r : ℝ) : ℝ :=
  omitC3 s r (s.lamMinus ε₀ B) (s.lamPlus B κ) (s.M3 B κ) (B + r) (s.osumCy B κ)

/-- `c₄` of Theorem `appA:thm:omit` at the constants of the proof. -/
noncomputable def osumc4 (B κ ε₀ r : ℝ) : ℝ :=
  omitC4 s r (s.lamMinus ε₀ B) (s.lamPlus B κ) (s.M3 B κ) (B + r) (s.osumCy B κ)

/-- `c₅` of Theorem `appA:thm:omit` at the constants of the proof. -/
noncomputable def osumc5 (B κ ε₀ r : ℝ) : ℝ :=
  omitC5 s r (s.lamMinus ε₀ B) (s.lamPlus B κ) (s.M3 B κ) (B + r) (s.osumCy B κ)

/-- `c₆` of Theorem `appA:thm:omit` at the constants of the proof. -/
noncomputable def osumc6 (B κ ε₀ r : ℝ) : ℝ :=
  omitC6 s r (s.lamMinus ε₀ B) (s.lamPlus B κ) (s.M3 B κ) (B + r) (s.osumCy B κ)

/-- `c₇` of Theorem `appA:thm:omit` at the constants of the proof. -/
noncomputable def osumc7 (B κ ε₀ r : ℝ) : ℝ :=
  omitC7 s r (s.lamMinus ε₀ B) (s.lamPlus B κ) (s.M3 B κ) (s.osumCy B κ) (s.osumTm B ε₀ r)

/-- `ϑ' = α²ϑ + ωε`. -/
noncomputable def osumThp (ϑ ε : ℝ) : ℝ := s.α ^ 2 * ϑ + s.ω * ε

/-- `ι = 2ω(ω + 2/(σ²τ_β²))`, a bound on the rank-one coefficient of `∇²J_S(b̂_S)`. -/
noncomputable def osumIota : ℝ := 2 * s.ω * (s.ω + 2 / (s.σ ^ 2 * s.τβ ^ 2))

/-- `K₁ = (1 + ιB_h²/λ₋)/λ₋`, `B_h = B + r + r/2`. -/
noncomputable def osumK1 (B ε₀ r : ℝ) : ℝ :=
  (1 + s.osumIota * (B + r + r / 2) ^ 2 / s.lamMinus ε₀ B) / s.lamMinus ε₀ B

/-- The envelope `a₁` of `appE:eq:env-bounds`. -/
noncomputable def osumA1 (B ε₀ r ϑ₀ ϑ e0 ε gmax : ℝ) : ℝ :=
  (s.α ^ 2 * ϑ₀ + s.ω * e0) * (B + r + r / 2) / s.lamMinus ε₀ B +
    s.osumThp ϑ ε * s.osumK1 B ε₀ r * √(2 * gmax / s.lamMinus ε₀ B) +
    s.osumThp ϑ ε ^ 2 * (B + r + r / 2) / s.lamMinus ε₀ B ^ 2

/-- The envelope `a₂` of `appE:eq:env-bounds`. -/
noncomputable def osumA2 (ϑ₀ ϑ e0 ε : ℝ) : ℝ := s.α ^ 2 * ϑ₀ + s.ω * e0 + s.osumThp ϑ ε

/-- `K_L = (α²(τ_x² + κ) + 1)K₁(λ₊/λ₋)^{1/2}`. -/
noncomputable def osumKL (B κ ε₀ r : ℝ) : ℝ :=
  (s.α ^ 2 * (s.τx ^ 2 + κ) + 1) * s.osumK1 B ε₀ r * √(s.lamPlus B κ / s.lamMinus ε₀ B)

/-- The per-omission cost `e^{om} = 2(c₄²s̄²a₁²/n + c₅²s̄⁴a₂²/n³)/(λ₋ε^{om})`. -/
noncomputable def osumEom (B κ ε₀ r : ℝ) (n sb : ℕ) (a1 a2 εom : ℝ) : ℝ :=
  2 / (s.lamMinus ε₀ B * εom) * (s.osumc4 B κ ε₀ r ^ 2 * ((sb : ℝ) ^ 2 * a1 ^ 2 / n) +
    s.osumc5 B κ ε₀ r ^ 2 * ((sb : ℝ) ^ 4 * a2 ^ 2 / (n : ℝ) ^ 3))

/-- The comparison cost `Υ^{om} = 2c₆²/(λ₋ε^{om}n) + log 4`. -/
noncomputable def osumUps (B κ ε₀ r : ℝ) (n : ℕ) (εom : ℝ) : ℝ :=
  2 * s.osumc6 B κ ε₀ r ^ 2 / (s.lamMinus ε₀ B * εom * n) + Real.log 4

lemma osum_sqNorm_mask_le {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] (Y : ι → ℝ) :
    sqNorm (fun j ↦ if P j then Y j else 0) ≤ sqNorm Y ∧
      sqNorm (fun j ↦ if P j then 0 else Y j) ≤ sqNorm Y := by
  constructor <;> refine Finset.sum_le_sum fun j _ ↦ ?_ <;> by_cases h : P j <;>
    simp [h, sq_nonneg]

variable {s} {n p : ℕ} {θ : Truth n p}

namespace OsumCtx

variable {sbar : ℕ} {B κ δ ε₀ r ε gmax : ℝ} {ω : Noise n p}
  (C : s.OsumCtx θ sbar B κ δ ε₀ r ε gmax ω)
include C

lemma thp_nonneg : 0 ≤ s.osumThp (θ.crossCorr s sbar) ε := by
  have := Real.iSup_nonneg fun U : θ.calU sbar ↦ opNormRect_nonneg
    (θ.Gblk s θ.supp (U.1 \ θ.supp))
  have := C.eps_nonneg; have := s.ω_pos
  unfold osumThp; unfold Truth.crossCorr at *; positivity

lemma thp_le : s.osumThp (θ.crossCorr s sbar) ε ≤ s.α ^ 2 * (s.τx ^ 2 + κ) + 1 := by
  have hκ := C.geo.hκ
  have hc := Truth.crossCorr_le s θ (sbar := sbar) (c := s.τx ^ 2 + κ) (by positivity)
    fun U hU v hv ↦ (C.geo.hD1 U hU v hv).2
  have := C.geo.h10
  unfold osumThp
  have := mul_le_mul_of_nonneg_left hc (sq_nonneg s.α)
  nlinarith

/-- The bilinear form of `Hfull` for `X` supported in `O = S₀ \ S` and `Y` in `S`, split along
`S ∩ S₀` and `S \ S₀`. -/
lemma env_bilin {S : Finset (Fin p)} (hS : S.card ≤ sbar) {X Y : Fin p → ℝ}
    (hX : ∀ j ∉ θ.supp \ S, X j = 0) (hY : ∀ j ∉ S, Y j = 0) :
    |X ⬝ᵥ (s.Hfull (s.data θ ω) *ᵥ Y)| ≤
      (s.α ^ 2 * √((θ.supp \ S).card : ℝ) * θ.coherence s + s.ω * s.tol θ κ B (Real.log n) 0)
          * √(sqNorm X) * √(sqNorm (fun j ↦ if j ∈ θ.supp then Y j else 0)) +
        s.osumThp (θ.crossCorr s sbar) ε * √(sqNorm X) *
          √(sqNorm (fun j ↦ if j ∈ θ.supp then 0 else Y j)) := by
  classical
  set YT : Fin p → ℝ := fun j ↦ if j ∈ θ.supp then Y j else 0
  set YA : Fin p → ℝ := fun j ↦ if j ∈ θ.supp then 0 else Y j
  have hY2 : Y = YT + YA := by funext j; by_cases hj : j ∈ θ.supp <;> simp [YT, YA, hj]
  rw [hY2, mulVec_add, dotProduct_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine s.osum_H_within θ C.hn C.base Finset.sdiff_subset hX fun j hj ↦ ?_
    by_cases hjs : j ∈ θ.supp
    · simp only [YT, hjs, ite_true]
      refine hY j fun hjS ↦ hj (Finset.mem_sdiff.2 ⟨hjs, fun hjO ↦ ?_⟩)
      exact (Finset.mem_sdiff.1 hjO).2 hjS
    · simp [YT, hjs]
  · have := s.osum_H_cross θ C.geo C.base (A := S \ θ.supp) (fun j hj ↦
      Finset.mem_compl.2 (Finset.mem_sdiff.1 hj).2)
      ((Finset.card_le_card Finset.sdiff_subset).trans hS) (X := X) (Y := YA)
      (fun j hj ↦ hX j fun h ↦ hj (Finset.mem_sdiff.1 h).1) (fun j hj ↦ by
        by_cases hjs : j ∈ θ.supp
        · simp [YA, hjs]
        · simp only [YA, hjs, ite_false]
          exact hY j fun hjS ↦ hj (Finset.mem_sdiff.2 ⟨hjS, hjs⟩))
    unfold osumThp
    exact this

/-- The envelope `‖H_{OS}‖_op ≤ |O|^{1/2}a₂` of `appE:eq:env-bounds`. -/
theorem env_H {S : Finset (Fin p)} (hS : S.card ≤ sbar) (hO : (θ.supp \ S).Nonempty) :
    opNormRect (blkOS (osum_subset_U S) (s.H (s.data θ ω) (osumU θ S))) ≤
      √((θ.supp \ S).card : ℝ) * s.osumA2 (θ.coherence s) (θ.crossCorr s sbar)
        (s.tol θ κ B (Real.log n) 0) ε := by
  classical
  set U := osumU θ S
  have hSU : S ⊆ U := osum_subset_U S
  have hO1 : (1 : ℝ) ≤ √((θ.supp \ S).card : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hO.card_pos
  have hϑ0 : 0 ≤ θ.coherence s := Real.iSup_nonneg fun _ ↦ Real.sqrt_nonneg _
  have he0 : 0 ≤ s.tol θ κ B (Real.log n) 0 := tol_zero_nonneg_of_mem C.base
  have hthp := C.thp_nonneg
  have hω := s.ω_pos
  have hA2 : 0 ≤ s.osumA2 (θ.coherence s) (θ.crossCorr s sbar) (s.tol θ κ B (Real.log n) 0) ε :=
    by unfold osumA2; positivity
  refine opNormRect_le _ (by positivity) fun x y hx hy ↦ ?_
  rw [dot_blkOS hSU, s.osum_H_dot]
  set X := extZero (padD S x)
  set Y := extZero (pad U y)
  have hXs : ∀ j ∉ θ.supp \ S, X j = 0 := by
    intro j hj
    by_cases hjU : j ∈ U
    · rw [show X j = padD S x ⟨j, hjU⟩ from extZero_coe _ ⟨j, hjU⟩]
      by_cases hjS : j ∈ S
      · exact padD_mem x ⟨j, hjU⟩ hjS
      · exfalso; refine hj (Finset.mem_sdiff.2 ⟨?_, hjS⟩)
        rcases Finset.mem_union.1 hjU with h | h
        · exact h
        · exact absurd (Finset.mem_sdiff.1 h).1 hjS
    · exact extZero_of_not_mem _ hjU
  have hYs : ∀ j ∉ S, Y j = 0 := by
    intro j hj
    rw [show Y = extZero y from extZero_pad' hSU y]
    exact extZero_of_not_mem y hj
  have hXn : √(sqNorm X) = 1 := by rw [sqNorm_extZero, sqNorm_padD hSU, hx, Real.sqrt_one]
  have hYn : sqNorm Y = 1 := by rw [sqNorm_extZero, sqNorm_pad hSU, hy]
  have h := C.env_bilin hS hXs hYs
  obtain ⟨hT, hA⟩ := osum_sqNorm_mask_le (fun j ↦ j ∈ θ.supp) Y
  rw [hYn] at hT hA
  have hT' : √(sqNorm (fun j ↦ if j ∈ θ.supp then Y j else 0)) ≤ 1 :=
    (Real.sqrt_le_sqrt hT).trans_eq Real.sqrt_one
  have hA' : √(sqNorm (fun j ↦ if j ∈ θ.supp then 0 else Y j)) ≤ 1 :=
    (Real.sqrt_le_sqrt hA).trans_eq Real.sqrt_one
  rw [hXn, mul_one, mul_one] at h
  refine h.trans ?_
  have k1 : 0 ≤ s.α ^ 2 * √((θ.supp \ S).card : ℝ) * θ.coherence s +
      s.ω * s.tol θ κ B (Real.log n) 0 := by positivity
  have := mul_le_mul_of_nonneg_left hT' k1
  have := mul_le_mul_of_nonneg_left hA' hthp
  have k2 : s.ω * s.tol θ κ B (Real.log n) 0 ≤
      √((θ.supp \ S).card : ℝ) * (s.ω * s.tol θ κ B (Real.log n) 0) :=
    le_mul_of_one_le_left (by positivity) hO1
  have k3 : s.osumThp (θ.crossCorr s sbar) ε ≤
      √((θ.supp \ S).card : ℝ) * s.osumThp (θ.crossCorr s sbar) ε :=
    le_mul_of_one_le_left hthp hO1
  unfold osumA2
  linarith

end OsumCtx

end Scales

end BayesEIVR

namespace BayesEIVR

namespace Scales

variable {s : Scales} {n p : ℕ} {θ : Truth n p}

namespace OsumCtx

variable {sbar : ℕ} {B κ δ ε₀ r ε gmax : ℝ} {ω : Noise n p}
  (C : s.OsumCtx θ sbar B κ δ ε₀ r ε gmax ω)
include C

lemma rankOne_le {S : Finset (Fin p)} (b : S → ℝ) : s.rankOneCoef n b ≤ s.osumIota := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast C.hn
  have hv := s.one_le_v b
  have hω := s.ω_pos; have hσ := s.σ_pos; have hτ := s.τβ_pos
  have e : s.rankOneCoef n b = 2 * s.ω * (s.ω / s.v b ^ 2 + 2 / (s.v b * (n * s.σ ^ 2 * s.τβ ^ 2)))
      := by unfold rankOneCoef; field_simp
  rw [e]; unfold osumIota
  have h1 : s.ω / s.v b ^ 2 ≤ s.ω := div_le_self hω.le (by nlinarith)
  have h2 : 2 / (s.v b * (n * s.σ ^ 2 * s.τβ ^ 2)) ≤ 2 / (s.σ ^ 2 * s.τβ ^ 2) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : s.σ ^ 2 * s.τβ ^ 2 ≤ n * s.σ ^ 2 * s.τβ ^ 2 := by
      have : 0 < s.σ ^ 2 * s.τβ ^ 2 := by positivity
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ n * s.σ ^ 2 * s.τβ ^ 2)]
  have := add_le_add h1 h2
  nlinarith

/-- The `A`-part of `h = {∇²J_S(b̂_S)}⁻¹b̂_S`, from the `A`-rows of `∇²J_S(b̂_S)h = b̂_S`:
`λ₋‖h_A‖ ≤ ‖b̂_{S,A}‖ + (ϑ' + ιB_h‖b̂_{S,A}‖)‖h‖`. -/
lemma env_hA {S : Finset (Fin p)} (hS : S.card ≤ sbar) {bS : S → ℝ}
    (hmin : s.IsMinimizer (s.data θ ω) S bS)
    (hcoer : ∀ z, s.lamMinus ε₀ B * sqNorm z ≤ z ⬝ᵥ (s.hess (s.data θ ω) S bS *ᵥ z))
    (hbS : √(sqNorm bS) ≤ B + r + r / 2) :
    s.lamMinus ε₀ B * √(sqNorm (fun i : S ↦ if (i : Fin p) ∈ θ.supp then 0 else
        ((s.hess (s.data θ ω) S bS)⁻¹ *ᵥ bS) i)) ≤
      √(sqNorm (fun i : S ↦ if (i : Fin p) ∈ θ.supp then 0 else bS i)) +
        (s.osumThp (θ.crossCorr s sbar) ε + s.osumIota * (B + r + r / 2) *
          √(sqNorm (fun i : S ↦ if (i : Fin p) ∈ θ.supp then 0 else bS i))) *
          √(sqNorm ((s.hess (s.data θ ω) S bS)⁻¹ *ᵥ bS)) := by
  classical
  set D := s.data θ ω
  set M := s.hess D S bS
  set h := M⁻¹ *ᵥ bS
  have hlm := C.lm_pos
  obtain ⟨-, hMM, -, -⟩ := coercive_inv hlm hcoer
  have hMh : M *ᵥ h = bS := by simp only [h, mulVec_mulVec, hMM, one_mulVec]
  set f : S → ℝ := fun i ↦ if (i : Fin p) ∈ θ.supp then 0 else h i
  set e : S → ℝ := fun i ↦ if (i : Fin p) ∈ θ.supp then h i else 0
  set bA : S → ℝ := fun i ↦ if (i : Fin p) ∈ θ.supp then 0 else bS i
  have hfe : h = e + f := by funext i; by_cases hi : (i : Fin p) ∈ θ.supp <;> simp [e, f, hi]
  have hfe0 : f ⬝ᵥ e = 0 := by
    unfold dotProduct; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : (i : Fin p) ∈ θ.supp <;> simp [e, f, hi]
  have hfb : f ⬝ᵥ bS = f ⬝ᵥ bA := by
    unfold dotProduct; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (i : Fin p) ∈ θ.supp <;> simp [f, bA, hi]
  -- the Hessian at the minimizer
  have hM := s.hess_at_min D S C.hn hmin
  set v := s.v bS
  set ι' := s.rankOneCoef n bS
  have hv : 1 ≤ v := s.one_le_v bS
  have hι0 : 0 ≤ ι' := (s.rankOneCoef_pos S C.hn bS).le
  have hι : ι' ≤ s.osumIota := C.rankOne_le bS
  have hfMe : f ⬝ᵥ (M *ᵥ e) = v⁻¹ * (f ⬝ᵥ (s.H D S *ᵥ e)) + ι' * ((bS ⬝ᵥ e) * (f ⬝ᵥ bS)) := by
    rw [show M = _ from hM]
    simp only [add_mulVec, smul_mulVec, Hk_mulVec, vecMulVec_mulVec', dotProduct_add,
      dotProduct_smul, smul_eq_mul, hfe0]
    ring
  -- the cross block
  have hcr : |f ⬝ᵥ (s.H D S *ᵥ e)| ≤ s.osumThp (θ.crossCorr s sbar) ε * √(sqNorm e) *
      √(sqNorm f) := by
    rw [dot_mulVec_symm (s.H_transpose D S), s.osum_H_dot, ← sqNorm_extZero e,
      ← sqNorm_extZero f]
    refine s.osum_H_cross θ C.geo C.base (A := S \ θ.supp) (fun j hj ↦
      Finset.mem_compl.2 (Finset.mem_sdiff.1 hj).2)
      ((Finset.card_le_card Finset.sdiff_subset).trans hS) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · by_cases hjS : j ∈ S
      · rw [show extZero e j = e ⟨j, hjS⟩ from extZero_coe e ⟨j, hjS⟩]; simp [e, hj]
      · exact extZero_of_not_mem _ hjS
    · by_cases hjS : j ∈ S
      · rw [show extZero f j = f ⟨j, hjS⟩ from extZero_coe f ⟨j, hjS⟩]
        have : j ∈ θ.supp := by
          by_contra hc; exact hj (Finset.mem_sdiff.2 ⟨hjS, hc⟩)
        simp [f, this]
      · exact extZero_of_not_mem _ hjS
  -- norms
  set nf := √(sqNorm f)
  set ne := √(sqNorm e)
  set nh := √(sqNorm h)
  set nb := √(sqNorm bA)
  obtain ⟨heh, hfh⟩ := osum_sqNorm_mask_le (fun i : S ↦ (i : Fin p) ∈ θ.supp) h
  have hne : ne ≤ nh := Real.sqrt_le_sqrt heh
  have hbe : |bS ⬝ᵥ e| ≤ (B + r + r / 2) * ne :=
    (abs_dot_le bS e).trans (mul_le_mul_of_nonneg_right hbS (Real.sqrt_nonneg _))
  have hfbA : |f ⬝ᵥ bA| ≤ nf * nb := abs_dot_le f bA
  have hthp := C.thp_nonneg
  have hι1 : 0 ≤ s.osumIota := hι0.trans hι
  -- the quadratic inequality
  have hq : s.lamMinus ε₀ B * sqNorm f ≤ f ⬝ᵥ (M *ᵥ f) := hcoer f
  have hsum : f ⬝ᵥ (M *ᵥ f) = f ⬝ᵥ bA - f ⬝ᵥ (M *ᵥ e) := by
    have : f ⬝ᵥ (M *ᵥ h) = f ⬝ᵥ bS := by rw [hMh]
    rw [hfe, mulVec_add, dotProduct_add, hfb] at this
    linarith
  have hvinv : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv
  have hv0 : 0 ≤ v⁻¹ := by positivity
  have hfMe' : |f ⬝ᵥ (M *ᵥ e)| ≤ s.osumThp (θ.crossCorr s sbar) ε * ne * nf +
      s.osumIota * (((B + r + r / 2) * ne) * (nf * nb)) := by
    rw [hfMe, hfb]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hv0]
      calc v⁻¹ * |f ⬝ᵥ (s.H D S *ᵥ e)| ≤ 1 * |f ⬝ᵥ (s.H D S *ᵥ e)| :=
            mul_le_mul_of_nonneg_right hvinv (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hcr
    · rw [abs_mul, abs_of_nonneg hι0, abs_mul]
      have hBh : 0 ≤ B + r + r / 2 := by linarith [C.B_nonneg, C.r_pos]
      exact mul_le_mul hι (mul_le_mul hbe hfbA (abs_nonneg _)
        (mul_nonneg hBh (Real.sqrt_nonneg _)))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hι1
  have hnf2 : nf ^ 2 = sqNorm f := Real.sq_sqrt (sqNorm_nonneg _)
  have hmain : s.lamMinus ε₀ B * nf * nf ≤
      (nb + (s.osumThp (θ.crossCorr s sbar) ε + s.osumIota * (B + r + r / 2) * nb) * ne) * nf := by
    have := neg_abs_le (f ⬝ᵥ (M *ᵥ e))
    have := le_abs_self (f ⬝ᵥ bA)
    nlinarith
  have hBh : 0 ≤ B + r + r / 2 := by linarith [C.B_nonneg, C.r_pos]
  have hK0 : 0 ≤ s.osumThp (θ.crossCorr s sbar) ε + s.osumIota * (B + r + r / 2) * nb :=
    add_nonneg hthp (mul_nonneg (mul_nonneg hι1 hBh) (Real.sqrt_nonneg _))
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (sqNorm f)) with h0 | hpos
  · have h0' : nf = 0 := h0.symm
    rw [h0', mul_zero]
    exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hK0 (Real.sqrt_nonneg _))
  · have h1 := le_of_mul_le_mul_right hmain hpos
    have h2 : (s.osumThp (θ.crossCorr s sbar) ε + s.osumIota * (B + r + r / 2) * nb) * ne ≤
        (s.osumThp (θ.crossCorr s sbar) ε + s.osumIota * (B + r + r / 2) * nb) * nh :=
      mul_le_mul_of_nonneg_left hne hK0
    linarith

end OsumCtx

end Scales

end BayesEIVR
