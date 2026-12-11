import BayesEIVR.AppB.Event
import BayesEIVR.AppA.NestedThm
import BayesEIVR.AppA.DetCompare
import BayesEIVR.AppA.Jensen

/-!
# Pure supermodels: the regularity event and the nested hypotheses

Paper: Appendix D (`app:supermodels`), proof of Theorem `appD:thm:super`, first case: the
clauses of the regularity event (Definition `appB:def:event`) give the hypotheses (N1)-(N4) of
Definition `appA:def:N` for the nested pair `S' = S₀ ⊊ S = U = S₀ ∪ A`, with center `β_{0,S₀}`,
`B̄ = B + r`, `C_y = 2 + (τ_x² + κ)B²` and `Θ_min = ½ε₀Δᵐ` (`supNestedHyp`).

Departure from the paper. (N3) asks for an operator-norm bound on `D⁴J_{S₀}`; clause (v) of the
event bounds the diagonal values `D⁴J_{S₀}(b)[h, h, h, h]`, and the passage to the operator norm
uses the polarization bound `opBound_of_diag` (constant `4⁴/4! = 32/3`) in place of Banach's
theorem. Hence the constant `M₄` of the nested theorem is `(32/3) M4reg`.
-/

open Matrix

namespace BayesEIVR

namespace Scales

variable (s : Scales) {n p : ℕ}

/-- `(β_{0,S₀}, 0_A) = β_{0,U}` for `S₀ ⊆ U`, as `β₀` vanishes off `S₀`. -/
lemma supPad_restr (θ : Truth n p) {U : Finset (Fin p)} :
    pad U (restr θ.supp θ.β0) = restr U θ.β0 := by
  funext j
  rw [pad_apply, extZero_restr fun i hi ↦ θ.β0_eq_zero_of_not_mem hi]
  rfl

/-- The quadratic form of clause (ii) of the regularity event, written with `hess`. -/
lemma supHess_bounds (hn : 0 < n) {θ : Truth n p} {sbar : ℕ} {B κ ε₀ r : ℝ} {D : Data n p}
    (hR : s.RegEvent θ sbar B κ ε₀ r D) {T : Finset (Fin p)} (hT : T ∈ θ.calU sbar)
    {b : T → ℝ} (hb : √(sqNorm (b - restr T θ.β0)) ≤ r) (k : T → ℝ) :
    s.lamMinus ε₀ B * sqNorm k ≤ k ⬝ᵥ (s.hess D T b *ᵥ k) ∧
      k ⬝ᵥ (s.hess D T b *ᵥ k) ≤ s.lamPlus B κ * sqNorm k := by
  have h := ((hR.2 T hT).2.1 b hb).1 k
  rwa [← iteratedFDeriv_two_diag, s.iteratedFDeriv_two_J D T hn] at h

/-- Definition `appB:def:event` gives the hypotheses (N1)-(N4) of Definition `appA:def:N` for
`S' = S₀`, `S = S₀ ∪ A ∈ 𝒰`, center `β_{0,S₀}`, `B̄ = B + r`, `C_y = 2 + (τ_x² + κ)B²`,
`Θ_min = ½ε₀Δᵐ` and `M₄ = (32/3) M4reg` (proof of Theorem `appD:thm:super`).

Status: proved. -/
theorem supNestedHyp (hn : 0 < n) {θ : Truth n p} {sbar : ℕ} {B κ ε₀ r : ℝ} {D : Data n p}
    (hR : s.RegEvent θ sbar B κ ε₀ r D) {U : Finset (Fin p)}
    (hU : U ∈ θ.calU sbar) (hS0 : θ.supp ∈ θ.calU sbar) (hr : 0 < r) (hM4 : 0 ≤ s.M4reg B κ r) :
    s.NestedHyp D θ.supp U (restr θ.supp θ.β0) r (s.lamMinus ε₀ B) (s.lamPlus B κ) (s.M3 B κ)
      (32 / 3 * s.M4reg B κ r) (B + r) (2 + (s.τx ^ 2 + κ) * B ^ 2) (ε₀ * s.DeltaM B r / 2)
      (s.bhat D θ.supp) := by
  obtain ⟨hY, hall⟩ := hR
  obtain ⟨⟨hmin0, -, hd0, hb0, -⟩, -, -, -, hv0, -⟩ := hall θ.supp hS0
  obtain ⟨⟨hminU, -, hdU, -, -⟩, hiiU, hiiiU, -, -, -⟩ := hall U hU
  have hc : pad U (restr θ.supp θ.β0) = restr U θ.β0 := supPad_restr θ
  refine ⟨hd0, hb0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb z
    rw [hc] at hb
    exact s.supHess_bounds hn ⟨hY, hall⟩ hU hb z
  · intro b hb
    rw [hc] at hb
    exact (hiiU b hb).2
  · refine ⟨s.bhat D U, hminU, ?_⟩
    rw [hc]; linarith
  · intro b hb
    rw [hc] at hb
    have h := hiiiU b hb
    rw [(s.isMinimizer_iff D U _).mp hminU] at h
    linarith
  · intro x hx
    have hdiag : ∀ h : θ.supp → ℝ, |iteratedFDeriv ℝ 4 (s.J D θ.supp) x (fun _ ↦ h)|
        ≤ s.M4reg B κ r * √(sqNorm h) ^ 4 :=
      diag_bound_of_unit (by norm_num) _ hM4 fun h hh ↦ (hv0 x hx h hh).2
    have := opBound_of_diag (s.contDiff_J D θ.supp hn) hM4 hdiag
    refine this.mono (le_of_eq ?_)
    norm_num [Nat.factorial]
  · calc sqNorm D.Y ≤ (2 + (s.τx ^ 2 + κ) * B ^ 2) * (n * s.σ ^ 2) := hY
      _ = (2 + (s.τx ^ 2 + κ) * B ^ 2) * n * s.σ ^ 2 := by ring

end Scales

end BayesEIVR
