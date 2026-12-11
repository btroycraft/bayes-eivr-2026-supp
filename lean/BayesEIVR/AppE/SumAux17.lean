import BayesEIVR.AppE.SumAux16

/-!
# The omission part of the capped sum: the remaining sequences and their orders

Paper: Appendix E, proof of Proposition `appE:prop:sum` (main.tex 5298-5320, 5515-5530,
5602-5640): the local level `ε_Θ = {ρ + |S₀|(W + log|S₀|)/n}^{1/2}` (`osumEpsTh`), the level
`x = log log n` of `𝓔_G` and `𝓔_𝒫` (`osumXl`), `ε^G` (`osumEpsG`), the shift fraction
`ε^{sh} = min{½, λ₊ε_ψ/ε_add + 1/log(en)}` (`osumEpsSh`), the factor `1 - ε^{tc}` (`osumCtc`),
and the rank-free remainder (`osumRF`).
-/

open MeasureTheory Matrix Filter Topology Set Asymptotics

namespace BayesEIVR

namespace Problem

variable (P : Problem) (s : Scales)

/-- `ε_Θ = {ρ + |S₀|(W + log|S₀|)/n}^{1/2}`. -/
noncomputable def osumEpsTh (n : ℕ) : ℝ :=
  √(P.ρ n + P.s0 n * (P.W s n + Real.log (P.s0 n)) / n)

/-- The level `x = log log n`. -/
noncomputable def osumXl (n : ℕ) : ℝ := Real.log (Real.log n)

/-- `ε^G = c₂(x^{1/2} + x/n^{1/2} + (|S₀| + log n)/n^{1/2})`, `c₂ = decompC2`. -/
noncomputable def osumEpsG (B κ ε₀ r : ℝ) (n : ℕ) : ℝ :=
  s.decompC2 B κ ε₀ r * (√(osumXl n) + osumXl n / √(n : ℝ) +
    (P.s0 n + Real.log n) / √(n : ℝ))

/-- `ε_ψ` at the problem sequence. -/
noncomputable def osumEpsPsiN (B κ ε₀ r CF : ℝ) (n : ℕ) : ℝ :=
  s.osumEpsPsi B κ ε₀ r (P.ϑ s n) (P.epsMom s κ B n) (P.osumGmax s B κ ε₀ r CF n)

/-- `ε^{sh} = min{½, λ₊ε_ψ/ε_add + 1/log(en)}`. -/
noncomputable def osumEpsSh (B κ ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (n : ℕ) : ℝ :=
  min (1 / 2) (s.lamPlus B κ * P.osumEpsPsiN s B κ ε₀ r CF n / εadd n +
    1 / Real.log (Real.exp 1 * n))

/-- `1 - ε^{tc} = (1 - ε^{om})f_Θf₁f₂(1 - ε^{sh})`. -/
noncomputable def osumCtc (B κ ε₀ r CF : ℝ) (εadd : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 - P.osumEpsOm s B κ ε₀ r CF n) *
    s.osumFTh B κ ε₀ (P.epsMom s κ B n) (P.osumEpsTh s n) *
    s.osumF1 B κ ε₀ (P.epsMom s κ B n) (P.epsB s κ B ε₀ n) (P.osumGmax s B κ ε₀ r CF n) *
    s.osumF2 B κ ε₀ r (P.ϑ s n) * (1 - P.osumEpsSh s B κ ε₀ r CF εadd n)

/-- The rank-free remainder `2^{|S₀|}{e(p - |S₀|)}^{s̄}e^{M}`, written as one exponential. -/
noncomputable def osumRF (B κ ε₀ r CF : ℝ) (n : ℕ) : ℝ :=
  Real.exp (P.s0 n * Real.log 2 + P.sbar n * Real.log (Real.exp 1 * ((P.p n : ℝ) - P.s0 n)) +
    (P.s0 n * s.Λ (P.πn n) - n * (P.osumEpsTh s n - P.osumGmax s B κ ε₀ r CF n) +
      P.sbar n * Real.log (s.osumK6 B κ) +
      P.s0 n / 2 * Real.log (n * s.lamPlus B κ / (2 * Real.pi)) + 2 * Real.log 2))

end Problem

end BayesEIVR
