import BayesEIVR.AppI.Norms
import BayesEIVR.AppG.Gordon

/-!
# Gordon's bounds discharge the hypothesis `GordonBounds`

Paper: Appendix I, Lemma `appG:lem:norms`(b), which cites Gordon's bounds on the expected extreme
singular values of a Gaussian matrix (Vershynin 2012, Theorem 5.32).

The Appendix I results carry `GordonBounds` (file `Norms.lean`) as an explicit hypothesis. It is
proved here from `Gordon.gordon_expected_singMax` and `Gordon.gordon_expected_singMin`
(`AppG/Gordon.lean`): the laws `GaussConc.gaussMatLaw (Fin P) (Fin d)` and
`Gordon.stdGaussMatrix P d` are the same product of standard normals, and `GaussConc.matOpNorm`,
`GaussConc.matSMin` are `Gordon.singMax`, `Gordon.singMin` by definition.
-/

namespace BayesEIVR.AppI

/-- Gordon's expectation bounds in the form used by Appendix I (`appG:lem:norms`(b)).

Status: proved. -/
theorem gordonBounds_holds : GordonBounds := fun P d ↦
  ⟨Gordon.gordon_expected_singMax P d, fun hd ↦ Gordon.gordon_expected_singMin P d hd⟩

end BayesEIVR.AppI
