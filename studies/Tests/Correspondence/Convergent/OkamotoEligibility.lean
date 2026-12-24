/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for
  `examples/post17/okamoto_eligibility.spthy` (`equations [convergent]:`): Okamoto's voting
  protocol with blind signatures and trapdoor commitments.
  The equations `tdcommit(m2, f(m1, r, td, m2), td) = tdcommit(m1, r, td)` and
  `f(m1, f(m, r, td, m1), td, m2) = f(m, r, td, m2)` are not subterm-convergent, and their
  left-hand sides overlap. The theory is in the fragment because its equations pass the check
  `rulesStable`, and the command proves their confluence with the check that all critical pairs
  join (`Equation.joinableK`, `Equations/ConvergentCheck.lean`).
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory in the fragment, `L.semantics_iff`. One module has one use of the command, since the
  command creates the DyLean instances of the theory's model.
-/
import Distribution.examples.post17.okamoto_eligibility.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace Okamoto_Eligibilty
#tamarin_semantics_iff
end Okamoto_Eligibilty

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) Okamoto_Eligibilty.deep
    Okamoto_Eligibilty.eligibility.deep ↔ Okamoto_Eligibilty.eligibility :=
  Okamoto_Eligibilty.eligibility.semantics_iff
