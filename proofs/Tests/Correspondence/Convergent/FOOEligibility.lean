/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for
  `examples/post17/foo_eligibility.spthy` (`equations [convergent]:`): the voting protocol of Fujioka, Okamoto and Ohta with blind signatures and commitments: only eligible voters vote.
  The equation `unblind(sign(blind(m, r), k), r) = sign(m, k)` is not subterm-convergent. The
  theory is in the fragment because its equations pass the check `rulesStable`
  (`Equations/ConvergentCheck.lean`): rewriting at the root gives normal forms.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.post17.foo_eligibility.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace FOO_Eligibility
#tamarin_semantics_iff
end FOO_Eligibility

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) FOO_Eligibility.deep
    FOO_Eligibility.eligibility.deep ↔ FOO_Eligibility.eligibility :=
  FOO_Eligibility.eligibility.semantics_iff
