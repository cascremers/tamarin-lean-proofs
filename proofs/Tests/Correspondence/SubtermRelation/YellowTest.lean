/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for `examples/csf23-subterms/YellowTest.spthy`,
  the example of the paper that introduced the subterm relation: its restriction
  `Start2Complication` is `All s t #i. Start(s, t)@i ==> s << t`.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.csf23_subterms.YellowTest.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace YellowTest
#tamarin_semantics_iff
end YellowTest

/-- The lemma holds in the semantics of the Tamarin book, for the traces that satisfy the
    restriction with `<<`, iff the generated statement holds in Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) YellowTest.deep
    YellowTest.YellowGreen.deep ↔ YellowTest.YellowGreen :=
  YellowTest.YellowGreen.semantics_iff
