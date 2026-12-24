/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for the two sides of the bi-system
  `examples/features/equivalence/InputOutput.spthy`.
  The command, written once in the namespace of the bi-system, proves the hypotheses of
  `semantics_iff_dsl` for each side and, for each lemma `L` of a side, `L.semantics_iff`. It proves nothing
  about the equivalence statement of the bi-system, which has no meaning in the semantics.
-/
import Distribution.examples.features.equivalence.InputOutput.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace InputOutputTest
#tamarin_semantics_iff
end InputOutputTest

/-- The lemma on the left side holds in the semantics of the Tamarin book, for the left instance
    of the bi-system, iff the generated statement holds in Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) InputOutputTest.left.deep
    InputOutputTest.left.Client_session_key_secrecy.deep ↔ InputOutputTest.left.Client_session_key_secrecy :=
  InputOutputTest.left.Client_session_key_secrecy.semantics_iff

/-- The lemma on the right side holds in the semantics of the Tamarin book, for the right instance
    of the bi-system, iff the generated statement holds in Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) InputOutputTest.right.deep
    InputOutputTest.right.Diff_test.deep ↔ InputOutputTest.right.Diff_test :=
  InputOutputTest.right.Diff_test.semantics_iff
