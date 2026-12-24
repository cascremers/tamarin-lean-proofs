/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for the two sides of the bi-system
  `examples/ccs15/rfid-feldhofer.spthy`, with lemmas annotated `[left]` and `[right]`: each is a
  lemma of its side only.
  The command, written once in the namespace of the bi-system, proves the hypotheses of
  `semantics_iff_dsl` for each side and, for each lemma `L` of a side, `L.semantics_iff`. It proves nothing
  about the equivalence statement of the bi-system, which has no meaning in the semantics.
-/
import Distribution.examples.ccs15.rfid_feldhofer.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace RFID_Feldhofer
#tamarin_semantics_iff
end RFID_Feldhofer

/-- The lemma on the left side holds in the semantics of the Tamarin book, for the left instance
    of the bi-system, iff the generated statement holds in Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) RFID_Feldhofer.left.deep
    RFID_Feldhofer.left.executable_left.deep ↔ RFID_Feldhofer.left.executable_left :=
  RFID_Feldhofer.left.executable_left.semantics_iff

/-- The lemma on the right side holds in the semantics of the Tamarin book, for the right instance
    of the bi-system, iff the generated statement holds in Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) RFID_Feldhofer.right.deep
    RFID_Feldhofer.right.executable_right.deep ↔ RFID_Feldhofer.right.executable_right :=
  RFID_Feldhofer.right.executable_right.semantics_iff
