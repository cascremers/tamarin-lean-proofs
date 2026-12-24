/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for `examples/csf26-ac/jcs19-xor-UD/CRxor.spthy`: `xorr/2 [AC]` with the neutral element `zeroo` and
  the equations of an exclusive-or.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.csf26_ac.jcs19_xor_UD.CRxor.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace CRXOR
#tamarin_semantics_iff
end CRXOR

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) CRXOR.deep
    CRXOR.alive.deep ↔ CRXOR.alive :=
  CRXOR.alive.semantics_iff
