/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for `examples/features/xor/CRxor.spthy` (`builtins: xor, hashing`): a challenge-response protocol with
  `h(na XOR k XOR nb)`.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.csf18_xor.CRxor.Theory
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
