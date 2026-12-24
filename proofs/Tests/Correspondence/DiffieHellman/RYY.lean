/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for
  `examples/ake/bilinear/RYY.spthy` (`builtins: bilinear-pairing`): the identity-based key
  exchange of Ryu, Yoon and Yoo, with `pmult` and `em`.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.ake.bilinear.RYY.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace RYY
#tamarin_semantics_iff
end RYY

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) RYY.deep
    RYY.key_secrecy_WPFS.deep ↔ RYY.key_secrecy_WPFS :=
  RYY.key_secrecy_WPFS.semantics_iff
