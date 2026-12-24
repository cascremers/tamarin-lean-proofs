/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for
  `examples/ake/bilinear/Scott.spthy` (`builtins: bilinear-pairing`): the identity-based key
  exchange of Scott. Its restriction `notneutral` has the constant `DH_neutral` in its formula,
  `All x #i. NotNeutral(x) @ i ==> not (x = DH_neutral)`.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.ake.bilinear.Scott.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace Scott
#tamarin_semantics_iff
end Scott

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) Scott.deep
    Scott.key_secrecy.deep ↔ Scott.key_secrecy :=
  Scott.key_secrecy.semantics_iff
