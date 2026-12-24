/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for
  `examples/ake/bilinear/Joux.spthy` (`builtins: bilinear-pairing, signing, multiset`): the
  tripartite protocol of Joux; its lemmas have `B + C` in their formulas.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.ake.bilinear.Joux.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace Joux
#tamarin_semantics_iff
end Joux

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) Joux.deep
    Joux.Session_Key_Secrecy_PFS.deep ↔ Joux.Session_Key_Secrecy_PFS :=
  Joux.Session_Key_Secrecy_PFS.semantics_iff
