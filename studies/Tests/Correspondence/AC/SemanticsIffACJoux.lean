/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for
  `examples/csf26-ac/multiset-UD/bilinear/Joux.spthy` (`builtins: diffie-hellman,
  bilinear-pairing`, with the user-defined AC symbol `add/2 [AC]` and its element destructor
  `unionUD` in place of the built-in `multiset`): the tripartite protocol of Joux; its lemmas
  have `add` in their formulas.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.csf26_ac.Shared.ACJoux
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
