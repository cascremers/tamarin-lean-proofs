/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for
  `examples/csf12/SignedDH_PFS.spthy` (`builtins: diffie-hellman, signing`): the signed
  Diffie-Hellman exchange, and perfect forward secrecy of its key.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.csf12.SignedDH_PFS.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace SignedDH_PFS
#tamarin_semantics_iff
end SignedDH_PFS

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) SignedDH_PFS.deep
    SignedDH_PFS.Perfect_Forward_Secrecy.deep ↔ SignedDH_PFS.Perfect_Forward_Secrecy :=
  SignedDH_PFS.Perfect_Forward_Secrecy.semantics_iff
