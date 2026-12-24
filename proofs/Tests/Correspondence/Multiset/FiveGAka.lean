/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for a 5G AKA theory of `examples/ccs18-5G` (`builtins: multiset, xor`, and equations of its
  own): the two built-ins together, 72 lemmas.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs.Shared.Secrecy.NC_cleanAttack_secrecy_seaf_supi_noRev
import TamarinDyLean.SemanticsIff

open Tamarin

namespace «5G_aka»
#tamarin_semantics_iff
end «5G_aka»

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) «5G_aka».deep
    «5G_aka».sqn_ue_nodecrease.deep ↔ «5G_aka».sqn_ue_nodecrease :=
  «5G_aka».sqn_ue_nodecrease.semantics_iff
