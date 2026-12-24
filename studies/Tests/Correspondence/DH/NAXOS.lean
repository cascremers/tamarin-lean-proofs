/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for
  `examples/ake/dh/NAXOS_eCK.spthy` (`builtins: diffie-hellman`, and two hash functions): the
  NAXOS protocol in the eCK model.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.csf12.NAXOS_eCK.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace NAXOS_eCK
#tamarin_semantics_iff
end NAXOS_eCK

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) NAXOS_eCK.deep
    NAXOS_eCK.eCK_key_secrecy.deep ↔ NAXOS_eCK.eCK_key_secrecy :=
  NAXOS_eCK.eCK_key_secrecy.semantics_iff
