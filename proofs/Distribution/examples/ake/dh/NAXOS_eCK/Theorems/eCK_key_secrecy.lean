import Distribution.examples.ake.dh.NAXOS_eCK.Proofs
import Distribution.examples.ake.dh.NAXOS_eCK.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NAXOS_eCK.eCK_key_secrecy` of `examples/ake/dh/NAXOS_eCK.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.dh.NAXOS_eCK.eCK_key_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NAXOS_eCK.deep _root_.NAXOS_eCK.eCK_key_secrecy.deep :=
  NAXOS_eCK.eCK_key_secrecy.semantics_iff.2 NAXOS_eCK.eCK_key_secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.dh.NAXOS_eCK.eCK_key_secrecy.holds via NAXOS_eCK.eCK_key_secrecy_proof
