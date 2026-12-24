import Distribution.examples.csf12.KEA_plus.Proofs
import Distribution.examples.csf12.KEA_plus.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `KEA_plus.keaplus_initiator_key` of `examples/csf12/KEA_plus.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.KEA_plus.keaplus_initiator_key.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KEA_plus.deep _root_.KEA_plus.keaplus_initiator_key.deep :=
  KEA_plus.keaplus_initiator_key.semantics_iff.2 KEA_plus.keaplus_initiator_key_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.KEA_plus.keaplus_initiator_key.holds via KEA_plus.keaplus_initiator_key_proof
