import Distribution.examples.csf17.commitment_protocol.Csf17CommitmentDYProofs
import Distribution.examples.csf17.commitment_protocol.Correspondence.DyLeanTheory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `commitment_example.force_nonce_ordering` of `examples/csf17/commitment-protocol.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.commitment_protocol.force_nonce_ordering.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.commitment_example.deep _root_.commitment_example.force_nonce_ordering.deep :=
  commitment_example.force_nonce_ordering.semantics_iff.2 commitment_example.force_nonce_ordering_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.commitment_protocol.force_nonce_ordering.holds via commitment_example.force_nonce_ordering_proof
