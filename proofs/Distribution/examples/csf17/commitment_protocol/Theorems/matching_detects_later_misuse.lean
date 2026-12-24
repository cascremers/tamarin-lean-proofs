import Distribution.examples.csf17.commitment_protocol.Csf17CommitmentLaterProofs
import Distribution.examples.csf17.commitment_protocol.Correspondence.LaterMisuseTheory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `commitment_example.matching_detects_later_misuse` of `examples/csf17/commitment-protocol.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.commitment_protocol.matching_detects_later_misuse.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.commitment_example.deep _root_.commitment_example.matching_detects_later_misuse.deep :=
  commitment_example.matching_detects_later_misuse.semantics_iff.2 commitment_example.matching_detects_later_misuse_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.commitment_protocol.matching_detects_later_misuse.holds via commitment_example.matching_detects_later_misuse_proof
