import Distribution.examples.csf17.commitment_protocol.Csf17CommitmentProofs
import Distribution.examples.csf17.commitment_protocol.Correspondence.Theory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `commitment_example.sent_commit_implies_generated` of `examples/csf17/commitment-protocol.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.commitment_protocol.sent_commit_implies_generated.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.commitment_example.deep _root_.commitment_example.sent_commit_implies_generated.deep :=
  commitment_example.sent_commit_implies_generated.semantics_iff.2 commitment_example.sent_commit_implies_generated_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.commitment_protocol.sent_commit_implies_generated.holds via commitment_example.sent_commit_implies_generated_proof
