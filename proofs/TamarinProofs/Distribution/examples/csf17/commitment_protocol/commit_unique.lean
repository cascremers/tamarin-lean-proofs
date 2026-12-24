import Distribution.examples.csf17.commitment_protocol.Csf17CommitmentProofs
import Generated.Correspondence.Distribution.examples.csf17.commitment_protocol.Theory
import TamarinDyLean.SemanticsHolds

/-- `commitment_example.commit_unique` of `examples/csf17/commitment-protocol.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.commitment_protocol.commit_unique.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.commitment_example.deep _root_.commitment_example.commit_unique.deep :=
  commitment_example.commit_unique.semantics_iff.2 commitment_example.commit_unique_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.commitment_protocol.commit_unique.holds via commitment_example.commit_unique_proof
