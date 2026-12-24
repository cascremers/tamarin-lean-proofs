import Distribution.examples.csf17.commitment_protocol.Csf17CommitmentProofs
import Generated.Correspondence.Distribution.examples.csf17.commitment_protocol.Theory
import TamarinDyLean.SemanticsHolds

/-- `commitment_example.token_compromise_source` of `examples/csf17/commitment-protocol.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.commitment_protocol.token_compromise_source.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.commitment_example.deep _root_.commitment_example.token_compromise_source.deep :=
  commitment_example.token_compromise_source.semantics_iff.2 commitment_example.token_compromise_source_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.commitment_protocol.token_compromise_source.holds via commitment_example.token_compromise_source_proof
