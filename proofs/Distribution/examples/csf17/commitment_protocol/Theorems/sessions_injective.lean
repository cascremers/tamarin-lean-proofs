import Distribution.examples.csf17.commitment_protocol.Csf17CommitmentInjProofs
import Distribution.examples.csf17.commitment_protocol.Correspondence.Theory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `commitment_example.sessions_injective` of `examples/csf17/commitment-protocol.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.commitment_protocol.sessions_injective.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.commitment_example.deep _root_.commitment_example.sessions_injective.deep :=
  commitment_example.sessions_injective.semantics_iff.2 commitment_example.sessions_injective_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.commitment_protocol.sessions_injective.holds via commitment_example.sessions_injective_proof
