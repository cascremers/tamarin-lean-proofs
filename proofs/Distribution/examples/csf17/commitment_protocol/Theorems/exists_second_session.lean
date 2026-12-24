import Distribution.examples.csf17.commitment_protocol.Replay.exists_second_session
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `commitment_example.exists_second_session` of `examples/csf17/commitment-protocol.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.commitment_protocol.exists_second_session.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.commitment_example.deep _root_.commitment_example.exists_second_session.deep :=
  commitment_example.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.commitment_protocol.exists_second_session.holds via commitment_example.Replay.proof
