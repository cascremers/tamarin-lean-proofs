import Distribution.examples.Tutorial.Replay.Client_session_key_honest_setup
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Tutorial.Client_session_key_honest_setup` of `examples/Tutorial.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.Tutorial.Client_session_key_honest_setup.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Tutorial.deep _root_.Tutorial.Client_session_key_honest_setup.deep :=
  Tutorial.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.Tutorial.Client_session_key_honest_setup.holds via Tutorial.Replay.proof
