import Distribution.manual.code.FirstExample.Replay.Client_session_key_honest_setup
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `FirstExample.Client_session_key_honest_setup` of `manual/code/FirstExample.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.FirstExample.Client_session_key_honest_setup.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.FirstExample.deep _root_.FirstExample.Client_session_key_honest_setup.deep :=
  FirstExample.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.FirstExample.Client_session_key_honest_setup.holds via FirstExample.Replay.proof
