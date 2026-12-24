import Distribution.manual.code.FirstTimeUser.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `FirstTimeUser.functional` of `manual/code/FirstTimeUser.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.FirstTimeUser.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.FirstTimeUser.deep _root_.FirstTimeUser.functional.deep :=
  FirstTimeUser.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.FirstTimeUser.functional.holds via FirstTimeUser.Replay.proof
