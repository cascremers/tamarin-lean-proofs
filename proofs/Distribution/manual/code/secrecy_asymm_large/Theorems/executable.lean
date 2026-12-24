import Distribution.manual.code.secrecy_asymm_large.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `secrecy_template.executable` of `manual/code/secrecy-asymm-large.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.secrecy_asymm_large.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.secrecy_template.deep _root_.secrecy_template.executable.deep :=
  secrecy_template.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.secrecy_asymm_large.executable.holds via secrecy_template.Replay.proof
