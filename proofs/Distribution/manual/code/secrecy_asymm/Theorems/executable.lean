import Distribution.manual.code.secrecy_asymm.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `secrecy_asym_enc.executable` of `manual/code/secrecy-asymm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.secrecy_asymm.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.secrecy_asym_enc.deep _root_.secrecy_asym_enc.executable.deep :=
  secrecy_asym_enc.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.secrecy_asymm.executable.holds via secrecy_asym_enc.Replay.proof
