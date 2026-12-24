import Distribution.manual.code.auth_signing.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `auth_signing.executable` of `manual/code/auth-signing.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.auth_signing.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.auth_signing.deep _root_.auth_signing.executable.deep :=
  auth_signing.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.auth_signing.executable.holds via auth_signing.Replay.proof
