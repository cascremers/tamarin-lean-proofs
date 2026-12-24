import Distribution.manual.code.auth_signing_simple.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `auth_signing_simple.executable` of `manual/code/auth-signing-simple.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.auth_signing_simple.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.auth_signing_simple.deep _root_.auth_signing_simple.executable.deep :=
  auth_signing_simple.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.auth_signing_simple.executable.holds via auth_signing_simple.Replay.proof
