import Distribution.examples.asiaccs20_POIDC.POIDC.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `POIDC.executable` of `examples/asiaccs20-POIDC/POIDC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.asiaccs20_POIDC.POIDC.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.POIDC.deep _root_.POIDC.executable.deep :=
  POIDC.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.asiaccs20_POIDC.POIDC.executable.holds via POIDC.Replay.proof
