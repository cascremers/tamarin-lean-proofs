import Distribution.examples.features.visualization.roles.Replay.session_key_setup_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NSPK3_roles.session_key_setup_possible` of `examples/features/visualization/roles.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.visualization.roles.session_key_setup_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSPK3_roles.deep _root_.NSPK3_roles.session_key_setup_possible.deep :=
  NSPK3_roles.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.visualization.roles.session_key_setup_possible.holds via NSPK3_roles.Replay.proof
