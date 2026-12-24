import Distribution.examples.features.visualization.roles.Replay.nonce_secrecy
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NSPK3_roles.nonce_secrecy` of `examples/features/visualization/roles.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.visualization.roles.nonce_secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSPK3_roles.deep _root_.NSPK3_roles.nonce_secrecy.deep :=
  NSPK3_roles.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.visualization.roles.nonce_secrecy.fails via NSPK3_roles.Replay.refutation
