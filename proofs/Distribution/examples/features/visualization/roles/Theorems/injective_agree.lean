import Distribution.examples.features.visualization.roles.Replay.injective_agree
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NSPK3_roles.injective_agree` of `examples/features/visualization/roles.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.visualization.roles.injective_agree.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSPK3_roles.deep _root_.NSPK3_roles.injective_agree.deep :=
  NSPK3_roles.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.visualization.roles.injective_agree.fails via NSPK3_roles.Replay.refutation
