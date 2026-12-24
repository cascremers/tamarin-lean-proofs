import Distribution.examples.experiments.DJB.DjbHandshakeResponderProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DJB.Reachable_R` of `examples/experiments/DJB.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.DJB.Reachable_R.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DJB.deep _root_.DJB.Reachable_R.deep :=
  DJB.Replay.Reachable_R_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.DJB.Reachable_R.fails via DJB.Replay.Reachable_R_refutation
