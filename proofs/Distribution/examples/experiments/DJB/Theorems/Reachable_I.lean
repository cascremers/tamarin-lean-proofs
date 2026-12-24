import Distribution.examples.experiments.DJB.DjbHandshakeInitiatorProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DJB.Reachable_I` of `examples/experiments/DJB.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.DJB.Reachable_I.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DJB.deep _root_.DJB.Reachable_I.deep :=
  DJB.Replay.Reachable_I_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.DJB.Reachable_I.fails via DJB.Replay.Reachable_I_refutation
