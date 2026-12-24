import Distribution.examples.sapic.fast.basic.replication.Replay.onlyOneSecret
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Replication.onlyOneSecret` of `examples/sapic/fast/basic/replication.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.replication.onlyOneSecret.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Replication.deep _root_.Replication.onlyOneSecret.deep :=
  Replication.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.replication.onlyOneSecret.holds via Replication.Replay.proof
