import Distribution.examples.sapic.export.ExistingSapicModels.AC.Replay.can_run_v
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `AttestedComputation.can_run_v` of `examples/sapic/export/ExistingSapicModels/AC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.ExistingSapicModels.AC.can_run_v.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.AttestedComputation.deep _root_.AttestedComputation.can_run_v.deep :=
  AttestedComputation.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.ExistingSapicModels.AC.can_run_v.holds via AttestedComputation.Replay.proof
