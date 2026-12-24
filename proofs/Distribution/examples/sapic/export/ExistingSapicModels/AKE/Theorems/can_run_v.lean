import Distribution.examples.sapic.export.ExistingSapicModels.AKE.Replay.can_run_v
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `AKE.can_run_v` of `examples/sapic/export/ExistingSapicModels/AKE.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.ExistingSapicModels.AKE.can_run_v.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.AKE.deep _root_.AKE.can_run_v.deep :=
  AKE.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.ExistingSapicModels.AKE.can_run_v.holds via AKE.Replay.proof
