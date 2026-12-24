import Distribution.examples.sapic.export.ExistingSapicModels.AKE.Replay.can_run_p
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `AKE.can_run_p` of `examples/sapic/export/ExistingSapicModels/AKE.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.ExistingSapicModels.AKE.can_run_p.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.AKE.deep _root_.AKE.can_run_p.deep :=
  AKE.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.ExistingSapicModels.AKE.can_run_p.holds via AKE.Replay.proof
