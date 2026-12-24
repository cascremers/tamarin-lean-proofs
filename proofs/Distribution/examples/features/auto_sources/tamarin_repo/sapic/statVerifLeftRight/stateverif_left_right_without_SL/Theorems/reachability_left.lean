import Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.stateverif_left_right_without_SL.Replay.reachability_left
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `StatVerif_Security_Device.reachability_left` of `examples/features/auto-sources/tamarin-repo/sapic/statVerifLeftRight/stateverif_left_right-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.stateverif_left_right_without_SL.reachability_left.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.StatVerif_Security_Device.deep _root_.StatVerif_Security_Device.reachability_left.deep :=
  StatVerif_Security_Device.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.stateverif_left_right_without_SL.reachability_left.holds via StatVerif_Security_Device.Replay.proof
