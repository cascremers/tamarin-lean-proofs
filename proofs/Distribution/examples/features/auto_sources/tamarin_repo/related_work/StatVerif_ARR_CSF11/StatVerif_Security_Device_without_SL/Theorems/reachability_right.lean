import Distribution.examples.features.auto_sources.tamarin_repo.related_work.StatVerif_ARR_CSF11.StatVerif_Security_Device_without_SL.Replay.reachability_right
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `StatVerif_Security_Device.reachability_right` of `examples/features/auto-sources/tamarin-repo/related_work/StatVerif_ARR_CSF11/StatVerif_Security_Device-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.related_work.StatVerif_ARR_CSF11.StatVerif_Security_Device_without_SL.reachability_right.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.StatVerif_Security_Device.deep _root_.StatVerif_Security_Device.reachability_right.deep :=
  StatVerif_Security_Device.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.related_work.StatVerif_ARR_CSF11.StatVerif_Security_Device_without_SL.reachability_right.holds via StatVerif_Security_Device.Replay.proof
