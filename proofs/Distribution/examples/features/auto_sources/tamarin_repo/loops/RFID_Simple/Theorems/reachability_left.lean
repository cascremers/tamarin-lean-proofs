import Distribution.examples.features.auto_sources.tamarin_repo.loops.RFID_Simple.Replay.reachability_left
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RFID_Simple.reachability_left` of `examples/features/auto-sources/tamarin-repo/loops/RFID_Simple.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.loops.RFID_Simple.reachability_left.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RFID_Simple.deep _root_.RFID_Simple.reachability_left.deep :=
  RFID_Simple.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.loops.RFID_Simple.reachability_left.holds via RFID_Simple.Replay.proof
