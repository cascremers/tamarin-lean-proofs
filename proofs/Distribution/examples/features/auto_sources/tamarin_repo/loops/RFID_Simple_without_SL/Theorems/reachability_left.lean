import Distribution.examples.features.auto_sources.tamarin_repo.loops.RFID_Simple_without_SL.BeyondRFIDSimpleNoSLAutoSrcProofs
import Distribution.examples.features.auto_sources.tamarin_repo.loops.RFID_Simple_without_SL.Correspondence.BeyondRFIDSimpleNoSL
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RFID_Simple.reachability_left` of `examples/features/auto-sources/tamarin-repo/loops/RFID_Simple-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.loops.RFID_Simple_without_SL.reachability_left.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RFID_Simple.deep _root_.RFID_Simple.reachability_left.deep :=
  RFID_Simple.reachability_left.semantics_iff.2 RFID_Simple.reachability_left_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.loops.RFID_Simple_without_SL.reachability_left.holds via RFID_Simple.reachability_left_proof
