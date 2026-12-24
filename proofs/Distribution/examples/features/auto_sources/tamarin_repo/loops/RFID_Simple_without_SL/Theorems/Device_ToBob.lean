import Distribution.examples.features.auto_sources.tamarin_repo.loops.RFID_Simple_without_SL.LoopRFIDSimpleNoSLProofs
import Distribution.examples.features.auto_sources.tamarin_repo.loops.RFID_Simple_without_SL.Correspondence.LoopRFIDSimpleNoSL
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `RFID_Simple.Device_ToBob` of `examples/features/auto-sources/tamarin-repo/loops/RFID_Simple-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.loops.RFID_Simple_without_SL.Device_ToBob.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RFID_Simple.deep _root_.RFID_Simple.Device_ToBob.deep :=
  RFID_Simple.Device_ToBob.semantics_iff.2 RFID_Simple.Device_ToBob_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.loops.RFID_Simple_without_SL.Device_ToBob.holds via RFID_Simple.Device_ToBob_proof
