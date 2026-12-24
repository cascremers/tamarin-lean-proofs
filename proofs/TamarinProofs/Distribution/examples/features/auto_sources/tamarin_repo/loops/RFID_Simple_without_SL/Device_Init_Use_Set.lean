import Distribution.examples.features.auto_sources.tamarin_repo.loops.RFID_Simple_without_SL.LoopRFIDSimpleNoSLProofs
import Generated.Correspondence.Distribution.examples.features.auto_sources.tamarin_repo.loops.RFID_Simple_without_SL.LoopRFIDSimpleNoSL
import TamarinDyLean.SemanticsHolds

/-- `RFID_Simple.Device_Init_Use_Set` of `examples/features/auto-sources/tamarin-repo/loops/RFID_Simple-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.loops.RFID_Simple_without_SL.Device_Init_Use_Set.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.RFID_Simple.deep _root_.RFID_Simple.Device_Init_Use_Set.deep :=
  RFID_Simple.Device_Init_Use_Set.semantics_iff.2 RFID_Simple.Device_Init_Use_Set_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.loops.RFID_Simple_without_SL.Device_Init_Use_Set.holds via RFID_Simple.Device_Init_Use_Set_proof
