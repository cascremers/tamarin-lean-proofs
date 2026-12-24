import Distribution.examples.loops.RFID_Simple.Proofs
import Distribution.examples.loops.RFID_Simple.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.loops.RFID_Simple.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `RFID_Simple.Device_Init_Use_Set` of `examples/features/auto-sources/tamarin-repo/loops/RFID_Simple.spthy`, `examples/loops/RFID_Simple.spthy` holds in Tamarin's trace semantics. -/
theorem RFID_Simple.Device_Init_Use_Set.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV RFID_Simple.deep RFID_Simple.Device_Init_Use_Set.deep :=
  RFID_Simple.Device_Init_Use_Set.semantics_iff.2 RFID_Simple.Device_Init_Use_Set_proof
#semantics_holds_axioms RFID_Simple.Device_Init_Use_Set.holds via RFID_Simple.Device_Init_Use_Set_proof

/-- `RFID_Simple.Device_ToBob` of `examples/features/auto-sources/tamarin-repo/loops/RFID_Simple.spthy`, `examples/loops/RFID_Simple.spthy` holds in Tamarin's trace semantics. -/
theorem RFID_Simple.Device_ToBob.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV RFID_Simple.deep RFID_Simple.Device_ToBob.deep :=
  RFID_Simple.Device_ToBob.semantics_iff.2 RFID_Simple.Device_ToBob_proof
#semantics_holds_axioms RFID_Simple.Device_ToBob.holds via RFID_Simple.Device_ToBob_proof
