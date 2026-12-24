import Distribution.examples.sapic.export.States.secure_device.SapicLkSecureDeviceProofs
import Generated.Correspondence.Distribution.examples.sapic.export.States.secure_device.Theory
import TamarinDyLean.SemanticsHolds

/-- `StatVerif_Security_Device.uniqInit` of `examples/sapic/export/States/secure-device.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.States.secure_device.uniqInit.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.StatVerif_Security_Device.deep _root_.StatVerif_Security_Device.uniqInit.deep :=
  StatVerif_Security_Device.uniqInit.semantics_iff.2 StatVerif_Security_Device.uniqInit_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.States.secure_device.uniqInit.holds via StatVerif_Security_Device.uniqInit_proof
