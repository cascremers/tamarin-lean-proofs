import Distribution.examples.sapic.export.States.secure_device.SapicXSecureDeviceProofs
import Distribution.examples.sapic.export.States.secure_device.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `StatVerif_Security_Device.initdev2` of `examples/sapic/export/States/secure-device.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.States.secure_device.initdev2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.StatVerif_Security_Device.deep _root_.StatVerif_Security_Device.initdev2.deep :=
  StatVerif_Security_Device.initdev2.semantics_iff.2 StatVerif_Security_Device.initdev2_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.States.secure_device.initdev2.holds via StatVerif_Security_Device.initdev2_proof
