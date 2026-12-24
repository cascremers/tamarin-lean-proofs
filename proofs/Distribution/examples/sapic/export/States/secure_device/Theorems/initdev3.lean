import Distribution.examples.sapic.export.States.secure_device.SapicXSecureDeviceProofs
import Distribution.examples.sapic.export.States.secure_device.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `StatVerif_Security_Device.initdev3` of `examples/sapic/export/States/secure-device.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.States.secure_device.initdev3.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.StatVerif_Security_Device.deep _root_.StatVerif_Security_Device.initdev3.deep :=
  StatVerif_Security_Device.initdev3.semantics_iff.2 StatVerif_Security_Device.initdev3_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.States.secure_device.initdev3.holds via StatVerif_Security_Device.initdev3_proof
