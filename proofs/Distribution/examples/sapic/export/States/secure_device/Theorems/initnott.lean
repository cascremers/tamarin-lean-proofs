import Distribution.examples.sapic.export.States.secure_device.SapicLkSecureDeviceProofs
import Distribution.examples.sapic.export.States.secure_device.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `StatVerif_Security_Device.initnott` of `examples/sapic/export/States/secure-device.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.States.secure_device.initnott.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.StatVerif_Security_Device.deep _root_.StatVerif_Security_Device.initnott.deep :=
  StatVerif_Security_Device.initnott.semantics_iff.2 StatVerif_Security_Device.initnott_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.States.secure_device.initnott.holds via StatVerif_Security_Device.initnott_proof
