import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecPEioLegJW.BluetoothBleSecPEioLegJWSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecPEioLegJW.secPEio_legJW_auth_init` of `examples/esorics23-bluetooth/models/ble+SecPEioLegJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEioLegJW.secPEio_legJW_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecPEioLegJW.deep _root_.BluetoothLowEnergyPairing_SecPEioLegJW.secPEio_legJW_auth_init.deep :=
  BluetoothLowEnergyPairing_SecPEioLegJW.secPEio_legJW_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecPEioLegJW.secPEio_legJW_auth_init.holds via BluetoothLowEnergyPairing_SecPEioLegJW.secPEio_legJW_auth_init_proof
