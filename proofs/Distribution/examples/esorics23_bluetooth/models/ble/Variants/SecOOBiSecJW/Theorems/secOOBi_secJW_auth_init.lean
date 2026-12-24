import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBiSecJW.BluetoothBleSecOOBiSecJWSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecOOBiSecJW.secOOBi_secJW_auth_init` of `examples/esorics23-bluetooth/models/ble+SecOOBiSecJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBiSecJW.secOOBi_secJW_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecOOBiSecJW.deep _root_.BluetoothLowEnergyPairing_SecOOBiSecJW.secOOBi_secJW_auth_init.deep :=
  BluetoothLowEnergyPairing_SecOOBiSecJW.secOOBi_secJW_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBiSecJW.secOOBi_secJW_auth_init.holds via BluetoothLowEnergyPairing_SecOOBiSecJW.secOOBi_secJW_auth_init_proof
