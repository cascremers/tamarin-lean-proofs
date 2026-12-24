import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBiLegJW.BluetoothBleSecOOBiLegJWSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecOOBiLegJW.secOOBi_legJW_auth_init` of `examples/esorics23-bluetooth/models/ble+SecOOBiLegJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBiLegJW.secOOBi_legJW_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecOOBiLegJW.deep _root_.BluetoothLowEnergyPairing_SecOOBiLegJW.secOOBi_legJW_auth_init.deep :=
  BluetoothLowEnergyPairing_SecOOBiLegJW.secOOBi_legJW_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBiLegJW.secOOBi_legJW_auth_init.holds via BluetoothLowEnergyPairing_SecOOBiLegJW.secOOBi_legJW_auth_init_proof
