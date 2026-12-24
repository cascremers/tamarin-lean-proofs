import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCSecOOBo.BluetoothBleSecNCSecOOBoSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecNCSecOOBo.secNC_secOOBo_auth_init` of `examples/esorics23-bluetooth/models/ble+SecNCSecOOBo.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCSecOOBo.secNC_secOOBo_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecNCSecOOBo.deep _root_.BluetoothLowEnergyPairing_SecNCSecOOBo.secNC_secOOBo_auth_init.deep :=
  BluetoothLowEnergyPairing_SecNCSecOOBo.secNC_secOOBo_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCSecOOBo.secNC_secOOBo_auth_init.holds via BluetoothLowEnergyPairing_SecNCSecOOBo.secNC_secOOBo_auth_init_proof
