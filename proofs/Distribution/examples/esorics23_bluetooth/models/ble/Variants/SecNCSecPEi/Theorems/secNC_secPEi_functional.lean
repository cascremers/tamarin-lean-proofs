import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCSecPEi.BluetoothBleSecNCSecPEiFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecNCSecPEi.secNC_secPEi_functional` of `examples/esorics23-bluetooth/models/ble+SecNCSecPEi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCSecPEi.secNC_secPEi_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecNCSecPEi.deep _root_.BluetoothLowEnergyPairing_SecNCSecPEi.secNC_secPEi_functional.deep :=
  BluetoothLowEnergyPairing_SecNCSecPEi.secNC_secPEi_functional_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCSecPEi.secNC_secPEi_functional.holds via BluetoothLowEnergyPairing_SecNCSecPEi.secNC_secPEi_functional_proof
