import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCLegPEi.BluetoothBleSecNCLegPEiFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecNCLegPEi.secNC_legPEi_functional` of `examples/esorics23-bluetooth/models/ble+SecNCLegPEi.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCLegPEi.secNC_legPEi_functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecNCLegPEi.deep _root_.BluetoothLowEnergyPairing_SecNCLegPEi.secNC_legPEi_functional.deep :=
  BluetoothLowEnergyPairing_SecNCLegPEi.secNC_legPEi_functional_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCLegPEi.secNC_legPEi_functional.holds via BluetoothLowEnergyPairing_SecNCLegPEi.secNC_legPEi_functional_proof
