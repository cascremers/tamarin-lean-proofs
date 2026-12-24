import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecNCSecOOBo.BluetoothBleSecNCSecOOBoFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecNCSecOOBo.secNC_secOOBo_functional` of `examples/esorics23-bluetooth/models/ble+SecNCSecOOBo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCSecOOBo.secNC_secOOBo_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecNCSecOOBo.deep _root_.BluetoothLowEnergyPairing_SecNCSecOOBo.secNC_secOOBo_functional.deep :=
  BluetoothLowEnergyPairing_SecNCSecOOBo.secNC_secOOBo_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecNCSecOOBo.secNC_secOOBo_functional.fails via BluetoothLowEnergyPairing_SecNCSecOOBo.secNC_secOOBo_functional_refutation
