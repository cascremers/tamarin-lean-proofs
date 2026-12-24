import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoLegJW.BluetoothBleSecOOBoLegJWFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_SecOOBoLegJW.secOOBo_legJW_functional` of `examples/esorics23-bluetooth/models/ble+SecOOBoLegJW.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBoLegJW.secOOBo_legJW_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_SecOOBoLegJW.deep _root_.BluetoothLowEnergyPairing_SecOOBoLegJW.secOOBo_legJW_functional.deep :=
  BluetoothLowEnergyPairing_SecOOBoLegJW.secOOBo_legJW_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_SecOOBoLegJW.secOOBo_legJW_functional.fails via BluetoothLowEnergyPairing_SecOOBoLegJW.secOOBo_legJW_functional_refutation
