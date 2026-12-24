import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegJWSecOOBo.BluetoothBleLegJWSecOOBoFunctionalProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegJWSecOOBo.legJW_secOOBo_functional` of `examples/esorics23-bluetooth/models/ble+LegJWSecOOBo.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecOOBo.legJW_secOOBo_functional.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegJWSecOOBo.deep _root_.BluetoothLowEnergyPairing_LegJWSecOOBo.legJW_secOOBo_functional.deep :=
  BluetoothLowEnergyPairing_LegJWSecOOBo.legJW_secOOBo_functional_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegJWSecOOBo.legJW_secOOBo_functional.fails via BluetoothLowEnergyPairing_LegJWSecOOBo.legJW_secOOBo_functional_refutation
