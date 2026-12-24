import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegPEiLegJW.BluetoothBleLegPEiLegJWSafetyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BluetoothLowEnergyPairing_LegPEiLegJW.legPEi_legJW_auth_init` of `examples/esorics23-bluetooth/models/ble+LegPEiLegJW.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEiLegJW.legPEi_legJW_auth_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BluetoothLowEnergyPairing_LegPEiLegJW.deep _root_.BluetoothLowEnergyPairing_LegPEiLegJW.legPEi_legJW_auth_init.deep :=
  BluetoothLowEnergyPairing_LegPEiLegJW.legPEi_legJW_auth_init_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.esorics23_bluetooth.models.ble_LegPEiLegJW.legPEi_legJW_auth_init.holds via BluetoothLowEnergyPairing_LegPEiLegJW.legPEi_legJW_auth_init_proof
