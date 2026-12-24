import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.executability
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BLE_SC_JW_NC_PE_OOB.executability` of `corpus-large/ble-sc-pairing/BLE_SC-KeyboardDisplay_KeyboardDisplay.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.executability.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BLE_SC_JW_NC_PE_OOB.deep _root_.BLE_SC_JW_NC_PE_OOB.executability.deep :=
  BLE_SC_JW_NC_PE_OOB.executability.proof
#semantics_holds_axioms TamarinProofs.Large.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.executability.holds via BLE_SC_JW_NC_PE_OOB.executability.proof
