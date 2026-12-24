import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.LTKCP
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BLE_SC_JW_NC_PE_OOB.LTKCP` of `corpus-large/ble-sc-pairing/BLE_SC-KeyboardDisplay_KeyboardDisplay.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.LTKCP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BLE_SC_JW_NC_PE_OOB.deep _root_.BLE_SC_JW_NC_PE_OOB.LTKCP.deep :=
  BLE_SC_JW_NC_PE_OOB.LTKCP.proof
#semantics_holds_axioms TamarinProofs.Large.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.LTKCP.holds via BLE_SC_JW_NC_PE_OOB.LTKCP.proof
