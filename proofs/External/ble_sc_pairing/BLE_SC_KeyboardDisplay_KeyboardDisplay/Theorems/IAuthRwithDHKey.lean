import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.IAuthRwithDHKey
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BLE_SC_JW_NC_PE_OOB.IAuthRwithDHKey` of `corpus-large/ble-sc-pairing/BLE_SC-KeyboardDisplay_KeyboardDisplay.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.IAuthRwithDHKey.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BLE_SC_JW_NC_PE_OOB.deep _root_.BLE_SC_JW_NC_PE_OOB.IAuthRwithDHKey.deep :=
  BLE_SC_JW_NC_PE_OOB.IAuthRwithDHKey.refutation
#semantics_holds_axioms TamarinProofs.Large.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.IAuthRwithDHKey.fails via BLE_SC_JW_NC_PE_OOB.IAuthRwithDHKey.refutation
