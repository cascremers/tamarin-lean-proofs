import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.RAuthIwithLTK
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BLE_SC_JW_NC_PE_OOB.RAuthIwithLTK` of `corpus-large/ble-sc-pairing/BLE_SC-KeyboardDisplay_KeyboardDisplay.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.RAuthIwithLTK.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BLE_SC_JW_NC_PE_OOB.deep _root_.BLE_SC_JW_NC_PE_OOB.RAuthIwithLTK.deep :=
  BLE_SC_JW_NC_PE_OOB.RAuthIwithLTK.refutation
#semantics_holds_axioms TamarinProofs.Large.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.RAuthIwithLTK.fails via BLE_SC_JW_NC_PE_OOB.RAuthIwithLTK.refutation
