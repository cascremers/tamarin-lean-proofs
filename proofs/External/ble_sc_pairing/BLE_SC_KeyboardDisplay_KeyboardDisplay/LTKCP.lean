import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Agreement

/-! `LTKCP`: as in `MITMP`, the two devices never both fail to agree on the long-term key. -/

namespace BLE_SC_JW_NC_PE_OOB.LTKCP
open Tamarin.Semantics

theorem proof : BLE_SC_JW_NC_PE_OOB.LTKCP := by
  intro tr adm _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨nA3,nA4,_⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  exact Agreement.notBoth adm valid nA3 nA4

#tamarin_check_axioms proof
end BLE_SC_JW_NC_PE_OOB.LTKCP
