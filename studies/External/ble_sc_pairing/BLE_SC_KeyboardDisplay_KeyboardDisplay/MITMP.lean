import External.ble_sc_pairing.BLE_SC_KeyboardDisplay_KeyboardDisplay.Agreement

/-! `MITMP`: the two devices of a pairing never both fail to agree on the long-term key. If the
responder's commitment has no matching initiator run and the responder ran no Just Works, then
the initiator ran numeric comparison, and its commitment is matched by the responder's run. -/

namespace BLE_SC_JW_NC_PE_OOB.MITMP
open Tamarin.Semantics

theorem proof : BLE_SC_JW_NC_PE_OOB.MITMP := by
  intro tr adm _ _ _ _ _ _ _ _ ⟨_,_,_,_,_,_,nA3,nA4,_,_⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  exact Agreement.notBoth adm valid nA3 nA4

#tamarin_check_axioms proof
end BLE_SC_JW_NC_PE_OOB.MITMP
