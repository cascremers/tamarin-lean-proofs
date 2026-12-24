import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBSecJW.Theory
import Distribution.examples.esorics23_bluetooth.models.ble.Shared.BluetoothSafetyProofsLegacy

namespace BluetoothLowEnergyPairing_LegOOBSecJW
open Bluetooth.Legacy Tamarin.Semantics

set_option maxHeartbeats 1000000

theorem legOOB_secJW_weaksecret_init_proof : legOOB_secJW_weaksecret_init := by
  intro tr adm θ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ stk _ _ _ _
  rintro ⟨_,_,finish⟩ ⟨_,known⟩
  exact noKnowledge (U := deep) rfl protectedPaths (by decide +kernel) adm.1 finish known
    (x := Msg.cls deep.sig.equations stk) (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)

theorem legOOB_secJW_double_impersonation_proof : legOOB_secJW_double_impersonation := by
  intro tr adm θ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ stk _ _ _ _ _ _ _ _ _ _ _
  rintro ⟨finish,_⟩ ⟨_,_,known,_⟩
  exact noKnowledge (U := deep) rfl protectedPaths (by decide +kernel) adm.1 finish known
    (x := Msg.cls deep.sig.equations stk) (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)

end BluetoothLowEnergyPairing_LegOOBSecJW
