import Distribution.examples.esorics23_bluetooth.models.ble.Variants.LegOOBSecPEi.Theory
import Distribution.examples.esorics23_bluetooth.models.ble.Shared.BluetoothSafetyProofsLegacy

namespace BluetoothLowEnergyPairing_LegOOBSecPEi
open Bluetooth.Legacy Tamarin.Semantics

set_option maxHeartbeats 1000000

theorem legOOB_secPEi_weaksecret_init_proof : legOOB_secPEi_weaksecret_init := by
  intro tr adm θ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ stk _ _ _ _
  rintro ⟨_,_,finish⟩ ⟨_,known⟩
  exact noKnowledge (U := deep) rfl protectedPaths (by decide +kernel) adm.1 finish known
    (x := Msg.cls deep.sig.equations stk) (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)

end BluetoothLowEnergyPairing_LegOOBSecPEi
