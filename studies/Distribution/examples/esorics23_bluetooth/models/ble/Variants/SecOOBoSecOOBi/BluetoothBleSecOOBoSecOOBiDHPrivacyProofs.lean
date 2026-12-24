import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoSecOOBi.ReplayModel
import Distribution.examples.esorics23_bluetooth.models.ble.Shared.BluetoothSafetyProofsOOBBle

namespace BluetoothLowEnergyPairing_SecOOBoSecOOBi
open Tamarin.Semantics Bluetooth.DH

private theorem setup : Setup deep :=
  ⟨Ble.sound, by decide +kernel, rfl⟩

private theorem secure {ex : Execution FV PV deep.sig.equations}
    (valid : ex.Valid deep.sig deep.protocolAndDeductionRules) :
    ∀ r ∈ deep.rules, preserves setup ex 6 false true r :=
  Ble.protocol setup valid false true
    (chooseI := deep.rules[5]) (chooseR := deep.rules[6])
    (actI := deep.rules[14]) (actR := deep.rules[15]) rfl
    (fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ pre => ⟨rfl,pre.1,trivial⟩)
    (fun _ _ _ pre => ⟨trivial,pre.1,trivial⟩)

theorem secOOBo_secOOBi_weaksecret_resp_proof : secOOBo_secOOBi_weaksecret_resp := by
  intro tr adm θ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltk _ _ finish
  rintro ⟨_,known⟩
  exact hidden setup 6 false true secure adm.1 finish known (Msg.cls _ ltk)
    (fun _ h => h rfl) (fun _ h => h)

theorem secOOBo_secOOBi_double_impersonation_proof : secOOBo_secOOBi_double_impersonation := by
  intro tr adm θ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltk _ _ _
  rintro ⟨_,finish⟩ ⟨_,_,_,known⟩
  exact hidden setup 6 false true secure adm.1 finish known (Msg.cls _ ltk)
    (fun _ h => h rfl) (fun _ h => h)

end BluetoothLowEnergyPairing_SecOOBoSecOOBi
