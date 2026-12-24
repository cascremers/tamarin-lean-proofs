import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBiSecOOBo.ReplayModel
import Distribution.examples.esorics23_bluetooth.models.ble.Shared.BluetoothSafetyProofsOOBBle

namespace BluetoothLowEnergyPairing_SecOOBiSecOOBo
open Tamarin.Semantics Bluetooth.DH

private theorem setup : Setup deep :=
  ⟨Ble.sound, by decide +kernel, rfl⟩

private theorem secure {ex : Execution FV PV deep.sig.equations}
    (valid : ex.Valid deep.sig deep.protocolAndDeductionRules) :
    ∀ r ∈ deep.rules, preserves setup ex 6 true false r :=
  Ble.protocol setup valid true false
    (chooseI := deep.rules[5]) (chooseR := deep.rules[6])
    (actI := deep.rules[14]) (actR := deep.rules[15]) rfl
    (fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ pre => ⟨trivial,pre.1,trivial⟩)
    (fun _ _ _ pre => ⟨rfl,pre.1,trivial⟩)

theorem secOOBi_secOOBo_weaksecret_init_proof : secOOBi_secOOBo_weaksecret_init := by
  intro tr adm θ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltk _ _ finish
  rintro ⟨_,known⟩
  exact hidden setup 6 true false secure adm.1 finish known (Msg.cls _ ltk)
    (fun _ h => h rfl) (fun _ h => h)

theorem secOOBi_secOOBo_double_impersonation_proof : secOOBi_secOOBo_double_impersonation := by
  intro tr adm θ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltk _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rintro ⟨finish,_⟩ ⟨_,_,known,_⟩
  exact hidden setup 6 true false secure adm.1 finish known (Msg.cls _ ltk)
    (fun _ h => h rfl) (fun _ h => h)

end BluetoothLowEnergyPairing_SecOOBiSecOOBo
