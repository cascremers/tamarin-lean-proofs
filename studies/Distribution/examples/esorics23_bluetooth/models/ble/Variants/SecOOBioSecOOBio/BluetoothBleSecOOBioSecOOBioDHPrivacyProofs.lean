import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBioSecOOBio.ReplayModel
import Distribution.examples.esorics23_bluetooth.models.ble.Shared.BluetoothSafetyProofsOOBBle

namespace BluetoothLowEnergyPairing_SecOOBioSecOOBio
open Tamarin.Semantics Bluetooth.DH

private theorem setup : Setup deep :=
  ⟨Ble.sound, by decide +kernel, rfl⟩

private theorem secure {ex : Execution FV PV deep.sig.equations}
    (valid : ex.Valid deep.sig deep.protocolAndDeductionRules) :
    ∀ r ∈ deep.rules, preserves setup ex 6 true true r :=
  Ble.protocol setup valid true true
    (chooseI := deep.rules[5]) (chooseR := deep.rules[6])
    (actI := deep.rules[14]) (actR := deep.rules[15]) rfl
    (fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ pre => ⟨trivial,pre.1,trivial⟩)
    (fun _ _ _ pre => ⟨trivial,pre.1,trivial⟩)

theorem secOOBio_secOOBio_weaksecret_init_proof : secOOBio_secOOBio_weaksecret_init := by
  intro tr adm θ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltk _ _ finish
  rintro ⟨_,known⟩
  exact hidden setup 6 true true secure adm.1 finish known (Msg.cls _ ltk)
    (fun _ h => h rfl) (fun _ h => h)

theorem secOOBio_secOOBio_weaksecret_resp_proof : secOOBio_secOOBio_weaksecret_resp := by
  intro tr adm θ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltk _ _ finish
  rintro ⟨_,known⟩
  exact hidden setup 6 true true secure adm.1 finish known (Msg.cls _ ltk)
    (fun _ h => h rfl) (fun _ h => h)

theorem secOOBio_secOOBio_double_impersonation_proof : secOOBio_secOOBio_double_impersonation := by
  intro tr adm θ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltk _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rintro ⟨finish,_⟩ ⟨_,_,known,_⟩
  exact hidden setup 6 true true secure adm.1 finish known (Msg.cls _ ltk)
    (fun _ h => h rfl) (fun _ h => h)

end BluetoothLowEnergyPairing_SecOOBioSecOOBio
