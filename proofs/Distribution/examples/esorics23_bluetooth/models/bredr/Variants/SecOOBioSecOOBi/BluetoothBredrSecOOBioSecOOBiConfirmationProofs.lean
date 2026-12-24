import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBioSecOOBi.Theory
import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsGateBredr

namespace BluetoothClassicPairing_SecOOBioSecOOBi
open Tamarin.Semantics Bluetooth.DH

private theorem setup : Setup deep :=
  ⟨Bredr.sound, by decide +kernel, rfl⟩

/-- The input-only role cannot obtain the confirmation required for completion. -/
theorem secOOBio_secOOBi_auth_resp_proof : secOOBio_secOOBi_auth_resp := by
  intro tr adm θ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ finish
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have prior := Bredr.protocol setup valid true true
    (chooseI := deep.rules[5]) (chooseR := deep.rules[6])
    (actI := deep.rules[14]) (actR := deep.rules[15]) rfl
    (fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ pre => ⟨trivial,pre.1,trivial⟩)
    (fun _ _ _ pre => ⟨trivial,pre.1,trivial⟩)
  have step := Gate.Bredr.protocol (ex := ex) setup Gate.Bredr.compatible false
    (chooseI := deep.rules[5]) (chooseR := deep.rules[6])
    (actI := deep.rules[14]) (actR := deep.rules[15]) rfl
    (fun _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ _ _ => ⟨rfl,trivial,trivial⟩)
    (fun _ _ _ _ _ => ⟨trivial,trivial,trivial⟩)
  have denied := Gate.invariant (Gate.Bredr.system setup Gate.Bredr.compatible false)
    valid prior step finish
  exact Bool.noConfusion (show false = true from denied)

end BluetoothClassicPairing_SecOOBioSecOOBi
