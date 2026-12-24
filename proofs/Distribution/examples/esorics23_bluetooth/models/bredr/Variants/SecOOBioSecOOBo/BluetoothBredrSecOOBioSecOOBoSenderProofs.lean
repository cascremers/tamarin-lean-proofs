import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBioSecOOBo.Theory
import Distribution.examples.esorics23_bluetooth.models.bredr.Variants.SecOOBioSecOOBo.BluetoothBredrSecOOBioSecOOBoFunctionalProofs
import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsSenderBredr

namespace BluetoothClassicPairing_SecOOBioSecOOBo
open Tamarin.Semantics Bluetooth.DH

private theorem setup : Setup deep :=
  ⟨Bredr.sound, by decide +kernel, rfl⟩

private abbrev system := Sender.Bredr.system setup ⟨false,true⟩ (Sender.Bredr.compatible _)

private theorem prior {ex : Execution FV PV deep.sig.equations}
    (valid : ex.Valid deep.sig deep.protocolAndDeductionRules) :
    ∀ r ∈ deep.rules, preserves setup ex 4 true false r :=
  Bredr.protocol setup valid true false
    (chooseI := deep.rules[5]) (chooseR := deep.rules[6])
    (actI := deep.rules[14]) (actR := deep.rules[15]) rfl
    (fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ pre => ⟨trivial,pre.1,trivial⟩)
    (fun _ _ _ pre => ⟨rfl,pre.1,trivial⟩)

private theorem protocol {ex : Execution FV PV deep.sig.equations}
    (valid : ex.Valid deep.sig deep.protocolAndDeductionRules) :
    ∀ r ∈ deep.rules, Sender.keeps system ex r := by
  refine Sender.Bredr.protocol valid setup ⟨false,true⟩ (Sender.Bredr.compatible _) ?_ ?_
    (chooseI := deep.rules[5]) (chooseR := deep.rules[6])
    (actI := deep.rules[14]) (actR := deep.rules[15]) rfl
    (fun _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ _ _ => ⟨rfl,trivial,trivial⟩)
    (fun _ _ _ _ _ => ⟨trivial,trivial,trivial⟩)
  · intro _ _ i σ fire
    exact noChannelConfirmation valid (r := deep.rules[28]) fire
      (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem ..))) (.head _)
  · exact fun _ h => Bool.noConfusion h

theorem secOOBio_secOOBo_weaksecret_resp_proof : secOOBio_secOOBo_weaksecret_resp := by
  intro tr adm θ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltk _ _ finish
  rintro ⟨_,known⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have required := Sender.invariant system valid (prior valid) (protocol valid) finish
  exact Bool.noConfusion (show true = false from required.1)

theorem secOOBio_secOOBo_auth_resp_proof : secOOBio_secOOBo_auth_resp := by
  intro tr adm θ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltk _ _ finish
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have required := Sender.invariant system valid (prior valid) (protocol valid) finish
  exact Bool.noConfusion (show true = false from required.1)

end BluetoothClassicPairing_SecOOBioSecOOBo
