import Distribution.examples.esorics23_bluetooth.models.ble.Variants.SecOOBoSecOOBi.ReplayModel
import Distribution.examples.esorics23_bluetooth.models.ble.Shared.BluetoothSafetyProofsSenderBle

namespace BluetoothLowEnergyPairing_SecOOBoSecOOBi
open Tamarin.Semantics Bluetooth.DH

private theorem setup : Setup deep :=
  ⟨Ble.sound, by decide +kernel, rfl⟩

private abbrev system := Sender.Ble.system setup ⟨true,false⟩ (Sender.Ble.compatible _)

private theorem prior {ex : Execution FV PV deep.sig.equations}
    (valid : ex.Valid deep.sig deep.protocolAndDeductionRules) :
    ∀ r ∈ deep.rules, preserves setup ex 6 false true r :=
  Ble.protocol setup valid false true
    (chooseI := deep.rules[5]) (chooseR := deep.rules[6])
    (actI := deep.rules[14]) (actR := deep.rules[15]) rfl
    (fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ pre => ⟨rfl,pre.1,trivial⟩)
    (fun _ _ _ pre => ⟨trivial,pre.1,trivial⟩)

private theorem protocol {ex : Execution FV PV deep.sig.equations}
    (valid : ex.Valid deep.sig deep.protocolAndDeductionRules) :
    ∀ r ∈ deep.rules, Sender.keeps system ex r := by
  refine Sender.Ble.protocol valid setup ⟨true,false⟩ (Sender.Ble.compatible _) ?_ ?_
    (chooseI := deep.rules[5]) (chooseR := deep.rules[6])
    (actI := deep.rules[14]) (actR := deep.rules[15]) rfl
    (fun _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ _ _ => ⟨trivial,trivial,trivial⟩)
    (fun _ _ _ _ _ => ⟨rfl,trivial,trivial⟩)
  · exact fun h => Bool.noConfusion h
  · exact fun h => Bool.noConfusion h

theorem secOOBo_secOOBi_weaksecret_init_proof : secOOBo_secOOBi_weaksecret_init := by
  intro tr adm θ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltk _ _ finish
  rintro ⟨_,known⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  have required := Sender.invariant system valid (prior valid) (protocol valid) finish
  have secret : Secret (left (((Sender.inspect system ex).eval ltk).1)) := required.2 rfl
  unfold Sender.inspect at secret
  rw [Sender.first] at secret
  have visible := Bluetooth.DH.invariant setup valid 6 false true (prior valid) known
  exact Bool.noConfusion (secret.symm.trans (visible [false]).2)

end BluetoothLowEnergyPairing_SecOOBoSecOOBi
