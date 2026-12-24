import Distribution.examples.esorics23_bluetooth.models.bredr.Shared.BluetoothSafetyProofsPrivacy

namespace Bluetooth.Contents.OOB
open Tamarin.Semantics Bluetooth.DH
noncomputable section

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace input
open BluetoothClassicPairing_SecOOBiSecOOBo

private theorem setup : Setup deep :=
  ⟨Bredr.sound, by decide +kernel, rfl⟩

private abbrev system := Sender.Bredr.system setup ⟨false,false⟩ (Sender.Bredr.compatible _)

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
  refine Sender.Bredr.protocol valid setup ⟨false,false⟩ (Sender.Bredr.compatible _) ?_ ?_
    (chooseI := deep.rules[5]) (chooseR := deep.rules[6])
    (actI := deep.rules[14]) (actR := deep.rules[15]) rfl
    (fun _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ _ _ => ⟨rfl,trivial,trivial⟩)
    (fun _ _ _ _ _ => ⟨trivial,trivial,trivial⟩)
  · exact fun h => Bool.noConfusion h
  · exact fun h => Bool.noConfusion h

theorem privacy {ex : Ex} (valid : Valid .input ex) : Privacy .input ex := by
  refine ⟨publicOOB (s := .input) setup valid (prior valid),?_,?_⟩
  · intro i σ fire
    have hidden := Bluetooth.DH.invariant setup valid 4 true false (prior valid)
      ((fire.firingAt valid).action (rf 30).actions[0] (.head _))
    change true = true → Secret (left (observed ex (cls (keyI σ)))) at hidden
    exact dhSecret fire (hidden rfl)
  · intro i σ fire
    have required := Sender.invariant system valid (prior valid) (protocol valid)
      ((fire.firingAt valid).action (rf 31).actions[0] (.head _))
    have secret : Secret (left (((Sender.inspect system ex).eval (keyR σ)).1)) := required.2 rfl
    unfold Sender.inspect at secret
    rw [Sender.first] at secret
    exact secret

end input

namespace output
open BluetoothClassicPairing_SecOOBoSecOOBi

private theorem setup : Setup deep :=
  ⟨Bredr.sound, by decide +kernel, rfl⟩

private abbrev system := Sender.Bredr.system setup ⟨true,false⟩ (Sender.Bredr.compatible _)

private theorem prior {ex : Execution FV PV deep.sig.equations}
    (valid : ex.Valid deep.sig deep.protocolAndDeductionRules) :
    ∀ r ∈ deep.rules, preserves setup ex 4 false true r :=
  Bredr.protocol setup valid false true
    (chooseI := deep.rules[5]) (chooseR := deep.rules[6])
    (actI := deep.rules[14]) (actR := deep.rules[15]) rfl
    (fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ pre => ⟨rfl,pre.1,trivial⟩)
    (fun _ _ _ pre => ⟨trivial,pre.1,trivial⟩)

private theorem protocol {ex : Execution FV PV deep.sig.equations}
    (valid : ex.Valid deep.sig deep.protocolAndDeductionRules) :
    ∀ r ∈ deep.rules, Sender.keeps system ex r := by
  refine Sender.Bredr.protocol valid setup ⟨true,false⟩ (Sender.Bredr.compatible _) ?_ ?_
    (chooseI := deep.rules[5]) (chooseR := deep.rules[6])
    (actI := deep.rules[14]) (actR := deep.rules[15]) rfl
    (fun _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ _ _ => ⟨trivial,trivial,trivial⟩)
    (fun _ _ _ _ _ => ⟨rfl,trivial,trivial⟩)
  · exact fun h => Bool.noConfusion h
  · exact fun h => Bool.noConfusion h

theorem privacy {ex : Ex} (valid : Valid .output ex) : Privacy .output ex := by
  refine ⟨publicOOB (s := .output) setup valid (prior valid),?_,?_⟩
  · intro i σ fire
    have required := Sender.invariant system valid (prior valid) (protocol valid)
      ((fire.firingAt valid).action (rf 30).actions[0] (.head _))
    have secret : Secret (left (((Sender.inspect system ex).eval (keyI σ)).1)) := required.2 rfl
    unfold Sender.inspect at secret
    rw [Sender.first] at secret
    exact dhSecret fire secret
  · intro i σ fire
    have hidden := Bluetooth.DH.invariant setup valid 4 false true (prior valid)
      ((fire.firingAt valid).action (rf 31).actions[0] (.head _))
    change true = true → Secret (left (observed ex (cls (keyR σ)))) at hidden
    exact hidden rfl

end output

namespace both
open BluetoothClassicPairing_SecOOBioSecOOBio

private theorem setup : Setup deep :=
  ⟨Bredr.sound, by decide +kernel, rfl⟩

private theorem prior {ex : Execution FV PV deep.sig.equations}
    (valid : ex.Valid deep.sig deep.protocolAndDeductionRules) :
    ∀ r ∈ deep.rules, preserves setup ex 4 true true r :=
  Bredr.protocol setup valid true true
    (chooseI := deep.rules[5]) (chooseR := deep.rules[6])
    (actI := deep.rules[14]) (actR := deep.rules[15]) rfl
    (fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ _ => ⟨trivial,trivial,trivial,trivial,trivial⟩)
    (fun _ _ _ pre => ⟨trivial,pre.1,trivial⟩)
    (fun _ _ _ pre => ⟨trivial,pre.1,trivial⟩)

theorem privacy {ex : Ex} (valid : Valid .both ex) : Privacy .both ex := by
  refine ⟨publicOOB (s := .both) setup valid (prior valid),?_,?_⟩
  · intro i σ fire
    have hidden := Bluetooth.DH.invariant setup valid 4 true true (prior valid)
      ((fire.firingAt valid).action (rf 30).actions[0] (.head _))
    change true = true → Secret (left (observed ex (cls (keyI σ)))) at hidden
    exact dhSecret fire (hidden rfl)
  · intro i σ fire
    have hidden := Bluetooth.DH.invariant setup valid 4 true true (prior valid)
      ((fire.firingAt valid).action (rf 31).actions[0] (.head _))
    change true = true → Secret (left (observed ex (cls (keyR σ)))) at hidden
    exact hidden rfl

end both

theorem privacy {s : Reading} {ex : Ex} (mode : s ≠ .nc) (valid : Valid s ex) : Privacy s ex := by
  cases s with
  | nc => contradiction
  | input => exact input.privacy valid
  | output => exact output.privacy valid
  | both => exact both.privacy valid

end
end Bluetooth.Contents.OOB
