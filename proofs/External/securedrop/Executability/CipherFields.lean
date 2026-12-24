import External.securedrop.Executability.ReplaySetup
import TamarinDyLean.ProtocolProofs.ConstructorLayers
import TamarinDyLean.ProtocolProofs.FreeConstructors
import TamarinDyLean.ProtocolProofs.GroundBindings

namespace SecureDrop.CipherFields
open Tamarin.Semantics GroundExecution Exposure ConstructorOccurrence
abbrev T := SecureDrop.deep
abbrev R := T.rules
abbrev E := T.sig.equations
abbrev M := Msg FV PV
abbrev C := MsgE FV PV E
abbrev Tr := Trace FV PV E
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev row (name : String) (args : List C) : GFact FV PV E := ⟨name,false,args⟩
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
abbrev pk (x : M) : M := .app "pk" [x]
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev lit (x : String) : M := .pub x.toUTF8
abbrev pub (σ : GSubst FV PV) (x : String) := σ ⟨x,.pub⟩
abbrev fr (σ : GSubst FV PV) (x : String) := σ ⟨x,.fresh⟩
abbrev msg (σ : GSubst FV PV) (x : String) := σ ⟨x,.msg⟩

/-- Decryption returns the third APKE argument, and APKE_AD returns the fourth.
PKE decryption returns the second PKE argument. -/
def cipherView (markCipher : Bool) (f : FunctionSymbolName) : Option ArgumentView :=
  let contents : ArgumentView := if markCipher then .project true (.arg 0) else .arg 0
  match f.text with
  | "APKE_Enc" => some (.pair (.arg 2) (.arg 3))
  | "APKE_Dec_Adversary" => some (.project false contents)
  | "APKE_AD" => some (.project true contents)
  | "PKE_Enc" => some (.arg 1)
  | "PKE_Dec_Adversary" => some (.arg 0)
  | _ => none

inductive Target where | ciphertext | derivation | signature | publicKey
def target : Target → Pattern
  | .ciphertext => { name := "APKE_Enc", retained := some (.pair (.arg 2) (.arg 3)), views := cipherView true }
  | .derivation => { name := "kdf", views := cipherView false }
  | .signature => { name := "sign", views := cipherView false }
  | .publicKey => { name := "pk", views := cipherView false }

set_option maxHeartbeats 1500000 in
theorem respects (kind : Target) (guard : Guard E) : (ConstructorOccurrence.model (target kind) guard).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [payload,payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12],E[13],E[14],E[15]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals cases kind
    all_goals first
      | rfl
      | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
      | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
      | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..

end SecureDrop.CipherFields
