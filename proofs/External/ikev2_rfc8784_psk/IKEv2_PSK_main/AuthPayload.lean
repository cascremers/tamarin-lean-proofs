import External.ikev2_rfc8784_psk.IKEv2_PSK_main.PresharedKeys
import External.ikev2_rfc8784_psk.IKEv2_PSK_main.ReplaySetup
import TamarinDyLean.ProtocolProofs.ConstructorFields
import TamarinDyLean.ProtocolProofs.PublicKeyFields
import TamarinDyLean.ProtocolProofs.FreeConstructors
import TamarinDyLean.ProtocolProofs.ExecutionAgreement

namespace IKEv2PSK_main.AuthPayload
open Tamarin.Semantics PresharedKeys

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev M := Msg FV PV
abbrev lit (s : String) : M := .pub s.toUTF8
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev hash (x : M) : M := .app "h" [x]
abbrev pad (k : M) := pair k (lit "KeyPadforIKEv2")
abbrev body (key msg nonce mac : M) := pair (hash (pad key)) (pair msg (pair nonce mac))
abbrev v (σ : GSubst FV PV) (s : String) := σ ⟨s,.msg⟩
abbrev pub (σ : GSubst FV PV) (s : String) := σ ⟨s,.pub⟩

def symbols := ["h","hmac","prf","select"]

theorem constructorOK (symbol : String) (supported : symbol ∈ symbols) (g : ConstructorOccurrence.Guard E) :
    (ConstructorOccurrence.model symbol g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [ConstructorOccurrence.payload,ConstructorOccurrence.payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [symbols,List.mem_cons,List.not_mem_nil,or_false] at supported
    all_goals rcases supported with rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
      | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
      | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..

theorem ok (g : ConstructorOccurrence.Guard E) : (ConstructorOccurrence.model "h" g).Respects E :=
  constructorOK _ (by decide) g

def network : Exposure.Columns := [("Agent",[1]),("DHtoReveal",[1]),("In",[0]),
  ("Init_PPK",[2]),("K",[0]),("Out",[0]),("SecurityAssociation",[4,5])]

abbrev sites := ConstructorOccurrence.obligations "h" network rules

theorem sigOK : TamarinDyLean.SigOK T.sig :=
  .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

theorem parts {a b c d : M} (h : cls (pair a b) = cls (pair c d)) : cls a = cls c ∧ cls b = cls d :=
  pairClassParts (by decide +kernel) (by decide +kernel) h

theorem pairNePub (x y : M) (s : String) : cls (pair x y) ≠ cls (lit s) :=
  Ne.symm (TamarinDyLean.public_ne_free_app sigOK (by decide) s.toUTF8
    (by decide : TamarinDyLean.freeSym T.sig "pair" = true) [x,y] (by decide : T.sig.hasSym "pair" 2 = true))

theorem literals {a b : String} (same : cls (lit a) = cls (lit b)) : a = b :=
  String.toByteArray_inj.mp (Term.pub.inj (TamarinDyLean.freeMessage_injective sigOK (by decide) rfl rfl same))

end IKEv2PSK_main.AuthPayload
