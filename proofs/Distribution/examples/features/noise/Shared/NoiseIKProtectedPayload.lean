import Distribution.examples.features.noise.Shared.NoiseIKHandshakeKeys
import TamarinDyLean.ProtocolProofs.SealedProjection
import TamarinDyLean.ProtocolProofs.IndexedBudget

namespace secrecy_2_IK.Security
open Tamarin.Semantics SealedExposure
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure Packet (ex : Exe) where
  index : Nat
  subst : GS
  send : Fire ex index R[6] subst

abbrev Packet.payload {ex} (packet : Packet ex) := V packet.subst "payload"

theorem Packet.created {ex} (packet : Packet ex) (valid : Valid ex) :
    ∃ n : FV, cls packet.payload = cls (.fresh n) ∧ Execution.AllocatedWith ex "Handshake_Snd_2" (cls (.fresh n)) := by
  obtain ⟨ep,he,σ,i,_,fire,eq⟩ := packet.send.origin valid R[6].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[26],R[26].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have same : cls (V σ "msg") = cls packet.payload := Option.some.inj (col eq 1)
  have ⟨n,value⟩ := fire.freshClass valid cleanFresh ⟨"msg",.msg⟩ (by decide +kernel)
  change cls (V σ "msg") = cls (.fresh n) at value
  have parent : row "Fr" [cls (V σ "msg")] ∈ (R[26].inst E σ).premises :=
    List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[26].premises) (n := 3) (by decide))
  exact ⟨n,same.symm.trans value,(fire.allocatedWith_iff valid cleanFresh (value ▸ parent) _).mpr
    ⟨R[26].conclusions[1],List.getElem_mem ..,rfl⟩⟩

theorem Packet.sameKey {ex} (valid : Valid ex) (a b : Packet ex) (same : cls a.payload = cls b.payload) :
    cls (responderKey a.subst) = cls (responderKey b.subst) := by
  have member (p : Packet ex) : R[6].premises[1].inst E p.subst ∈ (ex.seq[p.index]'p.send.within).1.premises := by
    rw [p.send.same]
    exact List.mem_map_of_mem (f := Fact.inst E p.subst) (List.getElem_mem ..)
  have one := IndexedBudget.uniqueConsumption valid [("Handshake_Snd_2",1)] (by decide +kernel) cleanFresh
    (cls b.payload) a.send.within b.send.within (member a) (member b) rfl rfl (congrArg some same) rfl
  have eq := a.send.same.symm.trans (by simpa only [one] using b.send.same)
  exact Option.some.inj (congrArg (fun r : GroundRuleInstance FV PV E => r.conclusions[1]? >>= (·.args[3]?)) eq)

private abbrev Value := C × Stream

private noncomputable def observable (ex : Exe) (f : FunctionSymbolName) (xs : List Value) : Stream :=
  match f.text,xs with
  | "aead",[k,_,_,m] => if DHObservation.marked (view ex k.1) then close m.2 else m.2
  | "decrypt",[k,_,c] => if DHObservation.marked (view ex k.1) then unlock c.2 else c.2
  | "exp",[a,_] | "inv",[a] => a.2
  | "mult",[a,b] => fun p => Bool.xor (a.2 p) (b.2 p)
  | _,_ => SealedExposure.run (SealedExposure.base f) (xs.map Prod.snd)

noncomputable def sealModel (ex : Exe) (tag : FV) : EquationModel FV PV Value where
  fresh n := (cls (.fresh n),fun _ => decide (n = tag))
  pub s := (cls (.pub s),blank)
  app f xs := (MsgE.applySym f (xs.map Prod.fst),observable ex f xs)

theorem payloadClass (ex : Exe) (tag : FV) (x : M) : ((sealModel ex tag).eval x).1 = cls x := by
  induction x using Msg.ind with
  | hfresh => rfl
  | hpub => rfl
  | happ f xs ih =>
    change _ = Msg.cls E (.app f xs)
    rw [Msg.cls_app]
    change MsgE.applySym f (((sealModel ex tag).evalList xs).map Prod.fst) = _
    rw [EquationModel.evalList_eq_map,List.map_map]
    exact congrArg (MsgE.applySym f) (List.map_congr_left ih)

theorem sealSound (ex : Exe) (tag : FV) : (sealModel ex tag).Respects E := by
  have undo (k : Value) (m : Stream) :
      (if DHObservation.marked (view ex k.1) then unlock (if DHObservation.marked (view ex k.1) then close m else m)
       else if DHObservation.marked (view ex k.1) then close m else m) = m := by
    cases h : DHObservation.marked (view ex k.1) <;> rfl
  intro e he σ
  apply Prod.ext
  · rw [payloadClass,payloadClass]; exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..
      | exact undo _ _


noncomputable abbrev unsealed (ex : Exe) (tag : FV) (q : C) := visible (((sealModel ex tag).onClass (sealSound ex tag) q).2)
abbrev Clear (ex : Exe) (tag : FV) (q : C) := unsealed ex tag q = Exposure.clear

theorem freshClear {ex : Exe} {tag n : FV} (different : n ≠ tag) : Clear ex tag (cls (.fresh n)) := by
  funext p; exact decide_eq_false different

theorem ciphertextClear {ex : Exe} {tag : FV} (k n aad m : M) (safe : hidden ex k ∨ Clear ex tag (cls m)) :
    Clear ex tag (cls (.app "aead" [k,n,aad,m])) := by
  change visible (if DHObservation.marked (view ex (((sealModel ex tag).eval k).1)) then close _ else _) = _
  rw [payloadClass]
  by_cases lock : DHObservation.marked (view ex (cls k)) = true
  · rw [if_pos lock]; exact visible_close _
  · rw [if_neg lock]; exact safe.resolve_left lock

theorem decryptClear {ex : Exe} {tag : FV} (k n c : M) (publicKey : networkPublic ex k)
    (clear : Clear ex tag (cls c)) : Clear ex tag (cls (.app "decrypt" [k,n,c])) := by
  change visible (if DHObservation.marked (view ex (((sealModel ex tag).eval k).1)) then unlock _ else _) = _
  rw [payloadClass,if_neg (by rw [show DHObservation.marked (view ex (cls k)) = false from (publicKey []).2]; decide)]
  exact clear

end secrecy_2_IK.Security
