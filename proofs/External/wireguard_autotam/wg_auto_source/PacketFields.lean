import External.wireguard_autotam.wg_auto_source.StaticSecret
import External.wireguard_autotam.wg_auto_source.AEAD
import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace Wireguard.PacketFields
set_option maxHeartbeats 1500000
open Tamarin.Semantics StaticDH
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev null : M := .app "NULL" []
abbrev lit (s : String) : M := .pub s.toUTF8
abbrev hash (x : M) : M := .app "keyhash" [null,x]
abbrev tag (k n m d : M) : M := .app "aead_mac" [k,n,m,d]
abbrev cipher (k n m d : M) : M := .app "aead_enc" [k,n,m,d]
abbrev decrypt (k n c : M) : M := .app "aead_decr" [k,n,c]
abbrev context (previous x y : M) := hash (pair previous (pair x y))
abbrev shareContext (peer ephemeral : M) := hash (pair
  (hash (pair (hash (pair (hash (lit "Noise_IKpsk2_25519_ChaChaPoly_BLAKE2s")) (lit "WireGuard v1 zx2c4 Jason@zx2c4.com"))) peer)) ephemeral)

theorem parts {a b c d : M} (h : cls (pair a b) = cls (pair c d)) :
    cls a = cls c ∧ cls b = cls d := pairClassParts (by decide +kernel) (by decide +kernel) h

theorem hashPart {a b : M} (h : cls (hash a) = cls (hash b)) : cls a = cls b :=
  (List.cons.inj (List.cons.inj (AEAD.fields (name := "keyhash") (.inr (.inl rfl)) h)).2).1

theorem macParts {a b c d : M} (h : cls (StaticDH.mac a b) = cls (StaticDH.mac c d)) :
    cls a = cls c ∧ cls b = cls d := by
  have eq := AEAD.fields (name := "hmac") (.inr (.inr rfl)) h
  exact ⟨(List.cons.inj eq).1,(List.cons.inj (List.cons.inj eq).2).1⟩

theorem contextParts {a b c x y z : M} (h : cls (context a b c) = cls (context x y z)) :
    cls a = cls x ∧ cls b = cls y ∧ cls c = cls z :=
  ⟨(parts (hashPart h)).1,parts (parts (hashPart h)).2⟩

theorem peers {a b c d : M} (h : cls (shareContext a b) = cls (shareContext c d)) :
    cls a = cls c ∧ cls b = cls d :=
  ⟨(parts (hashPart (parts (hashPart h)).1)).2,(parts (hashPart h)).2⟩

private def shape : EquationModel FV PV Exposure.Bits where
  fresh _ := fun _ => true
  pub _ := fun _ => true
  app f xs := if f.text = "hmac" ∨ f.text = "keyhash" then fun _ => true else (AEAD.operations f).run xs

private theorem shapeSound : shape.Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
    | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
    | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
    | funext p; exact Bool.xor_comm ..
    | funext p; exact (Bool.xor_assoc ..).symm
    | funext p; exact Bool.xor_false ..
    | funext p; exact Bool.xor_self ..

theorem distinct {a b : M} (left : shape.eval a [] = true) (right : shape.eval b [] = false) :
    cls a ≠ cls b := fun eq => Bool.noConfusion (left.symm.trans ((congrFun (shape.sound shapeSound (Msg.cls_eq_iff.mp eq)) []).trans right))

theorem openCipher (k n m d : M) : cls (decrypt k n (cipher k n m d)) = cls m := by
  let σ : Nat → M := fun i => [k,n,m,d][i]?.getD null
  exact Msg.cls_eq_iff.mpr (EqE.inst (List.getElem_mem (l := E) (n := 2) (by decide)) σ)

theorem decryptSame {a b c d e f : M} (key : cls a = cls d) (nonce : cls b = cls e) (msg : cls c = cls f) :
    cls (decrypt a b c) = cls (decrypt d e f) := by
  change Msg.cls E (.app "aead_decr" [a,b,c]) = Msg.cls E (.app "aead_decr" [d,e,f])
  rw [Msg.cls_app,Msg.cls_app]
  change MsgE.applySym _ [cls a,cls b,cls c] = MsgE.applySym _ [cls d,cls e,cls f]
  rw [key,nonce,msg]

theorem checkedKey {k n c d s a b m e : M}
    (checked : cls (.app "aead_validate" [k,n,c,d,s]) = cls (.app "true" []))
    (stamp : cls s = cls (tag a b m e)) : cls a = cls k := by
  classical
  let guard := AEAD.matchFields (cls k) (cls n) (cls d)
  let model := ConstructorOccurrence.model AEAD.mac (AEAD.tag guard)
  have yes := AEAD.validated guard checked (by simp [guard,AEAD.matchFields])
  have same := congrArg (fun q => (model.onClass (AEAD.macSound _) q).2 []) stamp
  change (model.eval s).2 [] = (model.eval (tag a b m e)).2 [] at same
  have bit := same.symm.trans yes
  change (model.eval (tag a b m e)).2 [] = true at bit
  rw [show (model.eval (tag a b m e)).2 = _ from ConstructorOccurrence.observedApplication AEAD.mac (AEAD.tag guard) [a,b,m,e]] at bit
  change decide (cls a = cls k ∧ cls b = cls n ∧ cls e = cls d) = true at bit
  exact (of_decide_eq_true bit).1

end Wireguard.PacketFields
