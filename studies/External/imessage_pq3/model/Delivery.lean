import External.imessage_pq3.model.PacketAgreement
import External.imessage_pq3.model.KeyOrigin
import External.imessage_pq3.model.RatchetKeys

namespace iMessagePQ3.Delivery
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews SignedPackets
open SessionEvents (T R Q row atIndex)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
abbrev pow (x y : M) : M := .app "exp" [x,y]
abbrev share (x : M) := pow (lit "g") x
abbrev messageKey (ck : M) : M := .app "hkdf" [ck,lit "msg_key"]

structure Evidence (tr : Trace FV PV E) (t : Rat) (id index a b m ad pk key : Q) where
  sentAt : Rat
  sendId : Q
  sendSk : M
  recvSk : M
  ck : M
  root : Q
  sendSecrets : List Q
  sent : tr.actionOccursAt (row "MessageSent" [sendId,index,a,b,m,ad]) sentAt
  secrets : tr.actionOccursAt (row "SessionSecrets" sendSecrets) sentAt
  sentShare : atIndex sendSecrets 0 = cls (share sendSk)
  sentKey : atIndex sendSecrets 6 = key
  localInfo : tr.actionOccursAt (row "SessionInfo" [id,index,b,a]) t
  source : KeyOrigin.DHSource tr t id b a pk
  localShare : pk = cls (share recvSk)
  linked : RatchetKeys.Linked root (cls (pow (share sendSk) recvSk)) (cls ck)
  built : ck.Built T.sig
  derived : key = cls (messageKey ck)

private def info (k : Receive) := k.rule.actions.find? (·.name == "SessionInfo") |>.getD k.event
private def used (k : Receive) := k.rule.actions.find? (·.name == "KeysUsed") |>.getD k.event
private def chain (k : Receive) := k.secrets.args[5]?.getD (.pub "")
private def root (k : Receive) := k.secrets.args[4]?.getD (.pub "")

theorem evidence {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {t id index a b m ad pk peer kem enc rk ck key}
    (seen : ex.trace.actionOccursAt (row "MessageReceived" [id,index,a,b,m,ad]) t)
    (keys : ex.trace.actionOccursAt (row "SessionSecrets" [pk,peer,kem,enc,rk,ck,key]) t)
    (quiet : ¬∃ v, ex.trace.actionOccursAt (row "RevealIdentityKey" [a]) v ∧ v < t) :
    Nonempty (Evidence ex.trace t id index a b m ad pk key) := by
  obtain ⟨k,σ,i,recv,rfl,fields⟩ := PacketAgreement.received valid seen
  simp only [List.cons.injEq,and_true] at fields
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := fields
  have fire := recv.firingAt valid
  have eq := fire.identify_action "SessionSecrets" rfl k.secrets (by cases k <;> rfl) keys
  have pkEq : cls (share (fr σ "ecdhSk")) = pk := by cases k <;> exact Option.some.inj (field eq 0)
  have keyEq : cls (k.key.inst σ) = key := by cases k <;> exact Option.some.inj (field eq 6)
  obtain ⟨s,ρ,u,_,send,body⟩ := AuthenticatedPacket.fromSend adm valid k recv (fun v lt rev => quiet ⟨v,rev,lt⟩)
  have matched := PacketAgreement.matching adm valid s k send recv body
  have sent := PacketAgreement.sent valid s send
  rw [matched.index,matched.sender,matched.receiver,matched.message,matched.associated] at sent
  have secrets := (send.firingAt valid).action s.secrets (by cases s <;> decide +kernel)
  have localInfo := fire.action (info k) (by cases k <;> decide +kernel)
  have keysUsed := fire.action (used k) (by cases k <;> decide +kernel)
  have infoAct : ex.trace.actionOccursAt (row "SessionInfo" (Fact.inst E σ (info k)).args) ((i+1 : Nat) : Rat) := by cases k <;> exact localInfo
  have keyAct : ex.trace.actionOccursAt (row "KeysUsed" (Fact.inst E σ (used k)).args) ((i+1 : Nat) : Rat) := by cases k <;> exact keysUsed
  have origin := KeyOrigin.dhAt ⟨ex,valid,rfl⟩ infoAct keyAct
  have link := RatchetKeys.keysLink ⟨ex,valid,rfl⟩ keyAct
  have dh : cls (pow (share (fr ρ "ecdhSk")) (fr σ "ecdhSk")) = cls (pow (msg σ "theirEcdhPk") (fr σ "ecdhSk")) :=
    Msg.cls_eq_iff.mpr (EqE.cong "exp" [] [fr σ "ecdhSk"] (Msg.cls_eq_iff.mp (PacketAgreement.peerShare body)))
  refine ⟨⟨_,_,fr ρ "ecdhSk",fr σ "ecdhSk",(chain k).inst σ,cls ((root k).inst σ),
    (s.secrets.inst E ρ).args,sent,?_,?_,?_,?_,?_,pkEq.symm,?_,?_,?_⟩⟩
  · cases s <;> exact secrets
  · cases s <;> rfl
  · exact Eq.trans (by cases s <;> rfl : atIndex (s.secrets.inst E ρ).args 6 = cls (s.key.inst ρ)) (matched.key.trans keyEq)
  · cases k <;> exact localInfo
  · rw [← pkEq]
    cases k <;> exact origin
  · rw [dh]
    cases k <;> exact link
  · exact T.built_term AuthenticatedPacket.ok.natsyms recv.sorted (chain k) (by cases k <;> decide +kernel)
  · rw [← keyEq]
    cases k <;> rfl

end iMessagePQ3.Delivery
