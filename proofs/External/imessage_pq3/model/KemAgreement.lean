import External.imessage_pq3.model.KemRecipients

namespace iMessagePQ3.KemAgreement
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews SignedPackets KemProtection RatchetKeys
open SessionEvents (T R Q row noneKey justKey)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

inductive Decapsulation where | start | ratchet
def Decapsulation.recv : Decapsulation → Receive | .start => .start | .ratchet => .withKem
def EncSend : Encapsulation → Send | .start => .start | .ratchet => .withKem
abbrev box (σ : GSubst FV PV) : SignatureViews.M := .app "encap" [fr σ "kemSS",msg σ "theirKemPk"]
abbrev opened (σ : GSubst FV PV) : SignatureViews.M := .app "decap" [msg σ "kemEncap",fr σ "kemSk"]

private def packetBox : Send → TheoryTerm
  | .start | .withKem =>
    .app "Just" [.app "encap" [.var ⟨"kemSS",.fresh⟩,.var ⟨"theirKemPk",.msg⟩]]
  | _ => .app "None" []

private theorem original {ex} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (k : Decapsulation) (fire : Execution.Fired T ex i k.recv.rule σ)
    (quiet : IdentityKeys.Quiet ex.trace (cls (pub σ "Them")) i) :
    ∃ h : Encapsulation, ∃ u ρ, Execution.Fired T ex u (EncSend h).rule ρ ∧ cls (box ρ) = cls (msg σ "kemEncap") ∧
      cls ((EncSend h).key.inst ρ) = cls (k.recv.key.inst σ) := by
  obtain ⟨s,ρ,u,_,sent,body⟩ := AuthenticatedPacket.fromSend adm valid k.recv fire quiet
  have pk := PacketAgreement.corresponding (path 8) body (x := packetBox s) (y := .app "Just" [.var ⟨"kemEncap",.msg⟩])
    (by cases s <;> rfl) (by cases k <;> rfl)
  have matched := (PacketAgreement.matching adm valid s k.recv sent fire body).key
  cases s with
  | start => exact ⟨.start,u,ρ,sent,KemRecipients.sameJust pk,matched⟩
  | withKem => exact ⟨.ratchet,u,ρ,sent,KemRecipients.sameJust pk,matched⟩
  | symmetric | withoutKem => exact (SessionEvents.none_ne_just _ pk).elim

private def sendMaterial {ex : Exe} {i ρ} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (h : Encapsulation)
    (fire : Execution.Fired T ex i (EncSend h).rule ρ) : Material := match h with
  | .start => material12 (fire.firingAt valid)
  | .ratchet => material18 (fire.firingAt valid)
private def recvMaterial {ex : Exe} {i σ} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Decapsulation)
    (fire : Execution.Fired T ex i k.recv.rule σ) : Material := match k with
  | .start => material14 (fire.firingAt valid)
  | .ratchet => material21 (fire.firingAt valid)

private theorem sameSecret {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ u ρ}
    (h : Encapsulation) (k : Decapsulation) (sent : Execution.Fired T ex u (EncSend h).rule ρ)
    (recv : Execution.Fired T ex i k.recv.rule σ) (key : cls ((EncSend h).key.inst ρ) = cls (k.recv.key.inst σ)) :
    cls (fr ρ "kemSS") = cls (opened σ) := by
  let m := sendMaterial valid h sent
  let n := recvMaterial valid k recv
  have keyS : (EncSend h).key.inst ρ = .app "hkdf" [(right m.seed).term,lit "msg_key"] := by cases h <;> rfl
  have keyR : k.recv.key.inst σ = .app "hkdf" [(right n.seed).term,lit "msg_key"] := by cases k <;> rfl
  rw [keyS,keyR] at key
  have chain := TamarinDyLean.free_application_argument AuthenticatedPacket.ok (f := "hkdf")
    (xs := [(right m.seed).term,lit "msg_key"]) (ys := [(right n.seed).term,lit "msg_key"])
    (by decide) (by decide : T.sig.hasSym "hkdf" 2 = true) (by decide : T.sig.hasSym "hkdf" 2 = true)
    key 0 rfl rfl (right m.seed).built (right n.seed).built
  have salt := (Material.sameInputs ((Linked.initial m).sameRoot (.initial n) chain)).2
  have x : m.kem.term = fr ρ "kemSS" := by cases h <;> rfl
  have y : n.kem.term = opened σ := by cases k <;> rfl
  rwa [x,y] at salt

private theorem matchingKey {ρ σ : GSubst FV PV} {tag} (raw : fr ρ "kemSS" = .fresh tag)
    (cipher : cls (box ρ) = cls (msg σ "kemEncap")) (secret : cls (fr ρ "kemSS") = cls (opened σ)) :
    cls (msg ρ "theirKemPk") = cls (KemSeal.publicKey (fr σ "kemSk")) := by
  classical
  apply Classical.byContradiction
  intro ne
  let lock := fun key : SessionEvents.Q => decide (key = cls (msg ρ "theirKemPk"))
  have shut := KemSeal.sealedPayload lock tag (fr ρ "kemSS") (msg ρ "theirKemPk") (decide_eq_true rfl)
  have openKey := KemSeal.opened lock tag (msg σ "kemEncap") (fr σ "kemSk") (decide_eq_false (Ne.symm ne))
  have enc := congrArg (KemSeal.observer lock tag).view cipher
  have dec := congrArg (KemSeal.observer lock tag).view secret
  change KemSeal.inspect lock tag (box ρ) = KemSeal.inspect lock tag (msg σ "kemEncap") at enc
  change KemSeal.inspect lock tag (fr ρ "kemSS") = KemSeal.inspect lock tag (opened σ) at dec
  have impossible := congrFun (dec.trans (openKey.trans (enc.symm.trans shut))) []
  rw [raw] at impossible
  change decide (tag = tag) = false at impossible
  simp at impossible

/-- A receiving ratchet under an uncompromised peer identity opens exactly the
fresh shared secret addressed to its own KEM public key. -/
theorem encapsulated {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k : Decapsulation) {i σ} (recv : Execution.Fired T ex i k.recv.rule σ)
    (quiet : IdentityKeys.Quiet ex.trace (cls (pub σ "Them")) i) :
    ∃ h : Encapsulation, ∃ u ρ, Execution.Fired T ex u h.rule ρ ∧ cls (fr ρ "kemSS") = cls (opened σ) ∧
      cls (msg ρ "theirKemPk") = cls (KemSeal.publicKey (fr σ "kemSk")) := by
  obtain ⟨h,u,ρ,sent,cipher,key⟩ := original adm valid k recv quiet
  have salt := sameSecret valid h k sent recv key
  obtain ⟨n,value⟩ := (show ∃ n, fr ρ "kemSS" = .fresh n from sent.sorted ⟨"kemSS",.fresh⟩)
  exact ⟨h,u,ρ,by cases h <;> exact sent,salt,matchingKey value cipher salt⟩

end iMessagePQ3.KemAgreement
