import External.imessage_pq3.model.AuthenticatedPacket

namespace iMessagePQ3.PacketAgreement
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews SignedPackets
open SessionEvents (T R Q row)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem corresponding {a b x y : TheoryTerm} {ρ σ : GSubst FV PV} (directions : List TupleTags.Side)
    (same : cls (a.inst ρ) = cls (b.inst σ)) (sent : TupleTags.rawField directions a = some x)
    (received : TupleTags.rawField directions b = some y) : cls (x.inst ρ) = cls (y.inst σ) := by
  have one := TupleTags.field_sound (E := E) (by decide +kernel) (by decide +kernel) ρ _ _ _ sent
  have two := TupleTags.field_sound (E := E) (by decide +kernel) (by decide +kernel) σ _ _ _ received
  exact one.symm.trans ((congrArg (TupleTags.field directions) same).trans two)

abbrev decrypted (k : Receive) (σ : GSubst FV PV) : M := .app "sdec" [msg σ "ciphertext",k.key.inst σ]
private abbrev tag : TheoryTerm := .pub "msg_key_ind"

structure Matching (s : Send) (k : Receive) (ρ σ : GSubst FV PV) : Prop where
  sender : cls (pub ρ "Me") = cls (pub σ "Them")
  receiver : cls (pub ρ "Them") = cls (pub σ "Me")
  associated : cls (pub ρ "AD") = cls (pub σ "AD")
  index : cls (s.index.inst ρ) = cls (k.index.inst σ)
  key : cls (s.key.inst ρ) = cls (k.key.inst σ)
  message : cls (fr ρ "msg") = cls (decrypted k σ)

theorem matching {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i u σ ρ} (s : Send) (k : Receive) (send : Execution.Fired T ex u s.rule ρ) (recv : Execution.Fired T ex i k.rule σ)
    (body : cls (s.body.inst ρ) = cls (k.body.inst σ)) : Matching s k ρ σ := by
  have each (directions : List TupleTags.Side) (a b : TheoryTerm)
      (hs : TupleTags.rawField directions s.body = some a) (hr : TupleTags.rawField directions k.body = some b) :=
    corresponding directions body hs hr
  have ci : cls (.app "senc" [fr ρ "msg",s.key.inst ρ]) = cls (msg σ "ciphertext") :=
    each (path 1) (.app "senc" [.var ⟨"msg",.fresh⟩,s.key]) (.var ⟨"ciphertext",.msg⟩) (by cases s <;> rfl) (by cases k <;> rfl)
  have ind : cls (.app "hkdf" [s.key.inst ρ,lit "msg_key_ind"]) = cls (msg σ "msgKeyIndicator") :=
    each (path 3) (.app "hkdf" [s.key,tag]) (.var ⟨"msgKeyIndicator",.msg⟩) (by cases s <;> rfl) (by cases k <;> rfl)
  have key := TamarinDyLean.free_application_argument AuthenticatedPacket.ok (f := "hkdf")
    (xs := [s.key.inst ρ,lit "msg_key_ind"]) (ys := [k.key.inst σ,lit "msg_key_ind"]) (by decide)
    (by decide : T.sig.hasSym "hkdf" 2 = true) (by decide : T.sig.hasSym "hkdf" 2 = true)
    (ind.trans (indicatorKey adm valid k recv)) 0 rfl rfl
    (T.built_term AuthenticatedPacket.ok.natsyms send.sorted s.key (by cases s <;> decide +kernel))
    (T.built_term AuthenticatedPacket.ok.natsyms recv.sorted k.key (by cases k <;> decide +kernel))
  refine ⟨each (path 6 ++ path 0) (.var ⟨"Me",.pub⟩) (.var ⟨"Them",.pub⟩) (by cases s <;> rfl) (by cases k <;> rfl),
    each (path 6 ++ path 2) (.var ⟨"Them",.pub⟩) (.var ⟨"Me",.pub⟩) (by cases s <;> rfl) (by cases k <;> rfl),
    each (path 2) (.var ⟨"AD",.pub⟩) (.var ⟨"AD",.pub⟩) (by cases s <;> rfl) (by cases k <;> rfl),
    each (path 5) s.index k.index (by cases s <;> rfl) (by cases k <;> rfl),key,?_⟩
  apply Msg.cls_eq_iff.mpr
  have eq := EqE.inst (E := E) (e := Signature.symmetricEncryption.rules[0]) (by decide +kernel)
    (fun n => if n = 0 then fr ρ "msg" else s.key.inst ρ)
  exact eq.symm.trans ((EqE.cong "sdec" [] [s.key.inst ρ] (Msg.cls_eq_iff.mp ci)).trans
    (EqE.cong "sdec" [msg σ "ciphertext"] [] (Msg.cls_eq_iff.mp key)))

theorem peerShare {s : Send} {k : Receive} {ρ σ : GSubst FV PV}
    (body : cls (s.body.inst ρ) = cls (k.body.inst σ)) :
    cls (.app "exp" [lit "g",fr ρ "ecdhSk"]) = cls (msg σ "theirEcdhPk") :=
  corresponding (path 4) body (x := .app "exp" [.pub "g",.var ⟨"ecdhSk",.fresh⟩])
    (y := .var ⟨"theirEcdhPk",.msg⟩) (by cases s <;> rfl) (by cases k <;> rfl)

theorem received {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {time : Rat} {id index a b m ad : Q}
    (seen : ex.trace.actionOccursAt (row "MessageReceived" [id,index,a,b,m,ad]) time) :
    ∃ k : Receive, ∃ σ i, Execution.Fired T ex i k.rule σ ∧ time = ((i+1 : Nat) : Rat) ∧
      [cls (fr σ "id"),cls (k.index.inst σ),cls (pub σ "Them"),cls (pub σ "Me"),cls (decrypted k σ),cls (pub σ "AD")] =
        [id,index,a,b,m,ad] := by
  obtain ⟨ep,he,σ,i,fire,tm,e⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[14],R[14].actions[13]),(R[15],R[15].actions[6]),(R[20],R[20].actions[10]),(R[21],R[21].actions[11])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨.start,σ,i,fire,tm,congrArg Fact.args e⟩
  · exact ⟨.symmetric,σ,i,fire,tm,congrArg Fact.args e⟩
  · exact ⟨.withoutKem,σ,i,fire,tm,congrArg Fact.args e⟩
  · exact ⟨.withKem,σ,i,fire,tm,congrArg Fact.args e⟩

theorem sent {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {u ρ} (s : Send) (fire : Execution.Fired T ex u s.rule ρ) :
    ex.trace.actionOccursAt (row "MessageSent" [cls (fr ρ "id"),cls (s.index.inst ρ),cls (pub ρ "Me"),cls (pub ρ "Them"),
      cls (fr ρ "msg"),cls (pub ρ "AD")]) ((u+1 : Nat) : Rat) := by
  have act := (fire.firingAt valid).action s.event (by cases s <;> decide +kernel)
  cases s <;> exact act

end iMessagePQ3.PacketAgreement
