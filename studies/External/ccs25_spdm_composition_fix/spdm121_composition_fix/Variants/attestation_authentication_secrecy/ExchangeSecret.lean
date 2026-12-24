import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.HandshakeNetwork
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.PskProtection
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Signatures

namespace composition_spdm_fix.ExchangeSecret
open Tamarin.Semantics GroundExecution Options DHKeys Signatures TamarinDyLean.Transcript TupleTags
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
abbrev v (σ : GSubst FV PV) (s : String) := σ ⟨s,.msg⟩
abbrev fresh (σ : GSubst FV PV) (s : String) := σ (fr s)
abbrev share (x : Message) : Message := .app "exp" [lit "g",x]
abbrev tags := ["Get_Key_Exchange","Key_Exchange_Resp","Finish","Finish_Rsp",
  "Get_PSK_Exchange","PSK_Exchange_Resp","PSK_Finish","PSK_Finish_Rsp"]
abbrev item (t : TheoryTerm) := ((Pattern.read t).fields.lookup "Key_Exchange_Resp").getD (.pub "")
abbrev parts {a b c d : Message} (h : cls (pair a b) = cls (pair c d)) :
    cls a = cls c ∧ cls b = cls d := pairClassParts (by decide +kernel) (by decide +kernel) h

theorem origin {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (col : Nat) (stage : String)
    (holds : (⟨col,[],stage⟩ : Tag).holds (p.inst E σ).args) :
    ∃ ep ∈ (T.producers p.name).filter (fun ep => (⟨col,[],stage⟩ : Tag).fits ep.2), ∃ τ j,
      j < i ∧ Execution.Fired T ex j ep.1 τ ∧ ep.2.inst E τ = p.inst E σ := by
  obtain ⟨ep,he,τ,j,lt,made,eq⟩ := fire.origin valid p mem
  exact ⟨ep,List.mem_filter.mpr ⟨he,PskProtection.fits _ _ τ (eq ▸ holds)⟩,τ,j,lt,made,eq⟩


private theorem exchange33 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) {i σ} (accept : Execution.Fired T ex i R[33] σ)
    {key : Message} (sec : Credential.Protected ex.trace (cls key))
    (pubEq : cls (v σ "somepkR") = cls (.app "pk" [key])) :
    ∃ τ j, (Execution.Fired T ex j R[32] τ ∨ Execution.Fired T ex j R[55] τ) ∧
      cls (v σ "respPublicKey") = cls (share (fresh τ "respPrivKey")) := by
  let checked := R[33].actions[8].args[1]
  have crypto := eqEvent adm (accept.firingAt valid) R[33].actions[7] (List.getElem_mem ..)
    R[33].actions[7].args[0] R[33].actions[7].args[1] (by decide +kernel) (by decide +kernel) rfl
  have transcript := eqEvent adm (accept.firingAt valid) R[33].actions[8] (List.getElem_mem ..)
    R[33].actions[8].args[0] checked (by decide +kernel) (by decide +kernel) rfl
  change cls (v σ "K1_Transcript_Sign") = cls (checked.inst σ) at transcript
  have src := validInput valid accept R[33].premises[1] (List.getElem_mem ..) R[33].premises[1].args[0]
    (List.getElem_mem ..) ⟨"K1_Transcript_Sign",.msg⟩ ⟨"ltkR",.fresh⟩ (by decide +kernel)
    _ key "Key_Exchange_Resp_Signing" sec pubEq crypto transcript (fun a => SignatureOccurrence.hash_ne_pair (by decide +kernel) a _ _) true
  obtain ⟨τ,j,_,_,source⟩ := src
  rcases source with ⟨bad,_⟩ | ⟨bad,_⟩ | ⟨_,sender | sender⟩
  · contradiction
  · contradiction
  · obtain ⟨fire,matchBody⟩ := sender
    let receivedBag := tail 4 checked
    let sentBag := tail 4 (bodyFrom 32)
    let input := R[33].actions[4].args[0]
    have prior := invariant Transcripts.laws tags "KeyExchangeInit" "KETranscriptI" 8 (by decide +kernel)
      (q := cls (input.inst σ)) ⟨ex,valid,rfl⟩ ((accept.firingAt valid).action R[33].actions[4] (List.getElem_mem ..))
    have shape := Pattern.replace_sound Transcripts.laws (a := input) (b := receivedBag) (by decide +kernel) σ accept.sorted prior
    have x := Pattern.field_mem Transcripts.laws σ accept.sorted receivedBag rfl (by decide +kernel) "Key_Exchange_Resp"
      (item receivedBag) (by decide +kernel) (by decide +kernel)
    have y := Pattern.field_mem Transcripts.laws τ fire.sorted sentBag rfl (by decide +kernel) "Key_Exchange_Resp"
      (item sentBag) (by decide +kernel) (by decide +kernel)
    have bags : cls (sentBag.inst τ) = cls (receivedBag.inst σ) := (parts (parts (parts (parts (matchBody.trans transcript)).2).2).2).2
    change Msg.cls Transcripts.T.sig.equations _ = Msg.cls Transcripts.T.sig.equations _ at bags
    rw [bags] at y
    have data := Pattern.field_eq Transcripts.laws (by decide : tags.Nodup) shape x y
    exact ⟨τ,j,Or.inl fire,(parts (parts (parts (parts (parts (parts data).2).2).2).2).2).1⟩
  · obtain ⟨fire,matchBody⟩ := sender
    let receivedBag := tail 4 checked
    let sentBag := tail 4 (bodyFrom 55)
    let input := R[33].actions[4].args[0]
    have prior := invariant Transcripts.laws tags "KeyExchangeInit" "KETranscriptI" 8 (by decide +kernel)
      (q := cls (input.inst σ)) ⟨ex,valid,rfl⟩ ((accept.firingAt valid).action R[33].actions[4] (List.getElem_mem ..))
    have shape := Pattern.replace_sound Transcripts.laws (a := input) (b := receivedBag) (by decide +kernel) σ accept.sorted prior
    have x := Pattern.field_mem Transcripts.laws σ accept.sorted receivedBag rfl (by decide +kernel) "Key_Exchange_Resp"
      (item receivedBag) (by decide +kernel) (by decide +kernel)
    have y := Pattern.field_mem Transcripts.laws τ fire.sorted sentBag rfl (by decide +kernel) "Key_Exchange_Resp"
      (item sentBag) (by decide +kernel) (by decide +kernel)
    have bags : cls (sentBag.inst τ) = cls (receivedBag.inst σ) := (parts (parts (parts (parts (matchBody.trans transcript)).2).2).2).2
    change Msg.cls Transcripts.T.sig.equations _ = Msg.cls Transcripts.T.sig.equations _ at bags
    rw [bags] at y
    have data := Pattern.field_eq Transcripts.laws (by decide : tags.Nodup) shape x y
    exact ⟨τ,j,Or.inr fire,(parts (parts (parts (parts (parts (parts data).2).2).2).2).2).1⟩

private theorem exchange56 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) {i σ} (accept : Execution.Fired T ex i R[56] σ)
    {key : Message} (sec : Credential.Protected ex.trace (cls key))
    (pubEq : cls (v σ "somepkR") = cls (.app "pk" [key])) :
    ∃ τ j, (Execution.Fired T ex j R[32] τ ∨ Execution.Fired T ex j R[55] τ) ∧
      cls (v σ "respPublicKey") = cls (share (fresh τ "respPrivKey")) := by
  let checked := R[56].actions[8].args[1]
  have crypto := eqEvent adm (accept.firingAt valid) R[56].actions[7] (List.getElem_mem ..)
    R[56].actions[7].args[0] R[56].actions[7].args[1] (by decide +kernel) (by decide +kernel) rfl
  have transcript := eqEvent adm (accept.firingAt valid) R[56].actions[8] (List.getElem_mem ..)
    R[56].actions[8].args[0] checked (by decide +kernel) (by decide +kernel) rfl
  change cls (v σ "K1_Transcript_Sign") = cls (checked.inst σ) at transcript
  have src := validInput valid accept R[56].premises[1] (List.getElem_mem ..) R[56].premises[1].args[0]
    (List.getElem_mem ..) ⟨"K1_Transcript_Sign",.msg⟩ ⟨"ltkR",.fresh⟩ (by decide +kernel)
    _ key "Key_Exchange_Resp_Signing" sec pubEq crypto transcript (fun a => SignatureOccurrence.hash_ne_pair (by decide +kernel) a _ _) true
  obtain ⟨τ,j,_,_,source⟩ := src
  rcases source with ⟨bad,_⟩ | ⟨bad,_⟩ | ⟨_,sender | sender⟩
  · contradiction
  · contradiction
  · obtain ⟨fire,matchBody⟩ := sender
    let receivedBag := tail 4 checked
    let sentBag := tail 4 (bodyFrom 32)
    let input := R[56].actions[4].args[0]
    have prior := invariant Transcripts.laws tags "KeyExchangeInit" "KETranscriptI" 8 (by decide +kernel)
      (q := cls (input.inst σ)) ⟨ex,valid,rfl⟩ ((accept.firingAt valid).action R[56].actions[4] (List.getElem_mem ..))
    have shape := Pattern.replace_sound Transcripts.laws (a := input) (b := receivedBag) (by decide +kernel) σ accept.sorted prior
    have x := Pattern.field_mem Transcripts.laws σ accept.sorted receivedBag rfl (by decide +kernel) "Key_Exchange_Resp"
      (item receivedBag) (by decide +kernel) (by decide +kernel)
    have y := Pattern.field_mem Transcripts.laws τ fire.sorted sentBag rfl (by decide +kernel) "Key_Exchange_Resp"
      (item sentBag) (by decide +kernel) (by decide +kernel)
    have bags : cls (sentBag.inst τ) = cls (receivedBag.inst σ) := (parts (parts (parts (parts (matchBody.trans transcript)).2).2).2).2
    change Msg.cls Transcripts.T.sig.equations _ = Msg.cls Transcripts.T.sig.equations _ at bags
    rw [bags] at y
    have data := Pattern.field_eq Transcripts.laws (by decide : tags.Nodup) shape x y
    exact ⟨τ,j,Or.inl fire,(parts (parts (parts (parts (parts (parts data).2).2).2).2).2).1⟩
  · obtain ⟨fire,matchBody⟩ := sender
    let receivedBag := tail 4 checked
    let sentBag := tail 4 (bodyFrom 55)
    let input := R[56].actions[4].args[0]
    have prior := invariant Transcripts.laws tags "KeyExchangeInit" "KETranscriptI" 8 (by decide +kernel)
      (q := cls (input.inst σ)) ⟨ex,valid,rfl⟩ ((accept.firingAt valid).action R[56].actions[4] (List.getElem_mem ..))
    have shape := Pattern.replace_sound Transcripts.laws (a := input) (b := receivedBag) (by decide +kernel) σ accept.sorted prior
    have x := Pattern.field_mem Transcripts.laws σ accept.sorted receivedBag rfl (by decide +kernel) "Key_Exchange_Resp"
      (item receivedBag) (by decide +kernel) (by decide +kernel)
    have y := Pattern.field_mem Transcripts.laws τ fire.sorted sentBag rfl (by decide +kernel) "Key_Exchange_Resp"
      (item sentBag) (by decide +kernel) (by decide +kernel)
    have bags : cls (sentBag.inst τ) = cls (receivedBag.inst σ) := (parts (parts (parts (parts (matchBody.trans transcript)).2).2).2).2
    change Msg.cls Transcripts.T.sig.equations _ = Msg.cls Transcripts.T.sig.equations _ at bags
    rw [bags] at y
    have data := Pattern.field_eq Transcripts.laws (by decide : tags.Nodup) shape x y
    exact ⟨τ,j,Or.inr fire,(parts (parts (parts (parts (parts (parts data).2).2).2).2).2).1⟩

private theorem privateWeight {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ} (accept : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = "KeyExchangeInit") (stage : (⟨16,[],"WAIT_KEY_RESP"⟩ : Tag).holds (p.inst E σ).args)
    (slot : (p.inst E σ).args[9]? = some (cls (fresh σ "privKey"))) :
    view (selected ex) (cls (fresh σ "privKey")) = DHObservation.atom true := by
  obtain ⟨ep,he,τ,j,_,fire,eq⟩ := origin valid accept p mem 16 "WAIT_KEY_RESP" stage
  rw [name] at he
  change ep ∈ [(R[31],R[31].conclusions[0]),(R[46],R[46].conclusions[0]),(R[54],R[54].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  have matchField := (congrArg (fun f => f.args[9]?) eq).trans slot
  rcases he with rfl | rfl | rfl
  all_goals have matchKey := Option.some.inj matchField
  · rw [← matchKey]
    exact observed (v := fr "newPrivKey") (slot := 2) fire (by simp [DHKeys.sources]) rfl
  · change cls (lit "NULL") = cls (fresh σ "privKey") at matchKey
    obtain ⟨n,value⟩ := accept.sorted (fr "privKey")
    change fresh σ "privKey" = .fresh n at value
    rw [value] at matchKey
    cases TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide) rfl rfl matchKey
  · rw [← matchKey]
    exact observed (v := fr "newPrivKey") (slot := 2) fire (by simp [DHKeys.sources]) rfl

theorem derived {ex : Exe} (x y : Message)
    (own : view (selected ex) (cls x) = DHObservation.atom true)
    (remote : view (selected ex) (cls y) = DHObservation.power DHObservation.publicName (DHObservation.atom true)) :
    DHObservation.marked (view (selected ex) (cls (.app "hmac" [.app "exp" [y,x],lit "salt_o"]))) = true := by
  change (view (selected ex) (cls y) []).2 (0 + (view (selected ex) (cls x) []).1) = true
  rw [own,remote]
  rfl

theorem hidden33 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) {i σ} (fire : Execution.Fired T ex i R[33] σ)
    {key : Message} (sec : Credential.Protected ex.trace (cls key))
    (pubEq : cls (v σ "somepkR") = cls (.app "pk" [key])) :
    DHObservation.marked (view (selected ex) (cls (R[33].conclusions[0].args[12].inst σ))) = true := by
  obtain ⟨τ,j,sender,peer⟩ := exchange33 valid adm fire sec pubEq
  apply derived (fresh σ "privKey") (v σ "respPublicKey")
  · exact privateWeight valid fire R[33].premises[0] (List.getElem_mem ..) rfl rfl rfl
  · rw [peer]
    change DHObservation.power DHObservation.publicName (view (selected ex) (cls (fresh τ "respPrivKey"))) = _
    apply congrArg (DHObservation.power DHObservation.publicName)
    rcases sender with sender | sender <;> exact observed (v := fr "respPrivKey") (slot := 4) sender (by simp [DHKeys.sources]) rfl

theorem hidden56 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) {i σ} (fire : Execution.Fired T ex i R[56] σ)
    {key : Message} (sec : Credential.Protected ex.trace (cls key))
    (pubEq : cls (v σ "somepkR") = cls (.app "pk" [key])) :
    DHObservation.marked (view (selected ex) (cls (R[56].conclusions[0].args[12].inst σ))) = true := by
  obtain ⟨τ,j,sender,peer⟩ := exchange56 valid adm fire sec pubEq
  apply derived (fresh σ "privKey") (v σ "respPublicKey")
  · exact privateWeight valid fire R[56].premises[0] (List.getElem_mem ..) rfl rfl rfl
  · rw [peer]
    change DHObservation.power DHObservation.publicName (view (selected ex) (cls (fresh τ "respPrivKey"))) = _
    apply congrArg (DHObservation.power DHObservation.publicName)
    rcases sender with sender | sender <;> exact observed (v := fr "respPrivKey") (slot := 4) sender (by simp [DHKeys.sources]) rfl

end composition_spdm_fix.ExchangeSecret
