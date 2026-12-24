import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.FinishSignatures
import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.HandshakeNetwork

namespace spdm_kex.HandshakeHistory
open Tamarin.Semantics GroundExecution TamarinDyLean.Transcript Certificates SignedRecord StatePhases
open RootProtection (T E cls)
open Transcripts (laws)
abbrev request := "Get_Key_Exchange"
abbrev stateIn (r : Nat) : TheoryTerm := ((R[r]?.bind fun rule => rule.premises[0]?).bind fun f => f.args[8]?).getD (.pub "")
abbrev stateOut (r : Nat) : TheoryTerm := ((R[r]?.bind fun rule => rule.conclusions[0]?).bind fun f => f.args[8]?).getD (.pub "")
abbrev contains (v : Value T.sig) (q : SignedRecord.Q) := (codec T.sig).pack request v ∈ flat laws q
def initPacket (σ : GSubst FV PV) (h : σ.RespectsSorts T.sig) : Value T.sig :=
  ⟨R[15].conclusions[1].args[0].inst σ,T.built_term laws.ok.natsyms h _ (by decide +kernel)⟩
def respPacket (σ : GSubst FV PV) (h : σ.RespectsSorts T.sig) : Value T.sig :=
  ⟨R[16].premises[5].args[0].inst σ,T.built_term laws.ok.natsyms h _ (by decide +kernel)⟩

abbrev FromI (ex : Exe) (bag : SignedRecord.Q) :=
  ∃ σ i, ∃ start : Execution.Fired T ex i R[15] σ, contains (initPacket σ start.sorted) bag
abbrev FromR (ex : Exe) (bag secret : SignedRecord.Q) :=
  ∃ σ i, ∃ start : Execution.Fired T ex i R[16] σ, contains (respPacket σ start.sorted) bag ∧
    cls (R[16].conclusions[0].args[10].inst σ) = secret

private def keeps (a b : TheoryTerm) := decide ((Pattern.read a).source = a ∧ (Pattern.read b).source = b ∧
  (Pattern.read a).declared T.sig = true ∧ (Pattern.read b).declared T.sig = true ∧
  (Pattern.read a).residual = (Pattern.read b).residual ∧ request ∉ (Pattern.read a).fields.map Prod.fst)

theorem carry {a b : TheoryTerm} (check : keeps a b = true) {σ : GSubst FV PV}
    (sorted : σ.RespectsSorts T.sig) {v : Value T.sig} (h : contains v (cls (a.inst σ))) : contains v (cls (b.inst σ)) := by
  obtain ⟨asrc,bsrc,ad,bd,same,absent⟩ := of_decide_eq_true check
  exact Pattern.carry_field laws σ sorted asrc bsrc ad bd same request v absent h

theorem initStart {ex : Exe} {i σ} (start : Execution.Fired T ex i R[15] σ) : FromI ex (cls ((stateOut 15).inst σ)) := by
  exact ⟨σ,i,start,Pattern.field_mem laws σ start.sorted (stateOut 15) rfl (by decide +kernel) request
    R[15].conclusions[1].args[0] (by decide +kernel) (by decide +kernel)⟩

theorem respStart {ex : Exe} {i σ} (start : Execution.Fired T ex i R[16] σ) :
    FromR ex (cls ((stateOut 16).inst σ)) (cls (R[16].conclusions[0].args[10].inst σ)) := by
  exact ⟨σ,i,start,Pattern.field_mem laws σ start.sorted (stateOut 16) rfl (by decide +kernel) request
    R[16].premises[5].args[0] (by decide +kernel) (by decide +kernel),rfl⟩

theorem keyResponse {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[17] σ) : FromI ex (cls ((stateOut 17).inst σ)) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[17].premises[0] (List.getElem_mem ..) 15 "WAIT_KEY_RESP" rfl
  change ep ∈ [(R[15],R[15].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ρ,k,start,packet⟩ := initStart made
  have same : cls ((stateOut 15).inst τ) = cls ((stateIn 17).inst σ) := Option.some.inj (col eq 8)
  rw [same] at packet
  exact ⟨ρ,k,start,carry (a := stateIn 17) (b := (stateOut 17)) (by decide +kernel) fire.sorted packet⟩

theorem digest {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[21] σ) : FromI ex (cls ((stateOut 21).inst σ)) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[21].premises[0] (List.getElem_mem ..) 15 "AFTER_KE" rfl
  change ep ∈ [(R[17],R[17].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ρ,k,start,packet⟩ := keyResponse valid made
  have same : cls ((stateOut 17).inst τ) = cls ((stateIn 21).inst σ) := Option.some.inj (col eq 8)
  rw [same] at packet
  exact ⟨ρ,k,start,carry (a := stateIn 21) (b := (stateOut 21)) (by decide +kernel) fire.sorted packet⟩

theorem certificate {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[23] σ) : FromI ex (cls ((stateOut 23).inst σ)) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[23].premises[0] (List.getElem_mem ..) 15 "SENT_DIGEST" rfl
  change ep ∈ [(R[21],R[21].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ρ,k,start,packet⟩ := digest valid made
  have same : cls ((stateOut 21).inst τ) = cls ((stateIn 23).inst σ) := Option.some.inj (col eq 8)
  rw [same] at packet
  exact ⟨ρ,k,start,carry (a := stateIn 23) (b := (stateOut 23)) (by decide +kernel) fire.sorted packet⟩

theorem preprovisioned {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[25] σ) : FromI ex (cls ((stateOut 25).inst σ)) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[25].premises[0] (List.getElem_mem ..) 15 "AFTER_KE" rfl
  change ep ∈ [(R[17],R[17].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ρ,k,start,packet⟩ := keyResponse valid made
  have same : cls ((stateOut 17).inst τ) = cls ((stateIn 25).inst σ) := Option.some.inj (col eq 8)
  rw [same] at packet
  exact ⟨ρ,k,start,carry (a := stateIn 25) (b := (stateOut 25)) (by decide +kernel) fire.sorted packet⟩

theorem signedRequest {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[27] σ) : FromI ex (cls (FinishSignatures.initiatorBag.inst σ)) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[27].premises[0] (List.getElem_mem ..) 15 "SENT_CERTIFICATE" rfl
  change ep ∈ [(R[23],R[23].conclusions[0]),(R[25],R[25].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨ρ,k,start,packet⟩ := certificate valid made
    have same : cls ((stateOut 23).inst τ) = cls ((stateIn 27).inst σ) := Option.some.inj (col eq 8)
    rw [same] at packet
    exact ⟨ρ,k,start,carry (a := stateIn 27) (b := FinishSignatures.initiatorBag) (by decide +kernel) fire.sorted packet⟩
  · obtain ⟨ρ,k,start,packet⟩ := preprovisioned valid made
    have same : cls ((stateOut 25).inst τ) = cls ((stateIn 27).inst σ) := Option.some.inj (col eq 8)
    rw [same] at packet
    exact ⟨ρ,k,start,carry (a := stateIn 27) (b := FinishSignatures.initiatorBag) (by decide +kernel) fire.sorted packet⟩

theorem digestAck {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[22] σ) : FromR ex (cls ((stateOut 22).inst σ)) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[22].premises[0] (List.getElem_mem ..) 14 "AFTER_KE" rfl
  change ep ∈ [(R[16],R[16].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ρ,k,start,packet,secret⟩ := respStart made
  have same : cls ((stateOut 16).inst τ) = cls ((stateIn 22).inst σ) := Option.some.inj (col eq 8)
  rw [same] at packet
  exact ⟨ρ,k,start,carry (a := stateIn 22) (b := (stateOut 22)) (by decide +kernel) fire.sorted packet,secret.trans (Option.some.inj (col eq 10))⟩

theorem certificateAck {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[24] σ) : FromR ex (cls ((stateOut 24).inst σ)) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[24].premises[0] (List.getElem_mem ..) 14 "ACK_DIGEST" rfl
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ρ,k,start,packet,secret⟩ := digestAck valid made
  have same : cls ((stateOut 22).inst τ) = cls ((stateIn 24).inst σ) := Option.some.inj (col eq 8)
  rw [same] at packet
  exact ⟨ρ,k,start,carry (a := stateIn 24) (b := (stateOut 24)) (by decide +kernel) fire.sorted packet,secret.trans (Option.some.inj (col eq 10))⟩

theorem preprovisionedAck {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[26] σ) : FromR ex (cls ((stateOut 26).inst σ)) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[26].premises[0] (List.getElem_mem ..) 14 "AFTER_KE" rfl
  change ep ∈ [(R[16],R[16].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ρ,k,start,packet,secret⟩ := respStart made
  have same : cls ((stateOut 16).inst τ) = cls ((stateIn 26).inst σ) := Option.some.inj (col eq 8)
  rw [same] at packet
  exact ⟨ρ,k,start,carry (a := stateIn 26) (b := (stateOut 26)) (by decide +kernel) fire.sorted packet,secret.trans (Option.some.inj (col eq 10))⟩

theorem acceptedRequest {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[28] σ) : FromR ex (cls (FinishSignatures.responderBag.inst σ)) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[28].premises[0] (List.getElem_mem ..) 14 "ACK_CERTIFICATE" rfl
  change ep ∈ [(R[24],R[24].conclusions[0]),(R[26],R[26].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨ρ,k,start,packet,secret⟩ := certificateAck valid made
    have same : cls ((stateOut 24).inst τ) = cls ((stateIn 28).inst σ) := Option.some.inj (col eq 8)
    rw [same] at packet
    exact ⟨ρ,k,start,carry (a := stateIn 28) (b := FinishSignatures.responderBag) (by decide +kernel) fire.sorted packet,secret.trans (Option.some.inj (col eq 10))⟩
  · obtain ⟨ρ,k,start,packet,secret⟩ := preprovisionedAck valid made
    have same : cls ((stateOut 26).inst τ) = cls ((stateIn 28).inst σ) := Option.some.inj (col eq 8)
    rw [same] at packet
    exact ⟨ρ,k,start,carry (a := stateIn 28) (b := FinishSignatures.responderBag) (by decide +kernel) fire.sorted packet,secret.trans (Option.some.inj (col eq 10))⟩

end spdm_kex.HandshakeHistory
