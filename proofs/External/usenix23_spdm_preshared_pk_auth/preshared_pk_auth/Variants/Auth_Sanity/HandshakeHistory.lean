import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.FinishSignatures
import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.HandshakeNetwork

namespace spdm_pk_auth.HandshakeHistory
open Tamarin.Semantics GroundExecution TamarinDyLean.Transcript PeerCredentials SignedRecord StatePhases
open Transcripts (laws)
abbrev request := "Get_Key_Exchange"
abbrev stateIn (r : Nat) : TheoryTerm := ((R[r]?.bind fun rule => rule.premises[0]?).bind fun f => f.args[8]?).getD (.pub "")
abbrev stateOut (r : Nat) : TheoryTerm := ((R[r]?.bind fun rule => rule.conclusions[0]?).bind fun f => f.args[8]?).getD (.pub "")
abbrev contains (v : Value T.sig) (q : SignedRecord.Q) := (codec T.sig).pack request v ∈ flat laws q
def initPacket (σ : GSubst FV PV) (h : σ.RespectsSorts T.sig) : Value T.sig :=
  ⟨R[14].conclusions[1].args[0].inst σ,T.built_term laws.ok.natsyms h _ (by decide +kernel)⟩
def respPacket (σ : GSubst FV PV) (h : σ.RespectsSorts T.sig) : Value T.sig :=
  ⟨R[15].premises[5].args[0].inst σ,T.built_term laws.ok.natsyms h _ (by decide +kernel)⟩

abbrev FromI (ex : Exe) (bag : SignedRecord.Q) :=
  ∃ σ i, ∃ start : Execution.Fired T ex i R[14] σ, contains (initPacket σ start.sorted) bag
abbrev FromR (ex : Exe) (bag secret : SignedRecord.Q) :=
  ∃ σ i, ∃ start : Execution.Fired T ex i R[15] σ, contains (respPacket σ start.sorted) bag ∧
    cls (R[15].conclusions[0].args[10].inst σ) = secret

private def keeps (a b : TheoryTerm) := decide ((Pattern.read a).source = a ∧ (Pattern.read b).source = b ∧
  (Pattern.read a).declared T.sig = true ∧ (Pattern.read b).declared T.sig = true ∧
  (Pattern.read a).residual = (Pattern.read b).residual ∧ request ∉ (Pattern.read a).fields.map Prod.fst)

theorem carry {a b : TheoryTerm} (check : keeps a b = true) {σ : GSubst FV PV}
    (sorted : σ.RespectsSorts T.sig) {v : Value T.sig} (h : contains v (cls (a.inst σ))) : contains v (cls (b.inst σ)) := by
  obtain ⟨asrc,bsrc,ad,bd,same,absent⟩ := of_decide_eq_true check
  exact Pattern.carry_field laws σ sorted asrc bsrc ad bd same request v absent h

theorem initStart {ex : Exe} {i σ} (start : Execution.Fired T ex i R[14] σ) : FromI ex (cls ((stateOut 14).inst σ)) := by
  exact ⟨σ,i,start,Pattern.field_mem laws σ start.sorted (stateOut 14) rfl (by decide +kernel) request
    R[14].conclusions[1].args[0] (by decide +kernel) (by decide +kernel)⟩

theorem respStart {ex : Exe} {i σ} (start : Execution.Fired T ex i R[15] σ) :
    FromR ex (cls ((stateOut 15).inst σ)) (cls (R[15].conclusions[0].args[10].inst σ)) := by
  exact ⟨σ,i,start,Pattern.field_mem laws σ start.sorted (stateOut 15) rfl (by decide +kernel) request
    R[15].premises[5].args[0] (by decide +kernel) (by decide +kernel),rfl⟩

theorem keyResponse {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[16] σ) : FromI ex (cls ((stateOut 16).inst σ)) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[16].premises[0] (List.getElem_mem ..) 15 "WAIT_KEY_RESP" rfl
  change ep ∈ [(R[14],R[14].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ρ,k,start,packet⟩ := initStart made
  have same : cls ((stateOut 14).inst τ) = cls ((stateIn 16).inst σ) := Option.some.inj (col eq 8)
  rw [same] at packet
  exact ⟨ρ,k,start,carry (a := stateIn 16) (b := (stateOut 16)) (by decide +kernel) fire.sorted packet⟩

theorem signedRequest {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[17] σ) : FromI ex (cls (FinishSignatures.initiatorBag.inst σ)) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[17].premises[0] (List.getElem_mem ..) 15 "AFTER_KE" rfl
  change ep ∈ [(R[16],R[16].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ρ,k,start,packet⟩ := keyResponse valid made
  have same : cls ((stateOut 16).inst τ) = cls ((stateIn 17).inst σ) := Option.some.inj (col eq 8)
  rw [same] at packet
  exact ⟨ρ,k,start,carry (a := stateIn 17) (b := FinishSignatures.initiatorBag) (by decide +kernel) fire.sorted packet⟩

theorem acceptedRequest {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[18] σ) : FromR ex (cls (FinishSignatures.responderBag.inst σ)) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[18].premises[0] (List.getElem_mem ..) 14 "AFTER_KE" rfl
  change ep ∈ [(R[15],R[15].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ρ,k,start,packet,secret⟩ := respStart made
  have same : cls ((stateOut 15).inst τ) = cls ((stateIn 18).inst σ) := Option.some.inj (col eq 8)
  rw [same] at packet
  exact ⟨ρ,k,start,carry (a := stateIn 18) (b := FinishSignatures.responderBag) (by decide +kernel) fire.sorted packet,secret.trans (Option.some.inj (col eq 10))⟩

end spdm_pk_auth.HandshakeHistory
