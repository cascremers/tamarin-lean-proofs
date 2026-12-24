import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.ResponderSecret
import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.InitiatorSecret
import TamarinDyLean.ProtocolProofs.ConstructorFields

namespace spdm_kex.FinishedKeys
set_option maxHeartbeats 1500000
open Tamarin.Semantics GroundExecution Certificates SignedRecord StatePhases HandshakeSecrets
open RootProtection (T E cls)
open ConstructorOccurrence (Guard)

abbrev lit (s : String) : Message := .pub s.toUTF8
abbrev kdf (a b : Message) (label : String) : Message := .app "hkdf" [a,b,lit label]
abbrev finished (a b ver : Message) (label : String) := kdf (kdf a b label) ver "finished"

theorem sound (name : String) (allowed : name ∈ ["hkdf","hmac"]) (guard : Guard E) :
    (ConstructorOccurrence.model name guard).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [ConstructorOccurrence.payload,ConstructorOccurrence.payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he allowed
    rcases allowed with rfl | rfl <;> rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
      | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
      | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..
      | funext p; exact (Bool.or_assoc ..).symm
      | funext p; exact Bool.or_comm ..

theorem kdfParts {a b c d : Message} {s t : String} (h : cls (kdf a b s) = cls (kdf c d t)) :
    cls a = cls c ∧ s = t := by
  have eq := List.cons.inj (ConstructorOccurrence.application_fields "hkdf" [a,b,lit s] [c,d,lit t] (sound _ (by decide) _) h)
  exact ⟨eq.1,signature.literals _ _ (List.cons.inj (List.cons.inj eq.2).2).1⟩

abbrev Data (secret init resp : Q) :=
  ∃ ss th ver : Message, cls ss = secret ∧ cls (finished ss th ver "init_hs_data") = init ∧
    cls (finished ss th ver "resp_hs_data") = resp

theorem secretsAgree {s t a b c d : Q} (first : Data s a b) (second : Data t c d)
    (same : a = c ∨ b = d) : s = t := by
  obtain ⟨x,xt,xv,sx,ax,bx⟩ := first
  obtain ⟨y,yt,yv,sy,ay,by'⟩ := second
  rcases same with hi | hr
  · exact (sx.symm.trans (kdfParts (kdfParts ((ax.trans hi).trans ay.symm)).1).1).trans sy
  · exact (sx.symm.trans (kdfParts (kdfParts ((bx.trans hr).trans by'.symm)).1).1).trans sy

theorem directionsDiffer {s t a b c d : Q} (first : Data s a b) (second : Data t c d) : a ≠ d := by
  intro same
  obtain ⟨x,xt,xv,_,ax,_⟩ := first
  obtain ⟨y,yt,yv,_,_,dy⟩ := second
  exact (by decide : "init_hs_data" ≠ "resp_hs_data") (kdfParts (kdfParts ((ax.trans same).trans dy.symm)).1).2

theorem hidden {ex : Exe} {s a b : Q} (data : Data s a b) (secret : DHObservation.marked (view ex s) = true) :
    DHObservation.marked (view ex a) = true ∧ DHObservation.marked (view ex b) = true := by
  obtain ⟨ss,th,ver,rfl,rfl,rfl⟩ := data
  constructor <;> change ((DHObservation.marked (view ex (cls ss)) || false) || false) = true <;> simp [secret]

theorem baseR (σ : GSubst FV PV) : Data (cls (R[16].conclusions[0].args[10].inst σ))
    (cls (R[16].conclusions[0].args[12].inst σ)) (cls (R[16].conclusions[0].args[11].inst σ)) :=
  ⟨_,(TranscriptTerms.arg (TranscriptTerms.arg R[16].conclusions[0].args[12] 0) 1).inst σ,v σ "version",rfl,rfl,rfl⟩

theorem baseI (σ : GSubst FV PV) : Data (cls (R[17].conclusions[0].args[11].inst σ))
    (cls (R[17].conclusions[0].args[12].inst σ)) (cls (R[17].conclusions[0].args[13].inst σ)) :=
  ⟨_,(TranscriptTerms.arg (TranscriptTerms.arg R[17].conclusions[0].args[12] 0) 1).inst σ,v σ "version",rfl,rfl,rfl⟩

theorem finishRequest {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[18] σ) :
    Data (cls (v σ "handshake_secret")) (cls (v σ "init_finished_key")) (cls (v σ "resp_finished_key")) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[18].premises[0] (List.getElem_mem ..) 15 "AFTER_KE" rfl
  change ep ∈ [(R[17],R[17].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ss,th,ver,s,a,b⟩ := baseI τ
  exact ⟨ss,th,ver,s.trans (Option.some.inj (col eq 11)),a.trans (Option.some.inj (col eq 12)),b.trans (Option.some.inj (col eq 13))⟩

theorem digest {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[21] σ) :
    Data (cls (v σ "handshake_secret")) (cls (v σ "init_finished_key")) (cls (v σ "resp_finished_key")) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[21].premises[0] (List.getElem_mem ..) 15 "AFTER_KE" rfl
  change ep ∈ [(R[17],R[17].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ss,th,ver,s,a,b⟩ := baseI τ
  exact ⟨ss,th,ver,s.trans (Option.some.inj (col eq 11)),a.trans (Option.some.inj (col eq 12)),b.trans (Option.some.inj (col eq 13))⟩

theorem certificate {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[23] σ) :
    Data (cls (v σ "handshake_secret")) (cls (v σ "init_finished_key")) (cls (v σ "resp_finished_key")) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[23].premises[0] (List.getElem_mem ..) 15 "SENT_DIGEST" rfl
  change ep ∈ [(R[21],R[21].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ss,th,ver,s,a,b⟩ := digest valid made
  exact ⟨ss,th,ver,s.trans (Option.some.inj (col eq 11)),a.trans (Option.some.inj (col eq 12)),b.trans (Option.some.inj (col eq 13))⟩

theorem preprovisioned {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[25] σ) :
    Data (cls (v σ "handshake_secret")) (cls (v σ "init_finished_key")) (cls (v σ "resp_finished_key")) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[25].premises[0] (List.getElem_mem ..) 15 "AFTER_KE" rfl
  change ep ∈ [(R[17],R[17].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ss,th,ver,s,a,b⟩ := baseI τ
  exact ⟨ss,th,ver,s.trans (Option.some.inj (col eq 11)),a.trans (Option.some.inj (col eq 12)),b.trans (Option.some.inj (col eq 13))⟩

theorem authenticatedRequest {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[27] σ) :
    Data (cls (v σ "handshake_secret")) (cls (v σ "init_finished_key")) (cls (v σ "resp_finished_key")) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[27].premises[0] (List.getElem_mem ..) 15 "SENT_CERTIFICATE" rfl
  change ep ∈ [(R[23],R[23].conclusions[0]),(R[25],R[25].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨ss,th,ver,s,a,b⟩ := certificate valid made
    exact ⟨ss,th,ver,s.trans (Option.some.inj (col eq 11)),a.trans (Option.some.inj (col eq 12)),b.trans (Option.some.inj (col eq 13))⟩
  · obtain ⟨ss,th,ver,s,a,b⟩ := preprovisioned valid made
    exact ⟨ss,th,ver,s.trans (Option.some.inj (col eq 11)),a.trans (Option.some.inj (col eq 12)),b.trans (Option.some.inj (col eq 13))⟩

theorem finish {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[20] σ) :
    Data (cls (v σ "handshake_secret")) (cls (v σ "init_finished_key")) (cls (v σ "resp_finished_key")) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[20].premises[0] (List.getElem_mem ..) 15 "PROCESS_FINISH_REQUEST" rfl
  change ep ∈ [(R[18],R[18].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ss,th,ver,s,a,b⟩ := finishRequest valid made
  exact ⟨ss,th,ver,s.trans (Option.some.inj (col eq 11)),a.trans (Option.some.inj (col eq 12)),b.trans (Option.some.inj (col eq 13))⟩

theorem authenticatedFinish {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[29] σ) :
    Data (cls (v σ "handshake_secret")) (cls (v σ "init_finished_key")) (cls (v σ "resp_finished_key")) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[29].premises[0] (List.getElem_mem ..) 15 "PROCESS_FINISH_REQUEST_AUTH" rfl
  change ep ∈ [(R[27],R[27].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ss,th,ver,s,a,b⟩ := authenticatedRequest valid made
  exact ⟨ss,th,ver,s.trans (Option.some.inj (col eq 11)),a.trans (Option.some.inj (col eq 12)),b.trans (Option.some.inj (col eq 13))⟩

theorem digestAck {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[22] σ) :
    Data (cls (v σ "handshake_secret")) (cls (v σ "init_finished_key")) (cls (v σ "resp_finished_key")) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[22].premises[0] (List.getElem_mem ..) 14 "AFTER_KE" rfl
  change ep ∈ [(R[16],R[16].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ss,th,ver,s,a,b⟩ := baseR τ
  exact ⟨ss,th,ver,s.trans (Option.some.inj (col eq 10)),a.trans (Option.some.inj (col eq 12)),b.trans (Option.some.inj (col eq 11))⟩

theorem certAck {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[24] σ) :
    Data (cls (v σ "handshake_secret")) (cls (v σ "init_finished_key")) (cls (v σ "resp_finished_key")) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[24].premises[0] (List.getElem_mem ..) 14 "ACK_DIGEST" rfl
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ss,th,ver,s,a,b⟩ := digestAck valid made
  exact ⟨ss,th,ver,s.trans (Option.some.inj (col eq 10)),a.trans (Option.some.inj (col eq 12)),b.trans (Option.some.inj (col eq 11))⟩

theorem preAck {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[26] σ) :
    Data (cls (v σ "handshake_secret")) (cls (v σ "init_finished_key")) (cls (v σ "resp_finished_key")) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[26].premises[0] (List.getElem_mem ..) 14 "AFTER_KE" rfl
  change ep ∈ [(R[16],R[16].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ss,th,ver,s,a,b⟩ := baseR τ
  exact ⟨ss,th,ver,s.trans (Option.some.inj (col eq 10)),a.trans (Option.some.inj (col eq 12)),b.trans (Option.some.inj (col eq 11))⟩

theorem response {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[19] σ) :
    Data (cls (v σ "handshake_secret")) (cls (v σ "init_finished_key")) (cls (v σ "resp_finished_key")) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[19].premises[0] (List.getElem_mem ..) 14 "AFTER_KE" rfl
  change ep ∈ [(R[16],R[16].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ss,th,ver,s,a,b⟩ := baseR τ
  exact ⟨ss,th,ver,s.trans (Option.some.inj (col eq 10)),a.trans (Option.some.inj (col eq 12)),b.trans (Option.some.inj (col eq 11))⟩

theorem authenticatedResponse {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[28] σ) :
    Data (cls (v σ "handshake_secret")) (cls (v σ "init_finished_key")) (cls (v σ "resp_finished_key")) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[28].premises[0] (List.getElem_mem ..) 14 "ACK_CERTIFICATE" rfl
  change ep ∈ [(R[24],R[24].conclusions[0]),(R[26],R[26].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨ss,th,ver,s,a,b⟩ := certAck valid made
    exact ⟨ss,th,ver,s.trans (Option.some.inj (col eq 10)),a.trans (Option.some.inj (col eq 12)),b.trans (Option.some.inj (col eq 11))⟩
  · obtain ⟨ss,th,ver,s,a,b⟩ := preAck valid made
    exact ⟨ss,th,ver,s.trans (Option.some.inj (col eq 10)),a.trans (Option.some.inj (col eq 12)),b.trans (Option.some.inj (col eq 11))⟩

end spdm_kex.FinishedKeys
