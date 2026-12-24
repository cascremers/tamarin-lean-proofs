import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.HandshakeNetwork
import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.StatePhases

namespace spdm_kex.InitiatorSecret
open Tamarin.Semantics GroundExecution Certificates SignedRecord HandshakeSecrets StatePhases
open RootProtection (T E cls)
open PeerCredentials (row)

abbrev Run (ex : Exe) (bound : Nat) (pk secret : Q) :=
  ∃ τ j, j < bound ∧ Execution.Fired T ex j R[17] τ ∧ cls (v τ "somepkR") = pk ∧
    cls (R[17].conclusions[0].args[11].inst τ) = secret

theorem finishRequest {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[18] σ) : Run ex i (cls (v σ "somepkR")) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,lt,made,eq⟩ := origin valid fire R[18].premises[0] (List.getElem_mem ..) 15 "AFTER_KE" rfl
  change ep ∈ [(R[17],R[17].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨τ,j,lt,made,Option.some.inj (col eq 4),Option.some.inj (col eq 11)⟩

theorem digest {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[21] σ) : Run ex i (cls (v σ "somepkR")) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,lt,made,eq⟩ := origin valid fire R[21].premises[0] (List.getElem_mem ..) 15 "AFTER_KE" rfl
  change ep ∈ [(R[17],R[17].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨τ,j,lt,made,Option.some.inj (col eq 4),Option.some.inj (col eq 11)⟩

theorem preprovisioned {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[25] σ) : Run ex i (cls (v σ "somepkR")) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,lt,made,eq⟩ := origin valid fire R[25].premises[0] (List.getElem_mem ..) 15 "AFTER_KE" rfl
  change ep ∈ [(R[17],R[17].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨τ,j,lt,made,Option.some.inj (col eq 4),Option.some.inj (col eq 11)⟩

theorem certificate {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[23] σ) : Run ex i (cls (v σ "somepkR")) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,lt,made,eq⟩ := origin valid fire R[23].premises[0] (List.getElem_mem ..) 15 "SENT_DIGEST" rfl
  change ep ∈ [(R[21],R[21].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨κ,k,before,start,pk,key⟩ := digest valid made
  exact ⟨κ,k,Nat.lt_trans before lt,start,pk.trans (Option.some.inj (col eq 4)),key.trans (Option.some.inj (col eq 11))⟩

theorem authenticatedRequest {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[27] σ) : Run ex i (cls (v σ "somepkR")) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,lt,made,eq⟩ := origin valid fire R[27].premises[0] (List.getElem_mem ..) 15 "SENT_CERTIFICATE" rfl
  change ep ∈ [(R[23],R[23].conclusions[0]),(R[25],R[25].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨κ,k,before,start,pk,key⟩ := certificate valid made
    exact ⟨κ,k,Nat.lt_trans before lt,start,pk.trans (Option.some.inj (col eq 4)),key.trans (Option.some.inj (col eq 11))⟩
  · obtain ⟨κ,k,before,start,pk,key⟩ := preprovisioned valid made
    exact ⟨κ,k,Nat.lt_trans before lt,start,pk.trans (Option.some.inj (col eq 4)),key.trans (Option.some.inj (col eq 11))⟩

theorem finish {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[20] σ) : Run ex i (cls (v σ "somepkR")) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,lt,made,eq⟩ := origin valid fire R[20].premises[0] (List.getElem_mem ..) 15 "PROCESS_FINISH_REQUEST" rfl
  change ep ∈ [(R[18],R[18].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨κ,k,before,start,pk,key⟩ := finishRequest valid made
  exact ⟨κ,k,Nat.lt_trans before lt,start,pk.trans (Option.some.inj (col eq 4)),key.trans (Option.some.inj (col eq 11))⟩

theorem authenticatedFinish {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[29] σ) : Run ex i (cls (v σ "somepkR")) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,lt,made,eq⟩ := origin valid fire R[29].premises[0] (List.getElem_mem ..) 15 "PROCESS_FINISH_REQUEST_AUTH" rfl
  change ep ∈ [(R[27],R[27].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨κ,k,before,start,pk,key⟩ := authenticatedRequest valid made
  exact ⟨κ,k,Nat.lt_trans before lt,start,pk.trans (Option.some.inj (col eq 4)),key.trans (Option.some.inj (col eq 11))⟩

theorem keyProtected {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i j σ oid ltk pk} (accept : Execution.Fired T ex i R[17] σ) (honest : ex.trace.actionOccursAt (row "Honest" [oid,ltk,pk]) j)
    (used : cls (v σ "somepkR") = pk) : Protected ex (R[17].conclusions[0].args[11].inst σ) := by
  obtain ⟨n,secret,key⟩ := PeerCredentials.honestKey adm.1 honest
  rw [secret] at honest
  obtain ⟨τ,k,_,sent,_,signed⟩ := ResponseSignatures.validatedTranscript valid adm accept honest key used
  have remote := initiatorSeesShare valid accept sent signed
  obtain ⟨ep,he,ρ,l,_,start,eq⟩ := origin valid accept R[17].premises[0] (List.getElem_mem ..) 15 "WAIT_KEY_RESP" rfl
  change ep ∈ [(R[15],R[15].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have localKey : cls (fresh ρ "newPrivKey") = cls (fresh σ "privKey") := Option.some.inj (col eq 9)
  apply derived (x := fresh σ "privKey") (y := v σ "respPublicKey")
  · rw [← localKey]
    exact observed start _ (Or.inl ⟨rfl,rfl⟩)
  · rw [remote]
    change DHObservation.power DHObservation.publicName (view ex (cls (fresh τ "respPrivKey"))) = _
    rw [observed sent _ (Or.inr ⟨rfl,rfl⟩)]

end spdm_kex.InitiatorSecret
