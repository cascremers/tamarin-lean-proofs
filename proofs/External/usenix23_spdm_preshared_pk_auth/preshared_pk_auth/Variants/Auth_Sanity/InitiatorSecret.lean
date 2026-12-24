import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.HandshakeNetwork
import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.StatePhases

namespace spdm_pk_auth.InitiatorSecret
open Tamarin.Semantics GroundExecution PeerCredentials SignedRecord HandshakeSecrets StatePhases

abbrev Run (ex : Exe) (bound : Nat) (pk secret : Q) :=
  ∃ τ j, j < bound ∧ Execution.Fired T ex j R[16] τ ∧ cls (v τ "somepkR") = pk ∧
    cls (R[16].conclusions[0].args[11].inst τ) = secret

theorem finishRequest {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[17] σ) : Run ex i (cls (.app "pk" [fresh σ "ltkR"])) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,lt,made,eq⟩ := origin valid fire R[17].premises[0] (List.getElem_mem ..) 15 "AFTER_KE" rfl
  change ep ∈ [(R[16],R[16].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨τ,j,lt,made,Option.some.inj (col eq 4),Option.some.inj (col eq 11)⟩

theorem authenticatedFinish {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i R[19] σ) : Run ex i (cls (.app "pk" [fresh σ "ltkR"])) (cls (v σ "handshake_secret")) := by
  obtain ⟨ep,he,τ,j,lt,made,eq⟩ := origin valid fire R[19].premises[0] (List.getElem_mem ..) 15 "PROCESS_FINISH_REQUEST_AUTH" rfl
  change ep ∈ [(R[17],R[17].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨κ,k,before,start,pk,key⟩ := finishRequest valid made
  exact ⟨κ,k,Nat.lt_trans before lt,start,pk.trans (Option.some.inj (col eq 4)),key.trans (Option.some.inj (col eq 11))⟩

theorem keyProtected {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i j σ oid ltk pk} (accept : Execution.Fired T ex i R[16] σ) (honest : ex.trace.actionOccursAt (row "Honest" [oid,ltk,pk]) j)
    (used : cls (v σ "somepkR") = pk) : Protected ex (R[16].conclusions[0].args[11].inst σ) := by
  obtain ⟨n,secret,key⟩ := PeerCredentials.honestKey adm.1 honest
  rw [secret] at honest
  obtain ⟨τ,k,_,sent,_,signed⟩ := ResponseSignatures.validatedTranscript valid adm accept honest key used
  have remote := initiatorSeesShare valid accept sent signed
  obtain ⟨ep,he,ρ,l,_,start,eq⟩ := origin valid accept R[16].premises[0] (List.getElem_mem ..) 15 "WAIT_KEY_RESP" rfl
  change ep ∈ [(R[14],R[14].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have localKey : cls (fresh ρ "newPrivKey") = cls (fresh σ "privKey") := Option.some.inj (col eq 9)
  apply derived (x := fresh σ "privKey") (y := v σ "respPublicKey")
  · rw [← localKey]
    exact observed start _ (Or.inl ⟨rfl,rfl⟩)
  · rw [remote]
    change DHObservation.power DHObservation.publicName (view ex (cls (fresh τ "respPrivKey"))) = _
    rw [observed sent _ (Or.inr ⟨rfl,rfl⟩)]


theorem hidden {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) {i σ} (fire : Execution.Fired T ex i R[19] σ) :
    Protected ex (v σ "handshake_secret") := by
  obtain ⟨τ,j,_,start,peer,chosen⟩ := authenticatedFinish valid fire
  obtain ⟨ep,hm,ρ,t,_,prior,eq⟩ := (fire.firingAt valid).origin R[19].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[3],R[3].conclusions[0])] at hm
  obtain rfl := List.mem_singleton.mp hm
  have publicEq : cls (.app "pk" [fresh ρ "ltk2"]) = cls (.app "pk" [fresh σ "ltkR"]) :=
    Option.some.inj (col eq 3)
  have honest := prior.action R[3].actions[5] (List.getElem_mem ..)
  have prot := keyProtected valid adm start (oid := cls (fresh ρ "oid2")) (ltk := cls (fresh ρ "ltk2"))
    (j := t) honest (peer.trans publicEq.symm)
  unfold Protected at *
  rw [← chosen]
  exact prot

end spdm_pk_auth.InitiatorSecret
