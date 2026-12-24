import External._5g_eap_tls.pk_ausf_source.ClientHandshakeSignature

namespace «5G_EAP_TLS».AuthenticatedHandset
open Tamarin.Semantics GroundExecution TupleTags «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin «5G_EAP_TLS».SubscriberRequest «5G_EAP_TLS».CertificateIssuer «5G_EAP_TLS».ClientHandshakeSignature «5G_EAP_TLS».HandshakeEnrollment
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

abbrev RevealBefore (ex : Exe) (sub : M) (i : Nat) :=
  ∃ k, k < i ∧ ex.trace.actionOccursAt (row "Reveal" [cls (pair (lit "UE") sub)]) ((k+1 : Nat) : Rat)

include valid in
/-- The signer authenticated by the AUSF is the subscriber named in the UDM
response, unless that subscriber had already disclosed its handset signing key. -/
theorem source (adm : T.IsAdmissibleTrace ex.trace) {i σ} (recv : Execution.Fired T ex i R[24] σ) :
    (∃ j τ, j < i ∧ Execution.Fired T ex j R[22] τ ∧ Match σ τ ∧ cls (v τ "supi") = cls (v σ "supi")) ∨
    RevealBefore ex (v σ "supi") i := by
  obtain ⟨j,ρ,registered,id,sub⟩ := serverRecord valid recv
  rcases signedBy valid adm recv with ⟨k,τ,lt,send,h⟩ | ⟨k,τ,lt,sign,key⟩
  · obtain ⟨l,π,enroll,id',sub',_⟩ := handsetRecord valid send
    exact Or.inl ⟨k,τ,lt,send,h,sub'.symm.trans ((sameSubscriber valid adm enroll registered
      (id'.trans (h.client.trans id.symm))).trans sub)⟩
  · have inject {a b : M} (h : cls (pk a) = cls (pk b)) : cls a = cls b :=
      SignatureOccurrence.publicKey_injective (by decide +kernel : ∀ e ∈ E, e ∈ Exposure.equations) h
    rcases ServerCertificate.peerKey valid adm recv with ⟨u,π,owner,id',cert⟩ | ⟨u,π,owner,_,cert⟩
    · have sk := inject (key.trans cert.symm)
      obtain ⟨l,prior,reveal⟩ := HandsetSigningKey.revealBefore valid owner sign
        ClientHandshakeSignature.rules[49].premises[1] (List.getElem_mem ..) rfl (congrArg some sk)
      have subscriber := (sameSubscriber valid adm owner registered (id'.trans id.symm)).trans sub
      have payload : cls (pair (lit "UE") (fresh π "supi")) = cls (pair (lit "UE") (v σ "supi")) := pairClassCong rfl subscriber
      rw [payload] at reveal
      exact Or.inr ⟨l,by omega,reveal⟩
    · exact (InfrastructureKeys.privateAt valid .ausf owner sign ClientHandshakeSignature.rules[49].premises[1]
        (List.getElem_mem ..) rfl rfl (inject (key.trans cert.symm))).elim

end «5G_EAP_TLS».AuthenticatedHandset
