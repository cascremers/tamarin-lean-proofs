import External._5g_eap_tls.pk_ausf_source.FinishedMessages
import External._5g_eap_tls.pk_ausf_source.AuthenticatedHandset

namespace «5G_EAP_TLS».HandsetFinished
open Tamarin.Semantics ConstructorOccurrence «5G_EAP_TLS».SubscriberRequest «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin «5G_EAP_TLS».ClientHandshakeSignature «5G_EAP_TLS».HandshakeEnrollment
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem hashInj {x y : M} (h : cls (digest x) = cls (digest y)) : cls x = cls y :=
  Option.some.inj (col (application_fields "hash" [x] [y] (FinishedMessages.sound _ (by decide) _) h) 0)

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
/-- The handset accepts the transcript and subscriber of an earlier AUSF step
unless its chosen peer's private key has already been disclosed. -/
theorem source (adm : T.IsAdmissibleTrace ex.trace) {i0 σ0} (f0 : Execution.Fired T ex i0 R[26] σ0) :
    (∃ j τ, j < i0 ∧ Execution.Fired T ex j R[24] τ ∧
      cls (v τ "idAUSF") = cls (v σ0 "idAUSF") ∧ cls (v τ "supi") = cls (v σ0 "supi") ∧
      cls (prf (v τ "Rue1") (v τ "Rprekey") (v τ "Rausf")) = cls (v σ0 "Ksession")) ∨
    AuthenticatedHandset.RevealBefore ex (v σ0 "idAUSF") i0 := by
  classical
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  let C : Prekey.Context ex := ⟨valid,i1,σ1,f1⟩
  have peer : cls C.peer = cls (v σ0 "idAUSF") := Option.some.inj (col a1 3)
  by_cases hidden : C.HiddenUntil i0
  · have session : cls (prf (v σ1 "Rue1") (fresh σ1 "Rprekey") (v σ1 "Rausf")) = cls (v σ0 "Ksession") :=
      Option.some.inj (col a1 14)
    have secret : C.term (v σ0 "Ksession") = .secret := by
      change C.view (cls (v σ0 "Ksession")) = _
      rw [← session]
      exact C.sessionSecret rfl
    obtain ⟨j,τ,lt,server,fields⟩ := FinishedMessages.serverFinished C adm f0 hidden secret
    have received : cls (serverTranscript.inst τ) = cls (v σ0 "Handshake_UE") :=
      (parts (hashInj (Option.some.inj (col fields 2)))).1
    have transcript : cls (clientTranscript.inst σ1) = cls (serverTranscript.inst τ) :=
      (Option.some.inj (col a1 15)).trans received.symm
    have matched : Match τ σ1 := ⟨transcript,(parts (parts (parts (parts (parts transcript).2).2).1).2).1⟩
    obtain ⟨k,ρ,registered,id,sub⟩ := serverRecord valid server
    obtain ⟨l,π,enroll,id',sub',_⟩ := handsetRecord valid f1
    have same := sameSubscriber valid adm enroll registered (id'.trans (matched.client.trans id.symm))
    exact Or.inl ⟨j,τ,lt,server,matched.server.symm.trans peer,sub.symm.trans
      (same.symm.trans (sub'.trans (Option.some.inj (col a1 6)))),Option.some.inj (col fields 0)⟩
  · simp only [Prekey.Context.HiddenUntil,Classical.not_forall,Classical.not_imp,Classical.not_not] at hidden
    obtain ⟨k,lt,leak⟩ := hidden
    have eq : cls (pair (lit "UE") C.peer) = cls (pair (lit "UE") (v σ0 "idAUSF")) := pairClassCong rfl peer
    rw [eq] at leak
    exact Or.inr ⟨k,lt,leak⟩

end «5G_EAP_TLS».HandsetFinished
