import External._5g_eap_tls.pk_ausf_source.ConfirmationEvents

namespace «5G_EAP_TLS».ConfirmationRunning
open Tamarin.Semantics «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin
open «5G_EAP_TLS».ConfirmationEvents (Flow Datum body label dataCong Compromised)
open «5G_EAP_TLS».ConfirmationPaths (stored)
open «5G_EAP_TLS».SessionKeyMatch (derived)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem key (adm : T.IsAdmissibleTrace ex.trace) (f : Flow) {i σ} (finish : Execution.Fired T ex i f.rule σ)
    (safe : ConfirmedPeers.Unrevealed ex σ) : ∃ j, j < i ∧ ex.trace.actionOccursAt
      (row "Running" [cls (v σ f.peerId),cls (v σ f.localId),cls (label f (body .key (stored σ)))]) ((j+1 : Nat) : Rat) := by
  cases f
  · obtain ⟨j,τ,lt,send,link⟩ := (ConfirmedPeers.handset valid adm finish safe).1
    refine ⟨j,lt,?_⟩
    change ex.trace.actionOccursAt (row "Running" [cls (v σ "idSN"),cls (v σ "supi"),cls (label .ueSeaf (body .key (stored σ)))]) _
    rw [← link.sn,← link.sub,← dataCong .ueSeaf .key link.key]
    exact (send.firingAt valid).action R[29].actions[8] (List.getElem_mem ..)
  · obtain ⟨j,τ,lt,send,link⟩ := (ConfirmedPeers.handset valid adm finish safe).2
    refine ⟨j,lt,?_⟩
    change ex.trace.actionOccursAt (row "Running" [cls (v σ "idAUSF"),cls (v σ "supi"),cls (label .ueAusf (body .key (stored σ)))]) _
    rw [← link.au,← link.sub,← dataCong .ueAusf .key link.key]
    exact (send.firingAt valid).action R[28].actions[4] (List.getElem_mem ..)
  · obtain ⟨j,τ,lt,send,link⟩ := ConfirmedPeers.network valid adm finish safe
    refine ⟨j,lt,?_⟩
    change ex.trace.actionOccursAt (row "Running" [cls (v σ "supi"),cls (v σ "idSN"),cls (label .seafUe (body .key (stored σ)))]) _
    rw [← link.sub,← link.sn,← dataCong .seafUe .key link.key]
    exact (send.firingAt valid).action R[30].actions[6] (List.getElem_mem ..)
  · obtain ⟨j,τ,lt,send,link⟩ := ConfirmedPeers.server valid adm finish safe
    refine ⟨j,lt,?_⟩
    change ex.trace.actionOccursAt (row "Running" [cls (v σ "supi"),cls (v σ "idAUSF"),cls (label .ausfUe (body .key (stored σ)))]) _
    rw [← link.sub,← link.au,← dataCong .ausfUe .key link.key]
    exact (send.firingAt valid).action R[30].actions[2] (List.getElem_mem ..)

include valid in
theorem weak (adm : T.IsAdmissibleTrace ex.trace) (f : Flow) {a b x : M} {t}
    (seen : ex.trace.actionOccursAt (row "CommitConf" [cls a,cls b,cls (label f x)]) t) :
    (∃ z : M, z.Built T.sig ∧ ∃ u, ex.trace.actionOccursAt (row "Running" [cls b,cls a,cls (label f z)]) u) ∨ Compromised ex t := by
  classical
  by_cases leak : Compromised ex t
  · exact Or.inr leak
  obtain ⟨i,σ,finish,rfl,loc,peer,_⟩ := ConfirmationEvents.capture valid f seen
  obtain ⟨j,lt,run⟩ := key valid adm f finish (ConfirmationEvents.quiet valid f finish leak)
  rw [peer,loc] at run
  exact Or.inl ⟨body .key (stored σ),T.built_term (by intro h; contradiction) finish.sorted
    (.app "pair" [.pub "Kseaf",.var ⟨"Kseaf",.msg⟩]) (by decide),_,run⟩

abbrev direction : Bool → Flow | false => .ueAusf | true => .ausfUe

include valid in
theorem networkId (adm : T.IsAdmissibleTrace ex.trace) (reverse : Bool) {a b x : M} {t}
    (seen : ex.trace.actionOccursAt (row "CommitConf" [cls a,cls b,cls (label (direction reverse) (body .network x))]) t) :
    (∃ u, ex.trace.actionOccursAt (row "Running" [cls b,cls a,cls (label (direction reverse) (body .network x))]) u) ∨ Compromised ex t := by
  classical
  by_cases leak : Compromised ex t
  · exact Or.inr leak
  obtain ⟨i,σ,finish,rfl,loc,peer,net⟩ := ConfirmationEvents.captureDatum valid (direction reverse) .network seen
  have safe := ConfirmationEvents.quiet valid (direction reverse) finish leak
  apply Or.inl
  cases reverse
  · obtain ⟨_,τ,_,send,link⟩ := (ConfirmedPeers.handset valid adm finish safe).2
    obtain ⟨_,ρ,_,signed,_,au,sub,sn⟩ := SessionKeyMatch.serverState valid send
    obtain ⟨j,π,_,start,au',sub',sn'⟩ := HandsetPeers.serverStart valid signed
    rw [← (au'.trans (au.trans (link.au.trans peer))),← (sub'.trans (sub.trans (link.sub.trans loc))),
      ← dataCong .ueAusf .network (sn'.trans (sn.trans (link.sn.trans net)))]
    exact ⟨_,(start.firingAt valid).action R[16].actions[3] (List.getElem_mem ..)⟩
  · obtain ⟨j,τ,_,origin,link⟩ := ConfirmedPeers.server valid adm finish safe
    rw [← (link.sub.trans peer),← (link.au.trans loc),← dataCong .ausfUe .network (link.sn.trans net)]
    exact ⟨_,(origin.firingAt valid).action R[30].actions[1] (List.getElem_mem ..)⟩

end «5G_EAP_TLS».ConfirmationRunning
