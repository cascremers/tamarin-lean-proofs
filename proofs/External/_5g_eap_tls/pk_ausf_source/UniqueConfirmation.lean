import External._5g_eap_tls.pk_ausf_source.ConfirmationRunning

namespace «5G_EAP_TLS».UniqueConfirmation
open Tamarin.Semantics «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin
open «5G_EAP_TLS».ConfirmationPaths (stored)
open «5G_EAP_TLS».SessionKeyMatch (derived handsetSession)
open «5G_EAP_TLS».ConfirmationEvents (Flow body label Compromised)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
/-- Each handset network key consumes the unique allocation of its prekey
through three successive linear handset states. -/
theorem handsetBudget (a b c sn : M) : LinearStages.Single ex "St_5_UE" (At 17 (cls (kdf (prf a b c) sn))) := by
  have allocated := LinearStages.fresh valid (by decide +kernel) (cls b)
  have started : LinearStages.Single ex "St_3_UE" (At 14 (cls (prf a b c))) := by
    apply LinearStages.transfer valid allocated
    intro ep he i σ fire hit
    change ep ∈ [(R[22],R[22].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have eq : cls (handsetSession σ) = cls (prf a b c) := Option.some.inj hit
    exact ⟨by decide,R[22].premises[1],List.getElem_mem ..,rfl,rfl,congrArg (fun x => [x]) (SessionKeyMatch.nonces eq).1⟩
  have received : LinearStages.Single ex "St_4_UE" (At 14 (cls (prf a b c))) := by
    apply LinearStages.transfer valid started
    intro ep he i σ fire hit
    change ep ∈ [(R[26],R[26].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide,R[26].premises[0],List.getElem_mem ..,rfl,rfl,hit⟩
  apply LinearStages.transfer valid received
  intro ep he i σ fire hit
  change ep ∈ [(R[30],R[30].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq : cls (derived σ) = cls (kdf (prf a b c) sn) := Option.some.inj hit
  exact ⟨by decide,R[30].premises[0],List.getElem_mem ..,rfl,rfl,congrArg some (SessionKeyMatch.keys eq).1⟩

include valid in
theorem handset {i j σ τ} (one : Execution.Fired T ex i R[35] σ) (two : Execution.Fired T ex j R[35] τ)
    (key : cls (stored τ) = cls (stored σ)) : j = i := by
  obtain ⟨_,ρ,_,sent,link⟩ := ConfirmationPaths.handset valid one
  obtain ⟨_,π,_,recv,k1,_,_⟩ := SessionKeyMatch.clientState valid sent
  obtain ⟨_,γ,_,_,k0,_,_⟩ := SessionKeyMatch.issued valid recv
  have matchKey := (kdfCong (k0.trans k1) (Eq.refl (cls (v ρ "idSN")))).trans link.key
  have single := handsetBudget valid (v γ "Rue1") (SubscriberRequest.fresh γ "Rprekey") (v γ "Rausf") (v ρ "idSN")
  exact LinearStages.unique single two one (p := R[35].premises[0]) (q := R[35].premises[0])
    (List.getElem_mem ..) (List.getElem_mem ..) rfl rfl rfl rfl (congrArg some (key.trans matchKey.symm)) (congrArg some matchKey.symm)

include valid in
theorem network {i j σ τ} (one : Execution.Fired T ex i R[31] σ) (two : Execution.Fired T ex j R[31] τ)
    (key : cls (stored τ) = cls (stored σ)) : j = i := by
  obtain ⟨_,π,_,recv,link⟩ := ConfirmationPaths.network valid one
  obtain ⟨_,ρ,_,sent,grant⟩ := ConfirmationPaths.grant valid recv
  obtain ⟨s,hs⟩ := schedule valid sent
  have matchKey := hs.trans (grant.key.trans link.key)
  exact LinearStages.unique (acceptedState valid s) two one (p := R[31].premises[0]) (q := R[31].premises[0])
    (List.getElem_mem ..) (List.getElem_mem ..) rfl rfl rfl rfl (congrArg some (key.trans matchKey.symm)) (congrArg some matchKey.symm)

include valid in
theorem server {i j σ τ} (one : Execution.Fired T ex i R[32] σ) (two : Execution.Fired T ex j R[32] τ)
    (key : cls (stored τ) = cls (stored σ)) : j = i := by
  obtain ⟨_,ρ,_,sent,link⟩ := ConfirmationPaths.server valid one
  obtain ⟨s,hs⟩ := schedule valid sent
  have matchKey := hs.trans link.key
  have single : LinearStages.Single ex "St_5_AUSF" (At 14 (cls s.key)) := by
    apply LinearStages.transfer valid (authState valid s)
    intro ep he k ρ fire hit
    change ep ∈ [(R[28],R[28].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have same : cls (derived ρ) = cls s.key := Option.some.inj hit
    exact ⟨by decide,R[28].premises[0],List.getElem_mem ..,rfl,rfl,congrArg some (SessionKeyMatch.keys same).1⟩
  exact LinearStages.unique single two one (p := R[32].premises[0]) (q := R[32].premises[0])
    (List.getElem_mem ..) (List.getElem_mem ..) rfl rfl rfl rfl (congrArg some (key.trans matchKey.symm)) (congrArg some matchKey.symm)

include valid in
theorem agreement (adm : T.IsAdmissibleTrace ex.trace) (f : Flow) {a b k : M} {t}
    (seen : ex.trace.actionOccursAt (row "CommitConf" [cls a,cls b,cls (label f (body .key k))]) t) :
    ((∃ u, ex.trace.actionOccursAt (row "Running" [cls b,cls a,cls (label f (body .key k))]) u ∧ u < t) ∧
     ∀ x y u, ex.trace.actionOccursAt (row "CommitConf" [cls x,cls y,cls (label f (body .key k))]) u → u = t) ∨ Compromised ex t := by
  classical
  by_cases leak : Compromised ex t
  · exact Or.inr leak
  apply Or.inl
  obtain ⟨i,σ,finish,rfl,loc,peer,key⟩ := ConfirmationEvents.captureDatum valid f .key seen
  obtain ⟨j,lt,run⟩ := ConfirmationRunning.key valid adm f finish (ConfirmationEvents.quiet valid f finish leak)
  have data := ConfirmationEvents.dataCong f .key key
  change cls (label f (body .key (stored σ))) = _ at data
  rw [peer,loc,data] at run
  refine ⟨⟨_,run,by exact_mod_cast Nat.add_lt_add_right lt 1⟩,?_⟩
  intro x y u event
  obtain ⟨l,τ,other,rfl,_,_,same⟩ := ConfirmationEvents.captureDatum valid f .key event
  have atStep : l = i := by
    cases f <;> first | exact handset valid finish other (same.trans key.symm) | exact network valid finish other (same.trans key.symm) | exact server valid finish other (same.trans key.symm)
  exact congrArg (fun n : Nat => ((n+1 : Nat) : Rat)) atStep

end «5G_EAP_TLS».UniqueConfirmation
