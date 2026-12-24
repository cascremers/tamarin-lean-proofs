import External._5g_eap_tls.pk_ausf_source.PrekeySecrecy
import External._5g_eap_tls.pk_ausf_source.AuthenticatedHandset

namespace «5G_EAP_TLS».SessionKeyProtection
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin «5G_EAP_TLS».SubscriberRequest
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Revealed (ex : Exe) (sub : Q) : Prop :=
  ∃ x : M, x.Built T.sig ∧ cls x = sub ∧ ∃ t, ex.trace.actionOccursAt (row "Reveal" [cls (pair (lit "UE") x)]) t

def Protected (ex : Exe) (au sub key : Q) : Prop :=
  (∃ C : Prekey.Context ex, cls C.peer = au ∧ C.view key = .secret) ∨ Revealed ex sub

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem handset {i0 σ0} (f0 : Execution.Fired T ex i0 R[30] σ0) :
    Protected ex (cls (v σ0 "idAUSF")) (cls (v σ0 "supi")) (cls (kdf (v σ0 "Ksession") (v σ0 "idSN"))) := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[30].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[26],R[26].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨ep,he,σ2,i2,lt2,f2,eq2⟩ := f1.origin valid R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a2 := congrArg (fun f : GFact FV PV E => f.args) eq2
  let C : Prekey.Context ex := ⟨valid,i2,σ2,f2⟩
  have session : cls (prf (v σ2 "Rue1") (fresh σ2 "Rprekey") (v σ2 "Rausf")) = cls (v σ0 "Ksession") :=
    (Option.some.inj (col a2 14)).trans (Option.some.inj (col a1 14))
  refine Or.inl ⟨C,(Option.some.inj (col a2 3)).trans (Option.some.inj (col a1 3)),C.derivedSecret ?_⟩
  change C.view (cls (v σ0 "Ksession")) = _
  rw [← session]
  exact C.sessionSecret rfl

include valid in
theorem handsetConfirmed {i0 σ0} (f0 : Execution.Fired T ex i0 R[35] σ0) :
    Protected ex (cls (v σ0 "idAUSF")) (cls (v σ0 "supi")) (cls (v σ0 "Kseaf")) := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[35].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[30],R[30].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨C,id,secret⟩ | leak := handset valid f1
  · have key : cls (kdf (v σ1 "Ksession") (v σ1 "idSN")) = cls (v σ0 "Kseaf") := Option.some.inj (col a1 17)
    rw [← key]
    exact Or.inl ⟨C,id.trans (Option.some.inj (col a1 3)),secret⟩
  · have sub : cls (v σ1 "supi") = cls (v σ0 "supi") := Option.some.inj (col a1 6)
    exact Or.inr (sub ▸ leak)

include valid in
theorem server (adm : T.IsAdmissibleTrace ex.trace) {i0 σ0} (f0 : Execution.Fired T ex i0 R[28] σ0) :
    Protected ex (cls (v σ0 "idAUSF")) (cls (v σ0 "supi")) (cls (kdf (v σ0 "Ksession") (v σ0 "idSN"))) := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  rcases AuthenticatedHandset.source valid adm f1 with ⟨k,τ,_,origin,matched,_⟩ | ⟨k,_,leak⟩
  · let C : Prekey.Context ex := ⟨valid,k,τ,origin⟩
    refine Or.inl ⟨C,matched.server.trans (Option.some.inj (col a1 1)),C.derivedSecret ?_⟩
    have key : cls (prf (v σ1 "Rue1") (v σ1 "Rprekey") (v σ1 "Rausf")) = cls (v σ0 "Ksession") := Option.some.inj (col a1 13)
    change C.view (cls (v σ0 "Ksession")) = _
    rw [← key]
    exact C.sessionSecret matched.prekey.symm
  · exact Or.inr ⟨v σ1 "supi",f1.sorted ⟨"supi",.msg⟩,Option.some.inj (col a1 9),_,leak⟩

include valid in
theorem serverConfirmed (adm : T.IsAdmissibleTrace ex.trace) {i0 σ0} (f0 : Execution.Fired T ex i0 R[32] σ0) :
    Protected ex (cls (v σ0 "idAUSF")) (cls (v σ0 "supi")) (cls (v σ0 "Kseaf")) := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[32].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[28],R[28].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  have key : cls (kdf (v σ1 "Ksession") (v σ1 "idSN")) = cls (v σ0 "Kseaf") := Option.some.inj (col a1 14)
  have au : cls (v σ1 "idAUSF") = cls (v σ0 "idAUSF") := Option.some.inj (col a1 1)
  have sub : cls (v σ1 "supi") = cls (v σ0 "supi") := Option.some.inj (col a1 9)
  rw [← au,← sub,← key]
  exact server valid adm f1

include valid in
theorem network (adm : T.IsAdmissibleTrace ex.trace) {i σ} (recv : Execution.Fired T ex i R[29] σ) :
    Protected ex (cls (v σ "idAUSF")) (cls (v σ "supi")) (cls (v σ "Kseaf")) := by
  obtain ⟨ep,he,τ,j,_,send,args⟩ := sessionTransmission valid recv R[29].premises[1] (List.getElem_mem ..) rfl
    [srcTag] (by
      intro tag member
      obtain rfl := List.mem_singleton.mp member
      exact (packet (id := v σ "idUE") (sub := v σ "supi") (key := v σ "Kseaf") rfl).1)
  change ep ∈ [(R[28],R[28].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have payload := (parts (parts (parts (parts (Option.some.inj (col args 3))).2).2).2)
  have au : cls (v τ "idAUSF") = cls (v σ "idAUSF") := Option.some.inj (col args 1)
  have key : cls (kdf (v τ "Ksession") (v τ "idSN")) = cls (v σ "Kseaf") := payload.2
  have sub : cls (v τ "supi") = cls (v σ "supi") := payload.1
  rw [← au,← sub,← key]
  exact server valid adm send

include valid in
theorem networkConfirmed (adm : T.IsAdmissibleTrace ex.trace) {i0 σ0} (f0 : Execution.Fired T ex i0 R[34] σ0) :
    Protected ex (cls (v σ0 "idAUSF")) (cls (v σ0 "supi")) (cls (v σ0 "Kseaf")) := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[34].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[31],R[31].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨ep,he,σ2,i2,lt2,f2,eq2⟩ := f1.origin valid R[31].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[29],R[29].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a2 := congrArg (fun f : GFact FV PV E => f.args) eq2
  have au : cls (v σ2 "idAUSF") = cls (v σ0 "idAUSF") := (Option.some.inj (col a2 4)).trans (Option.some.inj (col a1 4))
  have sub : cls (v σ2 "supi") = cls (v σ0 "supi") := (Option.some.inj (col a2 11)).trans (Option.some.inj (col a1 11))
  have key : cls (v σ2 "Kseaf") = cls (v σ0 "Kseaf") := (Option.some.inj (col a2 12)).trans (Option.some.inj (col a1 12))
  rw [← au,← sub,← key]
  exact network valid adm f2

theorem reveal (adm : T.IsAdmissibleTrace ex.trace) {au sub x : M} {t u}
    (protection : Protected ex (cls au) (cls sub) (cls x)) (knowledge : ex.trace.actionOccursAt (row "K" [cls x]) u)
    (honestAu : ex.trace.actionOccursAt (row "Honest" [cls au]) t)
    (honestSub : ex.trace.actionOccursAt (row "Honest" [cls sub]) t) :
    ∃ c : M, c.Built T.sig ∧ ∃ j, ex.trace.actionOccursAt (row "Reveal" [cls (pair (lit "UE") c)]) j ∧
      ex.trace.actionOccursAt (row "Honest" [cls c]) t := by
  rcases protection with ⟨C,id,secret⟩ | ⟨c,built,eq,j,leak⟩
  · obtain ⟨k,leak⟩ := C.revealOfKnowledge adm secret knowledge
    exact ⟨C.peer,C.issued.sorted ⟨"idAUSF",.msg⟩,_,leak,id ▸ honestAu⟩
  · exact ⟨c,built,j,leak,eq ▸ honestSub⟩

end «5G_EAP_TLS».SessionKeyProtection
