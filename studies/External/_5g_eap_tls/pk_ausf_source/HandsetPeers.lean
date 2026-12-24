import External._5g_eap_tls.pk_ausf_source.HandsetFinished
import External._5g_eap_tls.pk_ausf_source.UdmAgreement

namespace «5G_EAP_TLS».HandsetPeers
open Tamarin.Semantics TupleTags «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin «5G_EAP_TLS».SubscriberRequest
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem serverStart {i0 σ0} (f0 : Execution.Fired T ex i0 R[24] σ0) :
    ∃ j τ, j < i0 ∧ Execution.Fired T ex j R[16] τ ∧
      cls (v τ "idAUSF") = cls (v σ0 "idAUSF") ∧ cls (v τ "supi") = cls (v σ0 "supi") ∧
      cls (v τ "idSN") = cls (v σ0 "idSN") := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨ep,he,σ2,i2,lt2,f2,eq2⟩ := f1.origin valid R[20].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[16],R[16].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a2 := congrArg (fun f : GFact FV PV E => f.args) eq2
  exact ⟨i2,σ2,by omega,f2,(Option.some.inj (col a2 1)).trans (Option.some.inj (col a1 1)),
    (Option.some.inj (col a2 8)).trans (Option.some.inj (col a1 9)),
    (parts (parts (Option.some.inj (col a2 6))).2).2.trans ((parts (parts (Option.some.inj (col a1 7))).2).2)⟩

include valid in
theorem homeResponse {i σ} (recv : Execution.Fired T ex i R[16] σ) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[15] τ ∧
      cls (v τ "supi") = cls (v σ "supi") ∧ cls (v τ "idUDM") = cls (v σ "idUDM") := by
  let tag : Tag := ⟨3,[.left],"agresp"⟩
  obtain ⟨ep,he,τ,j,lt,send,args⟩ := sessionTransmission valid recv R[16].premises[1] (List.getElem_mem ..) rfl
    [tag] (by
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      change some (field [.left] (cls (pair (lit "agresp") (pair (v σ "idUE") (pair (v σ "supi") (lit "Use_EAP_TLS")))))) = _
      simp [tag,field,fstPair,lit,PubConst.const])
  change ep ∈ [(R[15],R[15].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨j,τ,lt,send,(parts (parts (parts (Option.some.inj (col args 3))).2).2).1,Option.some.inj (col args 1)⟩

include valid in
theorem handsetEnrollment {i0 σ0} (f0 : Execution.Fired T ex i0 R[26] σ0) :
    ∃ j τ, Execution.Fired T ex j R[11] τ ∧ cls (fresh τ "supi") = cls (v σ0 "supi") ∧
      cls (UdmAgreement.party τ) = cls (v σ0 "idUDM") := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨ep,he,σ2,i2,lt2,f2,eq2⟩ := f1.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[18],R[18].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a2 := congrArg (fun f : GFact FV PV E => f.args) eq2
  obtain ⟨ep,he,σ3,i3,lt3,f3,eq3⟩ := f2.origin valid R[18].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[12],R[12].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a3 := congrArg (fun f : GFact FV PV E => f.args) eq3
  obtain ⟨j,τ,enrolled,sub,home⟩ := handset valid f3
  exact ⟨j,τ,enrolled,sub.trans ((Option.some.inj (col a3 5)).trans
    ((Option.some.inj (col a2 5)).trans (Option.some.inj (col a1 6)))),
    home.trans ((Option.some.inj (col a3 2)).trans ((Option.some.inj (col a2 2)).trans (Option.some.inj (col a1 2))))⟩

abbrev Starts (ex : Exe) (rule : Rule) (field : String) (sub id : Q) :=
  ∃ j τ, Execution.Fired T ex j rule τ ∧ cls (v τ "supi") = sub ∧ cls (v τ field) = id

include valid in
theorem starts (adm : T.IsAdmissibleTrace ex.trace) {i σ} (recv : Execution.Fired T ex i R[26] σ) :
    (Starts ex R[16] "idAUSF" (cls (v σ "supi")) (cls (v σ "idAUSF")) ∧
     Starts ex R[15] "idUDM" (cls (v σ "supi")) (cls (v σ "idUDM"))) ∨
    AuthenticatedHandset.RevealBefore ex (v σ "idAUSF") i := by
  rcases HandsetFinished.source valid adm recv with ⟨j,τ,_,server,peer,sub,_⟩ | leak
  · obtain ⟨k,ρ,_,start,au,sub',_⟩ := serverStart valid server
    obtain ⟨l,π,_,reply,sub'',_⟩ := homeResponse valid start
    have common := sub''.trans (sub'.trans sub)
    obtain ⟨_,a,enrollA,sa,ha⟩ := enrollment valid reply
    obtain ⟨_,b,enrollB,sb,hb⟩ := handsetEnrollment valid recv
    have home := UdmAgreement.sameHome valid adm enrollA enrollB (sa.trans (common.trans sb.symm))
    exact Or.inl ⟨⟨k,ρ,start,sub'.trans sub,au.trans peer⟩,⟨l,π,reply,common,ha.symm.trans (home.trans hb)⟩⟩
  · exact Or.inr leak

end «5G_EAP_TLS».HandsetPeers
