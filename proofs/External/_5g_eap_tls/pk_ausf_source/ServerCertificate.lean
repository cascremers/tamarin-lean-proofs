import External._5g_eap_tls.pk_ausf_source.HandshakeCertificate

namespace «5G_EAP_TLS».ServerCertificate
open Tamarin.Semantics GroundExecution TupleTags «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin «5G_EAP_TLS».CertificateIssuer «5G_EAP_TLS».HandshakeCertificate
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
private theorem trustedRoot {i0 σ0} (f0 : Execution.Fired T ex i0 R[24] σ0) :
    ∃ j τ, Execution.Fired T ex j R[3] τ ∧ cls (pk (InfrastructureKeys.key .ca τ)) = cls (v σ0 "pk_CA") := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨ep,he,σ2,i2,lt2,f2,eq2⟩ := f1.origin valid R[20].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[16],R[16].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a2 := congrArg (fun f : GFact FV PV E => f.args) eq2
  obtain ⟨ep,he,σ3,i3,lt3,f3,eq3⟩ := f2.origin valid R[16].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[14],R[14].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a3 := congrArg (fun f : GFact FV PV E => f.args) eq3
  obtain ⟨ep,he,σ4,i4,lt4,f4,eq4⟩ := f3.origin valid R[14].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[10],R[10].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a4 := congrArg (fun f : GFact FV PV E => f.args) eq4
  obtain ⟨ep,he,σ5,i5,lt5,f5,eq5⟩ := f4.origin valid R[10].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[9],R[9].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a5 := congrArg (fun f : GFact FV PV E => f.args) eq5
  obtain ⟨ep,he,σ6,i6,lt6,f6,eq6⟩ := f5.origin valid R[9].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[5],R[5].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a6 := congrArg (fun f : GFact FV PV E => f.args) eq6
  obtain ⟨ep,he,σ7,i7,lt7,f7,eq7⟩ := f6.origin valid R[5].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[3],R[3].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have a7 := congrArg (fun f : GFact FV PV E => f.args) eq7
  exact ⟨i7,σ7,f7,(parts (parts (Option.some.inj (col a7 0))).2).1.trans
    ((Option.some.inj (col a6 3)).trans ((Option.some.inj (col a5 1)).trans
    ((Option.some.inj (col a4 1)).trans ((Option.some.inj (col a3 3)).trans
    ((Option.some.inj (col a2 3)).trans (Option.some.inj (col a1 3)))))))⟩

include valid in
/-- The certificate presented at the AUSF names an agent whose key the model's CA issued. -/
theorem peerKey (adm : T.IsAdmissibleTrace ex.trace) {i σ} (recv : Execution.Fired T ex i R[24] σ) :
    RegisteredPeer R[4] "idUE" "sk_UE" ex (cls (v σ "idUE")) (cls (v σ "pk_UE")) ∨
    RegisteredPeer R[5] "idAUSF" "sk_AUSF" ex (cls (v σ "idUE")) (cls (v σ "pk_UE")) := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have law := adm.2 «5G_EAP_TLS».Equality.deep (List.getElem_mem (l := T.restrictions) (n := 0) (by decide)) θ b.sorted
  have event := (recv.firingAt valid).action R[24].actions[1] (List.getElem_mem ..)
  have crypto := Msg.cls_eq_iff.mpr (law _ (T.built_term (by intro h; contradiction) recv.sorted R[24].actions[1].args[0] (by decide +kernel))
    _ (T.built_term (by intro h; contradiction) recv.sorted R[24].actions[1].args[1] (by decide +kernel)) _ event)
  obtain ⟨j,ρ,root,trust⟩ := trustedRoot valid recv
  let payload := body (v σ "idUE") (v σ "pk_UE") (v σ "idCA")
  change cls (.app "verify" [v σ "sign_UE",payload,v σ "pk_CA"]) = cls (.app "true" []) at crypto
  have success : cls (.app "verify" [v σ "sign_UE",payload,pk (InfrastructureKeys.key .ca ρ)]) = cls (.app "true" []) :=
    (TamarinDyLean.cls_app_congr "verify" [v σ "sign_UE",payload] [_] [_] (congrArg (fun k : Q => [k]) trust)).trans crypto
  obtain ⟨k,τ,_,issue,id,key,_⟩ := issued valid recv root R[24].premises[1] (List.getElem_mem ..)
    R[24].premises[1].args[3] (List.getElem_mem ..) ⟨"sign_UE",.msg⟩ (by decide +kernel)
    (v σ "idUE") (v σ "pk_UE") (v σ "idCA") success
  exact registeredOwner valid issue id key

end «5G_EAP_TLS».ServerCertificate
