import External._5g_eap_tls.pk_ausf_source.CertificateIssuer
import External._5g_eap_tls.pk_ausf_source.SessionKeyOrigin

namespace «5G_EAP_TLS».HandshakeCertificate
open Tamarin.Semantics GroundExecution TupleTags «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin «5G_EAP_TLS».CertificateIssuer
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
private theorem trustedRoot {i0 σ0} (f0 : Execution.Fired T ex i0 R[22] σ0) :
    ∃ j τ, Execution.Fired T ex j R[3] τ ∧ cls (pk (InfrastructureKeys.key .ca τ)) = cls (v σ0 "pk_CA") := by
  obtain ⟨ep,he,σ1,i1,_,f1,eq1⟩ := f0.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[18],R[18].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := Option.some.inj (col (congrArg (fun f : GFact FV PV E => f.args) eq1) 3)
  obtain ⟨ep,he,σ2,i2,_,f2,eq2⟩ := f1.origin valid R[18].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[12],R[12].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a2 := Option.some.inj (col (congrArg (fun f : GFact FV PV E => f.args) eq2) 3)
  obtain ⟨ep,he,σ3,i3,_,f3,eq3⟩ := f2.origin valid R[12].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[11],R[11].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have a3 := Option.some.inj (col (congrArg (fun f : GFact FV PV E => f.args) eq3) 3)
  obtain ⟨ep,he,σ4,i4,_,f4,eq4⟩ := f3.origin valid R[11].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[4],R[4].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a4 := Option.some.inj (col (congrArg (fun f : GFact FV PV E => f.args) eq4) 4)
  obtain ⟨ep,he,σ5,i5,_,f5,eq5⟩ := f4.origin valid R[4].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[3],R[3].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have a5 := Option.some.inj (col (congrArg (fun f : GFact FV PV E => f.args) eq5) 0)
  exact ⟨i5,σ5,f5,(parts (parts a5).2).1.trans (a4.trans (a3.trans (a2.trans a1)))⟩

abbrev certLabel : Tag := ⟨3,[.left],"certReq"⟩
abbrev RegisteredPeer (rule : Rule) (agent secret : String) (ex : Exe) (id publicKey : Q) :=
  ∃ k τ, Execution.Fired T ex k rule τ ∧ cls (pub τ agent) = id ∧ cls (pk (τ ⟨secret,.fresh⟩)) = publicKey

include valid in
theorem registeredOwner {k τ} (issue : Execution.Fired T ex k R[6] τ) {id publicKey}
    (who : cls (pub τ "A") = id) (key : cls (v τ "pk_A") = publicKey) :
    RegisteredPeer R[4] "idUE" "sk_UE" ex id publicKey ∨ RegisteredPeer R[5] "idAUSF" "sk_AUSF" ex id publicKey := by
  obtain ⟨ep,he,ρ,j,_,registered,args⟩ := sessionTransmission valid issue R[6].premises[0] (List.getElem_mem ..) rfl
    [certLabel] (by
      intro tag member
      obtain rfl := List.mem_singleton.mp member
      change some (field [.left] (cls (pair (lit "certReq") (pair (pub τ "A") (v τ "pk_A"))))) = some (cls (lit "certReq"))
      simp [field,fstPair])
  change ep ∈ [(R[4],R[4].conclusions[2]),(R[5],R[5].conclusions[2])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have eq := Option.some.inj (col args 3)
    exact Or.inl ⟨j,ρ,registered,(Option.some.inj (col args 1)).trans who,(parts (parts eq).2).2.trans key⟩
  · have eq := Option.some.inj (col args 3)
    exact Or.inr ⟨j,ρ,registered,(Option.some.inj (col args 1)).trans who,(parts (parts eq).2).2.trans key⟩

include valid in
/-- The handset encrypts its prekey to a key issued for the received agent name.
The model's CA issues certificates to two sorts of registered agents. -/
theorem peerKey (adm : T.IsAdmissibleTrace ex.trace) {i σ} (recv : Execution.Fired T ex i R[22] σ) :
    RegisteredPeer R[4] "idUE" "sk_UE" ex (cls (v σ "idAUSF")) (cls (v σ "pk_AUSF")) ∨
    RegisteredPeer R[5] "idAUSF" "sk_AUSF" ex (cls (v σ "idAUSF")) (cls (v σ "pk_AUSF")) := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have law := adm.2 «5G_EAP_TLS».Equality.deep (List.getElem_mem (l := T.restrictions) (n := 0) (by decide)) θ b.sorted
  have event := (recv.firingAt valid).action R[22].actions[0] (List.getElem_mem ..)
  have crypto := Msg.cls_eq_iff.mpr (law _ (T.built_term (by intro h; contradiction) recv.sorted R[22].actions[0].args[0] (by decide +kernel))
    _ (T.built_term (by intro h; contradiction) recv.sorted R[22].actions[0].args[1] (by decide +kernel)) _ event)
  obtain ⟨j,ρ,root,trust⟩ := trustedRoot valid recv
  let payload := body (v σ "idAUSF") (v σ "pk_AUSF") (v σ "idCA")
  change cls (.app "verify" [v σ "sign_AUSF",payload,v σ "pk_CA"]) = cls (.app "true" []) at crypto
  have success : cls (.app "verify" [v σ "sign_AUSF",payload,pk (InfrastructureKeys.key .ca ρ)]) = cls (.app "true" []) :=
    (TamarinDyLean.cls_app_congr "verify" [v σ "sign_AUSF",payload] [_] [_] (congrArg (fun k : Q => [k]) trust)).trans crypto
  obtain ⟨k,τ,_,issue,id,key,_⟩ := issued valid recv root R[22].premises[2] (List.getElem_mem ..)
    R[22].premises[2].args[0] (List.getElem_mem ..) ⟨"sign_AUSF",.msg⟩ (by decide +kernel)
    (v σ "idAUSF") (v σ "pk_AUSF") (v σ "idCA") success
  exact registeredOwner valid issue id key

end «5G_EAP_TLS».HandshakeCertificate
