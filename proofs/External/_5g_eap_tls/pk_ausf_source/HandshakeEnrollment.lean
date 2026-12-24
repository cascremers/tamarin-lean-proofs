import External._5g_eap_tls.pk_ausf_source.HandshakeCertificate
import External._5g_eap_tls.pk_ausf_source.HandsetSigningKey
import TamarinDyLean.ProtocolProofs.FreshDetermines

namespace «5G_EAP_TLS».HandshakeEnrollment
open Tamarin.Semantics GroundExecution TupleTags «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin «5G_EAP_TLS».SubscriberRequest «5G_EAP_TLS».CertificateIssuer
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
/-- The handset keeps its enrolled identity, subscriber identifier and signing key together. -/
theorem handsetRecord {i0 σ0} (f0 : Execution.Fired T ex i0 R[22] σ0) :
    ∃ j τ, Execution.Fired T ex j R[4] τ ∧ cls (pub τ "idUE") = cls (v σ0 "idUE") ∧
      cls (fresh τ "supi") = cls (v σ0 "supi") ∧ cls (fresh τ "sk_UE") = cls (v σ0 "sk_UE") := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[18],R[18].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨ep,he,σ2,i2,lt2,f2,eq2⟩ := f1.origin valid R[18].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[12],R[12].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a2 := congrArg (fun f : GFact FV PV E => f.args) eq2
  obtain ⟨ep,he,σ3,i3,lt3,f3,eq3⟩ := f2.origin valid R[12].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[11],R[11].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have a3 := congrArg (fun f : GFact FV PV E => f.args) eq3
  obtain ⟨ep,he,σ4,i4,lt4,f4,eq4⟩ := f3.origin valid R[11].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[4],R[4].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a4 := congrArg (fun f : GFact FV PV E => f.args) eq4
  exact ⟨i4,σ4,f4,(Option.some.inj (col a4 0)).trans ((Option.some.inj (col a3 0)).trans ((Option.some.inj (col a2 1)).trans ((Option.some.inj (col a1 1))))),
    (Option.some.inj (col a4 1)).trans ((Option.some.inj (col a3 1)).trans ((Option.some.inj (col a2 5)).trans ((Option.some.inj (col a1 5))))),
    (Option.some.inj (col a4 2)).trans ((Option.some.inj (col a3 2)).trans ((Option.some.inj (col a2 6)).trans ((Option.some.inj (col a1 6)))))⟩

include valid in
/-- The AUSF learns the subscriber's record from the UDM's protected authentication response. -/
theorem serverRecord {i0 σ0} (f0 : Execution.Fired T ex i0 R[24] σ0) :
    ∃ j τ, Execution.Fired T ex j R[4] τ ∧ cls (pub τ "idUE") = cls (v σ0 "idUE") ∧
      cls (fresh τ "supi") = cls (v σ0 "supi") := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[20],R[20].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  obtain ⟨ep,he,σ2,i2,lt2,f2,eq2⟩ := f1.origin valid R[20].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[16],R[16].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a2 := congrArg (fun f : GFact FV PV E => f.args) eq2
  let tag : Tag := ⟨3,[.left],"agresp"⟩
  obtain ⟨ep,he,σ3,i3,_,f3,a3⟩ := sessionTransmission valid f2 R[16].premises[1] (List.getElem_mem ..) rfl
    [tag] (by
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      change some (field [.left] (cls (pair (lit "agresp") (pair (v σ2 "idUE") (pair (v σ2 "supi") (lit "Use_EAP_TLS")))))) = _
      simp [tag,field,fstPair,lit,PubConst.const])
  change ep ∈ [(R[15],R[15].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have payload := (parts (Option.some.inj (col a3 3))).2
  obtain ⟨ep,he,σ4,i4,lt4,f4,eq4⟩ := f3.origin valid R[15].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[11],R[11].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a4 := congrArg (fun f : GFact FV PV E => f.args) eq4
  obtain ⟨ep,he,σ5,i5,lt5,f5,eq5⟩ := f4.origin valid R[11].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[4],R[4].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a5 := congrArg (fun f : GFact FV PV E => f.args) eq5
  exact ⟨i5,σ5,f5,(Option.some.inj (col a5 0)).trans ((Option.some.inj (col a4 0))) |>.trans ((parts payload).1.trans ((Option.some.inj (col a2 7)).trans ((Option.some.inj (col a1 8))))),
    (Option.some.inj (col a5 1)).trans ((Option.some.inj (col a4 2))) |>.trans ((parts (parts payload).2).1.trans ((Option.some.inj (col a2 8)).trans ((Option.some.inj (col a1 9)))))⟩

include valid in
theorem sameSubscriber (adm : T.IsAdmissibleTrace ex.trace) {i j σ τ}
    (first : Execution.Fired T ex i R[4] σ) (second : Execution.Fired T ex j R[4] τ)
    (id : cls (pub σ "idUE") = cls (pub τ "idUE")) : cls (fresh σ "supi") = cls (fresh τ "supi") := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have law := adm.2 «5G_EAP_TLS».UE_Init_once.deep (List.getElem_mem (l := T.restrictions) (n := 7) (by decide)) θ b.sorted
  have one := (first.firingAt valid).action R[4].actions[0] (List.getElem_mem ..)
  have two := (second.firingAt valid).action R[4].actions[0] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "UE_Init" [cls (pub σ "idUE"),cls (fresh σ "supi")]) _ at one
  change ex.trace.actionOccursAt (row "UE_Init" [cls (pub τ "idUE"),cls (fresh τ "supi")]) _ at two
  rw [id] at one
  have time := law _ (T.built_term (by intro h; contradiction) second.sorted (.var ⟨"idUE",.pub⟩) (by decide))
    _ (T.built_term (by intro h; contradiction) first.sorted (.var ⟨"supi",.fresh⟩) (by decide))
    _ (T.built_term (by intro h; contradiction) second.sorted (.var ⟨"supi",.fresh⟩) (by decide)) _ _ ⟨one,two⟩
  change ((i+1 : Nat) : Rat) = ((j+1 : Nat) : Rat) at time
  rw [time] at one
  have eq := Theory.sameTimeAction adm.1 "UE_Init" (by decide +kernel) rfl rfl one two
  exact Option.some.inj (col (congrArg (fun f : GFact FV PV E => f.args) eq) 1)

end «5G_EAP_TLS».HandshakeEnrollment
