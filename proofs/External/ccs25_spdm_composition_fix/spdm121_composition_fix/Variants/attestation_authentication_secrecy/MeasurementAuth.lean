import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Signatures
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.CertOrigin

namespace composition_spdm_fix.Attestation
open Tamarin.Semantics GroundExecution Options Credential Signatures
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private theorem measurementEvent {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i oid key sig} (own : Owner ex oid key) (src : Source ex i key "Measurement_Signing" sig) :
    ∃ tid : Message, tid.Built T.sig ∧ ∃ peer : Message, peer.Built T.sig ∧ ∃ t,
      ex.trace.actionOccursAt (row "SendMeasurement" [cls tid,cls peer,oid,key,sig]) t := by
  obtain ⟨τ,j,_,keyEq,source⟩ := src
  rcases source with ⟨bad,_⟩ | ⟨_,fire,signedEq⟩ | ⟨bad,_⟩
  · contradiction
  · have owner := ownerOfLTK valid fire R[25].premises[2] (List.getElem_mem ..) rfl
    change Owner ex (cls (τ ⟨"oid",.fresh⟩)) (cls (τ ⟨"ltkR",.fresh⟩)) at owner
    rw [keyEq] at owner
    have oidEq := unique valid owner own
    refine ⟨τ ⟨"tid",.fresh⟩, ?_, τ ⟨"oidI",.fresh⟩, ?_, (j+1 : Nat), ?_⟩
    · obtain ⟨n,h⟩ := fire.sorted ⟨"tid",.fresh⟩
      exact h ▸ (Value.fresh n).built
    · obtain ⟨n,h⟩ := fire.sorted ⟨"oidI",.fresh⟩
      exact h ▸ (Value.fresh n).built
    · rw [← oidEq,← keyEq,← signedEq]
      exact (fire.firingAt valid).action R[25].actions[4] (List.getElem_mem ..)
  · contradiction


private theorem source28 {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (fire : Execution.Fired T ex i R[28] σ)
    {key : Message} (sec : Protected ex.trace (cls key))
    (pubEq : cls (σ ⟨"pkR",.msg⟩) = cls (.app "pk" [key])) :
    Source ex i (cls key) "Measurement_Signing" (cls (signed (σ ⟨"L1_transcript",.msg⟩) (σ ⟨"ltkR",.fresh⟩))) := by
  have crypto := eqEvent adm (fire.firingAt valid) R[28].actions[6] (List.getElem_mem ..)
    R[28].actions[6].args[0] R[28].actions[6].args[1] (by decide +kernel) (by decide +kernel) rfl
  have transcript := eqEvent adm (fire.firingAt valid) R[28].actions[7] (List.getElem_mem ..)
    R[28].actions[7].args[0] R[28].actions[7].args[1] (by decide +kernel) (by decide +kernel) rfl
  exact validInput valid fire R[28].premises[2] (List.getElem_mem ..) R[28].premises[2].args[0]
    (List.getElem_mem ..) ⟨"L1_transcript",.msg⟩ ⟨"ltkR",.fresh⟩ (by decide +kernel)
    _ key "Measurement_Signing" sec pubEq crypto transcript (fun a => hash_ne_union a _ _)

private theorem source26 {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ} (fire : Execution.Fired T ex i R[26] σ)
    {key : Message} (sec : Protected ex.trace (cls key))
    (pubEq : cls (σ ⟨"somepkR",.msg⟩) = cls (.app "pk" [key])) :
    Source ex i (cls key) "Measurement_Signing" (cls (signed (σ ⟨"L1_transcript",.msg⟩) (σ ⟨"ltkR",.fresh⟩))) := by
  have crypto := eqEvent adm (fire.firingAt valid) R[26].actions[7] (List.getElem_mem ..)
    R[26].actions[7].args[0] R[26].actions[7].args[1] (by decide +kernel) (by decide +kernel) rfl
  have transcript := eqEvent adm (fire.firingAt valid) R[26].actions[8] (List.getElem_mem ..)
    R[26].actions[8].args[0] R[26].actions[8].args[1] (by decide +kernel) (by decide +kernel) rfl
  exact validInput valid fire R[26].premises[1] (List.getElem_mem ..) R[26].premises[1].args[0]
    (List.getElem_mem ..) ⟨"L1_transcript",.msg⟩ ⟨"ltkR",.fresh⟩ (by decide +kernel)
    _ key "Measurement_Signing" sec pubEq crypto transcript (fun a => hash_ne_union a _ _)

theorem MeasurementAuthSharedPK.proof : composition_spdm_fix.MeasurementAuthSharedPK := by
  intro tr adm θ _ tid _ oidI _ oidR _ pk _ sig _ t seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[28],R[28].actions[4])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨key,built,owner,secure,pkEq⟩ := sharedKey valid fire R[28].premises[1] (List.getElem_mem ..) rfl
  have src := source28 adm valid fire secure pkEq
  obtain ⟨who,hw,peer,hp,u,send⟩ := measurementEvent valid owner src
  have fields := congrArg (fun f : GFact FV PV E => f.args) eq
  change [_,_,cls (σ ⟨"oidR",.fresh⟩),cls (σ ⟨"pkR",.msg⟩),cls (signed _ _)] =
    [cls tid,cls oidI,cls oidR,cls pk,cls sig] at fields
  simp only [List.cons.injEq,and_true] at fields
  obtain ⟨_,_,idEq,pubEq,sigEq⟩ := fields
  refine ⟨who,hw,key,built,peer,hp,u,?_,Msg.cls_eq_iff.mp (pkEq.symm.trans pubEq)⟩
  change ex.trace.actionOccursAt (row "SendMeasurement" [cls who,cls peer,cls oidR,cls key,cls sig]) u
  rw [← idEq,← sigEq]
  exact send

#tamarin_check_axioms MeasurementAuthSharedPK.proof


theorem MeasurementAuthCert.proof : composition_spdm_fix.MeasurementAuthCert := by
  intro tr adm θ _ tid _ oidI _ oidR _ key _ pk _ sig _ t n h
  obtain ⟨received,honest⟩ := h
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨owner,secure,pkEq⟩ := honestKey valid honest
  have publicEq : cls pk = cls (.app "pk" [key]) :=
    pkEq.trans (Msg.cls_app "pk" [key]).symm
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid received
  change ep ∈ [(R[26],R[26].actions[4]),(R[28],R[28].actions[3])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have pubEq := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) eq)
    change cls (σ ⟨"somepkR",.msg⟩) = cls pk at pubEq
    have src := source26 adm valid fire secure (pubEq.trans publicEq)
    obtain ⟨who,hw,peer,hp,u,send⟩ := measurementEvent valid owner src
    have sigEq := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
    change cls (signed (σ ⟨"L1_transcript",.msg⟩) (σ ⟨"ltkR",.fresh⟩)) = cls sig at sigEq
    refine ⟨who,hw,peer,hp,u,?_⟩
    change ex.trace.actionOccursAt (row "SendMeasurement" [cls who,cls peer,cls oidR,cls key,cls sig]) u
    rw [← sigEq]
    exact send
  · have pubEq := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) eq)
    change cls (σ ⟨"pkR",.msg⟩) = cls pk at pubEq
    have src := source28 adm valid fire secure (pubEq.trans publicEq)
    obtain ⟨who,hw,peer,hp,u,send⟩ := measurementEvent valid owner src
    have sigEq := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
    change cls (signed (σ ⟨"L1_transcript",.msg⟩) (σ ⟨"ltkR",.fresh⟩)) = cls sig at sigEq
    refine ⟨who,hw,peer,hp,u,?_⟩
    change ex.trace.actionOccursAt (row "SendMeasurement" [cls who,cls peer,cls oidR,cls key,cls sig]) u
    rw [← sigEq]
    exact send

#tamarin_check_axioms MeasurementAuthCert.proof

theorem MeasurementAuth.proof : composition_spdm_fix.MeasurementAuth := by
  intro tr adm θ hθ tid ht oidI hi oidR hr pk hk sig hs t received
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action adm.1 received
  change ep ∈ [(R[26],R[26].actions[4]),(R[28],R[28].actions[3])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have fields := congrArg (fun f : GFact FV PV E => f.args) eq
    change [_,_,_,_,_] = [cls tid,cls oidI,cls oidR,cls pk,cls sig] at fields
    simp only [List.cons.injEq,and_true] at fields
    obtain ⟨tidEq,initEq,respEq,pubEq,_⟩ := fields
    have measure : tr.actionOccursAt (row "MeasurePk" [cls tid,cls oidI,cls oidR,cls pk]) t := by
      rw [← tidEq,← initEq,← respEq,← pubEq]
      exact fire.action R[26].actions[3] (List.getElem_mem ..)
    rcases Certificates.NoArtificialLTKMeasure.proof tr adm θ hθ tid ht oidI hi oidR hr pk hk t measure with
      ⟨key,built,n,_,honest⟩ | ⟨key,built,peer,hp,n,lt,attacker⟩
    · obtain ⟨who,hw,peer,hp,u,send⟩ := MeasurementAuthCert.proof tr adm θ hθ
        tid ht oidI hi oidR hr key built pk hk sig hs t n ⟨received,honest⟩
      obtain ⟨ex,valid,rfl⟩ := adm.1
      have publicEq := (honestKey valid honest).2.2
      exact Or.inl ⟨who,hw,key,built,peer,hp,u,send,
        Msg.cls_eq_iff.mp ((Msg.cls_app "pk" [key]).trans publicEq.symm)⟩
    · exact Or.inr ⟨peer,hp,key,built,n,lt,attacker⟩
  · apply Or.inl
    apply MeasurementAuthSharedPK.proof tr adm θ hθ tid ht oidI hi oidR hr pk hk sig hs t
    have fields := congrArg (fun f : GFact FV PV E => f.args) eq
    change _ = [cls tid,cls oidI,cls oidR,cls pk,cls sig] at fields
    change tr.actionOccursAt (row "ReceiveMeasurementShared" [cls tid,cls oidI,cls oidR,cls pk,cls sig]) t
    rw [← fields]
    exact fire.action R[28].actions[4] (List.getElem_mem ..)

#tamarin_check_axioms MeasurementAuth.proof
end composition_spdm_fix.Attestation
