import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Signatures

namespace composition_spdm_fix.Credential
open Tamarin.Semantics GroundExecution Options
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {ex : Exe}

theorem freshBuilt {i r σ} (fire : Execution.Fired T ex i r σ) (name : String) :
    (σ ⟨name,.fresh⟩).Built T.sig := by
  obtain ⟨n,value⟩ := fire.sorted ⟨name,.fresh⟩
  exact value ▸ (Value.fresh n).built

theorem certificateKey (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    {oid cert : Q} {key : Message} (shape : p.inst E σ = ⟨"Cert",true,[oid,cls (.app "pk" [key]),cert]⟩) :
    Owner ex oid (cls key) := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := fire.origin valid p mem
  have name : p.name = "Cert" := congrArg Fact.name shape
  rw [name] at he
  change ep ∈ [(R[4],R[4].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have data := congrArg (fun f : GFact FV PV E => f.args) (eq.trans shape)
  have who := Option.some.inj (congrArg (fun xs => xs[0]?) data)
  have pub := Option.some.inj (congrArg (fun xs => xs[1]?) data)
  have sk := SignatureOccurrence.publicKey_injective (E := E) (by decide +kernel) pub
  change cls (τ ⟨"oid",.fresh⟩) = oid at who
  change cls (τ ⟨"ltk",.fresh⟩) = cls key at sk
  rw [← who,← sk]
  refine owner prior ?_ ?_
  · exact List.getElem_mem (l := (R[4].inst E τ).premises) (n := 2) (by simp only [Rule.inst,List.length_map]; decide)
  · exact List.getElem_mem (l := (R[4].inst E τ).conclusions) (n := 0) (by simp only [Rule.inst,List.length_map]; decide)


end composition_spdm_fix.Credential

namespace composition_spdm_fix.Attestation
open Tamarin.Semantics GroundExecution Options Credential Signatures
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem ResponderAuth.proof : composition_spdm_fix.ResponderAuth := by
  intro tr adm θ _ tid _ oidI _ oidR _ pk _ key _ t n h
  obtain ⟨received,honest⟩ := h
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨owner,secure,pkEq⟩ := honestKey valid honest
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid received
  change ep ∈ [(R[23],R[23].actions[6])] at he
  obtain rfl := List.mem_singleton.mp he
  have pubEq := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) eq)
  change cls (σ ⟨"somepkR",.msg⟩) = cls pk at pubEq
  have publicEq := pubEq.trans (pkEq.trans (Msg.cls_app "pk" [key]).symm)
  have crypto := eqEvent adm (fire.firingAt valid) R[23].actions[1] (List.getElem_mem ..)
    R[23].actions[1].args[0] R[23].actions[1].args[1] (by decide +kernel) (by decide +kernel) rfl
  have transcript := eqEvent adm (fire.firingAt valid) R[23].actions[2] (List.getElem_mem ..)
    R[23].actions[2].args[0] R[23].actions[2].args[1] (by decide +kernel) (by decide +kernel) rfl
  have src := validInput valid fire R[23].premises[1] (List.getElem_mem ..) R[23].premises[1].args[0]
    (List.getElem_mem ..) ⟨"M1_transcript",.msg⟩ ⟨"ltkR",.msg⟩ (by decide +kernel)
    _ key "Responder_Signing" secure publicEq crypto transcript (fun a => hash_ne_union a _ _)
  obtain ⟨τ,j,_,keyEq,source⟩ := src
  rcases source with ⟨_,sender⟩ | ⟨bad,_⟩ | ⟨bad,_⟩
  · have registered := certificateKey valid sender R[22].premises[1] (List.getElem_mem ..) rfl
    change Owner ex (cls (τ ⟨"oid",.fresh⟩)) (cls (τ ⟨"ltkR",.fresh⟩)) at registered
    rw [keyEq] at registered
    have oidEq := unique valid registered owner
    change cls (τ ⟨"oid",.fresh⟩) = cls oidR at oidEq
    refine ⟨τ ⟨"tid",.fresh⟩,freshBuilt sender "tid",(j+1 : Nat),?_⟩
    change ex.trace.actionOccursAt (row "RunningChallenge" [_,cls oidR,cls key]) _
    rw [← oidEq,← keyEq]
    exact (sender.firingAt valid).action R[22].actions[5] (List.getElem_mem ..)
  · contradiction
  · contradiction

#tamarin_check_axioms ResponderAuth.proof
end composition_spdm_fix.Attestation
