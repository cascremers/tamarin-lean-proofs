import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.ResponderAuth

namespace composition_spdm_fix.Credential
open Tamarin.Semantics GroundExecution Options
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {ex : Exe}

theorem certNotShared (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {oid k pk : Q} {t} (seen : ex.trace.actionOccursAt (row "Honest" [oid,k,pk]) t)
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    {peer device pkI : Q} (shape : p.inst E σ = ⟨"SharedPK",true,[peer,device,pkI,pk]⟩) : False := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := fire.origin valid p mem
  have name : p.name = "SharedPK" := congrArg Fact.name shape
  rw [name] at he
  change ep ∈ [(R[3],R[3].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,υ,m,honest,_,same⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[4],R[4].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have shared := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) (eq.trans shape))
  have cert := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) same)
  have keys := SignatureOccurrence.publicKey_injective (E := E) (by decide +kernel) (shared.trans cert.symm)
  change cls (τ ⟨"ltk2",.fresh⟩) = cls (υ ⟨"ltk",.fresh⟩) at keys
  have fr1 : ⟨"Fr",false,[cls (τ ⟨"ltk2",.fresh⟩)]⟩ ∈ (ex.seq[j]'prior.within).1.premises := by
    rw [prior.same]
    exact List.getElem_mem (l := (R[3].inst E τ).premises) (n := 1) (by simp only [Rule.inst,List.length_map]; decide)
  have fr2 : ⟨"Fr",false,[cls (τ ⟨"ltk2",.fresh⟩)]⟩ ∈ (ex.seq[m]'honest.within).1.premises := by
    rw [honest.same,keys]
    exact List.getElem_mem (l := (R[4].inst E υ).premises) (n := 2) (by simp only [Rule.inst,List.length_map]; decide)
  obtain rfl : j = m := ex.fresh_consumers_unique valid (fun rr hr a ha =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) a ha)) _
    prior.within honest.within fr1 fr2
  exact (by decide : (4 : Nat) ≠ 3) (congrArg (fun g : GroundRuleInstance FV PV E => g.actions.length)
    (prior.same.symm.trans honest.same))

end composition_spdm_fix.Credential

namespace composition_spdm_fix.Attestation
open Tamarin.Semantics GroundExecution Options Credential Signatures SignatureOccurrence
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem resp_authentication_before_finish.proof : composition_spdm_fix.resp_authentication_before_finish := by
  intro tr adm θ _ sid _ tid _ oidI _ oidR _ key _ pk _ n t h
  obtain ⟨received,honest⟩ := h
  obtain ⟨ex,valid,rfl⟩ := adm.1
  change ex.trace.actionOccursAt (row "Honest" [cls oidR,cls key,cls pk]) n at honest
  obtain ⟨owner,secure,pkEq⟩ := honestKey valid honest
  obtain ⟨ep,he,σ,i,fire,rfl,eq⟩ := Execution.fired_of_action valid
    (f := row "CommitBeforeFinish" [cls sid,cls tid,cls oidI,cls oidR,cls pk]) received
  change ep ∈ [(R[33],R[33].actions[6])] at he
  obtain rfl := List.mem_singleton.mp he
  have pubEq := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
  change cls (σ ⟨"somepkR",.msg⟩) = cls pk at pubEq
  have publicEq := pubEq.trans (pkEq.trans (Msg.cls_app "pk" [key]).symm)
  have crypto := eqEvent adm (fire.firingAt valid) R[33].actions[7] (List.getElem_mem ..)
    R[33].actions[7].args[0] R[33].actions[7].args[1] (by decide +kernel) (by decide +kernel) rfl
  have transcript := eqEvent adm (fire.firingAt valid) R[33].actions[8] (List.getElem_mem ..)
    R[33].actions[8].args[0] R[33].actions[8].args[1] (by decide +kernel) (by decide +kernel) rfl
  have src := validInput valid fire R[33].premises[1] (List.getElem_mem ..) R[33].premises[1].args[0]
    (List.getElem_mem ..) ⟨"K1_Transcript_Sign",.msg⟩ ⟨"ltkR",.fresh⟩ (by decide +kernel)
    _ key "Key_Exchange_Resp_Signing" secure publicEq crypto transcript (fun a => hash_ne_pair (by decide +kernel) a _ _)
  obtain ⟨τ,j,lt,keyEq,source⟩ := src
  rcases source with ⟨bad,_⟩ | ⟨bad,_⟩ | ⟨_,sender | sender⟩
  · contradiction
  · contradiction
  · have registered := certificateKey valid sender R[32].premises[1] (List.getElem_mem ..) rfl
    change Owner ex (cls (τ ⟨"oidR",.fresh⟩)) (cls (τ ⟨"ltkR",.fresh⟩)) at registered
    rw [keyEq] at registered
    have oidEq := unique valid registered owner
    have pkSame : cls (.app "pk" [τ ⟨"ltkR",.fresh⟩]) = cls pk := (Msg.cls_app ..).trans
      ((congrArg (fun k => MsgE.applySym "pk" [k]) keyEq).trans pkEq.symm)
    refine ⟨τ ⟨"oidI",.fresh⟩,freshBuilt sender _,τ ⟨"sid",.fresh⟩,freshBuilt sender _,
      τ ⟨"tidR",.fresh⟩,freshBuilt sender _,(j+1 : Nat),?_,?_⟩
    · change ex.trace.actionOccursAt (row "RunningBeforeFinish" [_,_,_,cls oidR,cls pk]) _
      rw [← oidEq,← pkSame]
      exact (sender.firingAt valid).action R[32].actions[3] (List.getElem_mem ..)
    · change ((j+1 : Nat) : Rat) < ((i+1 : Nat) : Rat)
      exact_mod_cast Nat.add_lt_add_right lt 1
  · have pkSame : cls (.app "pk" [τ ⟨"ltkR",.fresh⟩]) = cls pk := (Msg.cls_app ..).trans
      ((congrArg (fun k => MsgE.applySym "pk" [k]) keyEq).trans pkEq.symm)
    apply False.elim
    apply certNotShared valid honest sender R[55].premises[1] (List.getElem_mem ..)
      (peer := cls (τ ⟨"oidI",.fresh⟩)) (device := cls (τ ⟨"oidR",.fresh⟩))
      (pkI := cls (.app "pk" [τ ⟨"ltkI",.fresh⟩]))
    rw [← pkSame]
    rfl

#tamarin_check_axioms resp_authentication_before_finish.proof
end composition_spdm_fix.Attestation
