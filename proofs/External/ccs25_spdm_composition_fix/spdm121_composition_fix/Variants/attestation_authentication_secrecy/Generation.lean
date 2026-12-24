import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Stored
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.Certificates

namespace composition_spdm_fix.Stored
open Tamarin.Semantics GroundExecution Options
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
variable {tr : Trace FV PV E} {i t : Rat} {peer pk digest : MsgE FV PV E}

private theorem generated (adm : T.IsAdmissibleTrace tr)
    (issued : Certificates.Issued tr t peer pk) (bound : t ≤ i) :
    ∃ j, tr.actionOccursAt (row "GenDeviceCert" [peer,pk]) j ∧ j < i := by
  obtain ⟨ltk,_,j,lt,event⟩ := issued
  refine ⟨j,?_,Std.lt_of_lt_of_le lt bound⟩
  rcases event with honest | registered
  · obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action adm.1 honest
    change ep ∈ [(R[4],R[4].actions[1])] at he
    obtain rfl := List.mem_singleton.mp he
    have data := congrArg (fun f : GFact FV PV E => f.args) eq
    change [cls (σ ⟨"oid",.fresh⟩),cls (σ ⟨"ltk",.fresh⟩),cls (.app "pk" [σ ⟨"ltk",.fresh⟩])] =
      [peer,cls ltk,pk] at data
    simp only [List.cons.injEq,and_true] at data
    rw [← data.1,← data.2.2]
    exact fire.action R[4].actions[2] (List.getElem_mem ..)
  · obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action adm.1 registered
    change ep ∈ [(R[5],R[5].actions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have data := congrArg (fun f : GFact FV PV E => f.args) eq
    change [cls (σ ⟨"oid",.msg⟩),cls (σ ⟨"ltk",.fresh⟩),cls (.app "pk" [σ ⟨"ltk",.fresh⟩])] =
      [peer,cls ltk,pk] at data
    simp only [List.cons.injEq,and_true] at data
    rw [← data.1,← data.2.2]
    exact fire.action R[5].actions[1] (List.getElem_mem ..)

theorem generation (adm : T.IsAdmissibleTrace tr) (stored : Installed tr i peer pk digest) :
    ∃ j, tr.actionOccursAt (row "GenDeviceCert" [peer,pk]) j ∧ j < i := by
  obtain ⟨σ,t,le,⟨fire,rfl,rfl,rfl⟩ | ⟨fire,rfl,rfl,rfl⟩⟩ := stored
  · obtain ⟨id,idEq⟩ := fire.sorted ⟨"oidR",.fresh⟩
    change σ ⟨"oidR",.fresh⟩ = .fresh id at idEq
    rw [idEq]
    exact generated adm (Certificates.issuedOfInput fire R[20].premises[2] R[20].premises[1]
      (List.getElem_mem ..) (List.getElem_mem ..) rfl R[20].premises[2].args[0]
      (.app "pair" [.var ⟨"oidR",.fresh⟩,.app "pk" [.var ⟨"ltk",.fresh⟩]]) (.var ⟨"rootkey",.fresh⟩)
      (List.getElem_mem ..) (by decide +kernel) rfl id (.app "pk" [σ ⟨"ltk",.fresh⟩]) (by
        change cls (.app "pair" [σ ⟨"oidR",.fresh⟩,_]) = _
        rw [idEq] <;> rfl)) le
  · obtain ⟨id,idEq⟩ := fire.sorted ⟨"oidI",.fresh⟩
    change σ ⟨"oidI",.fresh⟩ = .fresh id at idEq
    rw [idEq]
    exact generated adm (Certificates.issuedOfInput fire R[37].premises[3] R[37].premises[1]
      (List.getElem_mem ..) (List.getElem_mem ..) rfl R[37].premises[3].args[0]
      (.app "pair" [.var ⟨"oidI",.fresh⟩,.app "pk" [.var ⟨"ltkI",.fresh⟩]]) (.var ⟨"rootKey",.fresh⟩)
      (List.getElem_mem ..) (by decide +kernel) rfl id (.app "pk" [σ ⟨"ltkI",.fresh⟩]) (by
        change cls (.app "pair" [σ ⟨"oidI",.fresh⟩,_]) = _
        rw [idEq] <;> rfl)) le

theorem cert_create_init.proof : composition_spdm_fix.cert_create_init := by
  intro tr adm θ _ tid _ oid _ peer hp digest _ pk _ i h
  exact ⟨peer,hp,generation adm (fromRequester adm h.1 (fun e => h.2 (Msg.cls_eq_iff.mp e)))⟩

theorem cert_create_resp.proof : composition_spdm_fix.cert_create_resp := by
  intro tr adm θ _ tid _ peer hp oid _ digest _ pk _ i h
  exact ⟨peer,hp,generation adm (fromResponder adm h.1 (fun e => h.2 (Msg.cls_eq_iff.mp e)))⟩

#tamarin_check_axioms cert_create_init.proof
#tamarin_check_axioms cert_create_resp.proof
end composition_spdm_fix.Stored
