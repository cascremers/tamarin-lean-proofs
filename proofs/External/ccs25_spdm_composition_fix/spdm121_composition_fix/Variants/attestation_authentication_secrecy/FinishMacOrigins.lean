import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.FinishedKeys
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.HandshakeNetwork

namespace composition_spdm_fix.FinishMacOrigins
open Tamarin.Semantics GroundExecution Options DHKeys ExchangeSecret ConstructorOccurrence
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev applications (t : TheoryTerm) := (encode "hmac" t).fields.filterMap fun
  | .application xs => some xs
  | _ => none
abbrev args (t : TheoryTerm) := (applications t)[0]!
abbrev values (t : TheoryTerm) (σ : GSubst FV PV) := (args t).map fun x => cls (x.inst σ)
abbrev send (r : Nat) : TheoryTerm := ((R[r]?.bind fun rule => rule.conclusions[1]?).bind fun f => f.args[0]?).getD (.pub "")
abbrev Made (ex : Exe) (bound r : Nat) (wanted : List Q) :=
  ∃ τ j, j < bound ∧ Execution.Fired T ex j ((R[r]?).getD R[0]) τ ∧ values (send r) τ = wanted
abbrev FromProtocol (ex : Exe) (bound : Nat) (wanted : List Q) :=
  Made ex bound 32 wanted ∨
  Made ex bound 40 wanted ∨
  Made ex bound 41 wanted ∨
  Made ex bound 43 wanted ∨
  Made ex bound 44 wanted ∨
  Made ex bound 47 wanted ∨
  Made ex bound 49 wanted ∨
  Made ex bound 51 wanted ∨
  Made ex bound 55 wanted ∨
  Made ex bound 57 wanted ∨
  Made ex bound 58 wanted
private abbrev sites := obligations "hmac" DHKeys.cols rules

theorem received {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (prem : p ∈ r.premises) (t : TheoryTerm)
    (sel : t ∈ Exposure.select DHKeys.cols p) (site : .application (args t) ∈ (encode "hmac" t).fields)
    {data key} (form : values t σ = [data,key]) (secret : PskFinish.protectedValue ex key = true ∨
      DHObservation.marked (view (selected ex) key) = true) : FromProtocol ex i (values t σ) := by
  classical
  let guard := exactArgs (values t σ)
  have ok := PskFinish.sound "hmac" (by simp) guard
  have dirty := dirtyAt ok DHKeys.cols sel site (σ := σ) (decide_eq_true rfl)
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := earlier "hmac" guard ok DHKeys.cols valid fire p prem dirty
  change ep ∈ [sites[0], sites[1], sites[2], sites[3], sites[4], sites[5], sites[6], sites[7], sites[8], sites[9], sites[10], sites[11]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; exact ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · right; left; exact ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · right; right; left; exact ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · right; right; right; left; exact ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · right; right; right; right; left; exact ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · right; right; right; right; right; left; exact ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · right; right; right; right; right; right; left; exact ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · right; right; right; right; right; right; right; left; exact ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · right; right; right; right; right; right; right; right; left; exact ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · right; right; right; right; right; right; right; right; right; left; exact ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · right; right; right; right; right; right; right; right; right; right; exact ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · have eq := List.cons.inj ((arguments_of_hit hit).trans form)
    have keyEq : cls (v τ "x2") = key := (List.cons.inj eq.2).1
    rcases secret with psk | dh
    · have visible := PskFinish.clearField valid made rules[93].premises[1] (List.getElem_mem ..)
        (k := cls (v τ "x2")) (List.mem_singleton_self _)
      rw [keyEq] at visible
      exact Bool.noConfusion (psk.symm.trans visible)
    · have visible := DHKeys.premise valid made rules[93].premises[1] (List.getElem_mem ..)
        (k := cls (v τ "x2")) (List.mem_singleton_self _)
      rw [keyEq] at visible
      exact Bool.noConfusion (dh.symm.trans (visible []).2)
end composition_spdm_fix.FinishMacOrigins
