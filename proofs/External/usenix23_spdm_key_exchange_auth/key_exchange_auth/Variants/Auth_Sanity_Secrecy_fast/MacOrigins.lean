import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.FinishedKeys

namespace spdm_kex.MacOrigins
open Tamarin.Semantics GroundExecution Certificates SignedRecord HandshakeSecrets ConstructorOccurrence
open RootProtection (T E cls)

abbrev applications (t : TheoryTerm) := (encode "hmac" t).fields.filterMap fun
  | .application xs => some xs
  | _ => none
abbrev args (t : TheoryTerm) := (applications t)[0]!
abbrev values (t : TheoryTerm) (σ : GSubst FV PV) := (args t).map fun x => cls (x.inst σ)
abbrev send (r : Nat) : TheoryTerm := ((R[r]?.bind fun rule => rule.conclusions[1]?).bind fun f => f.args[0]?).getD (.pub "")
abbrev recv (r : Nat) : TheoryTerm := ((R[r]?.bind fun rule => rule.premises[2]?).bind fun f => f.args[0]?).getD (.pub "")
abbrev Made (ex : Exe) (bound r : Nat) (wanted : List SignedRecord.Q) :=
  ∃ τ j, j < bound ∧ Execution.Fired T ex j ((R[r]?).getD R[0]) τ ∧ values (send r) τ = wanted
abbrev FromProtocol (ex : Exe) (bound : Nat) (wanted : List SignedRecord.Q) :=
  Made ex bound 16 wanted ∨ Made ex bound 18 wanted ∨ Made ex bound 19 wanted ∨ Made ex bound 27 wanted ∨ Made ex bound 28 wanted
private abbrev sites := obligations "hmac" HandshakeNetwork.cols rules

theorem received {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (prem : p ∈ r.premises) (t : TheoryTerm)
    (sel : t ∈ Exposure.select HandshakeNetwork.cols p) (site : .application (args t) ∈ (encode "hmac" t).fields)
    {data key} (form : values t σ = [data,key]) (secret : DHObservation.marked (view ex key) = true) :
    FromProtocol ex i (values t σ) := by
  classical
  let guard := exactArgs (values t σ)
  have ok := FinishedKeys.sound "hmac" (by decide) guard
  have dirty := dirtyAt ok HandshakeNetwork.cols sel site (σ := σ) (decide_eq_true rfl)
  obtain ⟨ep,he,τ,j,lt,made,hit⟩ := earlier "hmac" guard ok HandshakeNetwork.cols valid fire p prem dirty
  change ep ∈ [sites[0],sites[1],sites[2],sites[3],sites[4],sites[5]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · left; exact ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · right; left; exact ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · right; right; left; exact ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · right; right; right; left; exact ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · right; right; right; right; exact ⟨τ,j,lt,made,arguments_of_hit hit⟩
  · have eq := List.cons.inj ((arguments_of_hit hit).trans form)
    have keyEq : cls (v τ "x2") = key := (List.cons.inj eq.2).1
    have visible := HandshakeNetwork.premise valid made rules[63].premises[1] (List.getElem_mem ..)
      (cls (v τ "x2")) (List.mem_singleton_self _)
    rw [keyEq] at visible
    exact Bool.noConfusion (secret.symm.trans (visible []).2)

end spdm_kex.MacOrigins
