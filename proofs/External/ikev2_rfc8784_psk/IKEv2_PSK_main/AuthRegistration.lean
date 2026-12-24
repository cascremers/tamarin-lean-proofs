import External.ikev2_rfc8784_psk.IKEv2_PSK_main.AuthPayload

namespace IKEv2PSK_main.AuthRegistration
open Tamarin.Semantics PresharedKeys AuthPayload

abbrev key (σ : GSubst FV PV) := v σ "psk"
abbrev createdKey (σ : GSubst FV PV) := σ ⟨"psk",.fresh⟩
variable {ex : Execution FV PV E}

structure Enrolled (σ : GSubst FV PV) (ρ : GSubst FV PV) : Prop where
  key : cls (createdKey ρ) = cls (key σ)
  init : cls (pub ρ "I") = cls (pub σ "I")
  resp : cls (pub ρ "R") = cls (pub σ "R")

private theorem column {a b : GFact FV PV E} (eq : a = b) (i : Nat) :
    a.args[i]? = b.args[i]? := congrArg (fun f : GFact FV PV E => f.args[i]?) eq

theorem initiator {r σ i} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (fire : Execution.Fired T ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "Init_PSK")
    (keyField : (p.inst E σ).args[4]? = some (cls (key σ)))
    (initField : (p.inst E σ).args[0]? = some (cls (pub σ "I")))
    (respField : (p.inst E σ).args[1]? = some (cls (pub σ "R"))) :
    ∃ ρ j, Execution.Fired T ex j R[2] ρ ∧ Enrolled σ ρ := by
  obtain ⟨ep,he,ρ,j,_,registered,eq⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[2],R[2].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨ρ,j,registered,Option.some.inj ((column eq 4).trans keyField),
    Option.some.inj ((column eq 0).trans initField),Option.some.inj ((column eq 1).trans respField)⟩

theorem responder {σ i} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (fire : Execution.Fired T ex i R[7] σ) :
    ∃ ρ j, Execution.Fired T ex j R[2] ρ ∧ Enrolled σ ρ := by
  obtain ⟨ep,he,ρ,j,_,registered,eq⟩ := fire.origin valid R[7].premises[3] (List.getElem_mem ..)
  change ep ∈ [(R[2],R[2].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨ρ,j,registered,Option.some.inj (column eq 4),Option.some.inj (column eq 1),Option.some.inj (column eq 0)⟩

theorem actors {σ τ ρ κ i j} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (first : Execution.Fired T ex i R[2] ρ) (second : Execution.Fired T ex j R[2] κ)
    (left : Enrolled σ ρ) (right : Enrolled τ κ) (same : cls (key σ) = cls (key τ)) :
    cls (pub σ "I") = cls (pub τ "I") ∧ cls (pub σ "R") = cls (pub τ "R") := by
  have eq := first.sameAllocation second valid (by decide +kernel) (left.key.trans (same.trans right.key.symm))
    (List.mem_map_of_mem (f := Fact.inst E ρ) (List.getElem_mem (l := R[2].premises) (n := 0) (by decide)))
    (List.mem_map_of_mem (f := Fact.inst E κ) (List.getElem_mem (l := R[2].premises) (n := 0) (by decide)))
  have init := congrArg (fun (g : GroundRuleInstance FV PV E) => g.actions[1]?.bind (fun f => f.args[0]?)) eq
  have resp := congrArg (fun (g : GroundRuleInstance FV PV E) => g.actions[1]?.bind (fun f => f.args[1]?)) eq
  change some (cls (pub ρ "I")) = some (cls (pub κ "I")) at init
  change some (cls (pub ρ "R")) = some (cls (pub κ "R")) at resp
  exact ⟨left.init.symm.trans ((Option.some.inj init).trans right.init),
    left.resp.symm.trans ((Option.some.inj resp).trans right.resp)⟩

/-- A public hash invocation cannot use the enrolled PSK as the left
component of its input: the network invariant projects that component. -/
theorem hidden {σ ρ τ i j} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (registered : Execution.Fired T ex i R[2] ρ) (reg : Enrolled σ ρ)
    (app : Execution.Fired T ex j rules[22] τ) : cls (v τ "x1") ≠ cls (pad (key σ)) := by
  intro matchKey
  obtain ⟨tag,fresh⟩ := registered.sorted ⟨"psk",.fresh⟩
  change createdKey ρ = .fresh tag at fresh
  have keyEq := reg.key
  rw [fresh] at keyEq
  have event := (registered.firingAt valid).action R[2].actions[0] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "GenPSK" [cls (createdKey ρ)]) _ at event
  rw [fresh] at event
  have ok := Exposure.respects (E := E) (by decide +kernel) tag
  have h := Exposure.safePremiseUsing ok network (Exposure.independent "GenPSK") (by decide +kernel)
    (fun fire _ _ ind => Exposure.independent_clear fire (by decide +kernel)
      (by change rules.all (·.freshArgument "GenPSK" 0) = true; decide +kernel) (k := 0) rfl event ind)
    (app.firingAt valid) rules[22].premises[0] (List.getElem_mem ..)
  have clear := h (cls (v τ "x1")) (List.mem_singleton_self _)
  rw [matchKey] at clear
  have bit := congrFun clear [false]
  change ((Exposure.model tag).onClass ok (cls (key σ))) [] = false at bit
  rw [← keyEq] at bit
  change decide (tag = tag) = false at bit
  simp at bit

end IKEv2PSK_main.AuthRegistration
