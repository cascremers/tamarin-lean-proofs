import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Trace
import TamarinDyLean.ProtocolProofs.AllocationSlots
import TamarinDyLean.ProtocolProofs.ExposureBefore
import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace Visa_PinPlasticAppleSamsung.CardAccounts
open Tamarin.Semantics GroundExecution
abbrev T := Visa_PinPlasticAppleSamsung.deep
abbrev E := T.sig.equations
abbrev R := T.rules
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
abbrev Exe := Execution FV PV E
abbrev M := Message
abbrev Q := MsgE FV PV E
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev fr (σ : GSubst FV PV) (x : String) := σ ⟨x,.fresh⟩
abbrev v (σ : GSubst FV PV) (x : String) := σ ⟨x,.msg⟩
abbrev lit (x : String) : M := .pub x.toUTF8
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev row (n : String) (xs : List Q) : GFact FV PV E := ⟨n,false,xs⟩
abbrev col {a b : GFact FV PV E} (h : a = b) (i : Nat) := congrArg (fun f : GFact FV PV E => f.args[i]?) h
abbrev argCol {a b : List Q} (h : a = b) (i : Nat) := congrArg (fun xs => xs[i]?) h
abbrev cleanFresh : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel
abbrev parts {a b c d : M} (h : cls (pair a b) = cls (pair c d)) :=
  pairClassParts (by decide +kernel) (by decide +kernel) h

structure Issued (ex : Exe) (σ : GSubst FV PV) : Prop where
  origin : ∃ i, Execution.Fired T ex i R[5] σ

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem device {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm)
    (mem : p ∈ r.premises) (name : p.name = "PaymentDevice") :
    ∃ τ, Issued ex τ ∧ (R[5].conclusions[0].inst E τ) = p.inst E σ := by
  obtain ⟨ep,he,τ,j,_,registered,same⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[5],R[5].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨τ,⟨j,registered⟩,same⟩

private abbrev card (σ : GSubst FV PV) := R[5].conclusions[0].inst E σ

include valid in
theorem sameCard {σ τ} (one : Issued ex σ) (two : Issued ex τ)
    (same : cls (fr σ "KM") = cls (fr τ "KM") ∨ cls (fr σ "Track2") = cls (fr τ "Track2")) :
    card σ = card τ := by
  obtain ⟨i,left⟩ := one.origin
  obtain ⟨j,right⟩ := two.origin
  have eq : R[5].inst E σ = R[5].inst E τ := by
    rcases same with key | track
    · exact left.sameAllocation right valid cleanFresh key
        (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[5].premises) (n := 4) (by decide)))
        (List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[5].premises) (n := 4) (by decide)))
    · exact left.sameAllocation right valid cleanFresh track
        (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[5].premises) (n := 3) (by decide)))
        (List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[5].premises) (n := 3) (by decide)))
  exact Option.some.inj (congrArg (fun g : GroundRuleInstance FV PV E => g.conclusions[0]?) eq)

end Visa_PinPlasticAppleSamsung.CardAccounts
