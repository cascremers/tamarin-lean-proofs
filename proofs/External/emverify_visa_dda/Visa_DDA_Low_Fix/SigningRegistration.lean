import External.Shared.Visa.Cryptogram
import TamarinDyLean.ProtocolProofs.AllocationShape

namespace Visa_DDA_Low_Fix.SigningRegistration
open Tamarin.Semantics GroundExecution CorpusLarge.Visa
abbrev m := Variant.dda
abbrev T := m.T
abbrev R := T.rules
abbrev E := m.E
abbrev cls := m.cls

inductive Issuer | ca | bank | mastercard | visa deriving DecidableEq

def Issuer.site : Issuer → Rule
  | .ca => R[5] | .bank => R[6] | .mastercard => R[14] | .visa => R[39]
def Issuer.keyName : Issuer → String
  | .ca => "privkCA" | .bank => "privkBank" | .mastercard | .visa => "privkCard"
def Issuer.principal : Issuer → TheoryTerm
  | .ca => .var ⟨"CA",.pub⟩ | .bank => .var ⟨"Bank",.pub⟩ | .mastercard | .visa => freshTerm "PAN"
def Issuer.relation : Issuer → String
  | .ca => "LtkCA" | .bank => "LtkBank" | .mastercard | .visa => "LtkCard"
def Issuer.slot : Issuer → Nat | .ca | .bank => 0 | .mastercard => 1 | .visa => 2
def Issuer.stored : Issuer → Nat | .mastercard => 1 | _ => 0

def Issuer.fact (a : Issuer) : Fact TheoryTerm := ⟨a.relation,true,[a.principal,freshTerm a.keyName]⟩

theorem Issuer.atSlot (a : Issuer) : a.site.premises[a.slot]? = some (freshSlot a.keyName) := by cases a <;> rfl
theorem Issuer.atStored (a : Issuer) : a.site.conclusions[a.stored]? = some a.fact := by cases a <;> rfl

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
/-- Each private credential comes from one of the model's four enrollment rules.
The key and account fields are compared in the source equational quotient. -/
theorem origin {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (legal : p.name ∈ ["LtkCA","LtkBank","LtkCard"]) {principal key : m.Q}
    (fields : (p.inst E σ).args = [principal,key]) :
    ∃ (a : Issuer) (τ : GSubst FV PV) (j : Nat), Execution.Fired T ex j a.site τ ∧ a.relation = p.name ∧
      cls (a.principal.inst τ) = principal ∧ cls (fr τ a.keyName) = key := by
  obtain ⟨ep,he,τ,j,_,step,same⟩ := fire.origin valid p mem
  have data := (congrArg Fact.args same).trans fields
  simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
  rcases legal with h | h | h <;> rw [h] at he
  · change ep ∈ [(R[5],R[5].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨.ca,τ,j,step,h.symm,Option.some.inj (col data 0),Option.some.inj (col data 1)⟩
  · change ep ∈ [(R[6],R[6].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨.bank,τ,j,step,h.symm,Option.some.inj (col data 0),Option.some.inj (col data 1)⟩
  · change ep ∈ [(R[14],R[14].conclusions[1]),(R[39],R[39].conclusions[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact ⟨.mastercard,τ,j,step,h.symm,Option.some.inj (col data 0),Option.some.inj (col data 1)⟩
    · exact ⟨.visa,τ,j,step,h.symm,Option.some.inj (col data 0),Option.some.inj (col data 1)⟩

include valid in
theorem identify {i j σ τ a b} (one : Execution.Fired T ex i (Issuer.site a) σ)
    (two : Execution.Fired T ex j (Issuer.site b) τ) (key : cls (fr σ a.keyName) = cls (fr τ b.keyName)) :
    a = b ∧ cls (a.principal.inst σ) = cls (b.principal.inst τ) := by
  have x := List.mem_of_getElem? a.atSlot
  have y := List.mem_of_getElem? b.atSlot
  have names := one.allocationConclusionNames two valid (cleanFresh _) x y key
  have ab : a = b := by cases a <;> cases b <;> first | rfl | contradiction
  subst b
  have eq := one.sameAllocation two valid (cleanFresh _) key
    (List.mem_map_of_mem (f := Fact.inst E σ) x) (List.mem_map_of_mem (f := Fact.inst E τ) y)
  have f := congrArg (fun g : GroundRuleInstance FV PV E => g.conclusions[a.stored]?.bind fun z => z.args[0]?) eq
  refine ⟨rfl,?_⟩
  simpa only [Rule.inst,List.getElem?_map,a.atStored,Option.map_some,Option.bind_some,Issuer.fact,Fact.inst,
    List.map_cons,List.map_nil,List.getElem?_cons_zero,Option.some.injEq] using f

end Visa_DDA_Low_Fix.SigningRegistration
