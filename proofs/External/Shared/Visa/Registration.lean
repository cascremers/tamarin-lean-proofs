import External.emv_relay_mobile_visa.Mobile_Visa.Trace
import External.emverify_visa_dda.Visa_DDA_Low_Fix.Trace
import TamarinDyLean.ProtocolProofs.ScheduledOrigins
import TamarinDyLean.ProtocolProofs.AllocationSlots
import TamarinDyLean.ProtocolProofs.ExposureBefore
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.TupleTags

namespace CorpusLarge.Visa
open Tamarin.Semantics GroundExecution Exposure ConstructorOccurrence
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

inductive Variant | mobile | dda deriving DecidableEq
abbrev Variant.T : Variant → Theory | .mobile => Mobile_Visa_EMV_with_MagicBytes.deep | .dda => Visa_DDA_Low_Fix.deep
abbrev Variant.E (m : Variant) := m.T.sig.equations
abbrev Variant.Q (m : Variant) := MsgE FV PV m.E
abbrev Variant.Exe (m : Variant) := Execution FV PV m.E
abbrev Variant.cls (m : Variant) := Msg.cls (FreshValue := FV) (PublicConstant := PV) m.E
abbrev rules (m : Variant) := m.T.protocolAndDeductionRules ++ [freshRule]
abbrev fr (σ : GSubst FV PV) (x : String) := σ ⟨x,.fresh⟩
abbrev v (σ : GSubst FV PV) (x : String) := σ ⟨x,.msg⟩
abbrev pair (a b : Message) : Message := .app "pair" [a,b]
abbrev row {E} (n : String) (xs : List (MsgE FV PV E)) : GFact FV PV E := ⟨n,false,xs⟩
abbrev col {E} {a b : List (MsgE FV PV E)} (h : a = b) (i : Nat) := congrArg (fun xs => xs[i]?) h
abbrev freshTerm (s : String) : TheoryTerm := .var ⟨s,.fresh⟩
abbrev freshSlot (s : String) : Fact TheoryTerm := ⟨"Fr",false,[freshTerm s]⟩
abbrev shared : Fact TheoryTerm := ⟨"Shk",true,[freshTerm "PAN",freshTerm "MK"]⟩

abbrev Clean (m : Variant) (ex : m.Exe) (pan : m.Q) :=
  ¬ ∃ t, ex.trace.actionOccursAt (row "Compromise" [pan]) t

structure Registration (m : Variant) (ex : m.Exe) (σ : GSubst FV PV) : Prop where
  source : ∃ i r, Execution.Fired m.T ex i r σ ∧ freshSlot "MK" ∈ r.premises ∧
    r.actions[1]? = some ⟨"SecretPAN",false,[freshTerm "PAN"]⟩ ∧ r.actions[2]? = some ⟨"SecretMK",false,[freshTerm "MK"]⟩

theorem cleanFresh (m : Variant) : m.T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by
  cases m <;> decide +kernel

variable {m : Variant} {ex : m.Exe} (valid : ex.Valid m.T.sig m.T.protocolAndDeductionRules)

include valid in
theorem fromShared {i r σ} (fire : Execution.Fired m.T ex i r σ) (slot : shared ∈ r.premises) :
    ∃ τ, Registration m ex τ ∧ m.cls (fr τ "PAN") = m.cls (fr σ "PAN") ∧ m.cls (fr τ "MK") = m.cls (fr σ "MK") := by
  obtain ⟨ep,he,τ,j,_,registered,eq⟩ := fire.origin valid shared slot
  have finish (key : freshSlot "MK" ∈ ep.1.premises)
      (pan : ep.1.actions[1]? = some ⟨"SecretPAN",false,[freshTerm "PAN"]⟩)
      (mk : ep.1.actions[2]? = some ⟨"SecretMK",false,[freshTerm "MK"]⟩) (shape : ep.2 = shared) :
      ∃ ρ, Registration m ex ρ ∧ m.cls (fr ρ "PAN") = m.cls (fr σ "PAN") ∧ m.cls (fr ρ "MK") = m.cls (fr σ "MK") := by
    rw [shape] at eq
    have a := congrArg Fact.args eq
    exact ⟨τ,⟨j,ep.1,registered,key,pan,mk⟩,Option.some.inj (col a 0),Option.some.inj (col a 1)⟩
  cases m with
  | mobile =>
    let r := Variant.mobile.T.rules[15]
    change ep ∈ [(r,r.conclusions[4])] at he
    obtain rfl := List.mem_singleton.mp he
    exact finish (List.getElem_mem (n := 3) (by decide)) rfl rfl rfl
  | dda =>
    let a := Variant.dda.T.rules[12]
    let b := Variant.dda.T.rules[39]
    change ep ∈ [(a,a.conclusions[2]),(b,b.conclusions[4])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact finish (List.getElem_mem (n := 2) (by decide)) rfl rfl rfl
    · exact finish (List.getElem_mem (n := 3) (by decide)) rfl rfl rfl

include valid in
theorem sameAccount {σ τ} (one : Registration m ex σ) (two : Registration m ex τ) (key : m.cls (fr σ "MK") = m.cls (fr τ "MK")) :
    m.cls (fr σ "PAN") = m.cls (fr τ "PAN") := by
  obtain ⟨i,r,fire,slot,pan,_⟩ := one.source
  obtain ⟨j,s,reg,pos,id,_⟩ := two.source
  have both := fire.sameAllocation reg valid (cleanFresh _) key (List.mem_map_of_mem (f := Fact.inst m.E σ) slot)
    (List.mem_map_of_mem (f := Fact.inst m.E τ) pos)
  have field := congrArg (fun ri : GroundRuleInstance FV PV m.E => ri.actions[1]?.bind fun a => a.args[0]?) both
  change Msg.cls m.T.sig.equations ((freshTerm "PAN").inst σ) = Msg.cls m.T.sig.equations ((freshTerm "PAN").inst τ)
  simpa only [Rule.inst,List.getElem?_map,pan,id,Option.map_some,Option.bind_some,Fact.inst,List.map_cons,List.map_nil,
    List.getElem?_cons_zero,Option.some.injEq] using field

end CorpusLarge.Visa
