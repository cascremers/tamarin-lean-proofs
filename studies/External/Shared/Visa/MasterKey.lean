import External.Shared.Visa.Registration
import TamarinDyLean.ProtocolProofs.AllocationSeparation

namespace CorpusLarge.Visa
open Tamarin.Semantics GroundExecution Exposure
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def columns (m : Variant) (hidden : List (String × Nat) := []) : Columns :=
  ((rules m).flatMap (fun r => r.premises ++ r.conclusions)).map fun p =>
    (p.name,(List.range p.args.length).filter fun n => !(hidden.contains (p.name,n)))

abbrev masterCols (m : Variant) := columns m [("Fr",0),("Shk",1)]
abbrev compromiseRule := Variant.mobile.T.rules[11]
abbrev mkEvent : Fact TheoryTerm := ⟨"SecretMK",false,[freshTerm "MK"]⟩
private abbrev other (x : Var) : Fact TheoryTerm := ⟨"Fr",false,[.var x]⟩

private def extra (r : Rule) (x : Var) :=
  independent "SecretMK" r x || (r.actions[2]? == some mkEvent && x.sort == .fresh &&
    (decide ([other x,freshSlot "MK"].Sublist r.premises) || decide ([freshSlot "MK",other x].Sublist r.premises))) ||
    (r.name == compromiseRule.name && x == ⟨"MK",.fresh⟩)

private theorem checked (m : Variant) : (rules m).all (checkedUsing (masterCols m) extra) = true := by cases m <;> decide +kernel

/-- An adversary who can supply this master key shares a trace with a compromise
of this card's account. Other bank and card keys may be disclosed independently. -/
theorem masterPrivate {m : Variant} {ex : m.Exe} (valid : ex.Valid m.T.sig m.T.protocolAndDeductionRules)
    {owner} (reg : Registration m ex owner) (quiet : Clean m ex (m.cls (fr owner "PAN")))
    {i r σ} (fire : Execution.Fired m.T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "K")
    (known : (p.inst m.E σ).args[0]? = some (m.cls (fr owner "MK"))) : False := by
  obtain ⟨j,s,created,slot,_,mke⟩ := reg.source
  obtain ⟨tag,hTag⟩ := created.sorted ⟨"MK",.fresh⟩
  change fr owner "MK" = .fresh tag at hTag
  have allocated : row "Fr" [m.cls (fr owner "MK")] ∈ (s.inst m.E owner).premises :=
    List.mem_map_of_mem (f := Fact.inst m.E owner) slot
  have marked := (created.allocated_iff valid (cleanFresh _) allocated "SecretMK").mpr ⟨mkEvent,List.mem_of_getElem? mke,rfl⟩
  rw [hTag] at marked
  have ok := respects (E := m.E) (by cases m <;> decide +kernel) tag
  have safe := safePremiseBefore ok (masterCols m) extra (checked m) valid (cutoff := i) (by
    intro k s' τ lt step member x allow
    simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at allow
    rcases allow with (ind | ⟨⟨event,sort⟩,two⟩) | ⟨label,rfl⟩
    · exact clearIndependentAllocation valid (cleanFresh _) marked step ind
    · apply clear_of_separate_fresh (step.firingAt valid) x sort
      rw [← hTag]
      intro same
      have present : other x ∈ s'.premises := by rcases two with h | h <;> exact h.subset (by simp)
      have both := step.sameAllocation created valid (cleanFresh _) same (List.mem_map_of_mem (f := Fact.inst m.E τ) present) allocated
      have field := congrArg (fun ri : GroundRuleInstance FV PV m.E => ri.actions[2]?.bind fun a => a.args[0]?) both
      have different : m.cls (fr τ "MK") = m.cls (fr owner "MK") := by
        change Msg.cls m.T.sig.equations ((freshTerm "MK").inst τ) = Msg.cls m.T.sig.equations ((freshTerm "MK").inst owner)
        simpa only [Rule.inst,List.getElem?_map,event,mke,Option.map_some,Option.bind_some,Fact.inst,mkEvent,List.map_cons,List.map_nil,
          List.getElem?_cons_zero,Option.some.injEq] using field
      rcases two with h | h
      · exact (step.firingAt valid).distinctFreshPremises (cleanFresh _) (h.map (Fact.inst m.E τ)) (same.trans different.symm)
      · exact (step.firingAt valid).distinctFreshPremises (cleanFresh _) (h.map (Fact.inst m.E τ)) (different.trans same.symm)
    · have h : s' ∈ (rules m).filter (·.name == compromiseRule.name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr label⟩
      have names : (rules m).filter (·.name == compromiseRule.name) = [compromiseRule] := by cases m <;> rfl
      obtain rfl := List.mem_singleton.mp (names ▸ h)
      apply clear_of_separate_fresh (step.firingAt valid) _ rfl
      rw [← hTag]
      intro same
      obtain ⟨ρ,issued,account,key⟩ := fromShared valid step (List.getElem_mem (n := 1) (by decide))
      have id := account.symm.trans (sameAccount valid issued reg (key.trans same))
      apply quiet
      refine ⟨((k+1 : Nat) : Rat),?_⟩
      rw [← id]
      exact (step.firingAt valid).action compromiseRule.actions[1] (List.getElem_mem ..)) fire (Nat.le_refl _) p mem
  have choose : m.cls (fr owner "MK") ∈ select (masterCols m) (p.inst m.E σ) := by
    change _ ∈ (((masterCols m).lookup p.name).getD []).filterMap _
    rw [name,show (masterCols m).lookup "K" = some [0] by cases m <;> decide +kernel]
    exact List.mem_filterMap.mpr ⟨0,List.mem_singleton_self _,known⟩
  have bit := congrFun (safe _ choose) []
  rw [hTag] at bit
  exact Bool.noConfusion (show true = false from (decide_eq_true (rfl : tag = tag)).symm.trans bit)

end CorpusLarge.Visa
