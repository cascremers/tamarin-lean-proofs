import Distribution.examples.esorics23_bluetooth.models.Shared.BluetoothFunctionalityProofs
import TamarinDyLean.ProtocolProofs.AllocationShape
import TamarinDyLean.ProtocolProofs.ProjectionFlow

/-!
For a one-way pairing channel, an output is allocated in a particular rule.
Mark the fresh values allocated by any rule with that conclusion. Some fields
must carry a mark, and other fields must be clear under a projection of the
equational theory. A rule requiring both for the same variable cannot fire.
-/

namespace Bluetooth.Channel
open Tamarin.Semantics Tamarin.Semantics.Exposure
open Bluetooth.Functionality
namespace Flow
open Tamarin.Semantics.Exposure.ProjectionFlow

structure Certificate where
  source : String
  marked : Columns
  unmarked : Columns
  dead : List String
  blocked : List String

variable {T : Theory} {ex : Execution FV PV T.sig.equations}

def issues (source : String) (r : Rule) : Bool :=
  (r.conclusions.map Fact.name).contains source

def origin (T : Theory) (ex : Execution FV PV T.sig.equations) (source : String) (n : FV) : Prop :=
  ∃ i r σ, Execution.Fired T ex i r σ ∧ issues source r = true ∧
    ⟨"Fr", false, [Msg.cls T.sig.equations (.fresh n)]⟩ ∈ (r.inst T.sig.equations σ).premises

noncomputable def marks (T : Theory) (ex : Execution FV PV T.sig.equations) (source : String) (n : FV) : Bits := by
  classical
  exact fun _ => decide (origin T ex source n)

def allocatedBy (source : String) (b : Bool) (r : Rule) (v : Var) : Bool :=
  v.sort == .fresh && r.premises.contains ⟨"Fr",false,[.var v]⟩ && issues source r == b

variable {ops : Tamarin.Semantics.FunctionSymbolName → ArgumentView} {c : Certificate}

theorem allocation {i r σ} (fire : Execution.Fired T ex i r σ)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (v : Var) {source : String} {b : Bool} (slot : allocatedBy source b r v = true) :
    environment ops (marks T ex source) σ v = (fun _ => b) := by
  classical
  simp only [allocatedBy, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at slot
  obtain ⟨⟨sort,has⟩,issuer⟩ := slot
  have domain := fire.sorted v
  rw [sort] at domain
  obtain ⟨n,value⟩ := domain
  have fresh := List.mem_map_of_mem (f := Fact.inst T.sig.equations σ) has
  have prem : ⟨"Fr",false,[Msg.cls T.sig.equations (.fresh n)]⟩ ∈ (r.inst T.sig.equations σ).premises := by
    simpa only [Rule.inst,Fact.inst,List.map_cons,List.map_nil,Term.inst_var,value] using fresh
  unfold environment
  rw [value]
  funext path
  change decide (origin T ex source n) = b
  cases b with
  | true => exact decide_eq_true ⟨i,r,σ,fire,issuer,prem⟩
  | false =>
    apply decide_eq_false
    rintro ⟨j,s,τ,other,yes,mem⟩
    have same := fire.sameAllocation other valid clean rfl prem mem
    have names := congrArg (fun g : GroundRuleInstance FV PV T.sig.equations =>
      g.conclusions.map Fact.name) same
    simp only [Rule.inst, List.map_map, Function.comp_def, Fact.inst] at names
    unfold issues at issuer yes
    rw [names, yes] at issuer
    contradiction

def carries (c : Certificate) (r : Rule) : Bool :=
  (r.conclusions ++ r.actions).all fun p => (select c.marked p).all fun t =>
    match t with
    | .var v => allocatedBy c.source true r v ||
      (r.premises.flatMap (select c.marked)).contains (.var v)
    | _ => false

def Tagged {E} {atoms} (ok : (algebra ops atoms).Respects E) (cols : Columns) (f : GFact FV PV E) :=
  ∀ x ∈ select cols f, (algebra ops atoms).onClass ok x = (fun _ => true)

def preservesBoth (ops : FunctionSymbolName → ArgumentView) (c : Certificate) (r : Rule) :=
  r.premises.any (fun p => c.dead.contains p.name) ||
    (ProjectionFlow.check ops c.unmarked (allocatedBy c.source false) r && carries c r)

def clash (ops : FunctionSymbolName → ArgumentView) (c : Certificate) (r : Rule) :=
  !(c.blocked.contains r.name) || (ProjectionFlow.inputs ops c.unmarked r).any
    (fun v => (r.premises.flatMap (select c.marked)).contains (.var v))

private theorem tagInput {atoms} (ok : (algebra ops atoms).Respects T.sig.equations)
    {r : Rule} {σ : GSubst FV PV}
    (pre : ∀ p ∈ r.premises, Tagged ok c.marked (p.inst _ σ))
    {v : Var} (mem : (Term.var v : TheoryTerm) ∈ r.premises.flatMap (select c.marked)) :
    environment ops atoms σ v = (fun _ => true) := by
  obtain ⟨p,hp,selected⟩ := List.mem_flatMap.mp mem
  have g := List.mem_map_of_mem (f := fun t : TheoryTerm => (t.inst σ).cls T.sig.equations) selected
  rw [← select_inst] at g
  exact pre p hp _ g

theorem blocked (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (ok : (algebra ops (marks T ex c.source)).Respects T.sig.equations)
    (absent : closed T c.dead = true)
    (preserve : (T.protocolAndDeductionRules ++ [freshRule]).all (preservesBoth ops c) = true)
    (conflict : (T.protocolAndDeductionRules ++ [freshRule]).all (clash ops c) = true)
    {i r σ} (fire : Execution.Fired T ex i r σ)
    (member : r ∈ T.protocolAndDeductionRules ++ [freshRule]) (name : r.name ∈ c.blocked) :
    False := by
  let property := fun p : GFact FV PV T.sig.equations =>
    p.name ∉ c.dead ∧ ProjectionFlow.Safe ok c.unmarked p ∧ Tagged ok c.marked p
  have step : ∀ {i r σ}, Execution.Fired T ex i r σ →
      r ∈ T.protocolAndDeductionRules ++ [freshRule] →
      (∀ p ∈ r.premises, property (p.inst _ σ)) →
      ∀ p ∈ r.conclusions ++ r.actions, property (p.inst _ σ) := by
    intro j s τ here hs ih p hp
    have live : s.premises.any (fun a => c.dead.contains a.name) = false := by
      exact List.any_eq_false.mpr fun a ha => by
        have h : a.name ∉ c.dead := (ih a ha).1
        simp [h]
    have closedRule := List.all_eq_true.mp absent s hs
    simp only [live, List.contains_nil, Bool.or_false] at closedRule
    have checked := List.all_eq_true.mp preserve s hs
    simp only [preservesBoth,live,Bool.false_or,Bool.and_eq_true] at checked
    refine ⟨?_,?_,?_⟩
    · simpa [Fact.inst] using List.all_eq_true.mp closedRule p hp
    · exact ProjectionFlow.preserves (T := T) ok _ here.sorted _ checked.1
        (fun v slot => allocation here valid clean v slot) (fun a ha => (ih a ha).2.1) p hp
    · intro x hx
      rw [select_inst] at hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      have yes := List.all_eq_true.mp (List.all_eq_true.mp checked.2 p hp) t ht
      cases t with
      | var v =>
        rcases Bool.or_eq_true_iff.mp yes with first | earlier
        · exact allocation here valid clean v first
        · exact tagInput (T := T) (c := c) (r := s) (σ := τ) ok
            (fun a ha => (ih a ha).2.2) (List.contains_iff_mem.mp earlier)
      | _ => contradiction
  have pre := fire.premise_invariant valid property step
  have both := List.all_eq_true.mp conflict r member
  simp only [clash,List.contains_iff_mem.mpr name,Bool.not_true,Bool.false_or] at both
  obtain ⟨v,input,marked⟩ := List.any_eq_true.mp both
  have tag := tagInput (T := T) (c := c) (r := r) (σ := σ) (v := v) ok
    (fun p hp => (pre p hp).2.2) (List.contains_iff_mem.mp marked)
  obtain ⟨a,ha,field⟩ := List.mem_flatMap.mp input
  obtain ⟨p,hp,selected⟩ := List.mem_flatMap.mp ha
  have g := List.mem_map_of_mem (f := fun t : TheoryTerm => (t.inst σ).cls T.sig.equations) selected
  rw [← select_inst] at g
  have zero := (ProjectionFlow.encode ops a).clear_fields _ ((ProjectionFlow.sound ops
    (marks T ex c.source) σ a).trans ((pre p hp).2.1 _ g)) v field
  exact Bool.noConfusion (show true = false from congrFun (tag.symm.trans zero) [])

end Flow
end Bluetooth.Channel
