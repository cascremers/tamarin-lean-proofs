import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.TraceTheory
import TamarinDyLean.ProtocolProofs.StateProvenance
import TamarinDyLean.ProtocolProofs.AllocationCheck
import TamarinDyLean.ProtocolProofs.ProjectionBefore
import TamarinDyLean.ProtocolProofs.TaggedMessage
import TamarinDyLean.ProtocolProofs.GroundBindings

namespace «5G_n2_handover».Seaf
open Tamarin.Semantics GroundExecution Exposure CausalPredecessor

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev T := «5G_n2_handover».deep
abbrev E := T.sig.equations
abbrev R := T.rules
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
abbrev Exe := Execution FV PV E
abbrev M := Msg FV PV
abbrev Q := MsgE FV PV E
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev row (s : String) (xs : List Q) : GFact FV PV E := ⟨s,false,xs⟩
abbrev tag (s : String) (x : M) : M := .app "pair" [.pub s.toUTF8,x]
abbrev var (s : String) : Var := ⟨s,.fresh⟩
abbrev key := var "K_SEAF"
abbrev cn := var "CN_ID"

inductive Epoch where | initial | reset
def Epoch.rule : Epoch → Rule | .initial => R[8] | .reset => R[44]
def Epoch.slot : Epoch → Nat | .initial => 5 | .reset => 6
def Epoch.marker : Epoch → String | .initial => "Subscribe" | .reset => "Reset"
theorem atSlot (k : Epoch) : k.rule.premises[k.slot]? = some (Execution.freshSlot key) := by cases k <;> rfl
theorem clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel

/-- The core network retains the key and its owner in columns 1 and 0, including
the two optional identity procedures. Only initialization and reset introduce them. -/
def cnViews : List TermProjection :=
  ["St_1_CN","St_2_CN","St_3_CN","St_4_CN","St_5_CN","St_6_CN","St_6a_CN","St_6b_CN",
   "St_7_CN","St_8_CN","St_9_CN"].map fun name => ⟨name,false,[.arg 0,.arg 1]⟩
abbrev starts := [(R[8],R[8].conclusions[7]),(R[44],R[44].conclusions[7])]
theorem cnChecked : rules.all (StateProvenance.check cnViews starts) = true := by decide +kernel

theorem issuingEpoch {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (finish : Execution.Fired T ex i R[43] σ) :
    ∃ (k : Epoch), ∃ j τ, Execution.Fired T ex j k.rule τ ∧
      cls (τ cn) = cls (σ cn) ∧ cls (τ key) = cls (σ key) := by
  obtain ⟨ep,mem,τ,j,_,issued,eq⟩ := StateProvenance.originIn cnViews starts cnChecked valid finish
    R[43].premises[0] (List.getElem_mem ..) (k := [cls (σ cn),cls (σ key)]) rfl
  change ep ∈ [_,_] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · have eqs := Option.some.inj (show some [cls (τ cn),cls (τ key)] = some [cls (σ cn),cls (σ key)] from eq)
    exact ⟨.initial,j,τ,issued,(List.cons.inj eqs).1,(List.cons.inj (List.cons.inj eqs).2).1⟩
  · have eqs := Option.some.inj (show some [cls (τ cn),cls (τ key)] = some [cls (σ cn),cls (σ key)] from eq)
    exact ⟨.reset,j,τ,issued,(List.cons.inj eqs).1,(List.cons.inj (List.cons.inj eqs).2).1⟩

private abbrev pairParts {a b c d : M} (h : cls (.app "pair" [a,b]) = cls (.app "pair" [c,d])) :=
  pairClassParts (by decide +kernel) (by decide +kernel) h

/-- Both kinds of allocation write the owner to the same persistent credential.
A reveal of that key therefore names the owner that finished the handover. -/
theorem revealOwner {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k : Epoch) {i j σ τ} (reveal : Execution.Fired T ex i R[12] σ)
    (issued : Execution.Fired T ex j k.rule τ) (same : cls (σ key) = cls (τ key)) :
    cls (σ cn) = cls (τ cn) := by
  obtain ⟨ep,mem,ρ,u,_,source,eq⟩ := reveal.origin valid R[12].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0]),(R[44],R[44].conclusions[0])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  have relate (s : Epoch) (made : Execution.Fired T ex u s.rule ρ)
      (owner : cls (ρ cn) = cls (σ cn)) (value : cls (ρ key) = cls (σ key)) : cls (σ cn) = cls (τ cn) := by
    have eqRule := made.sameAllocation issued valid clean (value.trans same)
      (List.mem_map_of_mem (f := Fact.inst E ρ) (List.mem_of_getElem? (atSlot s)))
      (List.mem_map_of_mem (f := Fact.inst E τ) (List.mem_of_getElem? (atSlot k)))
    have eqOwner := congrArg (fun g : GroundRuleInstance FV PV E => g.conclusions[0]?.bind fun f => f.args[1]?) eqRule
    cases s <;> cases k <;> exact owner.symm.trans (Option.some.inj eqOwner)
  rcases mem with rfl | rfl
  · exact relate .initial source (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) eq))
      (pairParts (a := .pub "K_SEAF".toUTF8) (c := .pub "K_SEAF".toUTF8)
        (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) eq))).2
  · exact relate .reset source (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) eq))
      (pairParts (a := .pub "K_SEAF".toUTF8) (c := .pub "K_SEAF".toUTF8)
        (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) eq))).2

def cols : Columns :=
[("HSS",[0,1]),
  ("In",[0]),
  ("Intermediate_key",[3]),
  ("K",[0]),
  ("Ltk_sym",[0]),
  ("N2",[0,1]),
  ("NG_RAN",[0]),
  ("Out",[0]),
  ("PDU_Session",[0]),
  ("Sec",[0,3]),
  ("Session_key",[2]),
  ("SndS",[0,3]),
  ("St_1_CN",[3,5]),
  ("St_1_SRAN",[0,2,3]),
  ("St_1_UE",[1,10]),
  ("St_2_SRAN",[2]),
  ("St_2_UE",[0,1,10]),
  ("St_3_CN",[5]),
  ("St_3_UE",[0,1,10]),
  ("St_4_TRAN",[0]),
  ("St_4_UE",[0,1,10]),
  ("St_4a_UE",[1,10]),
  ("St_4b_UE",[0,1,10]),
  ("St_5_UE",[0,1,5]),
  ("UE",[0,1])]
private def mayUse (k : Epoch) (r : Rule) (v : Var) :=
  v.sort == .fresh && r.premises.contains (Execution.freshSlot v) &&
    (r.actions.all (·.name != k.marker) ||
     decide ([Execution.freshSlot v, Execution.freshSlot key].Sublist r.premises) ||
     decide ([Execution.freshSlot key, Execution.freshSlot v].Sublist r.premises))
private def extra (k : Epoch) (r : Rule) (v : Var) :=
  mayUse k r v || (r.name == R[12].name && v == key)

private theorem checked (k : Epoch) : rules.all (ProjectionFlow.check operation cols (extra k)) = true := by
  cases k <;> decide +kernel


private theorem otherKey {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Epoch)
    {i j r σ τ v} (step : Execution.Fired T ex i r σ) (issue : Execution.Fired T ex j k.rule τ)
    (member : r ∈ rules) (other : mayUse k r v = true) : cls (σ v) ≠ cls (τ key) := by
  simp only [mayUse,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,decide_eq_true_eq] at other
  rcases other with ⟨⟨_,fresh⟩,disj⟩
  have allocated := List.mem_of_getElem? (atSlot k)
  rcases disj with (absent | vk) | kv
  · exact step.separateByAction issue valid clean (.var v) (.var key) fresh allocated k.marker
      (by cases k <;> decide +kernel) absent
  all_goals
    by_cases marks : r.actions.all (·.name != k.marker) = true
    · exact step.separateByAction issue valid clean (.var v) (.var key) fresh allocated k.marker
        (by cases k <;> decide +kernel) marks
    have pool : rules.filter (fun s => !(s.actions.all (·.name != k.marker))) = [k.rule] := by
      cases k <;> rfl
    have hit : r ∈ rules.filter (fun s => !(s.actions.all (·.name != k.marker))) :=
      List.mem_filter.mpr ⟨member,by simpa using marks⟩
    have same := List.mem_singleton.mp (pool ▸ hit)
    subst r
    apply step.separateSlots issue valid clean (.var key) (.var v) k.slot (atSlot k)
  · exact .inr vk
  · exact .inl kv

private abbrev atoms (n : Nat) (m : FV) : Bits := fun _ => decide (m = n)
private theorem laws (n : Nat) : (ProjectionFlow.algebra operation (atoms n)).Respects E :=
  Exposure.respects (by decide +kernel) n
abbrev Rev (ex : Exe) (owner : Q) (m : M) :=
  ∃ t, ex.trace.actionOccursAt (row "Rev" [owner,cls (tag "K_SEAF" m)]) t

private theorem preservesSeed {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Epoch)
    {j τ n} (issue : Execution.Fired T ex j k.rule τ) (quiet : ¬ Rev ex (cls (τ cn)) (τ key)) (value : τ key = .fresh n) :
    ∀ {i r σ}, Execution.Fired T ex i r σ → r ∈ rules →
      (∀ p ∈ r.premises, ProjectionFlow.Safe (laws n) cols (p.inst E σ)) →
      ∀ p ∈ r.conclusions ++ r.actions, ProjectionFlow.Safe (laws n) cols (p.inst E σ) := by
  classical
  intro i r σ step member pre p hp
  apply ProjectionFlow.preserves (T := T) (laws n) cols step.sorted _ (List.all_eq_true.mp (checked k) r member) _ pre p hp
  intro v allowed
  rcases Bool.or_eq_true_iff.mp allowed with other | release
  · have h := otherKey valid k step issue member other
    have sort : v.sort = .fresh := by
      simp only [mayUse,Bool.and_eq_true,beq_iff_eq] at other
      exact other.1.1
    obtain ⟨m,raw⟩ := (show ∃ m : Nat, σ v = .fresh m from by have h := step.sorted v; rw [sort] at h; exact h)
    change (ProjectionFlow.algebra operation (atoms n)).eval (σ v) = clear
    rw [raw]; funext z; apply decide_eq_false
    rintro rfl; exact h (congrArg cls (raw.trans value.symm))
  · obtain ⟨nm,ev⟩ := Bool.and_eq_true_iff.mp release
    obtain rfl := beq_iff_eq.mp ev
    have found : r ∈ rules.filter (fun s => s.name == R[12].name) := List.mem_filter.mpr ⟨member,nm⟩
    change r ∈ [R[12]] at found
    obtain rfl := List.mem_singleton.mp found
    obtain ⟨m,raw⟩ := step.sorted key
    change (ProjectionFlow.algebra operation (atoms n)).eval (σ key) = clear
    rw [raw]; funext z; apply decide_eq_false
    rintro rfl
    have same := raw.trans value.symm
    have owner := revealOwner valid k step issue (congrArg cls same)
    refine quiet ⟨((i+1 : Nat) : Rat),?_⟩
    have seen := (step.firingAt valid).action R[12].actions[1] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "Rev" [cls (σ cn),cls (tag "K_SEAF" (σ key))]) _ at seen
    rwa [owner,same] at seen

theorem privateInput {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Epoch)
    {j τ} (issue : Execution.Fired T ex j k.rule τ) (quiet : ¬ Rev ex (cls (τ cn)) (τ key)) {i r σ} (step : Execution.Fired T ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (input : p.inst E σ = ⟨"K",true,[cls (τ key)]⟩) : False := by
  obtain ⟨n,value⟩ := issue.sorted key
  have inv := step.premise_invariant valid (ProjectionFlow.Safe (laws n) cols) (preservesSeed valid k issue quiet value) p mem
  rw [input] at inv
  have bit := congrFun (inv (cls (τ key)) (List.mem_singleton_self _)) []
  rw [value] at bit
  change decide (n = n) = false at bit
  simp at bit

theorem unlearned {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Epoch)
    {j τ} (issue : Execution.Fired T ex j k.rule τ) (quiet : ¬ Rev ex (cls (τ cn)) (τ key)) :
    ¬ ∃ t, ex.trace.actionOccursAt (row "K" [cls (τ key)]) t := by
  classical
  rintro ⟨t,known⟩
  obtain ⟨n,value⟩ := issue.sorted key
  have inv := Execution.valid_action_invariant valid (ProjectionFlow.Safe (laws n) cols) (preservesSeed valid k issue quiet value) known
  have bit := congrFun (inv (cls (τ key)) (List.mem_singleton_self _)) []
  rw [value] at bit
  change decide (n = n) = false at bit
  simp at bit

end «5G_n2_handover».Seaf
