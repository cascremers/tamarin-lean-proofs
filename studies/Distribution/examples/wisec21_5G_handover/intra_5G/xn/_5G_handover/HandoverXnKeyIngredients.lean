import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.TraceTheory
import TamarinDyLean.ProtocolProofs.StateProvenance
import TamarinDyLean.ProtocolProofs.AllocationCheck
import TamarinDyLean.ProtocolProofs.ProjectionBefore
import TamarinDyLean.ProtocolProofs.TaggedMessage
import TamarinDyLean.ProtocolProofs.GroundBindings

namespace «5G_xn_handover».KeySecurity
open Tamarin.Semantics GroundExecution Exposure CausalPredecessor

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev T := «5G_xn_handover».deep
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
abbrev seed := var "K_SEAF"
abbrev supi := var "SUPI"
abbrev kd (x y : M) : M := .app "KDF" [x,y]
abbrev Rev (ex : Exe) (owner : Q) (label : String) (m : M) :=
  ∃ t, ex.trace.actionOccursAt (row "Rev" [owner,cls (tag label m)]) t

inductive Issuer where | user | initial | reset deriving DecidableEq
def Issuer.rule : Issuer → Rule | .user => R[6] | .initial => R[7] | .reset => R[34]
def Issuer.slot : Issuer → Nat | .user => 0 | .initial => 3 | .reset => 4
def Issuer.secret : Issuer → Var | .user => supi | _ => seed
def Issuer.release : Issuer → Rule | .user => R[10] | _ => R[11]
def Issuer.marker : Issuer → String | .user => "UserEquipment" | .initial => "Subscribe" | .reset => "Reset"
def Issuer.label : Issuer → String | .user => "SUPI" | _ => "K_SEAF"
theorem atSlot (k : Issuer) : k.rule.premises[k.slot]? = some (Execution.freshSlot k.secret) := by cases k <;> rfl
theorem clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel

abbrev pairParts {a b c d : M} (h : cls (.app "pair" [a,b]) = cls (.app "pair" [c,d])) :=
  pairClassParts (by decide +kernel) (by decide +kernel) h

theorem disclosureOwner {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Issuer)
    {i j σ τ} (reveal : Execution.Fired T ex i k.release σ)
    (issued : Execution.Fired T ex j k.rule τ) (same : cls (σ k.secret) = cls (τ k.secret)) :
    cls (σ supi) = cls (τ supi) := by
  have epoch (e : Issuer) (which : e ≠ .user) {v j ρ τ}
      (step : Execution.Fired T ex v R[11] ρ) (source : Execution.Fired T ex j e.rule τ)
      (equal : cls (ρ seed) = cls (τ seed)) : cls (ρ supi) = cls (τ supi) := by
    obtain ⟨ep,hm,θ,u,_,made,eq⟩ := step.origin valid R[11].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[7],R[7].conclusions[0]),(R[34],R[34].conclusions[0])] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    have relate (d : Issuer) (dEpoch : d ≠ .user) (start : Execution.Fired T ex u d.rule θ)
        (owner : cls (θ supi) = cls (ρ supi)) (value : cls (θ seed) = cls (ρ seed)) : cls (ρ supi) = cls (τ supi) := by
      have frslot (a : Issuer) (epoch : a ≠ .user) : Execution.freshSlot seed ∈ a.rule.premises := by
        cases a <;> first | contradiction | exact List.mem_of_getElem? (atSlot .initial) | exact List.mem_of_getElem? (atSlot .reset)
      have ruleEq := start.sameAllocation source valid clean (value.trans equal)
        (List.mem_map_of_mem (f := Fact.inst E θ) (frslot d dEpoch)) (List.mem_map_of_mem (f := Fact.inst E τ) (frslot e which))
      have args := congrArg (fun g : GroundRuleInstance FV PV E => g.conclusions[0]?.bind fun f => f.args[0]?) ruleEq
      cases d <;> cases e <;> first | contradiction | exact owner.symm.trans (Option.some.inj args)
    rcases hm with rfl | rfl
    · exact relate .initial (by decide) made (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq))
        (pairParts (a := .pub "K_SEAF".toUTF8) (c := .pub "K_SEAF".toUTF8)
          (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) eq))).2
    · exact relate .reset (by decide) made (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq))
        (pairParts (a := .pub "K_SEAF".toUTF8) (c := .pub "K_SEAF".toUTF8)
          (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) eq))).2
  cases k with
  | user => exact same
  | initial => exact epoch .initial (by decide) reveal issued same
  | reset => exact epoch .reset (by decide) reveal issued same

def rawCols (k : Issuer) : Columns :=
  match k with
  | .user => [("In",[0]),
  ("Intermediate_key",[3]),
  ("K",[0]),
  ("Ltk_sym",[2]),
  ("N2",[0]),
  ("N3",[0]),
  ("NG_RAN",[0]),
  ("Out",[0]),
  ("RcvS",[0,3]),
  ("Sec",[0,3]),
  ("Session_key",[2]),
  ("SndS",[0,3]),
  ("St_1_SRAN",[2,5]),
  ("St_1_TRAN",[3,4]),
  ("St_1_UE",[1]),
  ("St_2_SRAN",[3]),
  ("St_2_TRAN",[3,4]),
  ("St_2_UE",[1]),
  ("St_3_CN",[3]),
  ("St_3_SRAN",[3,4,5,6]),
  ("St_3_TRAN",[3]),
  ("St_3_UE",[1]),
  ("St_4_CN",[1]),
  ("St_4_SRAN",[4]),
  ("St_4_TRAN",[3]),
  ("St_4_UE",[1]),
  ("St_5_TRAN",[3]),
  ("St_5_UE",[1]),
  ("Xn",[1])]
  | _ => [("In",[0]),
  ("Intermediate_key",[3]),
  ("K",[0]),
  ("Ltk_sym",[0]),
  ("N2",[0]),
  ("N3",[0]),
  ("NG_RAN",[0]),
  ("Out",[0]),
  ("RcvS",[0,3]),
  ("Sec",[0,3]),
  ("Session_key",[2]),
  ("SndS",[0,3]),
  ("St_1_SRAN",[2,5]),
  ("St_1_TRAN",[3,4]),
  ("St_1_UE",[1]),
  ("St_2_SRAN",[3]),
  ("St_2_TRAN",[3,4]),
  ("St_2_UE",[1]),
  ("St_3_CN",[3]),
  ("St_3_SRAN",[3,4,5,6]),
  ("St_3_TRAN",[3]),
  ("St_3_UE",[1]),
  ("St_4_CN",[1]),
  ("St_4_SRAN",[4]),
  ("St_4_TRAN",[3]),
  ("St_4_UE",[1]),
  ("St_5_TRAN",[3]),
  ("St_5_UE",[0,1]),
  ("UE",[0]),
  ("Xn",[1])]
private def mayUse (k : Issuer) (r : Rule) (v : Var) :=
  v.sort == .fresh && r.premises.contains (Execution.freshSlot v) &&
    (r.actions.all (·.name != k.marker) ||
     decide ([Execution.freshSlot v, Execution.freshSlot k.secret].Sublist r.premises) ||
     decide ([Execution.freshSlot k.secret, Execution.freshSlot v].Sublist r.premises))
private def extra (k : Issuer) (r : Rule) (v : Var) :=
  mayUse k r v || (r.name == k.release.name && v == k.secret)

private theorem checked (k : Issuer) : rules.all (ProjectionFlow.check operation (rawCols k) (extra k)) = true := by
  cases k <;> decide +kernel


private theorem otherKey {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Issuer)
    {i j r σ τ v} (step : Execution.Fired T ex i r σ) (issue : Execution.Fired T ex j k.rule τ)
    (member : r ∈ rules) (other : mayUse k r v = true) : cls (σ v) ≠ cls (τ k.secret) := by
  simp only [mayUse,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,decide_eq_true_eq] at other
  rcases other with ⟨⟨_,fresh⟩,disj⟩
  have allocated := List.mem_of_getElem? (atSlot k)
  rcases disj with (absent | vk) | kv
  · exact step.separateByAction issue valid clean (.var v) (.var k.secret) fresh allocated k.marker
      (by cases k <;> decide +kernel) absent
  all_goals
    by_cases marks : r.actions.all (·.name != k.marker) = true
    · exact step.separateByAction issue valid clean (.var v) (.var k.secret) fresh allocated k.marker
        (by cases k <;> decide +kernel) marks
    have pool : rules.filter (fun s => !(s.actions.all (·.name != k.marker))) = [k.rule] := by
      cases k <;> rfl
    have hit : r ∈ rules.filter (fun s => !(s.actions.all (·.name != k.marker))) :=
      List.mem_filter.mpr ⟨member,by simpa using marks⟩
    have same := List.mem_singleton.mp (pool ▸ hit)
    subst r
    apply step.separateSlots issue valid clean (.var k.secret) (.var v) k.slot (atSlot k)
  · exact .inr vk
  · exact .inl kv

private abbrev atoms (n : Nat) (m : FV) : Bits := fun _ => decide (m = n)
private theorem laws (n : Nat) : (ProjectionFlow.algebra operation (atoms n)).Respects E :=
  Exposure.respects (by decide +kernel) n
/-- A raw seed or subscriber identity stays out of the selected network facts
until its explicit reveal for the subscriber that owns it. -/
theorem rawInput {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Issuer)
    {j τ n} (issue : Execution.Fired T ex j k.rule τ) (value : τ k.secret = .fresh n)
    (quiet : ¬ Rev ex (cls (τ supi)) k.label (τ k.secret)) {v r ρ} (used : Execution.Fired T ex v r ρ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) : ProjectionFlow.Safe (laws n) (rawCols k) (p.inst E ρ) := by
  classical
  apply used.premise_invariant valid (ProjectionFlow.Safe (laws n) (rawCols k)) _ p mem
  intro i r σ step member pre p hp
  apply ProjectionFlow.preserves (T := T) (laws n) (rawCols k) step.sorted _ (List.all_eq_true.mp (checked k) r member) _ pre p hp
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
    have found : r ∈ rules.filter (fun s => s.name == k.release.name) := List.mem_filter.mpr ⟨member,nm⟩
    have one : rules.filter (fun s => s.name == k.release.name) = [k.release] := by cases k <;> rfl
    rw [one] at found
    obtain rfl := List.mem_singleton.mp found
    obtain ⟨m,raw⟩ := (show ∃ m : Nat, σ k.secret = .fresh m from by cases k <;> first | exact step.sorted supi | exact step.sorted seed)
    change (ProjectionFlow.algebra operation (atoms n)).eval (σ k.secret) = clear
    rw [raw]; funext z; apply decide_eq_false
    rintro rfl
    have same := raw.trans value.symm
    have owner := disclosureOwner valid k step issue (congrArg cls same)
    refine quiet ⟨((i+1 : Nat) : Rat),?_⟩
    have seen : ex.trace.actionOccursAt (row "Rev" [cls (σ supi),cls (tag k.label (σ k.secret))]) ((i+1 : Nat) : Rat) := by
      cases k <;> first | exact (step.firingAt valid).action R[10].actions[0] (List.getElem_mem ..) | exact (step.firingAt valid).action R[11].actions[0] (List.getElem_mem ..)
    rwa [owner,same] at seen

/-- The selected raw secret cannot be supplied as an argument to a public
operation while its subscriber has issued no corresponding reveal. -/
theorem noPublicInput {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (k : Issuer)
    {j τ} (issue : Execution.Fired T ex j k.rule τ)
    (quiet : ¬ Rev ex (cls (τ supi)) k.label (τ k.secret)) {i r ρ} (used : Execution.Fired T ex i r ρ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (input : p.inst E ρ = ⟨"K",true,[cls (τ k.secret)]⟩) : False := by
  obtain ⟨n,value⟩ := (show ∃ n : Nat, τ k.secret = .fresh n from by
    cases k <;> first | exact issue.sorted supi | exact issue.sorted seed)
  have safe := rawInput valid k issue value quiet used p mem
  rw [input] at safe
  have observed : cls (τ k.secret) ∈ select (rawCols k) (⟨"K",true,[cls (τ k.secret)]⟩ : GFact FV PV E) := by
    cases k <;> exact List.mem_singleton_self _
  have bit := congrFun (safe _ observed) []
  rw [value] at bit
  change decide (n = n) = false at bit
  simp at bit

end «5G_xn_handover».KeySecurity
