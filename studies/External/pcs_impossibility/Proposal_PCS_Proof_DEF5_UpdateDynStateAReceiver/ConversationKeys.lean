import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.Trace
import TamarinDyLean.ProtocolProofs.AllocationActions
import TamarinDyLean.ProtocolProofs.PremiseBefore

namespace Proposal.ConversationKeys
open Tamarin.Semantics GroundExecution
abbrev T := Proposal.deep
abbrev R := T.rules
abbrev E := T.sig.equations
abbrev M := Msg FV PV
abbrev Q := MsgE FV PV E
abbrev Exe := Execution FV PV E
abbrev cls (x : M) := x.cls E
abbrev fr (σ : GSubst FV PV) (x : String) := σ ⟨x,.fresh⟩
abbrev msg (σ : GSubst FV PV) (x : String) := σ ⟨x,.msg⟩
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev old (σ : GSubst FV PV) := pair (msg σ "old_keys") (msg σ "latest")
abbrev next (σ : GSubst FV PV) := pair (old σ) (fr σ "new_rootkey")
abbrev initial (σ : GSubst FV PV) := pair (fr σ "rk") (fr σ "next_rk")
abbrev row (s : String) (xs : List Q) : GFact FV PV E := ⟨s,false,xs⟩
abbrev field {f g : GFact FV PV E} (eq : f = g) (i : Nat) := congrArg (fun h : GFact FV PV E => h.args[i]?) eq
def parties (σ : GSubst FV PV) := [cls (fr σ "uidA"),cls (fr σ "idA"),cls (fr σ "uidB"),cls (fr σ "idB")]
def fromArgs (xs : List Q) (offset : Nat) := (xs.drop offset).take 4

inductive Birth where | created | sent
def Birth.rule : Birth → Rule | .created => R[2] | .sent => R[3]
def Birth.secret : Birth → String | .created => "rk" | .sent => "new_rootkey"
def Birth.slot : Birth → Nat | .created => 2 | .sent => 1

structure Marker (ex : Exe) where
  kind : Birth
  index : Nat
  env : GSubst FV PV
  fire : Execution.Fired T ex index kind.rule env

abbrev Marker.key {ex} (a : Marker ex) := fr a.env a.kind.secret
private abbrev norm (x : Q) := (EquationModel.pairing FV PV).onClass pairing_respects x
private def occurs (leaf : M) : M → Prop
  | .app _ (x :: y :: _) => occurs leaf x ∨ y = leaf
  | x => x = leaf

/-- Root keys form a left-nested history. Each update adds a single freshly
allocated leaf on the right. Membership is invariant under the pair equations. -/
def Marker.has {ex} (a : Marker ex) (key : Q) := occurs (norm (cls a.key)) (norm key)
def Marker.atom {ex} (a : Marker ex) (key : Q) := norm key = norm (cls a.key)

theorem Marker.pair {ex} (a : Marker ex) (x y : M) :
    a.has (cls (pair x y)) ↔ a.has (cls x) ∨ a.atom (cls y) := Iff.rfl

theorem Marker.fresh {ex} (a : Marker ex) {i r σ} (step : Execution.Fired T ex i r σ) (v : String) :
    a.has (cls (fr σ v)) ↔ a.atom (cls (fr σ v)) := by
  obtain ⟨n,h⟩ := (show ∃ n, fr σ v = .fresh n from step.sorted ⟨v,.fresh⟩)
  rw [h]; rfl

theorem Marker.atomEq {ex} (a : Marker ex) {i r σ} (step : Execution.Fired T ex i r σ) (v : String)
    (marked : a.atom (cls (fr σ v))) : cls (fr σ v) = cls a.key := by
  obtain ⟨n,h⟩ := (show ∃ n, fr σ v = .fresh n from step.sorted ⟨v,.fresh⟩)
  obtain ⟨m,k⟩ := (show ∃ n, a.key = .fresh n from a.fire.sorted ⟨a.kind.secret,.fresh⟩)
  unfold Marker.atom at marked
  rw [h,k] at marked ⊢
  exact congrArg cls marked

private theorem slot (b : Birth) : b.rule.premises[b.slot]? = some (Execution.freshSlot ⟨b.secret,.fresh⟩) := by cases b <;> rfl

theorem Marker.other {ex} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a : Marker ex) {i r σ}
    (step : Execution.Fired T ex i r σ) (member : r ∈ T.protocolAndDeductionRules ++ [freshRule]) (v : String)
    (diff : Execution.otherByActions a.kind.rule ⟨a.kind.secret,.fresh⟩ r ⟨v,.fresh⟩ = true) :
    ¬ a.atom (cls (fr σ v)) := by
  intro hit
  apply step.otherByActions_ne a.fire valid (by decide +kernel) _ (slot a.kind) member diff (a.atomEq step v hit)
  generalize a.kind = k
  cases k <;> rfl

theorem Marker.same {ex} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a : Marker ex) {i σ}
    (step : Execution.Fired T ex i a.kind.rule σ) (hit : a.atom (cls (fr σ a.kind.secret))) :
    a.index = i ∧ parties σ = parties a.env := by
  have eq := a.atomEq step a.kind.secret hit
  have here := List.mem_map_of_mem (f := Fact.inst E σ) (List.mem_of_getElem? (slot a.kind))
  have there := List.mem_map_of_mem (f := Fact.inst E a.env) (List.mem_of_getElem? (slot a.kind))
  have tm := step.sameAllocationTime a.fire valid (by decide +kernel) eq here there
  have ground := step.sameAllocation a.fire valid (by decide +kernel) eq here there
  have ids := congrArg (fun g : GroundRuleInstance FV PV E => g.actions[0]?.map (fun f => fromArgs f.args 1)) ground
  refine ⟨tm.symm,?_⟩
  cases a with | mk k j τ issued => cases k <;> exact Option.some.inj ids

end Proposal.ConversationKeys
