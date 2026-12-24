import Distribution.examples.sapic.export.SSH.Shared.SshBoundedChannelPublic
import Distribution.examples.sapic.export.SSH.Shared.SshBoundedVerification

namespace SSH.Bounded.Channel
open Tamarin.Semantics CausalPredecessor
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

/-- State projections start at the emitting rule and follow the named variables
through the subsequent control states of this process. -/
def pathViews (start stop : Nat) (vars : List Var) : List TermProjection :=
  let localFacts (r : Rule) := r.conclusions.filter (fun f => !(["K","In","Out","Fr"] : List String).contains f.name)
  let reached := (R.extract (start+1) stop).foldl (fun (facts : List (Fact TheoryTerm)) r =>
    if r.premises.any (fun p => facts.any (fun f => f.name == p.name)) then localFacts r ++ facts else facts)
    (localFacts (ruleAt start))
  reached.filterMap fun f => do
    let ids ← vars.mapM (fun v => f.args.idxOf? (.var v))
    pure ⟨f.name,f.persistent,ids.map KeyExpr.arg⟩

theorem earlierState {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ)
    (start stop : Nat) (vars : List Var) (xs : List C) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (checked : rules.all (StateProvenance.check (pathViews start stop vars) (origins start)) = true)
    (held : StateProvenance.key keyAlgebra (pathViews start stop vars) (p.inst E σ) = some xs) :
    ∃ j τ, j < i ∧ Fire ex j (ruleAt start) τ ∧
      StateProvenance.key keyAlgebra (pathViews start stop vars) ((conc0 start).inst E τ) = some xs := by
  obtain ⟨ep,found,τ,j,lt,made,same⟩ := StateProvenance.originIn (T := deep)
    (pathViews start stop vars) (origins start) checked valid fire p mem held
  obtain rfl := List.mem_singleton.mp found
  exact ⟨j,τ,lt,made,same⟩

abbrev scalar (s : String) : Var := ⟨s,.fresh⟩
abbrev msg (s : String) : Var := ⟨s,.msg⟩
abbrev EphemeralSlot (n : Nat) (v : Var) :=
  (n = 15 ∧ v = scalar "a.1") ∨ (n = 64 ∧ v = scalar "b.1") ∨ (n = 95 ∧ v = scalar "aR.1")

theorem liveSlot {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ) (v : Var) (n : Nat)
    (which : EphemeralSlot n v) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (held : holdsKey v (p.inst E σ) (Q (σ v))) : Live ex (Q (share (σ v))) := by
  have check : rules.all (StateProvenance.check (keyViews v) (origins n)) = true := by
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨ep,found,τ,j,_,made,same⟩ := StateProvenance.originIn (T := deep) (keyViews v) (origins n) check valid fire p mem held
  obtain rfl := List.mem_singleton.mp found
  have eq : Q (τ v) = Q (σ v) := by
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact (List.cons.inj (Option.some.inj same)).1
  obtain ⟨k,value,chosen⟩ := allocation valid made v
    (by rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl)
    (by rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact .tail _ (.head _))
  refine ⟨k,?_,shareCong (eq.symm.trans (congrArg Q value))⟩
  rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact chosen

theorem livePeer {ex i σ} (remote : Bool) (valid : Valid ex) (fire : Fire ex i (ruleAt (acceptNo remote)) σ)
    (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) :
    Live ex (Q (V σ (peer remote))) := by
  obtain ⟨_,_,_,_,ev⟩ := accepted remote valid fire adm θ sorts
  obtain ⟨ep,found,τ,j,made,_,same⟩ := Execution.fired_of_action (T := deep) valid ev
  change ep ∈ [(ruleAt 66,act0 66)] at found
  obtain rfl := List.mem_singleton.mp found
  have b : Q (share (F τ "b.1")) = Q (V σ (peer remote)) := congrArg (field 1) same
  exact b ▸ liveSlot valid made (scalar "b.1") 64 (.inr (.inl ⟨rfl,rfl⟩)) (arg0 66) (.head _) rfl

abbrev receiveKeyNo (remote : Bool) := if remote then 124 else 37
theorem liveReceiver {ex i σ} (remote : Bool) (valid : Valid ex) (fire : Fire ex i (ruleAt (receiveKeyNo remote)) σ)
    (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) :
    Live ex (Q (V σ (peer remote))) ∧ Live ex (Q (share (F σ (ephemeral remote)))) := by
  let v := msg (peer remote)
  obtain ⟨j,τ,_,made,proj⟩ := earlierState valid fire (acceptNo remote) (receiveKeyNo remote) [v]
    [Q (σ v)] (arg0 (receiveKeyNo remote)) (by cases remote <;> exact .head _)
    (by cases remote <;> decide +kernel) (by cases remote <;> rfl)
  have same : Q (τ v) = Q (σ v) := by cases remote <;> exact (List.cons.inj (Option.some.inj proj)).1
  refine ⟨same ▸ livePeer remote valid made adm θ sorts,?_⟩
  cases remote
  · exact liveSlot valid fire _ 15 (.inl ⟨rfl,rfl⟩) (arg0 37) (.head _) rfl
  · exact liveSlot valid fire _ 95 (.inr (.inr ⟨rfl,rfl⟩)) (arg0 124) (.head _) rfl

end
end SSH.Bounded.Channel
