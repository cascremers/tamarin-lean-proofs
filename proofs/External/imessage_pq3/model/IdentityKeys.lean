import External.imessage_pq3.model.SignatureViews
import TamarinDyLean.ProtocolProofs.AllocationCheck

namespace iMessagePQ3.IdentityKeys
open Tamarin.Semantics GroundExecution Exposure BranchingViews SessionIndex SignatureViews
open SessionEvents (T R Q row)
open ConstructorOccurrence (Site Guard)
set_option maxHeartbeats 1500000

def cols : Columns := [("IDSIdentityData",[1]),("K",[0]),("In",[0]),("Out",[0]),("Session",[8,9,10,11,12,13,14]),
  ("IDSClientData",[1,2,3]),("IDSQuery",[1,2,3,4]),("RootKey",[3,4]),("ChainKey",[3]),("MessageKey",[3]),
  ("NewKemKey",[2,3]),("ECDHKey",[2]),("ECDHPreKey",[1]),("KemPreKey",[1]),("KemKey",[1])]
private abbrev idVar : Var := ⟨"idKey",.fresh⟩
private def ignore (r : Rule) : Site → Bool
  | .variable v => v.sort == .pub || v.sort == .nat || Execution.otherAllocation R[2] idVar r v ||
    (r.name == R[3].name && v == idVar) || r.name == R[1].name
  | _ => false
private abbrev atoms (n : Nat) (x : FV) : Bits := fun _ => decide (x = n)
private abbrev silent : Guard E := fun _ => false

private theorem noPostQuantum {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ cutoff} (fire : Execution.Fired T ex i R[1] σ) (before : i < cutoff)
    (pre : ex.trace.actionOccursAt (row "PrePQAttack" []) ((cutoff+1 : Nat) : Rat)) : False := by
  obtain ⟨ep,he,τ,j,lt,start,_⟩ := fire.origin valid R[1].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[0],R[0].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  let env : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨env.subst,fun _ => 0⟩
  have later := adm iMessagePQ3.PQAttacker.deep (List.getElem_mem (l := T.restrictions) (n := 3) (by decide))
    θ env.sorted _ _ ⟨(start.firingAt valid).action R[0].actions[0] (List.getElem_mem ..),pre⟩
  have back : cutoff + 1 < j + 1 := Rat.natCast_lt_natCast.mp later
  omega

theorem sameOwner {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i j σ τ} (one : Execution.Fired T ex i R[2] σ) (two : Execution.Fired T ex j R[2] τ)
    (key : cls (fr σ "idKey") = cls (fr τ "idKey")) : cls (pub σ "A") = cls (pub τ "A") := by
  have rule := one.sameAllocation two valid (by decide +kernel) key
    (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[2].premises) (n := 0) (by decide)))
    (List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[2].premises) (n := 0) (by decide)))
  have h := congrArg (fun g : GroundRuleInstance FV PV E => g.conclusions[0]?.bind (fun (f : GFact FV PV E) => f.args[0]?)) rule
  exact Option.some.inj h

abbrev Quiet (tr : Trace FV PV E) (who : Q) (cutoff : Nat) :=
  ∀ t, t < ((cutoff+1 : Nat) : Rat) → ¬ tr.actionOccursAt (row "RevealIdentityKey" [who]) t

theorem hidden {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {j τ tag} (issue : Execution.Fired T ex j R[2] τ) (raw : fr τ "idKey" = .fresh tag)
    {cutoff} (pre : ex.trace.actionOccursAt (row "PrePQAttack" []) ((cutoff+1 : Nat) : Rat))
    (quiet : Quiet ex.trace (cls (pub τ "A")) cutoff)
    {u ρ} (constructed : Execution.Fired T ex u rules[29] ρ) (before : u < cutoff) :
    cls (msg ρ "x2") ≠ cls (fr τ "idKey") := by
  intro eq
  have law := laws .identity silent (atoms tag)
  have dirty : ¬ Clear ops none silent (atoms tag) law cols (rules[29].premises[1].inst E ρ) := by
    intro clean
    have off := clean (cls (msg ρ "x2")) (List.mem_singleton_self _)
    rw [eq,raw] at off
    have impossible := congrFun off []
    change decide (tag = tag) = false at impossible
    simp at impossible
  obtain ⟨ep,he,_⟩ := earlier ops none silent (atoms tag) law cols ignore valid (cutoff := cutoff)
    (by
      intro i r σ lt step member s skip
      cases s with
      | application xs => contradiction
      | «variable» v =>
        simp only [ignore,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at skip
        rcases skip with (((hp | hn) | other) | ⟨name,rfl⟩) | pq
        · have hv := step.sorted v
          rw [hp] at hv
          obtain ⟨a,h⟩ := hv
          change ((BranchingViews.model ops none silent (atoms tag)).eval (σ v)).2 = clear
          rw [h]; rfl
        · have hv := step.sorted v
          rw [hn] at hv
          change ((BranchingViews.model ops none silent (atoms tag)).eval (σ v)).2 = clear
          exact naturalClear .identity _ _ _ hv
        · have hv := step.sorted v
          rw [Execution.otherAllocation_fresh other] at hv
          obtain ⟨n,h⟩ := hv
          change ((BranchingViews.model ops none silent (atoms tag)).eval (σ v)).2 = clear
          rw [h]
          funext p
          apply decide_eq_false
          rintro rfl
          exact step.otherAllocation_ne issue valid (by decide +kernel) rfl (slot := 0) rfl member other (congrArg cls (h.trans raw.symm))
        · have h : r ∈ rules.filter (·.name == R[3].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
          change r ∈ [R[3]] at h
          obtain rfl := List.mem_singleton.mp h
          obtain ⟨n,hv⟩ := (show ∃ n, σ idVar = .fresh n from step.sorted idVar)
          change ((BranchingViews.model ops none silent (atoms tag)).eval (σ idVar)).2 = clear
          rw [hv]
          funext p
          apply decide_eq_false
          rintro rfl
          obtain ⟨ep,he,ν,v,_,reg,eq⟩ := step.origin valid R[3].premises[0] (List.getElem_mem ..)
          change ep ∈ [(R[2],R[2].conclusions[0])] at he
          obtain rfl := List.mem_singleton.mp he
          have owner : cls (pub ν "A") = cls (pub σ "A") := Option.some.inj (field eq 0)
          have key : cls (fr ν "idKey") = cls (σ idVar) := Option.some.inj (field eq 1)
          have who := owner.symm.trans (sameOwner valid reg issue (key.trans (congrArg cls (hv.trans raw.symm))))
          have logged := (step.firingAt valid).action R[3].actions[1] (List.getElem_mem ..)
          change ex.trace.actionOccursAt (row "RevealIdentityKey" [cls (pub σ "A")]) _ at logged
          exact quiet _ (Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ lt)) (who ▸ logged)
        · have h : r ∈ rules.filter (·.name == R[1].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr pq⟩
          change r ∈ [R[1]] at h
          obtain rfl := List.mem_singleton.mp h
          exact False.elim (noPostQuantum adm valid step lt pre)) constructed (Nat.le_of_lt before)
    rules[29].premises[1] (List.getElem_mem ..) dirty
  change ep ∈ [] at he
  contradiction

end iMessagePQ3.IdentityKeys
