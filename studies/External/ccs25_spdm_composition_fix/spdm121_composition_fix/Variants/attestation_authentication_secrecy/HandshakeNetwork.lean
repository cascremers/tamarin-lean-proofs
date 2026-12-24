import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.DHModel
namespace composition_spdm_fix.DHKeys
open Tamarin.Semantics GroundExecution Options DHProjection
open DHObservation (View Public zero atom publicName power marked)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
def cols : Exposure.Columns := [("In",[0]),("Out",[0]),("K",[0]),("AppDataKey",[6]),
  ("Device",[1,2,3]),("Cert",[2]),("Measurement",[1]),("KeyExchangeInit",[6]),("KeyExchangeResp",[6]),
  ("StateInit",[3,5]),("StateResp",[3,5])]
abbrev sources := [(R[31],fr "newPrivKey",2),(R[54],fr "newPrivKey",2),
  (R[32],fr "respPrivKey",4),(R[55],fr "respPrivKey",4)]
def other (r : Rule) (a : SealedExposure.Atom) := match a with
  | .variable v => sources.all (fun source => Execution.otherByActions source.1 source.2.1 r v)
  | _ => false
abbrev extra := (OpaqueFlow.exceptions ops cols rules).filter (fun p => !other p.1 p.2)

open scoped Classical
noncomputable def selected (ex : Exe) (n : Nat) : Bool := decide (
  ∃ (source : Rule × Var × Nat), source ∈ sources ∧ ∃ j τ, Execution.Fired T ex j source.1 τ ∧
    cls (τ source.2.1) = cls (.fresh n))

private theorem notSelected {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ v} (fire : Execution.Fired T ex i r σ) (member : r ∈ rules) (check : other r (.variable v))
    : visible (view (selected ex) (cls (σ v))) = Exposure.clear := by
  have all := List.all_eq_true.mp check
  have sort := all (R[31],fr "newPrivKey",2) (List.Mem.head _)
  simp only [Execution.otherByActions,Bool.and_eq_true,beq_iff_eq] at sort
  obtain ⟨n,value⟩ := sort.1.1 ▸ fire.sorted v
  change σ v = .fresh n at value
  have off : selected ex n = false := by
    apply decide_eq_false
    rintro ⟨src,mem,j,τ,made,eq⟩
    have known : rules.filter (fun r => r.actions.map Fact.name == src.1.actions.map Fact.name) = [src.1] ∧
        src.1.premises[src.2.2]? = some (Execution.freshSlot src.2.1) := by
      simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩
    exact fire.otherByActions_ne made valid (by decide +kernel) known.1 known.2 member (all src mem)
      ((congrArg cls value).trans eq.symm)
  rw [value]
  change visible (atom (selected ex n)) = _
  rw [off]
  rfl

theorem observed {ex : Exe} {i r σ v slot} (fire : Execution.Fired T ex i r σ)
    (source : (r,v,slot) ∈ sources) (sort : v.sort = .fresh) :
    view (selected ex) (cls (σ v)) = atom true := by
  obtain ⟨n,value⟩ := sort ▸ fire.sorted v
  change σ v = .fresh n at value
  have yes : selected ex n = true := decide_eq_true ⟨(r,v,slot),source,i,σ,fire,congrArg cls value⟩
  rw [value]
  exact congrArg atom yes

private theorem publicShare {ex : Exe} {i r σ} (fire : Execution.Fired T ex i r σ) (v : String) :
    visible (view (selected ex) (cls (.app "exp" [lit "g",σ (fr v)]))) = Exposure.clear := by
  obtain ⟨n,value⟩ := fire.sorted (fr v)
  change σ (fr v) = .fresh n at value
  rw [value]
  exact (clear_iff _).mpr (DHObservation.sharePublic _)

private theorem preserves {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i r σ} (fire : Execution.Fired T ex i r σ) (member : r ∈ rules)
    (pre : ∀ p ∈ r.premises, OpaqueFlow.Safe (observer (selected ex)) cols (p.inst E σ)) :
    ∀ q ∈ r.conclusions, OpaqueFlow.Safe (observer (selected ex)) cols (q.inst E σ) := by
  let obs := observer (selected ex)
  apply OpaqueFlow.preserves (T := T) obs cols member fire.sorted (fun x hx => by cases hx <;> rfl) pre
  intro a ha
  by_cases oth : other r a = true
  · cases a with
    | box => contradiction
    | «variable» v => exact notSelected valid fire member oth
  have he : (r,a) ∈ extra := List.mem_filter.mpr ⟨ha,by simp [oth]⟩
  change (r,a) ∈ [extra[0],extra[1],extra[2],extra[3],extra[4],extra[5],extra[6]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with eq | eq | eq | eq | eq | eq | eq
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  · exact publicShare fire "newPrivKey"
  · exact publicShare fire "respPrivKey"
  · exact publicShare fire "newPrivKey"
  · exact publicShare fire "respPrivKey"
  · have h1 := obs.input cols pre (.variable ⟨"x1",.msg⟩) (by decide +kernel)
    change visible (view (selected ex) (cls (σ ⟨"x1",.msg⟩))) = Exposure.clear at h1
    have h2 := obs.input cols pre (.variable ⟨"x2",.msg⟩) (by decide +kernel)
    change visible (view (selected ex) (cls (σ ⟨"x2",.msg⟩))) = Exposure.clear at h2
    apply (clear_iff _).mpr
    apply DHObservation.publicOperation "exp" [view (selected ex) (cls (σ ⟨"x1",.msg⟩)),view (selected ex) (cls (σ ⟨"x2",.msg⟩))]
    simpa using And.intro ((clear_iff _).mp h1) ((clear_iff _).mp h2)
  · have h1 := obs.input cols pre (.variable ⟨"x1",.msg⟩) (by decide +kernel)
    change visible (view (selected ex) (cls (σ ⟨"x1",.msg⟩))) = Exposure.clear at h1
    have h2 := obs.input cols pre (.variable ⟨"x2",.msg⟩) (by decide +kernel)
    change visible (view (selected ex) (cls (σ ⟨"x2",.msg⟩))) = Exposure.clear at h2
    apply (clear_iff _).mpr
    apply DHObservation.publicOperation "mult" [view (selected ex) (cls (σ ⟨"x1",.msg⟩)),view (selected ex) (cls (σ ⟨"x2",.msg⟩))]
    simpa using And.intro ((clear_iff _).mp h1) ((clear_iff _).mp h2)
  · have h1 := obs.input cols pre (.variable ⟨"x1",.msg⟩) (by decide +kernel)
    change visible (view (selected ex) (cls (σ ⟨"x1",.msg⟩))) = Exposure.clear at h1
    apply (clear_iff _).mpr
    apply DHObservation.publicOperation "inv" [view (selected ex) (cls (σ ⟨"x1",.msg⟩))]
    simpa using (clear_iff _).mp h1

private theorem preserveEvents {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) :
    ∀ {i r σ}, Execution.Fired T ex i r σ → r ∈ rules →
    (∀ p ∈ r.premises, OpaqueFlow.Safe (observer (selected ex)) cols (p.inst E σ)) →
    ∀ p ∈ r.conclusions ++ r.actions, OpaqueFlow.Safe (observer (selected ex)) cols (p.inst E σ) := by
  intro i r σ fire member pre p hp
  rcases List.mem_append.mp hp with concl | act
  · exact preserves valid fire member pre p concl
  · have checked : rules.all (fun r => r.actions.all fun a =>
      (Exposure.select cols a).all fun t => (r.premises.flatMap (Exposure.select cols)).contains t) = true := by decide +kernel
    have good := List.all_eq_true.mp (List.all_eq_true.mp checked r member) p act
    intro z hz
    rw [Exposure.select_inst] at hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp (List.all_eq_true.mp good t ht))
    exact pre q hq _ (by rw [Exposure.select_inst]; exact List.mem_map_of_mem mem)

theorem premise {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    {k : Q} (field : k ∈ Exposure.select cols (p.inst E σ)) : Public (view (selected ex) k) :=
  (clear_iff _).mp ((fire.premise_invariant valid _ (preserveEvents valid) p mem) k field)

theorem network {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {x : Q} {t}
    (seen : ex.trace.actionOccursAt (row "K" [x]) t) : Public (view (selected ex) x) := by
  have inv := Execution.valid_action_invariant valid (OpaqueFlow.Safe (observer (selected ex)) cols)
    (preserveEvents valid) seen
  exact (clear_iff _).mp (inv x (List.mem_singleton_self _))

end composition_spdm_fix.DHKeys
