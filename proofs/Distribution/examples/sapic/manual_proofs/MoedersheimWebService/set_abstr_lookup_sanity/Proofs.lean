import Distribution.examples.sapic.manual_proofs.MoedersheimWebService.set_abstr_lookup_sanity.ReplayModel
import TamarinDyLean.ProtocolProofs.StateProvenance
import TamarinDyLean.ProtocolProofs.AllocationConclusion
import TamarinDyLean.ProtocolProofs.ExposureFlow
import TamarinDyLean.Replay.Kernel

namespace SetAbst
open Tamarin.Semantics CausalPredecessor Exposure

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Revocation

abbrev T := SetAbst.deep
abbrev E := T.sig.equations
abbrev R := T.rules
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev F := GFact FV PV E
abbrev X := Execution FV PV E

theorem clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true :=
  by decide +kernel

/-- Only the initial key generation and the renewal key generation can
supply the field that HonestKey records. -/
def views : List TermProjection :=
  [⟨"State_01111111",false,[.arg 0]⟩,
   ⟨"State_011111111",false,[.arg 1]⟩,
   ⟨"State_0111111111",false,[.arg 1]⟩,
   ⟨"State_01111111111",false,[.arg 1]⟩,
   ⟨"State_011111111111",false,[.arg 1]⟩,
   ⟨"State_0121111",false,[.arg 0]⟩,
   ⟨"State_01211111",false,[.arg 1]⟩,
   ⟨"State_012111111",false,[.arg 1]⟩]

def sources := [(R[7],R[7].conclusions[0]),(R[30],R[30].conclusions[0])]

theorem origins : (T.protocolAndDeductionRules ++ [freshRule]).all
    (StateProvenance.check views sources) = true := by decide +kernel

variable {ex : X} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem issued {t q} (h : ex.trace.actionOccursAt ⟨"HonestKey",false,[q]⟩ t) :
    ∃ (n : FV) (name : String), q = cls (.fresh n) ∧ name ≠ "State_0121" ∧ name ≠ "K" ∧
      ex.AllocatedWith name (cls (.fresh n)) := by
  obtain ⟨ep,found,σ,i,f,_,eq⟩ := Execution.fired_of_action (T := T) valid h
  change ep ∈ [(R[9],R[9].actions[1]),(R[12],R[12].actions[1]),(R[34],R[34].actions[1])] at found
  have data := congrArg (fun w : F => w.args) eq
  have origin : ∃ ep ∈ sources, ∃ τ j, j < i ∧ Execution.Fired T ex j ep.1 τ ∧
      StateProvenance.key (KeyExpr.classAlgebra FV PV E) views (ep.2.inst E τ) = some [q] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl | rfl | rfl
    · exact StateProvenance.originIn (T := T) views sources origins valid f R[9].premises[0]
        (List.getElem_mem ..) (congrArg some data)
    · exact StateProvenance.originIn (T := T) views sources origins valid f R[12].premises[0]
        (List.getElem_mem ..) (congrArg some data)
    · exact StateProvenance.originIn (T := T) views sources origins valid f R[34].premises[0]
        (List.getElem_mem ..) (congrArg some data)
  obtain ⟨src,mem,τ,j,_,step,key⟩ := origin
  simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · obtain ⟨n,value⟩ := step.sorted ⟨"sk",.fresh⟩
    have same : cls (τ ⟨"sk",.fresh⟩) = q := (List.cons.inj (Option.some.inj key)).1
    have used : ⟨"Fr",false,[cls (.fresh n)]⟩ ∈ (R[7].inst E τ).premises := by
      rw [← value]
      exact List.mem_cons_of_mem _ (.head _)
    exact ⟨n,"State_01111111",same.symm.trans (congrArg cls value),by decide,by decide,
      (step.allocatedWith_iff valid clean used _).mpr ⟨_,.head _,rfl⟩⟩
  · obtain ⟨n,value⟩ := step.sorted ⟨"nsk",.fresh⟩
    have same : cls (τ ⟨"nsk",.fresh⟩) = q := (List.cons.inj (Option.some.inj key)).1
    have used : ⟨"Fr",false,[cls (.fresh n)]⟩ ∈ (R[30].inst E τ).premises := by
      rw [← value]
      exact List.mem_cons_of_mem _ (.head _)
    exact ⟨n,"State_0121111",same.symm.trans (congrArg cls value),by decide,by decide,
      (step.allocatedWith_iff valid clean used _).mpr ⟨_,.head _,rfl⟩⟩

def cols : Columns :=
  [("K",[0]),("In",[0]),("Out",[0]),
   ("State_0121",[0]),("State_01211",[0]),("State_012111",[0]),
   ("State_0121111",[1]),("State_01211111",[2]),("State_012111111",[3]),
   ("State_0121111111",[3]),("State_01211111111",[3]),("State_012111111111",[3]),
   ("State_0121111111111",[3])]

def extra (r : Rule) (v : Var) : Bool :=
  (r.premises.contains ⟨"Fr",false,[.var v]⟩ &&
    r.conclusions.all (fun c => c.name == "State_0121" || c.name == "K")) || (r.name == R[42].name && v == ⟨"sk",.fresh⟩)

theorem flow : (T.protocolAndDeductionRules ++ [freshRule]).all
    (checkedUsing cols extra) = true := by decide +kernel

theorem ok (n : FV) : (model n).Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/- The two sources of outputs left by the propagation check are the
separate allocation of a user identifier and the release of a revoked key. -/
include valid in
theorem hidden {n name} (alloc : ex.AllocatedWith name (cls (.fresh n)))
    (different : name ≠ "State_0121") (network : name ≠ "K")
    (quiet : ¬ ∃ t, ex.trace.actionOccursAt ⟨"Revoked",false,[cls (.fresh n)]⟩ t)
    {t} (seen : ex.trace.actionOccursAt ⟨"K",false,[cls (.fresh n)]⟩ t) : False := by
  have safe : Safe (ok n) cols ⟨"K",false,[cls (.fresh n)]⟩ := by
    refine Execution.valid_action_invariant (T := T) valid (Safe (ok n) cols) ?_ seen
    intro i r σ f hr pre p hp
    refine preservesUsing (f.firingAt valid) (ok n) cols extra
      (List.all_eq_true.mp flow r hr) ?_ pre p hp
    intro v hv
    simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hv
    rcases hv with ⟨has,other⟩ | ⟨h,rfl⟩
    · have prem := List.contains_iff_mem.mp has
      obtain ⟨m,eq⟩ := f.freshClass valid clean v prem
      change cls (σ v) = cls (.fresh m) at eq
      have sep : m ≠ n := by
        rintro rfl
        have used : ⟨"Fr",false,[cls (.fresh m)]⟩ ∈ (r.inst E σ).premises := by
          rw [← eq]
          exact List.mem_map_of_mem (f := Fact.inst E σ) prem
        obtain ⟨c,hc,hn⟩ := (f.allocatedWith_iff valid clean used _).mp alloc
        have test := List.all_eq_true.mp other c hc
        simp only [hn,Bool.or_eq_true,beq_iff_eq] at test
        exact test.elim different network
      change (model n).onClass (ok n) (cls (σ v)) = clear
      rw [eq]
      funext path
      exact decide_eq_false sep
    · have mem : r ∈ (T.protocolAndDeductionRules ++ [freshRule]).filter
          (fun u => u.name == R[42].name) := List.mem_filter.mpr ⟨hr,beq_iff_eq.mpr h⟩
      change r ∈ [R[42]] at mem
      obtain rfl := List.mem_singleton.mp mem
      apply clear_of_separate_fresh (f.firingAt valid) _ rfl
      intro eq
      obtain ⟨ep,found,τ,j,_,step,same⟩ := f.origin valid R[42].premises[0] (.head _)
      change ep ∈ [(R[41],R[41].conclusions[0])] at found
      obtain rfl := List.mem_singleton.mp found
      have field : cls (τ ⟨"sk",.fresh⟩) = cls (σ ⟨"sk",.fresh⟩) :=
        Option.some.inj (congrArg (fun w : F => w.args[2]?) same)
      apply quiet
      have key : cls (τ ⟨"sk",.fresh⟩) = cls (.fresh n) := field.trans eq
      rw [← key]
      exact ⟨_,(step.firingAt valid).action R[41].actions[1] (.tail _ (.head _))⟩
  have bit := congrFun (safe (cls (.fresh n)) (.head _)) []
  change decide (n = n) = false at bit
  simp at bit

end Revocation

open Revocation in
theorem Knows_Honest_Key_imp_Revoked_proof : Knows_Honest_Key_imp_Revoked := by
  intro tr adm θ _ sk _ i d seen
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨n,name,eq,diff,network,alloc⟩ := issued (ex := ex) valid (q := cls sk) seen.1
  have known : ex.trace.actionOccursAt ⟨"K",false,[cls sk]⟩ d := seen.2
  change ∃ t, ex.trace.actionOccursAt ⟨"Revoked",false,[cls sk]⟩ t
  rw [eq] at known ⊢
  exact Classical.byContradiction fun quiet => hidden (ex := ex) valid alloc diff network quiet known

#tamarin_check_axioms Knows_Honest_Key_imp_Revoked_proof

end SetAbst
