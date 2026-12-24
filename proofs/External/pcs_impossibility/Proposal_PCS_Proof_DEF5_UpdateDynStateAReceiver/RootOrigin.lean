import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.Trace
import TamarinDyLean.ProtocolProofs.FiringInduction
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.ProtocolProofs.FreshAction

namespace Proposal.RootOrigin
open Tamarin.Semantics

abbrev E := Proposal.deep.sig.equations
abbrev Q := MsgE FV PV E
abbrev M := Msg FV PV
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev row (name : String) (args : List Q) : GFact FV PV E := ⟨name,false,args⟩
private abbrev R := Proposal.deep.rules
private abbrev field (xs : List Q) (i : Nat) := xs[i]?.getD (cls (.fresh 0))

/-- The first coordinate of the initial key persists on the left of every update. -/
private def oldest : M → M
  | .app _ (x :: _) => oldest x
  | t => t

private def seed (q : Q) : Q := cls (oldest ((EquationModel.pairing FV PV).onClass pairing_respects q))

private theorem seed_pair (x y : M) : seed (cls (.app "pair" [x,y])) = seed (cls x) := by
  change cls (oldest (.app "pair" [_,_])) = _
  rw [oldest]
  rfl

private theorem seed_fresh (n : Nat) : seed (cls (.fresh n)) = cls (.fresh n) := by
  change cls (oldest (.fresh n)) = _
  simp [oldest]

private def Origin (tr : Trace FV PV E) (sid oldestKey : Q) : Prop :=
  ∃ args t, tr.actionOccursAt (row "CreateDynamicState" args) t ∧
    field args 0 = sid ∧ seed (field args 5) = oldestKey

private theorem consumes {args : List Q} {g : GroundRuleInstance FV PV E}
    (inst : IsGroundInstance Proposal.deep.sig (Proposal.deep.protocolAndDeductionRules ++ [freshRule]) g)
    (act : row "CreateDynamicState" args ∈ g.actions) :
    row "Fr" [seed (field args 5)] ∈ g.premises := by
  obtain ⟨r,hr,σ,sorted,rfl⟩ := inst
  obtain ⟨p,hp,equal⟩ := List.mem_map.mp act
  have name : p.name = "CreateDynamicState" := congrArg Fact.name equal
  have emitter : (r,p) ∈ Proposal.deep.emitters "CreateDynamicState" :=
    List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,beq_iff_eq.mpr name⟩,rfl⟩⟩
  change (r,p) ∈ [(R[2],R[2].actions[0]),(R[8],R[8].actions[0]),(R[9],R[9].actions[0])] at emitter
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at emitter
  rcases emitter with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    have key : field args 5 = cls (.app "pair" [σ ⟨"rk",.fresh⟩,σ ⟨"next_rk",.fresh⟩]) :=
      congrArg (fun f : GFact FV PV E => field f.args 5) equal.symm
    rw [key,seed_pair]
    obtain ⟨n,hn⟩ := sorted ⟨"rk",.fresh⟩
    change σ ⟨"rk",.fresh⟩ = .fresh n at hn
    rw [hn,seed_fresh,← hn]
    apply List.mem_map.mpr
    exact ⟨⟨"Fr",false,[.var ⟨"rk",.fresh⟩]⟩,by decide +kernel,rfl⟩

private theorem Origin.determines {tr : Trace FV PV E}
    (valid : IsTrace Proposal.deep.sig Proposal.deep.protocolAndDeductionRules tr)
    {sid sid' k} (a : Origin tr sid k) (b : Origin tr sid' k) : sid = sid' := by
  obtain ⟨as₁,t₁,a,ha,hk⟩ := a
  obtain ⟨as₂,t₂,b,hb,hk'⟩ := b
  have eq := Theory.time_of_fresh_consumption valid (by decide +kernel) k
    (fun _ inst act => hk ▸ consumes inst act) (fun _ inst act => hk' ▸ consumes inst act) a b
  subst t₂
  have same := Theory.sameTimeAction valid "CreateDynamicState" (by decide +kernel) rfl rfl a b
  exact ha.symm.trans ((congrArg (fun f : GFact FV PV E => field f.args 0) same).trans hb)

private theorem extend {tr sid} (old new : M) (h : Origin tr sid (seed (cls old))) :
    Origin tr sid (seed (cls (.app "pair" [old,new]))) := by
  rwa [seed_pair]

private def rooted (tr : Trace FV PV E) (f : GFact FV PV E) : Prop :=
  Origin tr (field f.args (f.args.length - 6)) (seed (field f.args (f.args.length - 1)))

private def states := ["DynamicStateA","DynamicStateB","CompromisedDynamicStateA","CompromisedDynamicStateB"]

private theorem state_origin {tr : Trace FV PV E} {t r σ} (fire : FiringAt Proposal.deep tr t r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (tracked : p.name ∈ states) :
    ∃ u, u < t ∧ rooted tr (p.inst E σ) := by
  apply fire.tracked_premise states (fun _ f => rooted tr f) _ p hp tracked
  intro name hn ep he t σ current ih
  simp only [states,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · change ep ∈ [(R[2],R[2].conclusions[0]), (R[3],R[3].conclusions[0]), (R[6],R[6].conclusions[0]), (R[8],R[8].conclusions[0]), (R[10],R[10].conclusions[1]), (R[21],R[21].conclusions[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_,t,current.action R[2].actions[0] (List.getElem_mem ..),rfl,rfl⟩
    · obtain ⟨_,_,prior⟩ := ih R[3].premises[0] (List.getElem_mem ..) (by decide +kernel)
      exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior
    · obtain ⟨_,_,prior⟩ := ih R[6].premises[0] (List.getElem_mem ..) (by decide +kernel)
      exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior
    · exact ⟨_,t,current.action R[8].actions[0] (List.getElem_mem ..),rfl,rfl⟩
    · obtain ⟨_,_,prior⟩ := ih R[10].premises[0] (List.getElem_mem ..) (by decide +kernel)
      exact prior
    · obtain ⟨_,_,prior⟩ := ih R[21].premises[0] (List.getElem_mem ..) (by decide +kernel)
      exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior
  · change ep ∈ [(R[2],R[2].conclusions[1]), (R[4],R[4].conclusions[0]), (R[5],R[5].conclusions[0]), (R[9],R[9].conclusions[0]), (R[11],R[11].conclusions[1]), (R[20],R[20].conclusions[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_,t,current.action R[2].actions[0] (List.getElem_mem ..),rfl,rfl⟩
    · obtain ⟨_,_,prior⟩ := ih R[4].premises[0] (List.getElem_mem ..) (by decide +kernel)
      exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior
    · obtain ⟨_,_,prior⟩ := ih R[5].premises[0] (List.getElem_mem ..) (by decide +kernel)
      exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior
    · exact ⟨_,t,current.action R[9].actions[0] (List.getElem_mem ..),rfl,rfl⟩
    · obtain ⟨_,_,prior⟩ := ih R[11].premises[0] (List.getElem_mem ..) (by decide +kernel)
      exact prior
    · obtain ⟨_,_,prior⟩ := ih R[20].premises[0] (List.getElem_mem ..) (by decide +kernel)
      exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior
  · change ep ∈ [(R[9],R[9].conclusions[1]), (R[10],R[10].conclusions[0]), (R[12],R[12].conclusions[0]), (R[15],R[15].conclusions[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨_,t,current.action R[9].actions[0] (List.getElem_mem ..),rfl,rfl⟩
    · obtain ⟨_,_,prior⟩ := ih R[10].premises[0] (List.getElem_mem ..) (by decide +kernel)
      exact prior
    · obtain ⟨_,_,prior⟩ := ih R[12].premises[0] (List.getElem_mem ..) (by decide +kernel)
      exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior
    · obtain ⟨_,_,prior⟩ := ih R[15].premises[0] (List.getElem_mem ..) (by decide +kernel)
      exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior
  · change ep ∈ [(R[8],R[8].conclusions[1]), (R[11],R[11].conclusions[0]), (R[13],R[13].conclusions[0]), (R[14],R[14].conclusions[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨_,t,current.action R[8].actions[0] (List.getElem_mem ..),rfl,rfl⟩
    · obtain ⟨_,_,prior⟩ := ih R[11].premises[0] (List.getElem_mem ..) (by decide +kernel)
      exact prior
    · obtain ⟨_,_,prior⟩ := ih R[13].premises[0] (List.getElem_mem ..) (by decide +kernel)
      exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior
    · obtain ⟨_,_,prior⟩ := ih R[14].premises[0] (List.getElem_mem ..) (by decide +kernel)
      exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior

private theorem originHonestStep {tr : Trace FV PV E} (valid : IsTrace Proposal.deep.sig Proposal.deep.protocolAndDeductionRules tr)
    {args t} (seen : tr.actionOccursAt (row "HonestStep" args) t) : rooted tr (row "HonestStep" args) := by
  obtain ⟨ep,he,σ,current,same⟩ := Proposal.deep.firing_of_action valid seen
  rw [← same]
  change ep ∈ [(R[3],R[3].actions[4]), (R[4],R[4].actions[4]), (R[5],R[5].actions[4]), (R[6],R[6].actions[4]), (R[20],R[20].actions[3]), (R[21],R[21].actions[3])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_,_,prior⟩ := state_origin current R[3].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior
  · obtain ⟨_,_,prior⟩ := state_origin current R[4].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior
  · obtain ⟨_,_,prior⟩ := state_origin current R[5].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior
  · obtain ⟨_,_,prior⟩ := state_origin current R[6].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior
  · obtain ⟨_,_,prior⟩ := state_origin current R[20].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior
  · obtain ⟨_,_,prior⟩ := state_origin current R[21].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior

theorem determinesHonestStep {tr : Trace FV PV E} (valid : IsTrace Proposal.deep.sig Proposal.deep.protocolAndDeductionRules tr)
    {a b : List Q} {t u : Rat} (left : tr.actionOccursAt (row "HonestStep" a) t)
    (right : tr.actionOccursAt (row "HonestStep" b) u)
    (same : field a (a.length - 1) = field b (b.length - 1)) :
    field a (a.length - 6) = field b (b.length - 6) := by
  have h := originHonestStep valid left
  have h' := originHonestStep valid right
  unfold rooted at h h'
  change Origin tr _ (seed (field a (a.length - 1))) at h
  rw [same] at h
  exact Origin.determines valid h h'

private theorem originAttackerStep {tr : Trace FV PV E} (valid : IsTrace Proposal.deep.sig Proposal.deep.protocolAndDeductionRules tr)
    {args t} (seen : tr.actionOccursAt (row "AttackerStep" args) t) : rooted tr (row "AttackerStep" args) := by
  obtain ⟨ep,he,σ,current,same⟩ := Proposal.deep.firing_of_action valid seen
  rw [← same]
  change ep ∈ [(R[12],R[12].actions[3]), (R[13],R[13].actions[3]), (R[14],R[14].actions[3]), (R[15],R[15].actions[3])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · obtain ⟨_,_,prior⟩ := state_origin current R[12].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior
  · obtain ⟨_,_,prior⟩ := state_origin current R[13].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior
  · obtain ⟨_,_,prior⟩ := state_origin current R[14].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior
  · obtain ⟨_,_,prior⟩ := state_origin current R[15].premises[0] (List.getElem_mem ..) (by decide +kernel)
    exact extend (.app "pair" [σ ⟨"old_keys",.msg⟩,σ ⟨"latest",.msg⟩]) (σ ⟨"new_rootkey",.fresh⟩) prior

theorem determinesAttackerStep {tr : Trace FV PV E} (valid : IsTrace Proposal.deep.sig Proposal.deep.protocolAndDeductionRules tr)
    {a b : List Q} {t u : Rat} (left : tr.actionOccursAt (row "AttackerStep" a) t)
    (right : tr.actionOccursAt (row "AttackerStep" b) u)
    (same : field a (a.length - 1) = field b (b.length - 1)) :
    field a (a.length - 6) = field b (b.length - 6) := by
  have h := originAttackerStep valid left
  have h' := originAttackerStep valid right
  unfold rooted at h h'
  change Origin tr _ (seed (field a (a.length - 1))) at h
  rw [same] at h
  exact Origin.determines valid h h'

end Proposal.RootOrigin
