import External.rhine.rhine_model.SignatureChecks
import TamarinDyLean.ProtocolProofs.ExposureBefore
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.ProtocolProofs.DistinctAllocations

namespace RHINE_Protocol_NSDI23_Revision.RegisteredKeys
open Tamarin.Semantics GroundExecution SignatureChecks Exposure
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
def Uncompromised (tr : Trace FV PV E) := ∀ a : Message, a.Built T.sig → ∀ t,
  ¬ tr.actionOccursAt (row "Compromised" [cls a]) t

variable {tr : Trace FV PV E}

theorem registered {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (name : p.name = "Pk") {agent key : Q}
    (fields : (p.inst E σ).args = [agent,key]) : ∃ n u,
    key = cls (.app "pk" [.fresh n]) ∧ tr.actionOccursAt (row "KeyGen" [agent,cls (.fresh n)]) u := by
  obtain ⟨ep,he,τ,u,_,before,eq⟩ := fire.origin p hp
  rw [name] at he
  change ep ∈ [(R[0],R[0].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨n,value⟩ := before.sorted ⟨"ltk",.fresh⟩
  change τ ⟨"ltk",.fresh⟩ = .fresh n at value
  have data := (congrArg (fun f : GFact FV PV E => f.args) eq).trans fields
  change [cls (τ ⟨"A",.pub⟩),cls (.app "pk" [τ ⟨"ltk",.fresh⟩])] = [agent,key] at data
  simp only [List.cons.injEq,and_true,value] at data
  refine ⟨n,u,data.2.symm,?_⟩
  have event := before.action R[0].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "KeyGen" [cls (τ ⟨"A",.pub⟩),cls (τ ⟨"ltk",.fresh⟩)]) u at event
  simpa only [data.1,value] using event

private def cols : Columns := [("AggregationQuota",[0]), ("CA_St_0",[0]), ("CA_St_1",[0, 2, 3, 4, 5, 6]), ("CA_St_2",[0, 2, 3]), ("CA_St_3",[0, 2, 3, 4, 5, 6]), ("CA_Update_1",[0, 2, 3, 4]), ("CA_Update_2",[0, 2, 3]), ("CA_Update_3",[0, 2, 3, 4, 5, 6]), ("C_St_0",[0, 1, 2]), ("C_St_1",[0, 2, 3]), ("C_St_2",[0, 2]), ("C_Upd_1",[0, 2, 3]), ("ChildInitSelector",[0]), ("ChildKeyToRegister",[0, 1, 2, 3]), ("ChildRCertBeforeUpdate",[0]), ("DSPReq",[0, 1, 2, 3, 4, 5]), ("DSPResp",[0, 1, 2, 3, 4]), ("DTLog",[0, 1]), ("DTMonitor",[0, 1, 2]), ("GenRecord",[0]), ("In",[0]), ("K",[0]), ("LOG_St_1",[0, 2, 3]), ("L_St_0",[0]), ("L_Update_1",[0, 2, 3]), ("Out",[0]), ("P_St_0",[0, 1, 2]), ("P_St_1",[0, 1, 2, 3, 4, 5]), ("P_St_2",[0, 1]), ("ParentToDT",[0]), ("Pk",[0, 1]), ("Record",[0, 1]), ("Sk",[0]), ("UserWaitingResp",[0, 1, 2]), ("ZPk_P",[0, 1]), ("ZSk_C",[0]), ("ZSk_P",[0, 1]), ("ZonePrePublish",[0, 1, 3, 4, 5]), ("ZonePublishable",[0, 1, 2, 4]), ("ZonePublishableSelector",[0, 1, 2, 4])]
private def extra (r : Rule) (v : Var) := independent "KeyGen" r v ||
  (r.name == R[1].name && v == ⟨"ltk",.fresh⟩)

private theorem ownerOfReleasedKey {s τ tag agent u}
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (registeredKey : tr.actionOccursAt (row "KeyGen" [agent,cls (.fresh tag)]) u)
    (release : FiringAt T tr s R[1] τ) (key : cls (τ ⟨"ltk",.fresh⟩) = cls (.fresh tag)) :
    tr.actionOccursAt (row "Compromised" [agent]) s := by
  obtain ⟨ep,member,ρ,v,_,reg,same⟩ := release.origin R[1].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[0],R[0].conclusions[1])] at member
  obtain rfl := List.mem_singleton.mp member
  have info := congrArg (fun f : GFact FV PV E => f.args) same
  change [cls (ρ ⟨"A",.pub⟩),cls (ρ ⟨"ltk",.fresh⟩)] = [cls (τ ⟨"A",.pub⟩),cls (τ ⟨"ltk",.fresh⟩)] at info
  simp only [List.cons.injEq,and_true] at info
  have generated := reg.action R[0].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "KeyGen" [cls (ρ ⟨"A",.pub⟩),cls (ρ ⟨"ltk",.fresh⟩)]) v at generated
  rw [info.1,info.2,key] at generated
  have allocated : rules.all (·.freshArgument "KeyGen" 1) = true := by decide +kernel
  obtain rfl : v = u := Theory.fresh_action_time valid (by decide +kernel) 1 1
    allocated allocated rfl rfl generated registeredKey
  have both := Theory.sameTimeAction valid "KeyGen" (by decide +kernel) rfl rfl generated registeredKey
  have owner : cls (τ ⟨"A",.pub⟩) = agent := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) both)
  rw [← owner]
  exact release.action R[1].actions[0] (List.getElem_mem ..)

/-- A signature constructed by public deduction needs an earlier compromise
of the owner of the particular signing key used. -/
theorem noPublicSigningKeyBefore {tag agent u}
    (made : tr.actionOccursAt (row "KeyGen" [agent,cls (.fresh tag)]) u)
    {t σ} (fire : FiringAt T tr t rules[51] σ)
    (clean : ∀ s, s < t → ¬ tr.actionOccursAt (row "Compromised" [agent]) s) :
    cls (σ ⟨"x2",.msg⟩) ≠ cls (.fresh tag) := by
  intro eq
  obtain ⟨ex,valid,traceEq,_⟩ := fire.occurred
  have traceValid : IsTrace T.sig T.protocolAndDeductionRules tr := ⟨ex,valid,traceEq⟩
  have safe := safePremiseBeforeTime (Exposure.respects (E := E) (by decide +kernel) tag) cols extra
    (by change rules.all (checkedUsing cols extra) = true; decide +kernel) fire (by
      intro s r τ earlier site member v allowed
      simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allowed
      rcases allowed with ind | ⟨name,rfl⟩
      · exact independent_clear site (by decide +kernel) (f := row "KeyGen" [agent,cls (.fresh tag)]) (k := 1)
          (by change rules.all (·.freshArgument "KeyGen" 1) = true; decide +kernel) rfl made ind
      · have member' : r ∈ rules.filter (fun q => q.name == R[1].name) :=
          List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
        change r ∈ [R[1]] at member'
        obtain rfl := List.mem_singleton.mp member'
        exact clear_of_separate_fresh site _ rfl tag (fun used =>
          clean s earlier (ownerOfReleasedKey traceValid made site used))) rules[51].premises[1] (List.getElem_mem ..)
  have no := safe (cls (σ ⟨"x2",.msg⟩)) (List.mem_singleton_self _)
  rw [eq] at no
  have bit := congrFun no []
  change decide (tag = tag) = false at bit
  simp at bit

theorem noPublicSigningKey (clean : Uncompromised tr) {tag agent u}
    (made : tr.actionOccursAt (row "KeyGen" [agent,cls (.fresh tag)]) u)
    {t σ} (fire : FiringAt T tr t rules[51] σ) :
    cls (σ ⟨"x2",.msg⟩) ≠ cls (.fresh tag) := by
  apply noPublicSigningKeyBefore made fire
  intro s _ seen
  obtain ⟨ep,member,τ,site,eq⟩ := T.firing_of_action (by
    obtain ⟨ex,valid,same,_⟩ := fire.occurred
    exact ⟨ex,valid,same⟩) seen
  change ep ∈ [(R[1],R[1].actions[0]),(R[2],R[2].actions[0])] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  all_goals
    have name := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
    first
    | obtain ⟨a,h⟩ := site.sorted ⟨"A",.pub⟩
      change τ ⟨"A",.pub⟩ = .pub a at h
      change cls (τ ⟨"A",.pub⟩) = agent at name
      exact clean _ (.pub a) s (by simpa only [← h,name] using seen)
    | obtain ⟨a,h⟩ := site.sorted ⟨"P",.pub⟩
      change τ ⟨"P",.pub⟩ = .pub a at h
      change cls (τ ⟨"P",.pub⟩) = agent at name
      exact clean _ (.pub a) s (by simpa only [← h,name] using seen)

end RHINE_Protocol_NSDI23_Revision.RegisteredKeys
