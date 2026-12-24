import External.rhine.rhine_model.RegisteredKeys

namespace RHINE_Protocol_NSDI23_Revision.ParentRegistration
open Tamarin.Semantics GroundExecution SignatureChecks Exposure
open RegisteredKeys (rules)

abbrev pub (σ : GSubst FV PV) (name : String) := σ ⟨name,.pub⟩
abbrev fr (σ : GSubst FV PV) (name : String) := σ ⟨name,.fresh⟩
abbrev pk (m : Message) : Message := .app "pk" [m]

variable {tr : Trace FV PV E}

/-- Only one parent can initialize the zone. Its event identifies the parent
across different lookups of the zone signing key. -/
theorem same {u v ρ π} (adm : T.IsAdmissibleTrace tr) (first : FiringAt T tr u R[4] ρ)
    (second : FiringAt T tr v R[4] π) : cls (pub ρ "P") = cls (pub π "P") := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have once := adm.2 OnlyOnce.deep (List.getElem_mem (l := T.restrictions) (n := 2) (by decide)) θ b.sorted
  obtain rfl : u = v := once (.pub "Parent_Init".toUTF8) (.pub _) u v
    ⟨first.action R[4].actions[0] (List.getElem_mem ..),second.action R[4].actions[0] (List.getElem_mem ..)⟩
  have event := Theory.sameTimeAction adm.1 "ParentZoneInitialized" (by decide +kernel) rfl rfl
    (first.action R[4].actions[8] (List.getElem_mem ..)) (second.action R[4].actions[8] (List.getElem_mem ..))
  exact Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) event)

theorem lookup {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (name : p.name = "ZPk_P") {agent key : Q}
    (fields : (p.inst E σ).args = [agent,key]) : ∃ u ρ, FiringAt T tr u R[4] ρ ∧
      cls (pub ρ "P") = agent ∧ cls (pk (fr ρ "zskP")) = key := by
  obtain ⟨ep,mem,ρ,u,_,before,eq⟩ := fire.origin p hp
  rw [name] at mem
  change ep ∈ [(R[4],R[4].conclusions[1])] at mem
  obtain rfl := List.mem_singleton.mp mem
  have data := (congrArg (fun f : GFact FV PV E => f.args) eq).trans fields
  change [cls (pub ρ "P"),cls (pk (fr ρ "zskP"))] = [agent,key] at data
  simpa only [List.cons.injEq,and_true] using (show ∃ u ρ, FiringAt T tr u R[4] ρ ∧
    [cls (pub ρ "P"),cls (pk (fr ρ "zskP"))] = [agent,key] from ⟨u,ρ,before,data⟩)

private def cols : Columns := [("AggregationQuota",[0]), ("CA_St_0",[0, 1]), ("CA_St_1",[0, 1, 2, 3, 4, 5, 6]), ("CA_St_2",[0, 1, 2, 3]), ("CA_St_3",[0, 1, 2, 3, 4, 5, 6]), ("CA_Update_1",[0, 1, 2, 3, 4]), ("CA_Update_2",[0, 1, 2, 3]), ("CA_Update_3",[0, 1, 2, 3, 4, 5, 6]), ("C_St_0",[0, 1, 2, 3]), ("C_St_1",[0, 1, 2, 3]), ("C_St_2",[0, 1, 2]), ("C_Upd_1",[0, 1, 2, 3]), ("ChildInitSelector",[0, 1]), ("ChildKeyToRegister",[0, 1, 2, 3]), ("ChildRCertBeforeUpdate",[0]), ("DSPReq",[0, 1, 2, 3, 4, 5]), ("DSPResp",[0, 1, 2, 3, 4]), ("DTLog",[0, 1]), ("DTMonitor",[0, 1, 2]), ("GenRecord",[0]), ("In",[0]), ("K",[0]), ("LOG_St_1",[0, 1, 2, 3]), ("L_St_0",[0, 1]), ("L_Update_1",[0, 1, 2, 3]), ("Out",[0]), ("P_St_0",[0, 2]), ("P_St_1",[0, 1, 3, 4, 5]), ("P_St_2",[0]), ("ParentToDT",[0]), ("Pk",[0, 1]), ("Record",[0, 1]), ("Sk",[0, 1]), ("UserWaitingResp",[0, 1, 2]), ("ZPk_P",[0, 1]), ("ZSk_C",[0, 1]), ("ZSk_P",[0]), ("ZonePrePublish",[0, 1, 3, 4, 5]), ("ZonePublishable",[0, 1, 2, 4]), ("ZonePublishableSelector",[0, 1, 2, 3, 4])]
private def extra (r : Rule) (v : Var) := independent "ParentZoneInitialized" r v ||
  (r.name == R[2].name && v == ⟨"zskP",.fresh⟩)

/-- The public signing rule cannot use the zone key before the registered
parent is compromised. Other actors and later compromises are unrestricted. -/
theorem signingKeyBefore {u ρ} (adm : T.IsAdmissibleTrace tr) (parent : FiringAt T tr u R[4] ρ)
    {t σ} (sign : FiringAt T tr t rules[51] σ)
    (clean : ∀ s, s < t → ¬ tr.actionOccursAt (row "Compromised" [cls (pub ρ "P")]) s) :
    cls (σ ⟨"x2",.msg⟩) ≠ cls (fr ρ "zskP") := by
  obtain ⟨tag,key⟩ := parent.sorted ⟨"zskP",.fresh⟩
  change fr ρ "zskP" = .fresh tag at key
  intro used
  rw [key] at used
  have allocated := parent.action R[4].actions[8] (List.getElem_mem ..)
  have safe := safePremiseBeforeTime (Exposure.respects (E := E) (by decide +kernel) tag) cols extra
    (by change rules.all (checkedUsing cols extra) = true; decide +kernel) sign (by
      intro s r τ earlier site member v allowed
      simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allowed
      rcases allowed with ind | ⟨name,rfl⟩
      · exact independent_clear site (by decide +kernel) (k := 2)
          (by change rules.all (·.freshArgument "ParentZoneInitialized" 2) = true; decide +kernel)
          (by change some (cls (fr ρ "zskP")) = some (cls (.fresh tag)); rw [key]) allocated ind
      · have member' : r ∈ rules.filter (fun q => q.name == R[2].name) :=
          List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
        change r ∈ [R[2]] at member'
        obtain rfl := List.mem_singleton.mp member'
        obtain ⟨ep,mem,π,w,_,init,fields⟩ := site.origin R[2].premises[0] (List.getElem_mem ..)
        change ep ∈ [(R[4],R[4].conclusions[0])] at mem
        obtain rfl := List.mem_singleton.mp mem
        have who : cls (pub π "P") = cls (pub τ "P") :=
          Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) fields)
        have bad := site.action R[2].actions[0] (List.getElem_mem ..)
        change tr.actionOccursAt (row "Compromised" [cls (pub τ "P")]) s at bad
        rw [← who,← same adm parent init] at bad
        exact (clean s earlier bad).elim) rules[51].premises[1] (List.getElem_mem ..)
  have no := safe (cls (σ ⟨"x2",.msg⟩)) (List.mem_singleton_self _)
  rw [used] at no
  have bit := congrFun no []
  change decide (tag = tag) = false at bit
  simp at bit

end RHINE_Protocol_NSDI23_Revision.ParentRegistration
