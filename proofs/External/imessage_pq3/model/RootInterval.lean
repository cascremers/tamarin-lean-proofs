import External.imessage_pq3.model.RootGrowth
import External.imessage_pq3.model.SessionEvents
import External.imessage_pq3.model.Auto_SessionStart
import TamarinDyLean.ProtocolProofs.LinearInterval

namespace iMessagePQ3.RootInterval
open Tamarin.Semantics SessionIndex SessionEvents RootGrowth
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
private abbrev states : IndexedBudget.Fields := [("Session",0)]
private abbrev events : IndexedBudget.Fields := [("SessionInfo",0)]
private abbrev selected (f : GFact FV PV E) (id : Q) := IndexedBudget.field states f = some id
private abbrev property (x : Q) (f : GFact FV PV E) := ∃ strict, Growth x strict (atIndex f.args 13)
variable {tr : Trace FV PV E}

private theorem base {i keys} (used : tr.actionOccursAt (row "KeysUsed" keys) i) (ep) (he : ep ∈ T.producers "Session")
    {σ} (fire : FiringAt T tr i ep.1 σ) : property (atIndex keys 9) (ep.2.inst E σ) := by
  change ep ∈ [(R[12],R[12].conclusions[1]), (R[13],R[13].conclusions[1]), (R[14],R[14].conclusions[0]), (R[15],R[15].conclusions[0]), (R[18],R[18].conclusions[1]), (R[19],R[19].conclusions[1]), (R[20],R[20].conclusions[0]), (R[21],R[21].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq := fire.identify_action "KeysUsed" rfl R[12].actions[9] rfl used
    have root := congrArg (fun f : GFact FV PV E => atIndex f.args 9) eq
    exact ⟨false,root ▸ Growth.initial⟩
  · have eq := fire.identify_action "KeysUsed" rfl R[13].actions[5] rfl used
    have root := congrArg (fun f : GFact FV PV E => atIndex f.args 9) eq
    exact ⟨false,root ▸ Growth.initial⟩
  · have eq := fire.identify_action "KeysUsed" rfl R[14].actions[16] rfl used
    have root := congrArg (fun f : GFact FV PV E => atIndex f.args 9) eq
    exact ⟨false,root ▸ Growth.initial⟩
  · have eq := fire.identify_action "KeysUsed" rfl R[15].actions[9] rfl used
    have root := congrArg (fun f : GFact FV PV E => atIndex f.args 9) eq
    exact ⟨false,root ▸ Growth.initial⟩
  · have eq := fire.identify_action "KeysUsed" rfl R[18].actions[7] rfl used
    have root := congrArg (fun f : GFact FV PV E => atIndex f.args 9) eq
    exact ⟨false,root ▸ Growth.initial⟩
  · have eq := fire.identify_action "KeysUsed" rfl R[19].actions[7] rfl used
    have root := congrArg (fun f : GFact FV PV E => atIndex f.args 9) eq
    exact ⟨false,root ▸ Growth.initial⟩
  · have eq := fire.identify_action "KeysUsed" rfl R[20].actions[12] rfl used
    have root := congrArg (fun f : GFact FV PV E => atIndex f.args 9) eq
    exact ⟨false,root ▸ Growth.initial⟩
  · have eq := fire.identify_action "KeysUsed" rfl R[21].actions[13] rfl used
    have root := congrArg (fun f : GFact FV PV E => atIndex f.args 9) eq
    exact ⟨false,root ▸ Growth.initial⟩

private theorem noRestart {i u id idx me peer a b} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (first : tr.actionOccursAt (row "SessionInfo" [id,idx,me,peer]) i) (lt : i < u)
    (start : tr.actionOccursAt (row "SessionInfo" [id,cls one,a,b]) u) : False := by
  obtain ⟨w,m,p,bound,initial⟩ := Auto_SessionStart.initialBy valid first
  have eq := Theory.time_of_fresh_consumption valid (by decide +kernel) id
    (fun _ inst act => consumes inst act) (fun _ inst act => consumes inst act) initial start
  grind

/-- At every later writer the predecessor root is carried forward or becomes
an input to the public-key ratchet. The latter case is strictly advancing. -/
private theorem update {i u id idx me peer x} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (first : tr.actionOccursAt (row "SessionInfo" [id,idx,me,peer]) i) (lt : i < u)
    (ep) (he : ep ∈ T.producers "Session") {σ} (fire : FiringAt T tr u ep.1 σ)
    (key : selected (ep.2.inst E σ) id)
    (ih : ∀ p ∈ ep.1.premises, p.name = "Session" → p.persistent = false →
      selected (p.inst E σ) id → property x (p.inst E σ)) :
    ∃ strict, Growth x strict (atIndex (ep.2.inst E σ).args 13) ∧
      (strict = false → ∀ ys, ¬tr.actionOccursAt (row "PublicKeyRatchet" ys) u) := by
  change ep ∈ [(R[12],R[12].conclusions[1]), (R[13],R[13].conclusions[1]), (R[14],R[14].conclusions[0]), (R[15],R[15].conclusions[0]), (R[18],R[18].conclusions[1]), (R[19],R[19].conclusions[1]), (R[20],R[20].conclusions[0]), (R[21],R[21].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : cls (σ ⟨"id",.fresh⟩) = id := Option.some.inj key
    have info := fire.action R[12].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,_,_]) u at info
    exact (noRestart valid first lt (eq ▸ info)).elim
  · obtain ⟨strict,prior⟩ := ih R[13].premises[2] (List.getElem_mem ..) rfl rfl key
    refine ⟨strict,prior,?_⟩
    intro _ ys pub
    obtain ⟨a,ha,same⟩ := List.mem_map.mp (fire.actionsAt pub)
    have named : a.name = "PublicKeyRatchet" := congrArg Fact.name same
    have empty : a ∈ R[13].actions.filter (·.name == "PublicKeyRatchet") :=
      List.mem_filter.mpr ⟨ha,beq_iff_eq.mpr named⟩
    change a ∈ [] at empty
    contradiction
  · have eq : cls (σ ⟨"id",.fresh⟩) = id := Option.some.inj key
    have info := fire.action R[14].actions[7] (List.getElem_mem ..)
    change tr.actionOccursAt (row "SessionInfo" [cls (σ ⟨"id",.fresh⟩),cls one,_,_]) u at info
    exact (noRestart valid first lt (eq ▸ info)).elim
  · obtain ⟨strict,prior⟩ := ih R[15].premises[1] (List.getElem_mem ..) rfl rfl key
    refine ⟨strict,prior,?_⟩
    intro _ ys pub
    obtain ⟨a,ha,same⟩ := List.mem_map.mp (fire.actionsAt pub)
    have named : a.name = "PublicKeyRatchet" := congrArg Fact.name same
    have empty : a ∈ R[15].actions.filter (·.name == "PublicKeyRatchet") :=
      List.mem_filter.mpr ⟨ha,beq_iff_eq.mpr named⟩
    change a ∈ [] at empty
    contradiction
  · obtain ⟨strict,prior⟩ := ih R[18].premises[4] (List.getElem_mem ..) rfl rfl key
    exact ⟨true,.extend (RatchetKeys.material18 fire) prior,by intro h; contradiction⟩
  · obtain ⟨strict,prior⟩ := ih R[19].premises[3] (List.getElem_mem ..) rfl rfl key
    exact ⟨true,.extend (RatchetKeys.material19 fire) prior,by intro h; contradiction⟩
  · obtain ⟨strict,prior⟩ := ih R[20].premises[1] (List.getElem_mem ..) rfl rfl key
    exact ⟨true,.extend (RatchetKeys.material20 fire) prior,by intro h; contradiction⟩
  · obtain ⟨strict,prior⟩ := ih R[21].premises[1] (List.getElem_mem ..) rfl rfl key
    exact ⟨true,.extend (RatchetKeys.material21 fire) prior,by intro h; contradiction⟩

theorem ordered (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {i j id idx me peer idx' me' peer' keys keys'} (lt : i < j)
    (first : tr.actionOccursAt (row "SessionInfo" [id,idx,me,peer]) i)
    (used : tr.actionOccursAt (row "KeysUsed" keys) i)
    (last : tr.actionOccursAt (row "SessionInfo" [id,idx',me',peer']) j)
    (used' : tr.actionOccursAt (row "KeysUsed" keys') j) :
    ∃ strict, Growth (atIndex keys 9) strict (atIndex keys' 9) ∧
      (strict = false → ∀ ys, ¬tr.actionOccursAt (row "PublicKeyRatchet" ys) j) := by
  obtain ⟨ep,he,σ,fire,ss,kk⟩ := together valid last used'
  have idEq := congrArg (fun xs => atIndex xs 0) ss
  have rootEq := congrArg (fun xs => atIndex xs 9) kk
  have next (out : Fact TheoryTerm) (prod : (ep.1,out) ∈ T.producers "Session")
      (key : selected (out.inst E σ) id) := update (x := atIndex keys 9) valid first lt _ prod fire key
    (fun p hp hn lin sel => fire.linearInterval states events id "Session" (property (atIndex keys 9))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) first rfl
      (fun ep he _ f _ => base used ep he f)
      (fun ep he _ _ f iu _ key ih => by
        obtain ⟨b,h,_⟩ := update valid first iu ep he f key ih
        exact ⟨b,h⟩)
      lt (Std.le_refl _) p hp hn lin sel)
  simp only [endpoints,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have key : selected (R[12].conclusions[1].inst E σ) id := congrArg some idEq
    exact rootEq ▸ next R[12].conclusions[1] (.head _) key
  · have key : selected (R[13].conclusions[1].inst E σ) id := congrArg some idEq
    exact rootEq ▸ next R[13].conclusions[1] (.tail _ (.head _)) key
  · have key : selected (R[14].conclusions[0].inst E σ) id := congrArg some idEq
    exact rootEq ▸ next R[14].conclusions[0] (.tail _ (.tail _ (.head _))) key
  · have key : selected (R[15].conclusions[0].inst E σ) id := congrArg some idEq
    exact rootEq ▸ next R[15].conclusions[0] (.tail _ (.tail _ (.tail _ (.head _)))) key
  · have key : selected (R[18].conclusions[1].inst E σ) id := congrArg some idEq
    exact rootEq ▸ next R[18].conclusions[1] (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) key
  · have key : selected (R[19].conclusions[1].inst E σ) id := congrArg some idEq
    exact rootEq ▸ next R[19].conclusions[1] (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) key
  · have key : selected (R[20].conclusions[0].inst E σ) id := congrArg some idEq
    exact rootEq ▸ next R[20].conclusions[0] (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) key
  · have key : selected (R[21].conclusions[0].inst E σ) id := congrArg some idEq
    exact rootEq ▸ next R[21].conclusions[0] (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) key

end iMessagePQ3.RootInterval
