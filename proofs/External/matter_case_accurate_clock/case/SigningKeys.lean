import External.matter_case_accurate_clock.case.FabricKeys
import TamarinDyLean.ProtocolProofs.AllocationSlots
import TamarinDyLean.ProtocolProofs.AllocationSeparation

namespace MatterCASE.SigningKeys
open Tamarin.Semantics Exposure Ephemeral FabricKeys
set_option maxHeartbeats 1500000
abbrev Exe := Execution FV PV E
abbrev LeakBefore (ex : Exe) (name : String) (key : Q) (bound : Nat) :=
  ∃ l, ex.trace.actionOccursAt (row name [key]) l ∧ l < ((bound+1 : Nat) : Rat)

private def common : Columns := [("Fabric",[2]),("I_Eph",[2]),("In",[0]),("K",[0]),
  ("Out",[0]),("R_Eph",[2]),("RootSk",[0])]

theorem node {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "NOsK")
    {node key : Q} (idField : (p.inst E σ).args[0]? = some node) (keyField : (p.inst E σ).args[2]? = some key) :
    ∃ τ j, Execution.Fired T ex j R[1] τ ∧ cls (fresh τ "nid") = node ∧ cls (fresh τ "NOsK") = key := by
  obtain ⟨ep,he,τ,j,_,registered,eq⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[1],R[1].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨τ,j,registered,Option.some.inj ((col eq 0).trans idField),Option.some.inj ((col eq 2).trans keyField)⟩

theorem sameNode {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (a : Execution.Fired T ex i R[1] σ) (b : Execution.Fired T ex j R[1] τ)
    (key : cls (fresh σ "NOsK") = cls (fresh τ "NOsK")) : cls (fresh σ "nid") = cls (fresh τ "nid") := by
  have eq := a.sameAllocation b valid (by decide +kernel) key
    (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[1].premises) (n := 2) (by decide)))
    (List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[1].premises) (n := 2) (by decide)))
  have field := congrArg (fun g : GroundRuleInstance FV PV E => g.actions[0]?.bind (fun f => f.args[0]?)) eq
  exact Option.some.inj field

private def colsRoot : Columns := ("NOsK",[0,1,2,3]) :: common
private def extraRoot (r : Rule) (z : Var) := independent "FabricCreated" r z ||
  (r.name == R[0].name && [⟨"fid",.fresh⟩,⟨"ipk",.fresh⟩].contains z)

theorem rootHidden {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (made : Execution.Fired T ex j R[0] τ) (app : Execution.Fired T ex i rules[24] σ)
    (matchKey : cls (v σ "x2") = cls (fresh τ "rootSk")) : False := by
  obtain ⟨tag,hTag⟩ := made.sorted ⟨"rootSk",.fresh⟩
  change fresh τ "rootSk" = .fresh tag at hTag
  have used : row "Fr" [cls (fresh τ "rootSk")] ∈ (R[0].inst E τ).premises :=
    List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[0].premises) (n := 0) (by decide))
  have allocated := (made.allocated_iff valid (by decide +kernel) used "FabricCreated").mpr
    ⟨R[0].actions[0],List.getElem_mem ..,rfl⟩
  rw [hTag] at allocated
  have ok := Ephemeral.modelOK tag
  have safe := safePremiseBefore ok colsRoot extraRoot (by decide +kernel) valid (cutoff := i) (by
    intro l r κ lt fire member x h
    simp only [extraRoot,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
    rcases h with ind | ⟨name,other⟩
    · exact clearIndependentAllocation valid (by decide +kernel) allocated fire ind
    · have only : r ∈ rules.filter (·.name == R[0].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
      change r ∈ [R[0]] at only
      obtain rfl := List.mem_singleton.mp only
      simp only [List.mem_cons,List.not_mem_nil,or_false] at other
      rcases other with rfl | rfl
      all_goals apply clear_of_separate_fresh (fire.firingAt valid) _ rfl
      all_goals rw [← hTag]
      all_goals first
        | exact fire.separateSlots made valid (by decide +kernel) (.var ⟨"rootSk",.fresh⟩) (.var ⟨"fid",.fresh⟩) 0 rfl (by decide +kernel)
        | exact fire.separateSlots made valid (by decide +kernel) (.var ⟨"rootSk",.fresh⟩) (.var ⟨"ipk",.fresh⟩) 0 rfl (by decide +kernel)) app (Nat.le_refl _) rules[24].premises[1] (List.getElem_mem ..)
  have impossible := congrFun (safe (cls (v σ "x2")) (List.mem_singleton_self _)) []
  rw [matchKey,hTag] at impossible
  change decide (tag = tag) = false at impossible
  simp at impossible

private def colsNode : Columns := ("NOsK",[0,1,3]) :: common
private def extraNode (r : Rule) (z : Var) := independent "NodeCommissioned" r z ||
  (r.name == R[1].name && [⟨"nid",.fresh⟩].contains z) || (r.name == R[3].name && z == ⟨"NOsK",.msg⟩)

theorem nodeHidden {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (made : Execution.Fired T ex j R[1] τ) (app : Execution.Fired T ex i rules[24] σ)
    (honest : ¬ LeakBefore ex "Leak_NOsK" (cls (fresh τ "nid")) i)
    (matchKey : cls (v σ "x2") = cls (fresh τ "NOsK")) : False := by
  obtain ⟨tag,hTag⟩ := made.sorted ⟨"NOsK",.fresh⟩
  change fresh τ "NOsK" = .fresh tag at hTag
  have used : row "Fr" [cls (fresh τ "NOsK")] ∈ (R[1].inst E τ).premises :=
    List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[1].premises) (n := 2) (by decide))
  have allocated := (made.allocated_iff valid (by decide +kernel) used "NodeCommissioned").mpr
    ⟨R[1].actions[0],List.getElem_mem ..,rfl⟩
  rw [hTag] at allocated
  have ok := Ephemeral.modelOK tag
  have safe := safePremiseBefore ok colsNode extraNode (by decide +kernel) valid (cutoff := i) (by
    intro l r κ lt fire member x h
    simp only [extraNode,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
    rcases h with (ind | ⟨name,other⟩) | ⟨name,rfl⟩
    · exact clearIndependentAllocation valid (by decide +kernel) allocated fire ind
    · have only : r ∈ rules.filter (·.name == R[1].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
      change r ∈ [R[1]] at only
      obtain rfl := List.mem_singleton.mp only
      simp only [List.mem_cons,List.not_mem_nil,or_false] at other
      obtain rfl := other
      all_goals apply clear_of_separate_fresh (fire.firingAt valid) _ rfl
      all_goals rw [← hTag]
      all_goals first
        | exact fire.separateSlots made valid (by decide +kernel) (.var ⟨"NOsK",.fresh⟩) (.var ⟨"nid",.fresh⟩) 2 rfl (by decide +kernel)
    · have only : r ∈ rules.filter (·.name == R[3].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
      change r ∈ [R[3]] at only
      obtain rfl := List.mem_singleton.mp only
      obtain ⟨ρ,k,registered,id,key⟩ := node valid fire R[3].premises[0] (List.getElem_mem ..)
        rfl (node := cls (v κ "nid")) (key := cls (v κ "NOsK")) rfl rfl
      obtain ⟨n,value⟩ := registered.sorted ⟨"NOsK",.fresh⟩
      change fresh ρ "NOsK" = .fresh n at value
      have ne : n ≠ tag := by
        intro same
        have eq : cls (fresh ρ "NOsK") = cls (fresh τ "NOsK") := by rw [value,hTag,same]
        have nid := id.symm.trans (sameNode valid registered made eq)
        have leaked := (fire.firingAt valid).action R[3].actions[0] (List.getElem_mem ..)
        change ex.trace.actionOccursAt (row "Leak_NOsK" [cls (v κ "nid")]) _ at leaked
        rw [nid] at leaked
        exact honest ⟨_,leaked,by exact_mod_cast Nat.succ_lt_succ lt⟩
      change (model tag).onClass ok (cls (v κ "NOsK")) = clear
      rw [← key,value]
      funext path
      exact decide_eq_false ne) app (Nat.le_refl _) rules[24].premises[1] (List.getElem_mem ..)
  have impossible := congrFun (safe (cls (v σ "x2")) (List.mem_singleton_self _)) []
  rw [matchKey,hTag] at impossible
  change decide (tag = tag) = false at impossible
  simp at impossible

end MatterCASE.SigningKeys
