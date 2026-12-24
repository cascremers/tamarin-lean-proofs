import External.matter_case_accurate_clock.case.FabricKeys
import TamarinDyLean.ProtocolProofs.AllocationSeparation

namespace MatterCASE.FabricSecrecy
open Tamarin.Semantics Exposure Ephemeral FabricKeys

private def cols : Columns := [("I_Eph",[2]),("In",[0]),("K",[0]),("NOsK",[0,1,2,3]),
  ("Out",[0]),("R_Eph",[2]),("RootSk",[0])]

private def extra (r : Rule) (x : Var) :=
  independent "FabricCreated" r x || (r.name == R[0].name && x == ⟨"fid",.fresh⟩) ||
    (r.name == R[4].name && x == ⟨"ipk",.msg⟩)

variable {ex : Execution FV PV E}

private theorem beforeMarked (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j r σ ρ}
    (made : Execution.Fired T ex j R[0] ρ) (app : Execution.Fired T ex i r σ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (x : Q) (hx : x ∈ select cols (p.inst E σ))
    (marked : ∀ tag, fresh ρ "ipk" = .fresh tag → (model tag).onClass (Ephemeral.modelOK tag) x ≠ Exposure.clear) :
    ∃ k τ, k < i ∧ Execution.Fired T ex k R[4] τ ∧ cls (v τ "fid") = cls (fresh ρ "fid") := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨tag,hTag⟩ := made.sorted ⟨"ipk",.fresh⟩
  change fresh ρ "ipk" = .fresh tag at hTag
  have allocated : row "Fr" [cls (fresh ρ "ipk")] ∈ (R[0].inst E ρ).premises :=
    List.mem_map_of_mem (f := Fact.inst E ρ) (List.getElem_mem (l := R[0].premises) (n := 2) (by decide))
  have origin := (made.allocated_iff valid (by decide +kernel) allocated "FabricCreated").mpr
    ⟨R[0].actions[0],List.getElem_mem ..,rfl⟩
  rw [hTag] at origin
  have ok := Ephemeral.modelOK tag
  have clear := safePremiseBefore ok cols extra (by decide +kernel) valid (cutoff := i) (by
    intro l r κ lt fire member x h
    simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    rcases h with (ind | ⟨name,rfl⟩) | ⟨name,rfl⟩
    · exact clearIndependentAllocation valid (by decide +kernel) origin fire ind
    · have only : r ∈ rules.filter (·.name == R[0].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
      change r ∈ [R[0]] at only
      obtain rfl := List.mem_singleton.mp only
      apply clear_of_separate_fresh (fire.firingAt valid) _ rfl
      rw [← hTag]
      intro same
      have instances := fire.sameAllocation made valid (by decide +kernel) same
        (List.mem_map_of_mem (f := Fact.inst E κ) (List.getElem_mem (l := R[0].premises) (n := 1) (by decide))) allocated
      have ipk := congrArg (fun g : GroundRuleInstance FV PV E => g.premises[2]?.bind (fun f => f.args[0]?)) instances
      have apart := (fire.firingAt valid).distinctFreshPremises (by decide +kernel)
        (x := cls (fresh κ "fid")) (y := cls (fresh κ "ipk"))
        (.cons _ (.cons_cons _ (.cons_cons _ (List.Sublist.refl []))))
      exact apart (same.trans (Option.some.inj ipk).symm)
    · have only : r ∈ rules.filter (·.name == R[4].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
      change r ∈ [R[4]] at only
      obtain rfl := List.mem_singleton.mp only
      obtain ⟨δ,u,registered,fid,ipk⟩ := registration valid fire R[4].premises[0] (List.getElem_mem ..)
        rfl (fid := cls (v κ "fid")) (ipk := cls (v κ "ipk")) rfl rfl
      obtain ⟨n,value⟩ := registered.sorted ⟨"ipk",.fresh⟩
      change fresh δ "ipk" = .fresh n at value
      have ne : n ≠ tag := by
        intro eq
        have matchKey : cls (fresh δ "ipk") = cls (fresh ρ "ipk") := by rw [value,hTag,eq]
        exact no ⟨l,κ,lt,fire,fid.symm.trans (sameFabric valid registered made matchKey)⟩
      change (model tag).onClass ok (cls (v κ "ipk")) = Exposure.clear
      rw [← ipk,value]
      funext path
      exact decide_eq_false ne) app (Nat.le_refl _) p hp
  exact marked tag hTag (clear x hx)

theorem beforeKnowledge (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ ρ}
    (made : Execution.Fired T ex j R[0] ρ) (app : Execution.Fired T ex i rules[29] σ)
    (key : cls (v σ "x1") = cls (fresh ρ "ipk")) :
    ∃ k τ, k < i ∧ Execution.Fired T ex k R[4] τ ∧ cls (v τ "fid") = cls (fresh ρ "fid") := by
  apply beforeMarked valid made app rules[29].premises[0] (List.getElem_mem ..) (cls (v σ "x1")) (List.mem_singleton_self _)
  intro tag hTag hidden
  rw [key,hTag] at hidden
  have impossible := congrFun hidden []
  change decide (tag = tag) = false at impossible
  simp at impossible

theorem beforeKeyDerivation (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ ρ}
    (made : Execution.Fired T ex j R[0] ρ) (app : Execution.Fired T ex i rules[30] σ)
    {tail : M} (key : cls (v σ "x2") = cls (.app "pair" [fresh ρ "ipk",tail])) :
    ∃ k τ, k < i ∧ Execution.Fired T ex k R[4] τ ∧ cls (v τ "fid") = cls (fresh ρ "fid") := by
  apply beforeMarked valid made app rules[30].premises[1] (List.getElem_mem ..) (cls (v σ "x2")) (List.mem_singleton_self _)
  intro tag hTag hidden
  rw [key,hTag] at hidden
  have impossible := congrFun hidden [false]
  change decide (tag = tag) = false at impossible
  simp at impossible

end MatterCASE.FabricSecrecy
