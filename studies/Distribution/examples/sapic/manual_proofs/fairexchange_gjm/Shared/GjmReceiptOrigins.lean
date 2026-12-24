import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmReceiptBudgets

namespace GJMLocks.Response
open Tamarin.Semantics IndexedBudget
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev stateContract (f : GFact FV PV E) := pair (col 0 f) (pair (col 1 f) (pair (col 2 f) (pair (lit "TTP") (col 3 f))))
abbrev conclusion (n : Nat) (gr : GroundRuleInstance FV PV E) := gr.conclusions.getD n ⟨"",false,[]⟩

theorem predecessor {H : Run} {i r σ} (f : Fire H.ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (r' : Rule) (q : Fact TheoryTerm) (only : deep.producers p.name = [(r',q)]) :
    ∃ j τ, Fire H.ex j r' τ ∧ q.inst E τ = p.inst E σ := by
  obtain ⟨ep,found,τ,j,_,g,eq⟩ := f.origin H.valid p mem
  rw [only] at found
  obtain rfl := List.mem_singleton.mp found
  exact ⟨j,τ,g,eq⟩

abbrev freshClaim (var : String) : Fact TheoryTerm := ⟨"Fr",false,[.var ⟨var,.fresh⟩]⟩

theorem sameFreshGround {H : Run} {i j r r' σ τ var} (a : Fire H.ex i r σ) (b : Fire H.ex j r' τ)
    (hm : freshClaim var ∈ r.premises) (hn : freshClaim var ∈ r'.premises)
    (eq : value σ var .fresh = value τ var .fresh) : r.inst E σ = r'.inst E τ :=
  a.sameAllocation b H.valid clean ((classNorm _).symm.trans ((congrArg Q eq).trans (classNorm _)))
    (List.mem_map_of_mem (f := Fact.inst E σ) hm) (List.mem_map_of_mem (f := Fact.inst E τ) hn)

private theorem pairBuilt {x y : M} (hx : Built x) (hy : Built y) : Built (pair x y) :=
  .app _ _ rfl (by intro a h; rcases List.mem_cons.mp h with rfl|h; exact hx; exact List.mem_singleton.mp h ▸ hy)

private theorem pubBuilt {H : Run} {i r σ} (f : Fire H.ex i r σ) (v : String) : Built (value σ v .pub) := by
  obtain ⟨p,h⟩ := sortedPub (H := H) f v; rw [h]; exact .pub _

private theorem contractBuilt {H : Run} {i r σ} (f : Fire H.ex i r σ) : Built (contract σ) :=
  pairBuilt (pubBuilt (H := H) f _) (pairBuilt (pubBuilt (H := H) f _)
    (pairBuilt (pubBuilt (H := H) f _) (pairBuilt (.pub _) (pubBuilt (H := H) f _))))

private theorem freshBuilt {H : Run} {i r σ} (f : Fire H.ex i r σ) (v : String) : Built (value σ v .fresh) := by
  obtain ⟨p,h⟩ := f.sorted ⟨v,.fresh⟩
  unfold value raw; rw [h]; exact .fresh _

theorem locked58 {H : Run} {i σ} (f : Fire H.ex i R[58] σ) : Locked H i (contract σ) :=
  ⟨value σ "lock6" .fresh,freshBuilt (H := H) f _,contractBuilt (H := H) f,
    normalized (xs := (R[58].actions[0].inst E σ).args) ((f.firingAt H.valid).action _ (.head _))⟩

theorem locked65 {H : Run} {i σ} (f : Fire H.ex i R[65] σ) : Locked H i (contract σ) :=
  ⟨value σ "lock6" .fresh,freshBuilt (H := H) f _,contractBuilt (H := H) f,
    normalized (xs := (R[65].actions[0].inst E σ).args) ((f.firingAt H.valid).action _ (.head _))⟩

theorem locked72 {H : Run} {i σ} (f : Fire H.ex i R[72] σ) : Locked H i (contract σ) :=
  ⟨value σ "lock7" .fresh,freshBuilt (H := H) f _,contractBuilt (H := H) f,
    normalized (xs := (R[72].actions[0].inst E σ).args) ((f.firingAt H.valid).action _ (.head _))⟩

theorem lockFor57 {H : Run} {i σ} (f : Fire H.ex i R[57] σ) :
    ∃ j τ, Fire H.ex j R[58] τ ∧ contract τ = contract σ ∧ value τ "prog_11111211" .fresh = value σ "prog_11111211" .fresh := by
  have start := (f.firingAt H.valid).action R[57].actions[0] (.head _)
  obtain ⟨t,done⟩ := H.adm.2 deep.restrictions[12] (List.getElem_mem ..) H.θ H.sorted (raw σ "prog_11111211" .fresh) (by obtain ⟨n,h⟩ := f.sorted ⟨"prog_11111211",.fresh⟩; rw [show raw σ "prog_11111211" .fresh = .fresh n from h]; exact .fresh _) (tick i) start
  obtain ⟨ep,found,ν,_,last,_,event⟩ := Execution.fired_of_action (T := deep) H.valid done
  change ep ∈ [(R[60],R[60].actions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  have mark : value ν "prog_11111211" .fresh = value σ "prog_11111211" .fresh := congrArg (col 0) event
  obtain ⟨_,τ_60,step_60,edge_60⟩ := predecessor (H := H) last R[60].premises[0] (List.getElem_mem ..) R[59] R[59].conclusions[1] rfl
  have scope_60 : contract τ_60 = contract ν := congrArg stateContract edge_60
  have token_60 : value τ_60 "prog_11111211" .fresh = value ν "prog_11111211" .fresh := congrArg (col 7) edge_60
  obtain ⟨_,τ_59,step_59,edge_59⟩ := predecessor (H := H) step_60 R[59].premises[1] (List.getElem_mem ..) R[58] R[58].conclusions[0] rfl
  have scope_59 : contract τ_59 = contract τ_60 := congrArg stateContract edge_59
  have token_59 : value τ_59 "prog_11111211" .fresh = value τ_60 "prog_11111211" .fresh := congrArg (col 7) edge_59
  have stored : value τ_59 "prog_11111211" .fresh = value σ "prog_11111211" .fresh := (token_59.trans (token_60)).trans mark
  obtain ⟨_,τ_58,step_58,edge_58⟩ := predecessor (H := H) step_59 R[58].premises[0] (List.getElem_mem ..) R[57] R[57].conclusions[0] rfl
  have scope_58 : contract τ_58 = contract τ_59 := congrArg stateContract edge_58
  have token_58 : value τ_58 "prog_11111211" .fresh = value τ_59 "prog_11111211" .fresh := congrArg (col 6) edge_58
  have same := sameFreshGround (H := H) (var := "prog_11111211") step_58 f (by decide +kernel) (by decide +kernel) ((token_58).trans stored)
  have scope : contract τ_58 = contract σ := congrArg (fun gr => stateContract (conclusion 0 gr)) same
  exact ⟨_,τ_59,step_59,(scope_58).symm.trans scope,stored⟩

theorem lockFor61 {H : Run} {i σ} (f : Fire H.ex i R[61] σ) :
    ∃ j τ, Fire H.ex j R[58] τ ∧ contract τ = contract σ ∧ value τ "lock6" .fresh = value σ "lock6" .fresh := by
  obtain ⟨_,τ_61,step_61,edge_61⟩ := predecessor (H := H) f R[61].premises[1] (List.getElem_mem ..) R[60] R[60].conclusions[0] rfl
  have scope_61 : contract τ_61 = contract σ := congrArg stateContract edge_61
  have token_61 : value τ_61 "lock6" .fresh = value σ "lock6" .fresh := congrArg (col 4) edge_61
  obtain ⟨_,τ_60,step_60,edge_60⟩ := predecessor (H := H) step_61 R[60].premises[0] (List.getElem_mem ..) R[59] R[59].conclusions[1] rfl
  have scope_60 : contract τ_60 = contract τ_61 := congrArg stateContract edge_60
  have token_60 : value τ_60 "lock6" .fresh = value τ_61 "lock6" .fresh := congrArg (col 4) edge_60
  obtain ⟨_,τ_59,step_59,edge_59⟩ := predecessor (H := H) step_60 R[59].premises[1] (List.getElem_mem ..) R[58] R[58].conclusions[0] rfl
  have scope_59 : contract τ_59 = contract τ_60 := congrArg stateContract edge_59
  have token_59 : value τ_59 "lock6" .fresh = value τ_60 "lock6" .fresh := congrArg (col 4) edge_59
  exact ⟨_,τ_59,step_59,scope_59.trans (scope_60.trans (scope_61)),token_59.trans (token_60.trans (token_61))⟩

theorem lockFor64 {H : Run} {i σ} (f : Fire H.ex i R[64] σ) :
    ∃ j τ, Fire H.ex j R[65] τ ∧ contract τ = contract σ ∧ value τ "prog_111112211" .fresh = value σ "prog_111112211" .fresh := by
  have start := (f.firingAt H.valid).action R[64].actions[0] (.head _)
  obtain ⟨t,done⟩ := H.adm.2 deep.restrictions[10] (List.getElem_mem ..) H.θ H.sorted (raw σ "prog_111112211" .fresh) (by obtain ⟨n,h⟩ := f.sorted ⟨"prog_111112211",.fresh⟩; rw [show raw σ "prog_111112211" .fresh = .fresh n from h]; exact .fresh _) (tick i) start
  obtain ⟨ep,found,ν,_,last,_,event⟩ := Execution.fired_of_action (T := deep) H.valid done
  change ep ∈ [(R[66],R[66].actions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  have mark : value ν "prog_111112211" .fresh = value σ "prog_111112211" .fresh := congrArg (col 0) event
  obtain ⟨_,τ_66,step_66,edge_66⟩ := predecessor (H := H) last R[66].premises[1] (List.getElem_mem ..) R[65] R[65].conclusions[0] rfl
  have scope_66 : contract τ_66 = contract ν := congrArg stateContract edge_66
  have token_66 : value τ_66 "prog_111112211" .fresh = value ν "prog_111112211" .fresh := congrArg (col 7) edge_66
  have stored : value τ_66 "prog_111112211" .fresh = value σ "prog_111112211" .fresh := (token_66).trans mark
  obtain ⟨_,τ_65,step_65,edge_65⟩ := predecessor (H := H) step_66 R[65].premises[0] (List.getElem_mem ..) R[64] R[64].conclusions[0] rfl
  have scope_65 : contract τ_65 = contract τ_66 := congrArg stateContract edge_65
  have token_65 : value τ_65 "prog_111112211" .fresh = value τ_66 "prog_111112211" .fresh := congrArg (col 6) edge_65
  have same := sameFreshGround (H := H) (var := "prog_111112211") step_65 f (by decide +kernel) (by decide +kernel) ((token_65).trans stored)
  have scope : contract τ_65 = contract σ := congrArg (fun gr => stateContract (conclusion 0 gr)) same
  exact ⟨_,τ_66,step_66,(scope_65).symm.trans scope,stored⟩

theorem lockFor67 {H : Run} {i σ} (f : Fire H.ex i R[67] σ) :
    ∃ j τ, Fire H.ex j R[65] τ ∧ contract τ = contract σ ∧ value τ "lock6" .fresh = value σ "lock6" .fresh := by
  obtain ⟨_,τ_67,step_67,edge_67⟩ := predecessor (H := H) f R[67].premises[1] (List.getElem_mem ..) R[66] R[66].conclusions[1] rfl
  have scope_67 : contract τ_67 = contract σ := congrArg stateContract edge_67
  have token_67 : value τ_67 "lock6" .fresh = value σ "lock6" .fresh := congrArg (col 4) edge_67
  obtain ⟨_,τ_66,step_66,edge_66⟩ := predecessor (H := H) step_67 R[66].premises[1] (List.getElem_mem ..) R[65] R[65].conclusions[0] rfl
  have scope_66 : contract τ_66 = contract τ_67 := congrArg stateContract edge_66
  have token_66 : value τ_66 "lock6" .fresh = value τ_67 "lock6" .fresh := congrArg (col 4) edge_66
  exact ⟨_,τ_66,step_66,scope_66.trans (scope_67),token_66.trans (token_67)⟩

theorem lockFor71 {H : Run} {i σ} (f : Fire H.ex i R[71] σ) :
    ∃ j τ, Fire H.ex j R[72] τ ∧ contract τ = contract σ ∧ value τ "prog_111112221" .fresh = value σ "prog_111112221" .fresh := by
  have start := (f.firingAt H.valid).action R[71].actions[0] (.head _)
  obtain ⟨t,done⟩ := H.adm.2 deep.restrictions[4] (List.getElem_mem ..) H.θ H.sorted (raw σ "prog_111112221" .fresh) (by obtain ⟨n,h⟩ := f.sorted ⟨"prog_111112221",.fresh⟩; rw [show raw σ "prog_111112221" .fresh = .fresh n from h]; exact .fresh _) (tick i) start
  obtain ⟨ep,found,ν,_,last,_,event⟩ := Execution.fired_of_action (T := deep) H.valid done
  change ep ∈ [(R[74],R[74].actions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  have mark : value ν "prog_111112221" .fresh = value σ "prog_111112221" .fresh := congrArg (col 0) event
  obtain ⟨_,τ_74,step_74,edge_74⟩ := predecessor (H := H) last R[74].premises[0] (List.getElem_mem ..) R[73] R[73].conclusions[1] rfl
  have scope_74 : contract τ_74 = contract ν := congrArg stateContract edge_74
  have token_74 : value τ_74 "prog_111112221" .fresh = value ν "prog_111112221" .fresh := congrArg (col 7) edge_74
  obtain ⟨_,τ_73,step_73,edge_73⟩ := predecessor (H := H) step_74 R[73].premises[1] (List.getElem_mem ..) R[72] R[72].conclusions[0] rfl
  have scope_73 : contract τ_73 = contract τ_74 := congrArg stateContract edge_73
  have token_73 : value τ_73 "prog_111112221" .fresh = value τ_74 "prog_111112221" .fresh := congrArg (col 7) edge_73
  have stored : value τ_73 "prog_111112221" .fresh = value σ "prog_111112221" .fresh := (token_73.trans (token_74)).trans mark
  obtain ⟨_,τ_72,step_72,edge_72⟩ := predecessor (H := H) step_73 R[72].premises[0] (List.getElem_mem ..) R[71] R[71].conclusions[0] rfl
  have scope_72 : contract τ_72 = contract τ_73 := congrArg stateContract edge_72
  have token_72 : value τ_72 "prog_111112221" .fresh = value τ_73 "prog_111112221" .fresh := congrArg (col 6) edge_72
  have same := sameFreshGround (H := H) (var := "prog_111112221") step_72 f (by decide +kernel) (by decide +kernel) ((token_72).trans stored)
  have scope : contract τ_72 = contract σ := congrArg (fun gr => stateContract (conclusion 0 gr)) same
  exact ⟨_,τ_73,step_73,(scope_72).symm.trans scope,stored⟩

theorem lockFor75 {H : Run} {i σ} (f : Fire H.ex i R[75] σ) :
    ∃ j τ, Fire H.ex j R[72] τ ∧ contract τ = contract σ ∧ value τ "lock7" .fresh = value σ "lock7" .fresh := by
  obtain ⟨_,τ_75,step_75,edge_75⟩ := predecessor (H := H) f R[75].premises[1] (List.getElem_mem ..) R[74] R[74].conclusions[0] rfl
  have scope_75 : contract τ_75 = contract σ := congrArg stateContract edge_75
  have token_75 : value τ_75 "lock7" .fresh = value σ "lock7" .fresh := congrArg (col 4) edge_75
  obtain ⟨_,τ_74,step_74,edge_74⟩ := predecessor (H := H) step_75 R[74].premises[0] (List.getElem_mem ..) R[73] R[73].conclusions[1] rfl
  have scope_74 : contract τ_74 = contract τ_75 := congrArg stateContract edge_74
  have token_74 : value τ_74 "lock7" .fresh = value τ_75 "lock7" .fresh := congrArg (col 4) edge_74
  obtain ⟨_,τ_73,step_73,edge_73⟩ := predecessor (H := H) step_74 R[73].premises[1] (List.getElem_mem ..) R[72] R[72].conclusions[0] rfl
  have scope_73 : contract τ_73 = contract τ_74 := congrArg stateContract edge_73
  have token_73 : value τ_73 "lock7" .fresh = value τ_74 "lock7" .fresh := congrArg (col 4) edge_73
  exact ⟨_,τ_73,step_73,scope_73.trans (scope_74.trans (scope_75)),token_73.trans (token_74.trans (token_75))⟩

theorem lockFor78 {H : Run} {i σ} (f : Fire H.ex i R[78] σ) :
    ∃ j τ, Fire H.ex j R[72] τ ∧ contract τ = contract σ ∧ value τ "lock7" .fresh = value σ "lock7" .fresh := by
  obtain ⟨_,τ_78,step_78,edge_78⟩ := predecessor (H := H) f R[78].premises[1] (List.getElem_mem ..) R[74] R[74].conclusions[0] rfl
  have scope_78 : contract τ_78 = contract σ := congrArg stateContract edge_78
  have token_78 : value τ_78 "lock7" .fresh = value σ "lock7" .fresh := congrArg (col 4) edge_78
  obtain ⟨_,τ_74,step_74,edge_74⟩ := predecessor (H := H) step_78 R[74].premises[0] (List.getElem_mem ..) R[73] R[73].conclusions[1] rfl
  have scope_74 : contract τ_74 = contract τ_78 := congrArg stateContract edge_74
  have token_74 : value τ_74 "lock7" .fresh = value τ_78 "lock7" .fresh := congrArg (col 4) edge_74
  obtain ⟨_,τ_73,step_73,edge_73⟩ := predecessor (H := H) step_74 R[73].premises[1] (List.getElem_mem ..) R[72] R[72].conclusions[0] rfl
  have scope_73 : contract τ_73 = contract τ_74 := congrArg stateContract edge_73
  have token_73 : value τ_73 "lock7" .fresh = value τ_74 "lock7" .fresh := congrArg (col 4) edge_73
  exact ⟨_,τ_73,step_73,scope_73.trans (scope_74.trans (scope_78)),token_73.trans (token_74.trans (token_78))⟩

theorem corruptHistory {H : Run} {i σ} (f : Fire H.ex i R[95] σ) : ∃ t, Act H.ex "Corrupt" [value σ "x" .pub] t := by
  obtain ⟨_,τ_95,step_95,edge_95⟩ := predecessor (H := H) f R[95].premises[0] (List.getElem_mem ..) R[94] R[94].conclusions[0] rfl
  have token_95 : value τ_95 "x" .pub = value σ "x" .pub := congrArg (col 0) edge_95
  obtain ⟨_,τ_94,step_94,edge_94⟩ := predecessor (H := H) step_95 R[94].premises[0] (List.getElem_mem ..) R[93] R[93].conclusions[0] rfl
  have token_94 : value τ_94 "x" .pub = value τ_95 "x" .pub := congrArg (col 0) edge_94
  obtain ⟨_,τ_93,step_93,edge_93⟩ := predecessor (H := H) step_94 R[93].premises[0] (List.getElem_mem ..) R[92] R[92].conclusions[0] rfl
  have token_93 : value τ_93 "x" .pub = value τ_94 "x" .pub := congrArg (col 0) edge_93
  obtain ⟨_,τ_92,step_92,edge_92⟩ := predecessor (H := H) step_93 R[92].premises[0] (List.getElem_mem ..) R[91] R[91].conclusions[0] rfl
  have token_92 : value τ_92 "x" .pub = value τ_93 "x" .pub := congrArg (col 0) edge_92
  rw [← show value τ_92 "x" .pub = value σ "x" .pub from token_92.trans (token_93.trans (token_94.trans (token_95)))]
  exact ⟨_,normalized (xs := (R[91].actions[1].inst E τ_92).args) ((step_92.firingAt H.valid).action _ (.tail _ (.head _)))⟩

end
end GJMLocks.Response
