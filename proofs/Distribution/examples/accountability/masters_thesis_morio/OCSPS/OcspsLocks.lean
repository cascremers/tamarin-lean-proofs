import Distribution.examples.accountability.masters_thesis_morio.OCSPS.OcspsJudgmentHistory

namespace OCSPS.Accountability
open Tamarin.Semantics CausalPredecessor
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev lockRule (a : Fin 3) : Nat := [12,68,84][a]
abbrev lockName (a : Fin 3) : String := ["Unlock_0","Unlock_1","Unlock_2"][a]
abbrev lockArg (a : Fin 3) (σ : GS) (k : Nat) := (TArg (lockRule a) k).inst σ
abbrev lockRow (a : Fin 3) (σ : GS) := [Q (lockArg a σ 0),Q (lockArg a σ 1),Q (lit "time")]

theorem lockBetween {ex i j σ τ} (ctx : Context ex) (a b : Fin 3)
    (left : Fire ex i (ruleAt (lockRule a)) σ) (right : Fire ex j (ruleAt (lockRule b)) τ)
    (lt : i < j) : ∃ t, Seen ex (lockName a) (lockRow a σ) t ∧ t < tick j := by
  have built {i σ} (k : Fin 3) (f : Fire ex i (ruleAt (lockRule k)) σ) (p : Fin 2) : (lockArg k σ p).Built deep.sig := by
    apply deep.built_term (by intro h; contradiction) f.sorted
    match k,p with | 0,0 | 0,1 | 1,0 | 1,1 | 2,0 | 2,1 => decide +kernel
  have generic : Seen ex "Lock" (lockRow b τ) (tick j) := by
    match b with
    | 0 => exact (right.firingAt ctx.valid).action ((ruleAt 12).actions[1]) (.tail _ (.head _))
    | 1 => exact (right.firingAt ctx.valid).action ((ruleAt 68).actions[1]) (.tail _ (.head _))
    | 2 => exact (right.firingAt ctx.valid).action ((ruleAt 84).actions[1]) (.tail _ (.head _))
  have before := tick_lt lt
  match a with
  | 0 =>
    have h := ctx.adm.2 deep.restrictions[7] (List.getElem_mem ..) ctx.θ ctx.sorted
      _ (built 0 left 0) _ (built b right 0) _ (built 0 left 1) (lit "time") (.pub _) _ (built b right 1) (tick i) (tick j)
      ⟨(left.firingAt ctx.valid).action (act0 12) (.head _),generic⟩
    rcases h with (⟨_,u,⟨⟨⟨⟨⟨unlocked,_⟩,bound⟩,_⟩,_⟩,_⟩⟩|after)|equal
    · exact ⟨u,unlocked,bound⟩
    · exact (Std.not_lt_of_ge (Rat.le_of_lt before) after).elim
    · exact (Std.ne_of_lt before equal).elim
  | 1 =>
    have h := ctx.adm.2 deep.restrictions[8] (List.getElem_mem ..) ctx.θ ctx.sorted
      _ (built 1 left 0) _ (built b right 0) _ (built 1 left 1) (lit "time") (.pub _) _ (built b right 1) (tick i) (tick j)
      ⟨(left.firingAt ctx.valid).action (act0 68) (.head _),generic⟩
    rcases h with (⟨_,u,⟨⟨⟨⟨⟨unlocked,_⟩,bound⟩,_⟩,_⟩,_⟩⟩|after)|equal
    · exact ⟨u,unlocked,bound⟩
    · exact (Std.not_lt_of_ge (Rat.le_of_lt before) after).elim
    · exact (Std.ne_of_lt before equal).elim
  | 2 =>
    have h := ctx.adm.2 deep.restrictions[9] (List.getElem_mem ..) ctx.θ ctx.sorted
      _ (built 2 left 0) _ (built b right 0) _ (built 2 left 1) (lit "time") (.pub _) _ (built b right 1) (tick i) (tick j)
      ⟨(left.firingAt ctx.valid).action (act0 84) (.head _),generic⟩
    rcases h with (⟨_,u,⟨⟨⟨⟨⟨unlocked,_⟩,bound⟩,_⟩,_⟩,_⟩⟩|after)|equal
    · exact ⟨u,unlocked,bound⟩
    · exact (Std.not_lt_of_ge (Rat.le_of_lt before) after).elim
    · exact (Std.ne_of_lt before equal).elim

theorem distinctActions {ex i j σ τ} (r s : Nat) (a : Fire ex i (ruleAt r) σ) (b : Fire ex j (ruleAt s) τ)
    (ne : (ruleAt r).actions.map Fact.name ≠ (ruleAt s).actions.map Fact.name) : i ≠ j := by
  rintro rfl
  have eq := congrArg (fun g : GroundRuleInstance FV PV E => g.actions.map Fact.name) (a.same.symm.trans b.same)
  exact ne (by simpa only [Rule.inst,List.map_map,Function.comp_def,Fact.inst] using eq)

end
end OCSPS.Accountability
