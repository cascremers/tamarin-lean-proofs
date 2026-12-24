import Distribution.examples.accountability.masters_thesis_morio.OCSPS.OcspsSession
import TamarinDyLean.ProtocolProofs.IndexedBudget

namespace OCSPS.Accountability
open Tamarin.Semantics CausalPredecessor
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem tick_lt {i j : Nat} (h : i < j) : tick i < tick j := by exact_mod_cast Nat.add_lt_add_right h 1
theorem tick_inj {i j : Nat} (h : tick i = tick j) : i = j := by
  have : i+1 = j+1 := by exact_mod_cast h
  omega

def timestampStates : IndexedBudget.Fields :=
  [(74,2),(75,2),(85,1),(86,1)].map fun (r,i) => ((conc0 r).name,i)

theorem oneTime {ex q i j} (ctx : Context ex) (a : Seen ex "Time" [q] i) (b : Seen ex "Time" [q] j) : i = j :=
  IndexedBudget.uniqueTime (T := deep) timestampStates [("Time",0)] (by decide +kernel) (by decide +kernel)
    ctx.adm.1 q rfl rfl a b

abbrev ClockWrite (ex : Exe) (q : C) (t : Rat) (n : Nat) (v : String) :=
  ∃ k σ, t = tick k ∧ Fire ex k (ruleAt n) σ ∧ Q (F σ v) = q

theorem clockWrite {ex q t} (ctx : Context ex) (ins : Seen ex "Insert" [Q (lit "time"),q] t) :
    ClockWrite ex q t 77 "t.4" ∨ ClockWrite ex q t 88 "t.5" := by
  obtain ⟨ep,found,σ,k,made,atTime,same⟩ := Execution.fired_of_action (T := deep) ctx.valid ins
  change ep ∈ [(ruleAt 7,act0 7),(ruleAt 48,act0 48),(ruleAt 49,act0 49),(ruleAt 69,act0 69),(ruleAt 77,act0 77),(ruleAt 88,act0 88)] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try exact (different (congrArg (field 0) same) (some (.inr "pair")) (some (.inl "time".toUTF8)) rfl rfl (by decide)).elim
  · exact .inl ⟨k,σ,atTime,made,congrArg (field 1) same⟩
  · exact .inr ⟨k,σ,atTime,made,congrArg (field 1) same⟩

theorem readClock {ex i σ} (ctx : Context ex) (fire : Fire ex i (ruleAt 13) σ) :
    ∃ t, t < tick i ∧ (ClockWrite ex (Q (F σ "t.1")) t 77 "t.4" ∨ ClockWrite ex (Q (F σ "t.1")) t 88 "t.5") ∧
      ∀ (u : Rat) (z : M), z.Built deep.sig → Seen ex "Insert" [Q (lit "time"),Q z] u → u ≤ t ∨ tick i < u := by
  have built (j : Nat) (hj : j < 2) : ((TArg 13 j).inst σ).Built deep.sig := by
    apply deep.built_term (by intro h; contradiction) fire.sorted
    match j,hj with | 0,_ | 1,_ => decide +kernel
  obtain ⟨t,lt,ins,last⟩ := lookup ctx (lit "time") (F σ "t.1") (built 0 (by decide)) (built 1 (by decide)) (tick i)
    ((fire.firingAt ctx.valid).action (act0 13) (.head _))
  exact ⟨t,lt,clockWrite ctx ins,last⟩

theorem timeBeforeRead {ex i σ t} (ctx : Context ex) (fire : Fire ex i (ruleAt 15) σ)
    (time : Seen ex "Time" [Q (F σ "t.1")] t) : t < tick i := by
  obtain ⟨j,τ,prior,read,carry⟩ := LocalStateHistory.earlier 13 15 [fv "t.1"] ctx.valid fire (.head _) (by decide +kernel)
  obtain ⟨u,lt,fromWrite,_⟩ := readClock ctx read
  have certified : ∃ v, v < u ∧ Seen ex "Time" [Q (F τ "t.1")] v := by
    rcases fromWrite with ⟨k,ρ,rfl,w,eq⟩|⟨k,ρ,rfl,w,eq⟩
    · obtain ⟨m,χ,earlier,step,same⟩ := LocalStateHistory.earlier 76 77 [fv "t.4"] ctx.valid w (.head _) (by decide +kernel)
      refine ⟨tick m,tick_lt earlier,?_⟩
      rw [← eq,← show Q (F χ "t.4") = Q (F ρ "t.4") from same _ (.head _)]
      exact (step.firingAt ctx.valid).action (act0 76) (.head _)
    · obtain ⟨m,χ,earlier,step,same⟩ := LocalStateHistory.earlier 87 88 [fv "t.5"] ctx.valid w (.head _) (by decide +kernel)
      refine ⟨tick m,tick_lt earlier,?_⟩
      rw [← eq,← show Q (F χ "t.5") = Q (F ρ "t.5") from same _ (.head _)]
      exact (step.firingAt ctx.valid).action (act0 87) (.head _)
  obtain ⟨v,before,event⟩ := certified
  rw [show Q (F τ "t.1") = Q (F σ "t.1") from carry _ (.head _)] at event
  rw [oneTime ctx time event]
  exact Std.lt_trans before (Std.lt_trans lt (tick_lt prior))

end
end OCSPS.Accountability
