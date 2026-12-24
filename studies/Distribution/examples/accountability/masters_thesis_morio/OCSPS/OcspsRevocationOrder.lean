import Distribution.examples.accountability.masters_thesis_morio.OCSPS.OcspsLocks

namespace OCSPS.Accountability
open Tamarin.Semantics CausalPredecessor
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem readBeforeRelease {ex i σ t args} (ctx : Context ex) (read : Fire ex i (ruleAt 15) σ)
    (released : Seen ex "Unlock_0" args t) : tick i < t := by
  obtain ⟨ep,found,τ,u,step,rfl,_⟩ := Execution.fired_of_action (T := deep) ctx.valid released
  change ep ∈ [(ruleAt 18,act0 18),(ruleAt 21,act0 21)] at found
  rcases List.mem_cons.mp found with rfl|b
  · obtain ⟨j,ρ,prior,other,_⟩ := LocalStateHistory.earlier 15 18 [] ctx.valid step (.head _) (by decide +kernel)
    obtain rfl := sameControl 15 15 ctx read other (by decide +kernel) rfl (.head _) (.head _) rfl rfl rfl
    exact tick_lt prior
  · obtain rfl := List.mem_singleton.mp b
    obtain ⟨j,ρ,_,other,_⟩ := LocalStateHistory.earlier 16 21 [] ctx.valid step (.head _) (by decide +kernel)
    exact (distinctActions 15 16 read other (by decide) (sameControl 15 16 ctx read other
      (by decide +kernel) rfl (.head _) (.head _) rfl rfl rfl)).elim

theorem writerBeforeReader {ex h k u i σ τ ρ χ} (ctx : Context ex)
    (wrLock : Fire ex h (ruleAt 68) σ) (wr : Fire ex k (ruleAt 69) τ)
    (rdLock : Fire ex u (ruleAt 12) ρ) (rd : Fire ex i (ruleAt 15) χ)
    (held : h < k) (updated : tick k < tick i) : h < u := by
  by_cases order : u < h
  · obtain ⟨t,released,prior⟩ := lockBetween ctx 0 1 rdLock wrLock order
    have chain := Std.lt_trans (readBeforeRelease ctx rd released) (Std.lt_trans prior (tick_lt held))
    exact (Std.not_lt_of_ge (Rat.le_of_lt updated) chain).elim
  · have ne := distinctActions 68 12 wrLock rdLock (by decide)
    omega

theorem changeBeforeRead {ex i j k σ τ ρ} (ctx : Context ex)
    (read : Fire ex i (ruleAt 15) σ) (clock : Fire ex j (ruleAt 13) τ)
    (change : Fire ex k (ruleAt 69) ρ) (updated : tick k < tick i) :
    ∃ w χ, Fire ex w (ruleAt 77) χ ∧ tick w < tick j := by
  obtain ⟨h,π,held,writer,_⟩ := LocalStateHistory.earlier 68 69 [] ctx.valid change (.head _) (by decide +kernel)
  obtain ⟨u,η,started,reader,_⟩ := LocalStateHistory.earlier 12 13 [] ctx.valid clock (.head _) (by decide +kernel)
  have before := writerBeforeReader ctx writer change reader read held updated
  obtain ⟨t,released,prior⟩ := lockBetween ctx 1 0 writer reader before
  obtain ⟨ep,found,ω,x,done_,rfl,_⟩ := Execution.fired_of_action (T := deep) ctx.valid released
  change ep ∈ [(ruleAt 78,act0 78)] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨w,χ,writeLt,written,_⟩ := LocalStateHistory.earlier 77 78 [] ctx.valid done_ (.head _) (by decide +kernel)
  exact ⟨w,χ,written,Std.lt_trans (tick_lt writeLt) (Std.lt_trans prior (tick_lt started))⟩

theorem sameReveal {ex i j σ τ} (ctx : Context ex) (a : Fire ex i (ruleAt 70) σ) (b : Fire ex j (ruleAt 70) τ) : i = j :=
  sameControl 70 70 ctx a b (by decide +kernel) rfl (.head _) (.head _) rfl rfl rfl

theorem revealBeforeUnlock {ex i t σ args} (ctx : Context ex) (fire : Fire ex i (ruleAt 70) σ)
    (done_ : Seen ex "Unlock_1" args t) : tick i < t := by
  obtain ⟨ep,found,τ,u,released,rfl,_⟩ := Execution.fired_of_action (T := deep) ctx.valid done_
  change ep ∈ [(ruleAt 78,act0 78)] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨j,ρ,prior,other,_⟩ := LocalStateHistory.earlier 70 78 [] ctx.valid released (.head _) (by decide +kernel)
  obtain rfl := sameReveal ctx fire other
  exact tick_lt prior

def clockLockStates : IndexedBudget.Fields := [84,85,86,87].map fun n => ((conc0 n).name,0)

theorem oneClockWrite {ex i j σ τ} (ctx : Context ex) (a : Fire ex i (ruleAt 88) σ)
    (b : Fire ex j (ruleAt 88) τ) (key : Q (V σ "lock.2") = Q (V τ "lock.2")) : i = j := by
  apply IndexedBudget.uniqueOutput ctx.valid clockLockStates [((conc0 88).name,0)] (by decide +kernel) (by decide +kernel)
    (Q (V τ "lock.2")) a.within b.within (p := (conc0 88).inst E σ) (q := (conc0 88).inst E τ)
  · rw [a.same]; exact List.Mem.head _
  · rw [b.same]; exact List.Mem.head _
  · exact congrArg some key
  · rfl

theorem clockWriteBeforeUnlock {ex i σ t k} (ctx : Context ex) (write : Fire ex i (ruleAt 88) σ)
    (done_ : Seen ex "Unlock_2" [Q (lit "2"),k,Q (lit "time")] t)
    (key : k = Q (V σ "lock.2")) : tick i < t := by
  obtain ⟨ep,found,τ,u,released,rfl,same⟩ := Execution.fired_of_action (T := deep) ctx.valid done_
  change ep ∈ [(ruleAt 89,act0 89)] at found
  obtain rfl := List.mem_singleton.mp found
  have lock : Q (V τ "lock.2") = k := congrArg (field 1) same
  obtain ⟨j,ρ,prior,other,carry⟩ := LocalStateHistory.earlier 88 89 [mv "lock.2"] ctx.valid released (.head _) (by decide +kernel)
  obtain rfl := oneClockWrite ctx other write ((carry _ (.head _)).trans (lock.trans key))
  exact tick_lt prior

end
end OCSPS.Accountability
