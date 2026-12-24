import External.looping_signal_revealing.SignalRevealing.Theory
import External.looping_signal.Signal.SecrecyInvariant

namespace SignalRevealing.Auto_Secrecy
open Tamarin.Semantics SignalSecrecy

theorem proof : SignalRevealing.Auto_Secrecy := by
  intro tr adm θ _ m _ a _ b _ t sent
  obtain ⟨ex,valid,rfl⟩ := adm.1
  apply Classical.byContradiction
  intro denied
  have quiet (who : C) (own : Own (cls a) (cls b) who) (name : String) (mem : name ∈ keyNames true) (u : Rat) :
      ¬ ex.trace.actionOccursAt (row name [who]) u := by
    intro ev
    change name ∈ ["RevealLtk","RevealPre"] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases own with rfl | rfl
    all_goals rcases mem with rfl | rfl
    all_goals apply denied; solve_by_elim (maxDepth := 10) only [Or.inl,Or.inr,Exists.intro,ev]
  have eph (_ : true = true) (u : Rat) : ¬ ex.trace.actionOccursAt (row "RevealEphemeral" [cls a,cls b]) u := by
    intro ev
    apply denied
    solve_by_elim (maxDepth := 10) only [Or.inl,Or.inr,Exists.intro,ev]
  let h : History true := ⟨ex,valid,cls a,cls b,quiet,eph⟩
  have secret : ¬ ∃ u, ex.trace.actionOccursAt (row "K" [cls m]) u := fun ⟨_,ev⟩ => h.secret sent ev
  exact denied (by solve_by_elim (maxDepth := 10) only [Or.inl,Or.inr,secret])

end SignalRevealing.Auto_Secrecy
