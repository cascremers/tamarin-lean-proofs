import Distribution.examples.idbased.BP_PRECISE_IBE_toyExample.Theory
import Distribution.examples.idbased.BP_PRECISE_IBE_toyExample.IbeChallengeSecurity

namespace BP_PRECISE_IBE_toyExample
open Tamarin.Semantics PreciseIBE
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem secrecy_session_key_proof : secrecy_session_key := by
  intro tr adm θ _ s _ t sent
  obtain ⟨ex,ok,rfl⟩ := adm.1
  apply Classical.byContradiction
  intro denied
  have quiet (who : C) (eq : who = Alice ∨ who = Bob) (u : Rat) (ev : ex.trace.actionOccursAt (reveal "USER_KEY" who) u) : False := by
    rcases eq with rfl | rfl <;> apply denied <;> solve_by_elim (maxDepth := 8) only [Or.inl,Or.inr,Exists.intro,ev]
  have master (u : Rat) (ev : ex.trace.actionOccursAt (reveal "MASTER_KEY" (Q (lit "PKG"))) u) : False := by
    apply denied
    solve_by_elim (maxDepth := 8) only [Or.inl,Or.inr,Exists.intro,ev]
  let h : History := ⟨ex,ok,true,master,quiet Bob (.inr rfl),fun _ => quiet Alice (.inl rfl),by intro eq; contradiction⟩
  have secret : ¬ ∃ u, ex.trace.actionOccursAt (row "K" [Q s]) u := fun ⟨_,ev⟩ => h.secret sent ev
  exact denied (by solve_by_elim (maxDepth := 6) only [Or.inl,Or.inr,secret])

end BP_PRECISE_IBE_toyExample
