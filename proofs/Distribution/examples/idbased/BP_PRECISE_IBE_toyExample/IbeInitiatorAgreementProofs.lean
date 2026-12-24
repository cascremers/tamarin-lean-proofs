import Distribution.examples.idbased.BP_PRECISE_IBE_toyExample.Theory
import Distribution.examples.idbased.BP_PRECISE_IBE_toyExample.IbeChallengeSecurity

namespace BP_PRECISE_IBE_toyExample
open Tamarin.Semantics PreciseIBE
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem nonInjectiveAgreementChallenge_Initiator_Acompro_proof : nonInjectiveAgreementChallenge_Initiator_Acompro := by
  intro tr adm θ ht a _ b _ x _ t commit
  obtain ⟨ex,ok,rfl⟩ := adm.1
  apply Classical.byContradiction
  intro denied
  have user (u : Rat) (ev : ex.trace.actionOccursAt (reveal "USER_KEY" (Q b)) u) : False := by
    apply denied
    solve_by_elim (maxDepth := 8) only [Or.inl,Or.inr,Exists.intro,ev]
  have master (u : Rat) (ev : ex.trace.actionOccursAt (reveal "MASTER_KEY" (Q (lit "PKG"))) u) : False := by
    apply denied
    solve_by_elim (maxDepth := 8) only [Or.inl,Or.inr,Exists.intro,ev]
  exact denied (.inl (peerAlive (x := x) ok adm θ ht commit master user))

end BP_PRECISE_IBE_toyExample
