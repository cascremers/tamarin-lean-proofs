import External.matter_case_accurate_clock.case.SessionDisclosures

namespace MatterCASE.attack_sk_I_IPK_iEph
open Tamarin.Semantics GroundExecution SessionDisclosures

theorem proof : MatterCASE.attack_sk_I_IPK_iEph := by
  let s : Side := .initiator
  refine ⟨actionsTrace (steps s true),admissible s true,?_⟩
  intro θ _
  obtain ⟨j,known⟩ := sessionKnown s
  obtain ⟨k,leak⟩ := fabricReleased s
  refine ⟨initiator.term,initiator.built,responder.term,responder.built,fabric.term,fabric.built,
    initiatorPK.term,initiatorPK.built,responderPK.term,responderPK.built,sessionKey.term,sessionKey.built,
    24,j,k,28,keyI s,known,leak,released s true,otherPrivate s true,?_⟩
  rintro ⟨n,_,t,h⟩
  exact nodePrivate s true h

#tamarin_check_axioms proof
end MatterCASE.attack_sk_I_IPK_iEph
