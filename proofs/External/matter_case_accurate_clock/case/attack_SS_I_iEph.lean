import External.matter_case_accurate_clock.case.SessionDisclosures

namespace MatterCASE.attack_SS_I_iEph
open Tamarin.Semantics GroundExecution SessionDisclosures

theorem proof : MatterCASE.attack_SS_I_iEph := by
  let s : Side := .initiator
  refine ⟨actionsTrace (steps s false),admissible s false,?_⟩
  intro θ _
  obtain ⟨j,known⟩ := sharedKnown s
  refine ⟨initiator.term,initiator.built,responder.term,responder.built,fabric.term,fabric.built,
    initiatorPK.term,initiatorPK.built,responderPK.term,responderPK.built,shared.term,shared.built,
    24,j,28,sharedI s,known,released s false,otherPrivate s false,?_,?_⟩
  · rintro ⟨f,_,t,h⟩
    exact fabricPrivate s h
  · rintro ⟨n,_,t,h⟩
    exact nodePrivate s false h

#tamarin_check_axioms proof
end MatterCASE.attack_SS_I_iEph
