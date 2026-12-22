import CorpusLarge.MatterCase.EarlyExpiry

namespace MatterCASE.no_commit_after_peer_expiry_R
open Tamarin.Semantics GroundExecution EarlyExpiry

theorem refutation : ¬ MatterCASE.no_commit_after_peer_expiry_R := by
  intro claim
  let b : GroundBindings MatterCASE.deep.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have before := claim (actionsTrace steps) admissible θ b.sorted
    responder.term responder.built initiator.term initiator.built fabric.term fabric.built initiatorPK.term initiatorPK.built responderPK.term responderPK.built sessionKey.term sessionKey.built 29 11 ⟨commitR,expiredI⟩
  exact (by decide : ¬ (29 : Rat) < 11) before

#tamarin_check_axioms refutation
end MatterCASE.no_commit_after_peer_expiry_R
