import CorpusLarge.MatterCase.EarlyExpiry

namespace MatterCASE.no_commit_after_peer_expiry_I
open Tamarin.Semantics GroundExecution EarlyExpiry

theorem refutation : ¬ MatterCASE.no_commit_after_peer_expiry_I := by
  intro claim
  let b : GroundBindings MatterCASE.deep.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have before := claim (actionsTrace steps) admissible θ b.sorted
    initiator.term initiator.built responder.term responder.built fabric.term fabric.built data.term data.built 26 12 ⟨commitI,expiredR⟩
  exact (by decide : ¬ (26 : Rat) < 12) before

#tamarin_check_axioms refutation
end MatterCASE.no_commit_after_peer_expiry_I
