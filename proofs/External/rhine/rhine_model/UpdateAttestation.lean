import External.rhine.rhine_model.SignatureChecks

namespace RHINE_Protocol_NSDI23_Revision.SignatureChecks
open Tamarin.Semantics GroundExecution

/-- The update logger passes the certificate data in the signature position.
A pair cannot pass that check under the source equality restriction. -/
theorem noUpdateAttestation {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr)
    {t σ} (fire : FiringAt T tr t R[28] σ) : False := by
  have yes := checked adm fire R[28].actions[9] (List.getElem_mem ..)
    R[28].actions[9].args[0] R[28].actions[9].args[1] (by decide +kernel) (by decide +kernel) rfl
  obtain ⟨k,sig,_⟩ := signingApp_verified _ _ _ yes
  exact (by decide : ("pair" : Tamarin.Semantics.FunctionSymbolName) ≠ "sign") (Term.app.inj sig).1

/-- Both logger-state outputs for an update come from its attestation step. -/
theorem noUpdateConfirmation {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr)
    {t σ} (fire : FiringAt T tr t R[30] σ) : False := by
  obtain ⟨ep,he,τ,u,_,prior,_⟩ := fire.origin R[30].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[28],R[28].conclusions[0]),(R[28],R[28].conclusions[1])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl <;> exact noUpdateAttestation adm prior

end RHINE_Protocol_NSDI23_Revision.SignatureChecks
