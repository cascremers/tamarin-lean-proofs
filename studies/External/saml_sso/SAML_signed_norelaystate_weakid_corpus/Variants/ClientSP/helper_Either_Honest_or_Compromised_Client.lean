import External.saml_sso.Shared.Theory
import TamarinDyLean.ProtocolProofs.UniqueProducer
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.Replay.Kernel

open SAML_signed_norelaystate_weakid

namespace SAML_signed_norelaystate_weakid_ClientSP.helper_Either_Honest_or_Compromised_Client
open Tamarin.Semantics

theorem proof : SAML_signed_norelaystate_weakid_ClientSP.helper_Either_Honest_or_Compromised_Client := by
  intro tr adm θ sorted agent built i j ⟨corrupted,honest⟩
  let args := [agent.cls SAML_signed_norelaystate_weakid_ClientSP.deep.sig.equations]
  have once := adm.2 SAML_signed_norelaystate_weakid_ClientSP.Agent_Initializes_Once.deep
    (List.getElem_mem (l := SamlClientSP.commonTheory.restrictions) (n := 0) (by decide)) θ sorted agent built
  have times := Theory.time_of_registered_token adm.1 "Agent_Initialized" "Initialize_Agent" args
    (by decide +kernel) (by decide +kernel) (fun u v a b => once u v ⟨a,b⟩)
    (fun _ inst act => action_consumes_token "Compromise_Agent" "Agent_Initialized" (by decide +kernel) inst act)
    (fun _ inst act => action_consumes_token "Initialize_Client" "Agent_Initialized" (by decide +kernel) inst act)
    corrupted honest
  change i = j at times
  subst j
  exact Theory.exclusive_actions adm.1 "Compromise_Agent" "Initialize_Client" rfl rfl (by decide +kernel) corrupted honest

#tamarin_check_axioms proof
end SAML_signed_norelaystate_weakid_ClientSP.helper_Either_Honest_or_Compromised_Client
