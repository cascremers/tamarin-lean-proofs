import External.oauth_wim.OAuth_proof.CredentialProtection
import TamarinDyLean.Replay.Kernel

namespace OAuth.secrecyOfCredentials
open Tamarin.Semantics GroundExecution Redirect CredentialRegistration CredentialColumns AuthorizationResponse

theorem proof : OAuth.secrecyOfCredentials := by
  intro tr adm θ _ login _ domain builtDomain browser _ i j ⟨registration,knowledge⟩
  by_cases server : compromisedDomain tr (cls domain)
  · exact .inl server
  by_cases browserLeak : compromised tr (cls browser)
  · exact .inr browserLeak
  obtain ⟨ep,he,σ,fire,event⟩ := T.firing_of_action adm.1 registration
  change ep ∈ [(R[72],R[72].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨tag,value⟩ := fire.sorted ⟨"login",.fresh⟩
  change fr σ "login" = .fresh tag at value
  have identified : cls (fr σ "login") = cls login := Option.some.inj (col event 2)
  rw [value] at identified
  let c : Protected tr := ⟨cls browser,⟨domain,builtDomain⟩,tag,⟨i,identified.symm ▸ registration⟩,browserLeak,server⟩
  exact False.elim (CredentialProtection.confidential adm c j (identified.symm ▸ knowledge))

#tamarin_check_axioms proof
end OAuth.secrecyOfCredentials
