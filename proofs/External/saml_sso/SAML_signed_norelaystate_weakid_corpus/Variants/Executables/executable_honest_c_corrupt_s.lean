import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.Executables.ConfiguredServiceProvider

namespace SAML_signed_norelaystate_weakid.executable_honest_c_corrupt_s
open Tamarin.Semantics GroundExecution ConfiguredServiceProvider
set_option maxRecDepth 32768

private abbrev T := SAML_signed_norelaystate_weakid_Executables.deep

theorem proof : SAML_signed_norelaystate_weakid.executable_honest_c_corrupt_s := by
  refine ⟨actionsTrace (witness false), admissible false, ?_⟩
  intro θ _
  let client : Value T.sig := .pub "Client"
  let service : Value T.sig := .pub "Service"
  let idp : Value T.sig := .pub "Identity"
  exact ⟨client.term, client.built, service.term, service.built, idp.term, idp.built, 109, 8, 12,
    ⟨⟨⟨109, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨8, rfl, ⟨by decide, by decide⟩, (.head _)⟩⟩, ⟨12, rfl, ⟨by decide, by decide⟩, (.head _)⟩⟩⟩

#tamarin_check_axioms proof

end SAML_signed_norelaystate_weakid.executable_honest_c_corrupt_s
