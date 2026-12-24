import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.Executables.ConfiguredServiceProvider

namespace SAML_signed_norelaystate_weakid.executable_honest_i_corrupt_s_c
open Tamarin.Semantics GroundExecution ConfiguredServiceProvider
set_option maxRecDepth 32768

private abbrev T := SAML_signed_norelaystate_weakid_Executables.deep

theorem proof : SAML_signed_norelaystate_weakid.executable_honest_i_corrupt_s_c := by
  refine ⟨actionsTrace (witness true), admissible true, ?_⟩
  intro θ _
  let finishClient : Value T.sig := .pub "FinishClient"
  let service : Value T.sig := .pub "Service"
  let idp : Value T.sig := .pub "Identity"
  exact ⟨finishClient.term, finishClient.built, service.term, service.built, idp.term, idp.built, 93, 8, 16,
    ⟨⟨⟨93, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨8, rfl, ⟨by decide, by decide⟩, (.head _)⟩⟩, ⟨16, rfl, ⟨by decide, by decide⟩, (.head _)⟩⟩⟩

#tamarin_check_axioms proof

end SAML_signed_norelaystate_weakid.executable_honest_i_corrupt_s_c
