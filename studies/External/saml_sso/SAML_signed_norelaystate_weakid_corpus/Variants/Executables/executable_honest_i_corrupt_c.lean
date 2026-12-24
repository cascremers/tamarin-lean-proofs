import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.Executables.FinishLabels

namespace SAML_signed_norelaystate_weakid.executable_honest_i_corrupt_c
open Tamarin.Semantics GroundExecution FinishLabels
set_option maxRecDepth 16384

theorem proof : SAML_signed_norelaystate_weakid.executable_honest_i_corrupt_c := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m88.term, m88.built, m0.term, m0.built, m6.term, m6.built, 74, 89, 8,
    ⟨⟨⟨74, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨89, rfl, ⟨by decide, by decide⟩, (.head _)⟩⟩, ⟨8, rfl, ⟨by decide, by decide⟩, (.head _)⟩⟩⟩

#tamarin_check_axioms proof

end SAML_signed_norelaystate_weakid.executable_honest_i_corrupt_c
