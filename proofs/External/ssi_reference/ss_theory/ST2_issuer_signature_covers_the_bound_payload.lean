import External.ssi_reference.ss_theory.helper_issued_credential_has_standard_shape

namespace Reference_SSI

theorem ST2_issuer_signature_covers_the_bound_payload.proof : ST2_issuer_signature_covers_the_bound_payload := by
  intro tr admissible θ hθ iid hi i hI holder hh ctype hc credential hcred t event
  obtain ⟨pdata, hp, metadata, hm, key, hk, shape, _⟩ :=
    helper_issued_credential_has_standard_shape.proof tr admissible θ hθ iid hi i hI
      holder hh ctype hc credential hcred t event
  exact ⟨pdata, hp, metadata, hm, key, hk, shape⟩

#tamarin_check_axioms ST2_issuer_signature_covers_the_bound_payload.proof
end Reference_SSI
