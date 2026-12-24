import External.ssi_reference.ss_theory.Trace

namespace Reference_SSI.executable_P5_accept_credential_offer
open Tamarin.Semantics GroundExecution
open Reference_SSI

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def term1 : Value Reference_SSI.deep.sig :=
  .app "cred_offer" [(.pub "issuer"), (.pub "holder"), (.fresh 11), (.pub "credentialType")] (by decide)

private def witness : List (Application Reference_SSI.deep) :=
  [ fresh Reference_SSI.deep 0,
    fresh Reference_SSI.deep 1,
    -- Setup_System
    GroundBindings.protocolStep Reference_SSI.deep 0 (by decide) {
        fresh := [("pdata", 0), ("skI", 1)] },
    fresh Reference_SSI.deep 11,
    -- P5_Send_Credential_Offer
    GroundBindings.protocolStep Reference_SSI.deep 7 (by decide) {
        fresh := [("iid", 11)],
        messages := [("h", (.pub "holder")), ("i", (.pub "issuer"))] },
    observe Reference_SSI.deep term1,
    send Reference_SSI.deep term1,
    -- P5_Accept_Credential_Offer
    GroundBindings.protocolStep Reference_SSI.deep 8 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 11))] } ]

theorem proof : Reference_SSI.executable_P5_accept_credential_offer := by
  refine ⟨actionsTrace witness, ?_, ?_⟩
  · apply admissibleScenario witness (by decide +kernel) (by decide +kernel)
    · intro xs hx
      exact nomatch (show xs ∈ [] from hx)
    all_goals decide +kernel
  · intro θ _
    refine ⟨(.fresh 11 : Value Reference_SSI.deep.sig).term, (.fresh 11 : Value Reference_SSI.deep.sig).built, (.pub "holder" : Value Reference_SSI.deep.sig).term, (.pub "holder" : Value Reference_SSI.deep.sig).built, (.pub "issuer" : Value Reference_SSI.deep.sig).term, (.pub "issuer" : Value Reference_SSI.deep.sig).built, (.pub "credentialType" : Value Reference_SSI.deep.sig).term, (.pub "credentialType" : Value Reference_SSI.deep.sig).built, 8, ?_⟩
    · refine ⟨8, rfl, ⟨by decide, by decide⟩, ?_⟩
      exact (.head _)

#tamarin_check_axioms proof

end Reference_SSI.executable_P5_accept_credential_offer
