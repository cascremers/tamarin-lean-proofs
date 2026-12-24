import External.ssi_reference.ss_theory.Trace

namespace Reference_SSI.executable_P6_retrieve_registry_entry
open Tamarin.Semantics GroundExecution
open Reference_SSI

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def term1 : Value Reference_SSI.deep.sig :=
  .app "pk" [(.fresh 1)] (by decide)

private def witness : List (Application Reference_SSI.deep) :=
  [ fresh Reference_SSI.deep 0,
    fresh Reference_SSI.deep 1,
    -- Setup_System
    GroundBindings.protocolStep Reference_SSI.deep 0 (by decide) {
        fresh := [("pdata", 0), ("skI", 1)] },
    -- P7_Request_Issuer_Registration
    GroundBindings.protocolStep Reference_SSI.deep 1 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("i", (.pub "issuer")), ("skI", (.fresh 1))] },
    -- P7_Register_Issuer
    GroundBindings.protocolStep Reference_SSI.deep 2 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("i", (.pub "issuer")), ("pkI", term1)] },
    -- P6_Retrieve_Registry_Entry_As_Issuer
    GroundBindings.protocolStep Reference_SSI.deep 3 (by decide) {
        messages := [("a", (.pub "issuer")), ("ctype", (.pub "credentialType")), ("i", (.pub "issuer")), ("pkI", term1)] } ]

theorem proof : Reference_SSI.executable_P6_retrieve_registry_entry := by
  refine ⟨actionsTrace witness, ?_, ?_⟩
  · apply admissibleScenario witness (by decide +kernel) (by decide +kernel)
    · intro xs hx
      exact nomatch (show xs ∈ [] from hx)
    all_goals decide +kernel
  · intro θ _
    refine ⟨(.pub "issuer" : Value Reference_SSI.deep.sig).term, (.pub "issuer" : Value Reference_SSI.deep.sig).built, (.pub "issuer" : Value Reference_SSI.deep.sig).term, (.pub "issuer" : Value Reference_SSI.deep.sig).built, term1.term, term1.built, (.pub "credentialType" : Value Reference_SSI.deep.sig).term, (.pub "credentialType" : Value Reference_SSI.deep.sig).built, 6, ?_⟩
    · refine ⟨6, rfl, ⟨by decide, by decide⟩, ?_⟩
      exact (.head _)

#tamarin_check_axioms proof

end Reference_SSI.executable_P6_retrieve_registry_entry
