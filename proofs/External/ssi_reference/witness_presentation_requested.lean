import External.ssi_reference.ss_theory.Trace

namespace Reference_SSI.witness_presentation_requested
open Tamarin.Semantics GroundExecution
open Reference_SSI

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def term1 : Value Reference_SSI.deep.sig :=
  .app "pres_req" [(.pub "verifier"), (.pub "holder"), (.pub "credentialType"), (.fresh 14), (.fresh 15)] (by decide)

private def witness : List (Application Reference_SSI.deep) :=
  [ fresh Reference_SSI.deep 0,
    fresh Reference_SSI.deep 1,
    -- Setup_System
    GroundBindings.protocolStep Reference_SSI.deep 0 (by decide) {
        fresh := [("pdata", 0), ("skI", 1)] },
    fresh Reference_SSI.deep 11,
    -- P2_Request_Service
    GroundBindings.protocolStep Reference_SSI.deep 15 (by decide) {
        fresh := [("pid", 11)],
        messages := [("h", (.pub "holder")), ("v", (.pub "verifier"))] },
    fresh Reference_SSI.deep 14,
    fresh Reference_SSI.deep 15,
    -- P2_Create_Presentation_Request
    GroundBindings.protocolStep Reference_SSI.deep 16 (by decide) {
        fresh := [("n", 15), ("reqAttrs", 14)],
        messages := [("h", (.pub "holder")), ("pid", (.fresh 11)), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] } ]

theorem proof : Reference_SSI.witness_presentation_requested := by
  refine ⟨actionsTrace witness, ?_, ?_⟩
  · apply admissibleScenario witness (by decide +kernel) (by decide +kernel)
    · intro xs hx
      exact nomatch (show xs ∈ [] from hx)
    all_goals decide +kernel
  · intro θ _
    refine ⟨(.fresh 11 : Value Reference_SSI.deep.sig).term, (.fresh 11 : Value Reference_SSI.deep.sig).built, (.pub "verifier" : Value Reference_SSI.deep.sig).term, (.pub "verifier" : Value Reference_SSI.deep.sig).built, (.pub "holder" : Value Reference_SSI.deep.sig).term, (.pub "holder" : Value Reference_SSI.deep.sig).built, term1.term, term1.built, 8, ?_⟩
    · refine ⟨8, rfl, ⟨by decide, by decide⟩, ?_⟩
      exact (.head _)

#tamarin_check_axioms proof

end Reference_SSI.witness_presentation_requested
