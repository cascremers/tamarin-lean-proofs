import External.ssi_reference.ss_theory.Trace

namespace Reference_SSI.executable_P5_request_based_issuance
open Tamarin.Semantics GroundExecution
open Reference_SSI

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def term1 : Value Reference_SSI.deep.sig :=
  .app "cred_req" [(.pub "holder"), (.pub "issuer"), (.fresh 11), (.pub "credentialType")] (by decide)
private def term2 : Value Reference_SSI.deep.sig :=
  .app "data_req" [(.pub "issuer"), (.pub "holder"), (.fresh 11), (.pub "credentialType"), (.fresh 19)] (by decide)
private def term3 : Value Reference_SSI.deep.sig :=
  .app "secure_data_msg" [(.pub "issuer"), (.pub "holder"), (.fresh 11), (.pub "credentialType"), (.fresh 19), (.fresh 0)] (by decide)
private def term4 : Value Reference_SSI.deep.sig :=
  .app "pk" [(.fresh 1)] (by decide)
private def term5 : Value Reference_SSI.deep.sig :=
  .app "cred" [(.pub "issuer"), (.pub "holder"), (.pub "credentialType"), (.fresh 0), (.fresh 38)] (by decide)
private def term6 : Value Reference_SSI.deep.sig :=
  .app "sign" [term5, (.fresh 1)] (by decide)
private def term7 : Value Reference_SSI.deep.sig :=
  .app "scred" [term5, term6] (by decide)

private def witness : List (Application Reference_SSI.deep) :=
  [ fresh Reference_SSI.deep 0,
    fresh Reference_SSI.deep 1,
    -- Setup_System
    GroundBindings.protocolStep Reference_SSI.deep 0 (by decide) {
        fresh := [("pdata", 0), ("skI", 1)] },
    fresh Reference_SSI.deep 11,
    -- P5_Request_Credential
    GroundBindings.protocolStep Reference_SSI.deep 5 (by decide) {
        fresh := [("iid", 11)],
        messages := [("h", (.pub "holder")), ("i", (.pub "issuer"))] },
    observe Reference_SSI.deep term1,
    send Reference_SSI.deep term1,
    -- P5_Receive_Credential_Request
    GroundBindings.protocolStep Reference_SSI.deep 6 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 11))] },
    fresh Reference_SSI.deep 19,
    -- P1_Request_Personal_Data
    GroundBindings.protocolStep Reference_SSI.deep 9 (by decide) {
        fresh := [("reqAttrs", 19)],
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 11))] },
    observe Reference_SSI.deep term2,
    send Reference_SSI.deep term2,
    -- P1_Select_Requested_Personal_Data
    GroundBindings.protocolStep Reference_SSI.deep 10 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 11)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 19))] },
    -- P1_Present_Selected_Personal_Data
    GroundBindings.protocolStep Reference_SSI.deep 11 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 11)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 19))] },
    observe Reference_SSI.deep term3,
    send Reference_SSI.deep term3,
    -- P1_Receive_Selected_Personal_Data
    GroundBindings.protocolStep Reference_SSI.deep 12 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 11)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 19))] },
    -- P7_Request_Issuer_Registration
    GroundBindings.protocolStep Reference_SSI.deep 1 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("i", (.pub "issuer")), ("skI", (.fresh 1))] },
    -- P7_Register_Issuer
    GroundBindings.protocolStep Reference_SSI.deep 2 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("i", (.pub "issuer")), ("pkI", term4)] },
    fresh Reference_SSI.deep 38,
    -- P5_Issue_Credential
    GroundBindings.protocolStep Reference_SSI.deep 13 (by decide) {
        fresh := [("meta", 38)],
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 11)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 19)), ("skI", (.fresh 1)), ("w", (.pub "wallet"))] } ]

theorem proof : Reference_SSI.executable_P5_request_based_issuance := by
  refine ⟨actionsTrace witness, ?_, ?_⟩
  · apply admissibleScenario witness (by decide +kernel) (by decide +kernel)
    · intro xs hx
      exact nomatch (show xs ∈ [] from hx)
    all_goals decide +kernel
  · intro θ _
    refine ⟨(.fresh 11 : Value Reference_SSI.deep.sig).term, (.fresh 11 : Value Reference_SSI.deep.sig).built, (.pub "holder" : Value Reference_SSI.deep.sig).term, (.pub "holder" : Value Reference_SSI.deep.sig).built, (.pub "issuer" : Value Reference_SSI.deep.sig).term, (.pub "issuer" : Value Reference_SSI.deep.sig).built, (.pub "credentialType" : Value Reference_SSI.deep.sig).term, (.pub "credentialType" : Value Reference_SSI.deep.sig).built, term7.term, term7.built, 5, 8, 21, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨5, rfl, ⟨by decide, by decide⟩, ?_⟩
      exact (.head _)
    · refine ⟨8, rfl, ⟨by decide, by decide⟩, ?_⟩
      exact (.head _)
    · refine ⟨21, rfl, ⟨by decide, by decide⟩, ?_⟩
      exact (.tail _ (.tail _ (.head _)))
    · exact (by decide : (5 : Rat) < 8)
    · exact (by decide : (8 : Rat) < 21)

#tamarin_check_axioms proof

end Reference_SSI.executable_P5_request_based_issuance
