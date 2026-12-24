import External.ssi_reference.ss_theory.Trace

namespace Reference_SSI.executable_P2_send_two_credential_presentation
open Tamarin.Semantics GroundExecution
open Reference_SSI

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def term1 : Value Reference_SSI.deep.sig :=
  .app "cred_req" [(.pub "holder"), (.pub "issuer"), (.fresh 11), (.pub "credentialType")] (by decide)
private def term2 : Value Reference_SSI.deep.sig :=
  .app "data_req" [(.pub "issuer"), (.pub "holder"), (.fresh 11), (.pub "credentialType"), (.fresh 19)] (by decide)
private def term3 : Value Reference_SSI.deep.sig :=
  .app "pres_req" [(.pub "verifier"), (.pub "holder"), (.pub "credentialType"), (.fresh 30), (.fresh 31)] (by decide)
private def term4 : Value Reference_SSI.deep.sig :=
  .app "pk" [(.fresh 1)] (by decide)
private def term5 : Value Reference_SSI.deep.sig :=
  .app "cred_req" [(.pub "holder"), (.pub "issuer"), (.fresh 46), (.pub "credentialType")] (by decide)
private def term6 : Value Reference_SSI.deep.sig :=
  .app "data_req" [(.pub "issuer"), (.pub "holder"), (.fresh 46), (.pub "credentialType"), (.fresh 54)] (by decide)
private def term7 : Value Reference_SSI.deep.sig :=
  .app "secure_data_msg" [(.pub "issuer"), (.pub "holder"), (.fresh 46), (.pub "credentialType"), (.fresh 54), (.fresh 0)] (by decide)
private def term8 : Value Reference_SSI.deep.sig :=
  .app "cred" [(.pub "issuer"), (.pub "holder"), (.pub "credentialType"), (.fresh 0), (.fresh 69)] (by decide)
private def term9 : Value Reference_SSI.deep.sig :=
  .app "sign" [term8, (.fresh 1)] (by decide)
private def term10 : Value Reference_SSI.deep.sig :=
  .app "scred" [term8, term9] (by decide)
private def term11 : Value Reference_SSI.deep.sig :=
  .app "secure_cred_msg" [(.pub "issuer"), (.pub "wallet"), (.pub "holder"), (.fresh 46), term10] (by decide)
private def term12 : Value Reference_SSI.deep.sig :=
  .app "secure_data_msg" [(.pub "issuer"), (.pub "holder"), (.fresh 11), (.pub "credentialType"), (.fresh 19), (.fresh 0)] (by decide)
private def term13 : Value Reference_SSI.deep.sig :=
  .app "cred" [(.pub "issuer"), (.pub "holder"), (.pub "credentialType"), (.fresh 0), (.fresh 95)] (by decide)
private def term14 : Value Reference_SSI.deep.sig :=
  .app "sign" [term13, (.fresh 1)] (by decide)
private def term15 : Value Reference_SSI.deep.sig :=
  .app "scred" [term13, term14] (by decide)
private def term16 : Value Reference_SSI.deep.sig :=
  .app "secure_cred_msg" [(.pub "issuer"), (.pub "wallet"), (.pub "holder"), (.fresh 11), term15] (by decide)
private def term17 : Value Reference_SSI.deep.sig :=
  .app "pres_proof" [term10, (.fresh 80), (.pub "verifier"), (.fresh 31)] (by decide)
private def term18 : Value Reference_SSI.deep.sig :=
  .app "item" [term10, (.fresh 80), term17] (by decide)
private def term19 : Value Reference_SSI.deep.sig :=
  .app "nil" [] (by decide)
private def term20 : Value Reference_SSI.deep.sig :=
  .app "cons" [term18, term19] (by decide)
private def term21 : Value Reference_SSI.deep.sig :=
  .app "pres_proof" [term15, (.fresh 106), (.pub "verifier"), (.fresh 31)] (by decide)
private def term22 : Value Reference_SSI.deep.sig :=
  .app "item" [term15, (.fresh 106), term21] (by decide)
private def term23 : Value Reference_SSI.deep.sig :=
  .app "cons" [term22, term20] (by decide)
private def term24 : Value Reference_SSI.deep.sig :=
  .app "binding_proof" [(.pub "holder"), (.pub "verifier"), (.fresh 27), term3, term23] (by decide)
private def term25 : Value Reference_SSI.deep.sig :=
  .app "pres" [(.pub "holder"), (.pub "verifier"), (.fresh 27), term3, term23, term24] (by decide)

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
    fresh Reference_SSI.deep 27,
    -- P2_Request_Service
    GroundBindings.protocolStep Reference_SSI.deep 15 (by decide) {
        fresh := [("pid", 27)],
        messages := [("h", (.pub "holder")), ("v", (.pub "verifier"))] },
    fresh Reference_SSI.deep 30,
    fresh Reference_SSI.deep 31,
    -- P2_Create_Presentation_Request
    GroundBindings.protocolStep Reference_SSI.deep 16 (by decide) {
        fresh := [("n", 31), ("reqAttrs", 30)],
        messages := [("h", (.pub "holder")), ("pid", (.fresh 27)), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    observe Reference_SSI.deep term3,
    send Reference_SSI.deep term3,
    -- P2_Receive_Presentation_Request_At_Wallet
    GroundBindings.protocolStep Reference_SSI.deep 17 (by decide) {
        messages := [("h", (.pub "holder")), ("pid", (.fresh 27)), ("req", term3), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    -- P2_Initialize_Presentation_Build
    GroundBindings.protocolStep Reference_SSI.deep 18 (by decide) {
        messages := [("h", (.pub "holder")), ("pid", (.fresh 27)), ("req", term3), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    -- P7_Request_Issuer_Registration
    GroundBindings.protocolStep Reference_SSI.deep 1 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("i", (.pub "issuer")), ("skI", (.fresh 1))] },
    -- P7_Register_Issuer
    GroundBindings.protocolStep Reference_SSI.deep 2 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("i", (.pub "issuer")), ("pkI", term4)] },
    fresh Reference_SSI.deep 46,
    -- P5_Request_Credential
    GroundBindings.protocolStep Reference_SSI.deep 5 (by decide) {
        fresh := [("iid", 46)],
        messages := [("h", (.pub "holder")), ("i", (.pub "issuer"))] },
    observe Reference_SSI.deep term5,
    send Reference_SSI.deep term5,
    -- P5_Receive_Credential_Request
    GroundBindings.protocolStep Reference_SSI.deep 6 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 46))] },
    fresh Reference_SSI.deep 54,
    -- P1_Request_Personal_Data
    GroundBindings.protocolStep Reference_SSI.deep 9 (by decide) {
        fresh := [("reqAttrs", 54)],
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 46))] },
    observe Reference_SSI.deep term6,
    send Reference_SSI.deep term6,
    -- P1_Select_Requested_Personal_Data
    GroundBindings.protocolStep Reference_SSI.deep 10 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 46)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 54))] },
    -- P1_Present_Selected_Personal_Data
    GroundBindings.protocolStep Reference_SSI.deep 11 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 46)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 54))] },
    observe Reference_SSI.deep term7,
    send Reference_SSI.deep term7,
    -- P1_Receive_Selected_Personal_Data
    GroundBindings.protocolStep Reference_SSI.deep 12 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 46)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 54))] },
    fresh Reference_SSI.deep 69,
    -- P5_Issue_Credential
    GroundBindings.protocolStep Reference_SSI.deep 13 (by decide) {
        fresh := [("meta", 69)],
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 46)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 54)), ("skI", (.fresh 1)), ("w", (.pub "wallet"))] },
    observe Reference_SSI.deep term11,
    send Reference_SSI.deep term11,
    -- P5_Receive_And_Store_Credential
    GroundBindings.protocolStep Reference_SSI.deep 14 (by decide) {
        messages := [("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 46)), ("scred", term10), ("w", (.pub "wallet"))] },
    fresh Reference_SSI.deep 80,
    -- P2_Select_First_Credential_And_Attributes
    GroundBindings.protocolStep Reference_SSI.deep 19 (by decide) {
        fresh := [("selAttrs", 80)],
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("meta", (.fresh 69)), ("n", (.fresh 31)), ("pdata", (.fresh 0)), ("pid", (.fresh 27)), ("reqAttrs", (.fresh 30)), ("sig", term9), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    -- P2_Give_First_Credential_Specific_Consent
    GroundBindings.protocolStep Reference_SSI.deep 20 (by decide) {
        messages := [("h", (.pub "holder")), ("pid", (.fresh 27)), ("req", term3), ("scred", term10), ("selAttrs", (.fresh 80)), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    -- P2_Add_First_Credential_To_Presentation
    GroundBindings.protocolStep Reference_SSI.deep 21 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("n", (.fresh 31)), ("pid", (.fresh 27)), ("reqAttrs", (.fresh 30)), ("scred", term10), ("selAttrs", (.fresh 80)), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    -- P1_Present_Selected_Personal_Data
    GroundBindings.protocolStep Reference_SSI.deep 11 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 11)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 19))] },
    observe Reference_SSI.deep term12,
    send Reference_SSI.deep term12,
    -- P1_Receive_Selected_Personal_Data
    GroundBindings.protocolStep Reference_SSI.deep 12 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 11)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 19))] },
    fresh Reference_SSI.deep 95,
    -- P5_Issue_Credential
    GroundBindings.protocolStep Reference_SSI.deep 13 (by decide) {
        fresh := [("meta", 95)],
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 11)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 19)), ("skI", (.fresh 1)), ("w", (.pub "wallet"))] },
    observe Reference_SSI.deep term16,
    send Reference_SSI.deep term16,
    -- P5_Receive_And_Store_Credential
    GroundBindings.protocolStep Reference_SSI.deep 14 (by decide) {
        messages := [("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 11)), ("scred", term15), ("w", (.pub "wallet"))] },
    fresh Reference_SSI.deep 106,
    -- P2_Select_Second_Credential_And_Attributes
    GroundBindings.protocolStep Reference_SSI.deep 22 (by decide) {
        fresh := [("selAttrs", 106)],
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("items", term20), ("meta", (.fresh 95)), ("n", (.fresh 31)), ("pdata", (.fresh 0)), ("pid", (.fresh 27)), ("reqAttrs", (.fresh 30)), ("sig", term14), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    -- P2_Give_Second_Credential_Specific_Consent
    GroundBindings.protocolStep Reference_SSI.deep 23 (by decide) {
        messages := [("h", (.pub "holder")), ("items", term20), ("pid", (.fresh 27)), ("req", term3), ("scred", term15), ("selAttrs", (.fresh 106)), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    -- P2_Add_Second_Credential_To_Presentation
    GroundBindings.protocolStep Reference_SSI.deep 24 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("items", term20), ("n", (.fresh 31)), ("pid", (.fresh 27)), ("reqAttrs", (.fresh 30)), ("scred", term15), ("selAttrs", (.fresh 106)), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    -- P2_Generate_And_Send_Two_Credential_Presentation
    GroundBindings.protocolStep Reference_SSI.deep 26 (by decide) {
        messages := [("firstItem", term22), ("h", (.pub "holder")), ("pid", (.fresh 27)), ("remainingItems", term20), ("req", term3), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] } ]

theorem proof : Reference_SSI.executable_P2_send_two_credential_presentation := by
  refine ⟨actionsTrace witness, ?_, ?_⟩
  · apply admissibleScenarioByKeys witness (by decide +kernel) (by decide +kernel)
    · intro xs hx
      exact nomatch (show xs ∈ [] from hx)
    all_goals decide +kernel
  · intro θ _
    refine ⟨(.fresh 27 : Value Reference_SSI.deep.sig).term, (.fresh 27 : Value Reference_SSI.deep.sig).built, (.pub "holder" : Value Reference_SSI.deep.sig).term, (.pub "holder" : Value Reference_SSI.deep.sig).built, (.pub "verifier" : Value Reference_SSI.deep.sig).term, (.pub "verifier" : Value Reference_SSI.deep.sig).built, term3.term, term3.built, term10.term, term10.built, term15.term, term15.built, (.fresh 80 : Value Reference_SSI.deep.sig).term, (.fresh 80 : Value Reference_SSI.deep.sig).built, (.fresh 106 : Value Reference_SSI.deep.sig).term, (.fresh 106 : Value Reference_SSI.deep.sig).built, term25.term, term25.built, 47, 60, 61, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨47, rfl, ⟨by decide, by decide⟩, ?_⟩
      exact (.head _)
    · refine ⟨60, rfl, ⟨by decide, by decide⟩, ?_⟩
      exact (.head _)
    · refine ⟨61, rfl, ⟨by decide, by decide⟩, ?_⟩
      exact (.tail _ (.head _))
    · intro he
      apply (show messageValue (Msg.cls Reference_SSI.deep.sig.equations term10.term) ≠
          messageValue (Msg.cls Reference_SSI.deep.sig.equations term15.term) by decide +kernel)
      exact congrArg messageValue (Msg.cls_eq_iff.mpr he)
    · exact (by decide : (47 : Rat) < 61)
    · exact (by decide : (60 : Rat) < 61)

#tamarin_check_axioms proof

end Reference_SSI.executable_P2_send_two_credential_presentation
