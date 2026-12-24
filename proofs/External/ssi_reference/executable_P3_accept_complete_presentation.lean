import External.ssi_reference.ss_theory.Trace

namespace Reference_SSI.executable_P3_accept_complete_presentation
open Tamarin.Semantics GroundExecution
open Reference_SSI

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def term1 : Value Reference_SSI.deep.sig :=
  .app "pk" [(.fresh 1)] (by decide)
private def term2 : Value Reference_SSI.deep.sig :=
  .app "cred_req" [(.pub "holder"), (.pub "issuer"), (.fresh 15), (.pub "credentialType")] (by decide)
private def term3 : Value Reference_SSI.deep.sig :=
  .app "data_req" [(.pub "issuer"), (.pub "holder"), (.fresh 15), (.pub "credentialType"), (.fresh 23)] (by decide)
private def term4 : Value Reference_SSI.deep.sig :=
  .app "secure_data_msg" [(.pub "issuer"), (.pub "holder"), (.fresh 15), (.pub "credentialType"), (.fresh 23), (.fresh 0)] (by decide)
private def term5 : Value Reference_SSI.deep.sig :=
  .app "pres_req" [(.pub "verifier"), (.pub "holder"), (.pub "credentialType"), (.fresh 39), (.fresh 40)] (by decide)
private def term6 : Value Reference_SSI.deep.sig :=
  .app "cred" [(.pub "issuer"), (.pub "holder"), (.pub "credentialType"), (.fresh 0), (.fresh 53)] (by decide)
private def term7 : Value Reference_SSI.deep.sig :=
  .app "sign" [term6, (.fresh 1)] (by decide)
private def term8 : Value Reference_SSI.deep.sig :=
  .app "scred" [term6, term7] (by decide)
private def term9 : Value Reference_SSI.deep.sig :=
  .app "secure_cred_msg" [(.pub "issuer"), (.pub "wallet"), (.pub "holder"), (.fresh 15), term8] (by decide)
private def term10 : Value Reference_SSI.deep.sig :=
  .app "pres_proof" [term8, (.fresh 64), (.pub "verifier"), (.fresh 40)] (by decide)
private def term11 : Value Reference_SSI.deep.sig :=
  .app "item" [term8, (.fresh 64), term10] (by decide)
private def term12 : Value Reference_SSI.deep.sig :=
  .app "nil" [] (by decide)
private def term13 : Value Reference_SSI.deep.sig :=
  .app "cons" [term11, term12] (by decide)
private def term14 : Value Reference_SSI.deep.sig :=
  .app "binding_proof" [(.pub "holder"), (.pub "verifier"), (.fresh 36), term5, term13] (by decide)
private def term15 : Value Reference_SSI.deep.sig :=
  .app "pres" [(.pub "holder"), (.pub "verifier"), (.fresh 36), term5, term13, term14] (by decide)
private def term16 : Value Reference_SSI.deep.sig :=
  .app "verify" [term7, term6, term1] (by decide)
private def term17 : Value Reference_SSI.deep.sig :=
  .app "true" [] (by decide)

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
    fresh Reference_SSI.deep 15,
    -- P5_Request_Credential
    GroundBindings.protocolStep Reference_SSI.deep 5 (by decide) {
        fresh := [("iid", 15)],
        messages := [("h", (.pub "holder")), ("i", (.pub "issuer"))] },
    observe Reference_SSI.deep term2,
    send Reference_SSI.deep term2,
    -- P5_Receive_Credential_Request
    GroundBindings.protocolStep Reference_SSI.deep 6 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 15))] },
    fresh Reference_SSI.deep 23,
    -- P1_Request_Personal_Data
    GroundBindings.protocolStep Reference_SSI.deep 9 (by decide) {
        fresh := [("reqAttrs", 23)],
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 15))] },
    observe Reference_SSI.deep term3,
    send Reference_SSI.deep term3,
    -- P1_Select_Requested_Personal_Data
    GroundBindings.protocolStep Reference_SSI.deep 10 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 15)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 23))] },
    -- P1_Present_Selected_Personal_Data
    GroundBindings.protocolStep Reference_SSI.deep 11 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 15)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 23))] },
    observe Reference_SSI.deep term4,
    send Reference_SSI.deep term4,
    fresh Reference_SSI.deep 36,
    -- P2_Request_Service
    GroundBindings.protocolStep Reference_SSI.deep 15 (by decide) {
        fresh := [("pid", 36)],
        messages := [("h", (.pub "holder")), ("v", (.pub "verifier"))] },
    fresh Reference_SSI.deep 39,
    fresh Reference_SSI.deep 40,
    -- P2_Create_Presentation_Request
    GroundBindings.protocolStep Reference_SSI.deep 16 (by decide) {
        fresh := [("n", 40), ("reqAttrs", 39)],
        messages := [("h", (.pub "holder")), ("pid", (.fresh 36)), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    observe Reference_SSI.deep term5,
    send Reference_SSI.deep term5,
    -- P2_Receive_Presentation_Request_At_Wallet
    GroundBindings.protocolStep Reference_SSI.deep 17 (by decide) {
        messages := [("h", (.pub "holder")), ("pid", (.fresh 36)), ("req", term5), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    -- P2_Initialize_Presentation_Build
    GroundBindings.protocolStep Reference_SSI.deep 18 (by decide) {
        messages := [("h", (.pub "holder")), ("pid", (.fresh 36)), ("req", term5), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    -- P1_Receive_Selected_Personal_Data
    GroundBindings.protocolStep Reference_SSI.deep 12 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 15)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 23))] },
    fresh Reference_SSI.deep 53,
    -- P5_Issue_Credential
    GroundBindings.protocolStep Reference_SSI.deep 13 (by decide) {
        fresh := [("meta", 53)],
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 15)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 23)), ("skI", (.fresh 1)), ("w", (.pub "wallet"))] },
    observe Reference_SSI.deep term9,
    send Reference_SSI.deep term9,
    -- P5_Receive_And_Store_Credential
    GroundBindings.protocolStep Reference_SSI.deep 14 (by decide) {
        messages := [("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 15)), ("scred", term8), ("w", (.pub "wallet"))] },
    fresh Reference_SSI.deep 64,
    -- P2_Select_First_Credential_And_Attributes
    GroundBindings.protocolStep Reference_SSI.deep 19 (by decide) {
        fresh := [("selAttrs", 64)],
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("meta", (.fresh 53)), ("n", (.fresh 40)), ("pdata", (.fresh 0)), ("pid", (.fresh 36)), ("reqAttrs", (.fresh 39)), ("sig", term7), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    -- P2_Give_First_Credential_Specific_Consent
    GroundBindings.protocolStep Reference_SSI.deep 20 (by decide) {
        messages := [("h", (.pub "holder")), ("pid", (.fresh 36)), ("req", term5), ("scred", term8), ("selAttrs", (.fresh 64)), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    -- P2_Add_First_Credential_To_Presentation
    GroundBindings.protocolStep Reference_SSI.deep 21 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("n", (.fresh 40)), ("pid", (.fresh 36)), ("reqAttrs", (.fresh 39)), ("scred", term8), ("selAttrs", (.fresh 64)), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    -- P2_Generate_And_Send_One_Credential_Presentation
    GroundBindings.protocolStep Reference_SSI.deep 25 (by decide) {
        messages := [("firstItem", term11), ("h", (.pub "holder")), ("pid", (.fresh 36)), ("remainingItems", term12), ("req", term5), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    observe Reference_SSI.deep term15,
    send Reference_SSI.deep term15,
    -- P3_Receive_Presentation_For_Verification
    GroundBindings.protocolStep Reference_SSI.deep 27 (by decide) {
        messages := [("h", (.pub "holder")), ("items", term13), ("pid", (.fresh 36)), ("req", term5), ("v", (.pub "verifier"))] },
    -- P3_Begin_First_Credential_Item_Verification
    GroundBindings.protocolStep Reference_SSI.deep 29 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("meta", (.fresh 53)), ("n", (.fresh 40)), ("pdata", (.fresh 0)), ("pid", (.fresh 36)), ("presentation", term15), ("remainingItems", term12), ("reqAttrs", (.fresh 39)), ("selAttrs", (.fresh 64)), ("sig", term7), ("v", (.pub "verifier"))] },
    -- P3_Verify_Presentation_Request_Binding
    GroundBindings.protocolStep Reference_SSI.deep 28 (by decide) {
        messages := [("h", (.pub "holder")), ("items", term13), ("pid", (.fresh 36)), ("req", term5), ("v", (.pub "verifier"))] },
    -- P3_Verify_Valid_Credential_Status
    GroundBindings.protocolStep Reference_SSI.deep 35 (by decide) {
        messages := [("pid", (.fresh 36)), ("scred", term8), ("v", (.pub "verifier"))] },
    -- P3_Resolve_Issuer_Verification_Method
    GroundBindings.protocolStep Reference_SSI.deep 33 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("i", (.pub "issuer")), ("pid", (.fresh 36)), ("pkI", term1), ("scred", term8), ("v", (.pub "verifier"))] },
    -- P4_Verify_Issuer_Signature
    GroundBindings.protocolStep Reference_SSI.deep 37 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("meta", (.fresh 53)), ("pdata", (.fresh 0)), ("pid", (.fresh 36)), ("pkI", term1), ("sig", term7), ("v", (.pub "verifier"))] },
    -- P3_Verify_Issuer_Authorization
    GroundBindings.protocolStep Reference_SSI.deep 34 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("i", (.pub "issuer")), ("pid", (.fresh 36)), ("pkI", term1), ("scred", term8), ("v", (.pub "verifier"))] },
    -- P3_Accept_First_Verified_Credential
    GroundBindings.protocolStep Reference_SSI.deep 30 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("i", (.pub "issuer")), ("pid", (.fresh 36)), ("pkI", term1), ("presentation", term15), ("remainingItems", term12), ("req", term5), ("scred", term8), ("v", (.pub "verifier"))] },
    -- P3_Accept_One_Credential_Presentation
    GroundBindings.protocolStep Reference_SSI.deep 38 (by decide) {
        messages := [("pid", (.fresh 36)), ("presentation", term15), ("req", term5), ("v", (.pub "verifier"))] } ]

theorem proof : Reference_SSI.executable_P3_accept_complete_presentation := by
  refine ⟨actionsTrace witness, ?_, ?_⟩
  · apply admissibleScenario witness (by decide +kernel) (by decide +kernel)
    · intro xs hx
      change xs ∈ [[term16.term, term17.term]] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      · refine ⟨_, _, rfl, ?_⟩
        exact EqE.inst (List.getElem_mem (l := Reference_SSI.deep.sig.equations) (n := 2) (by decide))
          (fun i => if i = 0 then term6.term else (.fresh 1 : Value Reference_SSI.deep.sig).term)
    all_goals decide +kernel
  · intro θ _
    refine ⟨(.pub "verifier" : Value Reference_SSI.deep.sig).term, (.pub "verifier" : Value Reference_SSI.deep.sig).built, (.fresh 36 : Value Reference_SSI.deep.sig).term, (.fresh 36 : Value Reference_SSI.deep.sig).built, term15.term, term15.built, term5.term, term5.built, 49, ?_⟩
    · refine ⟨49, rfl, ⟨by decide, by decide⟩, ?_⟩
      exact (.head _)

#tamarin_check_axioms proof

end Reference_SSI.executable_P3_accept_complete_presentation
