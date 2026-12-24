import External.ssi_reference.ss_theory.Trace

namespace Reference_SSI.witness_acceptance_and_revocation
open Tamarin.Semantics GroundExecution
open Reference_SSI

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def term1 : Value Reference_SSI.deep.sig :=
  .app "pres_req" [(.pub "verifier"), (.pub "holder"), (.pub "credentialType"), (.fresh 14), (.fresh 15)] (by decide)
private def term2 : Value Reference_SSI.deep.sig :=
  .app "pk" [(.fresh 1)] (by decide)
private def term3 : Value Reference_SSI.deep.sig :=
  .app "cred_req" [(.pub "holder"), (.pub "issuer"), (.fresh 30), (.pub "credentialType")] (by decide)
private def term4 : Value Reference_SSI.deep.sig :=
  .app "data_req" [(.pub "issuer"), (.pub "holder"), (.fresh 30), (.pub "credentialType"), (.fresh 38)] (by decide)
private def term5 : Value Reference_SSI.deep.sig :=
  .app "secure_data_msg" [(.pub "issuer"), (.pub "holder"), (.fresh 30), (.pub "credentialType"), (.fresh 38), (.fresh 0)] (by decide)
private def term6 : Value Reference_SSI.deep.sig :=
  .app "cred" [(.pub "issuer"), (.pub "holder"), (.pub "credentialType"), (.fresh 0), (.fresh 53)] (by decide)
private def term7 : Value Reference_SSI.deep.sig :=
  .app "sign" [term6, (.fresh 1)] (by decide)
private def term8 : Value Reference_SSI.deep.sig :=
  .app "scred" [term6, term7] (by decide)
private def term9 : Value Reference_SSI.deep.sig :=
  .app "secure_cred_msg" [(.pub "issuer"), (.pub "wallet"), (.pub "holder"), (.fresh 30), term8] (by decide)
private def term10 : Value Reference_SSI.deep.sig :=
  .app "pres_proof" [term8, (.fresh 64), (.pub "verifier"), (.fresh 15)] (by decide)
private def term11 : Value Reference_SSI.deep.sig :=
  .app "item" [term8, (.fresh 64), term10] (by decide)
private def term12 : Value Reference_SSI.deep.sig :=
  .app "nil" [] (by decide)
private def term13 : Value Reference_SSI.deep.sig :=
  .app "cons" [term11, term12] (by decide)
private def term14 : Value Reference_SSI.deep.sig :=
  .app "binding_proof" [(.pub "holder"), (.pub "verifier"), (.fresh 11), term1, term13] (by decide)
private def term15 : Value Reference_SSI.deep.sig :=
  .app "pres" [(.pub "holder"), (.pub "verifier"), (.fresh 11), term1, term13, term14] (by decide)
private def term16 : Value Reference_SSI.deep.sig :=
  .app "verify" [term7, term6, term2] (by decide)
private def term17 : Value Reference_SSI.deep.sig :=
  .app "true" [] (by decide)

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
        messages := [("h", (.pub "holder")), ("pid", (.fresh 11)), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    observe Reference_SSI.deep term1,
    send Reference_SSI.deep term1,
    -- P2_Receive_Presentation_Request_At_Wallet
    GroundBindings.protocolStep Reference_SSI.deep 17 (by decide) {
        messages := [("h", (.pub "holder")), ("pid", (.fresh 11)), ("req", term1), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    -- P2_Initialize_Presentation_Build
    GroundBindings.protocolStep Reference_SSI.deep 18 (by decide) {
        messages := [("h", (.pub "holder")), ("pid", (.fresh 11)), ("req", term1), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    -- P7_Request_Issuer_Registration
    GroundBindings.protocolStep Reference_SSI.deep 1 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("i", (.pub "issuer")), ("skI", (.fresh 1))] },
    -- P7_Register_Issuer
    GroundBindings.protocolStep Reference_SSI.deep 2 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("i", (.pub "issuer")), ("pkI", term2)] },
    fresh Reference_SSI.deep 30,
    -- P5_Request_Credential
    GroundBindings.protocolStep Reference_SSI.deep 5 (by decide) {
        fresh := [("iid", 30)],
        messages := [("h", (.pub "holder")), ("i", (.pub "issuer"))] },
    observe Reference_SSI.deep term3,
    send Reference_SSI.deep term3,
    -- P5_Receive_Credential_Request
    GroundBindings.protocolStep Reference_SSI.deep 6 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 30))] },
    fresh Reference_SSI.deep 38,
    -- P1_Request_Personal_Data
    GroundBindings.protocolStep Reference_SSI.deep 9 (by decide) {
        fresh := [("reqAttrs", 38)],
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 30))] },
    observe Reference_SSI.deep term4,
    send Reference_SSI.deep term4,
    -- P1_Select_Requested_Personal_Data
    GroundBindings.protocolStep Reference_SSI.deep 10 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 30)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 38))] },
    -- P1_Present_Selected_Personal_Data
    GroundBindings.protocolStep Reference_SSI.deep 11 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 30)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 38))] },
    observe Reference_SSI.deep term5,
    send Reference_SSI.deep term5,
    -- P1_Receive_Selected_Personal_Data
    GroundBindings.protocolStep Reference_SSI.deep 12 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 30)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 38))] },
    fresh Reference_SSI.deep 53,
    -- P5_Issue_Credential
    GroundBindings.protocolStep Reference_SSI.deep 13 (by decide) {
        fresh := [("meta", 53)],
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 30)), ("pdata", (.fresh 0)), ("reqAttrs", (.fresh 38)), ("skI", (.fresh 1)), ("w", (.pub "wallet"))] },
    observe Reference_SSI.deep term9,
    send Reference_SSI.deep term9,
    -- P5_Receive_And_Store_Credential
    GroundBindings.protocolStep Reference_SSI.deep 14 (by decide) {
        messages := [("h", (.pub "holder")), ("i", (.pub "issuer")), ("iid", (.fresh 30)), ("scred", term8), ("w", (.pub "wallet"))] },
    fresh Reference_SSI.deep 64,
    -- P2_Select_First_Credential_And_Attributes
    GroundBindings.protocolStep Reference_SSI.deep 19 (by decide) {
        fresh := [("selAttrs", 64)],
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("meta", (.fresh 53)), ("n", (.fresh 15)), ("pdata", (.fresh 0)), ("pid", (.fresh 11)), ("reqAttrs", (.fresh 14)), ("sig", term7), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    -- P2_Give_First_Credential_Specific_Consent
    GroundBindings.protocolStep Reference_SSI.deep 20 (by decide) {
        messages := [("h", (.pub "holder")), ("pid", (.fresh 11)), ("req", term1), ("scred", term8), ("selAttrs", (.fresh 64)), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    -- P2_Add_First_Credential_To_Presentation
    GroundBindings.protocolStep Reference_SSI.deep 21 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("n", (.fresh 15)), ("pid", (.fresh 11)), ("reqAttrs", (.fresh 14)), ("scred", term8), ("selAttrs", (.fresh 64)), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    -- P2_Generate_And_Send_One_Credential_Presentation
    GroundBindings.protocolStep Reference_SSI.deep 25 (by decide) {
        messages := [("firstItem", term11), ("h", (.pub "holder")), ("pid", (.fresh 11)), ("remainingItems", term12), ("req", term1), ("v", (.pub "verifier")), ("w", (.pub "wallet"))] },
    observe Reference_SSI.deep term15,
    send Reference_SSI.deep term15,
    -- P3_Receive_Presentation_For_Verification
    GroundBindings.protocolStep Reference_SSI.deep 27 (by decide) {
        messages := [("h", (.pub "holder")), ("items", term13), ("pid", (.fresh 11)), ("req", term1), ("v", (.pub "verifier"))] },
    -- P3_Begin_First_Credential_Item_Verification
    GroundBindings.protocolStep Reference_SSI.deep 29 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("meta", (.fresh 53)), ("n", (.fresh 15)), ("pdata", (.fresh 0)), ("pid", (.fresh 11)), ("presentation", term15), ("remainingItems", term12), ("reqAttrs", (.fresh 14)), ("selAttrs", (.fresh 64)), ("sig", term7), ("v", (.pub "verifier"))] },
    -- P3_Resolve_Issuer_Verification_Method
    GroundBindings.protocolStep Reference_SSI.deep 33 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("i", (.pub "issuer")), ("pid", (.fresh 11)), ("pkI", term2), ("scred", term8), ("v", (.pub "verifier"))] },
    -- P3_Verify_Issuer_Authorization
    GroundBindings.protocolStep Reference_SSI.deep 34 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("i", (.pub "issuer")), ("pid", (.fresh 11)), ("pkI", term2), ("scred", term8), ("v", (.pub "verifier"))] },
    -- P4_Verify_Issuer_Signature
    GroundBindings.protocolStep Reference_SSI.deep 37 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("h", (.pub "holder")), ("i", (.pub "issuer")), ("meta", (.fresh 53)), ("pdata", (.fresh 0)), ("pid", (.fresh 11)), ("pkI", term2), ("sig", term7), ("v", (.pub "verifier"))] },
    -- P3_Verify_Valid_Credential_Status
    GroundBindings.protocolStep Reference_SSI.deep 35 (by decide) {
        messages := [("pid", (.fresh 11)), ("scred", term8), ("v", (.pub "verifier"))] },
    -- P3_Accept_First_Verified_Credential
    GroundBindings.protocolStep Reference_SSI.deep 30 (by decide) {
        messages := [("ctype", (.pub "credentialType")), ("i", (.pub "issuer")), ("pid", (.fresh 11)), ("pkI", term2), ("presentation", term15), ("remainingItems", term12), ("req", term1), ("scred", term8), ("v", (.pub "verifier"))] },
    -- Aux_Revoke_Credential
    GroundBindings.protocolStep Reference_SSI.deep 40 (by decide) {
        messages := [("scred", term8)] } ]

theorem proof : Reference_SSI.witness_acceptance_and_revocation := by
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
    refine ⟨(.pub "verifier" : Value Reference_SSI.deep.sig).term, (.pub "verifier" : Value Reference_SSI.deep.sig).built, (.fresh 11 : Value Reference_SSI.deep.sig).term, (.fresh 11 : Value Reference_SSI.deep.sig).built, term8.term, term8.built, (.pub "issuer" : Value Reference_SSI.deep.sig).term, (.pub "issuer" : Value Reference_SSI.deep.sig).built, (.pub "credentialType" : Value Reference_SSI.deep.sig).term, (.pub "credentialType" : Value Reference_SSI.deep.sig).built, 47, 48, ?_, ?_⟩
    · refine ⟨47, rfl, ⟨by decide, by decide⟩, ?_⟩
      exact (.tail _ (.head _))
    · refine ⟨48, rfl, ⟨by decide, by decide⟩, ?_⟩
      exact (.head _)

#tamarin_check_axioms proof

end Reference_SSI.witness_acceptance_and_revocation
