import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.Executables.Trace

namespace SAML_signed_norelaystate_weakid.executable_honest_all
open Tamarin.Semantics GroundExecution
open SAML_signed_norelaystate_weakid

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := SAML_signed_norelaystate_weakid_Executables.deep

private def m0 : Value sourceTheory.sig := .pub "$SP"
private def m1 : Value sourceTheory.sig := .fresh 28
private def m2 : Value sourceTheory.sig := .pub "ResourceRequest"
private def m3 : Value sourceTheory.sig := .pub "$url"
private def m4 : Value sourceTheory.sig := .app "pair" [m2, m3] (by decide)
private def m5 : Value sourceTheory.sig := .app "https_request" [m0, m1, m4] (by decide)
private def m6 : Value sourceTheory.sig := .pub "$IdP"
private def m7 : Value sourceTheory.sig := .pub "AuthnRequest"
private def m8 : Value sourceTheory.sig := .fresh 72
private def m9 : Value sourceTheory.sig := .app "pair" [m0, m6] (by decide)
private def m10 : Value sourceTheory.sig := .app "pair" [m8, m9] (by decide)
private def m11 : Value sourceTheory.sig := .app "pair" [m7, m10] (by decide)
private def m12 : Value sourceTheory.sig := .fresh 12
private def m13 : Value sourceTheory.sig := .app "sign" [m11, m12] (by decide)
private def m14 : Value sourceTheory.sig := .app "pair" [m11, m13] (by decide)
private def m15 : Value sourceTheory.sig := .app "pair" [m3, m14] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m6, m15] (by decide)
private def m17 : Value sourceTheory.sig := .app "https_response" [m1, m16] (by decide)
private def m18 : Value sourceTheory.sig := .fresh 48
private def m19 : Value sourceTheory.sig := .app "https_request" [m6, m18, m16] (by decide)
private def m20 : Value sourceTheory.sig := .pub "PlsAuthAndConsent"
private def m21 : Value sourceTheory.sig := .fresh 115
private def m22 : Value sourceTheory.sig := .app "pair" [m6, m21] (by decide)
private def m23 : Value sourceTheory.sig := .app "pair" [m0, m22] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m20, m23] (by decide)
private def m25 : Value sourceTheory.sig := .app "https_response" [m18, m24] (by decide)
private def m26 : Value sourceTheory.sig := .fresh 94
private def m27 : Value sourceTheory.sig := .pub "IAuthAndConsent"
private def m28 : Value sourceTheory.sig := .fresh 1
private def m29 : Value sourceTheory.sig := .fresh 91
private def m30 : Value sourceTheory.sig := .app "pair" [m29, m21] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m6, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "pair" [m0, m31] (by decide)
private def m33 : Value sourceTheory.sig := .app "pair" [m28, m32] (by decide)
private def m34 : Value sourceTheory.sig := .app "pair" [m27, m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "https_request" [m6, m26, m34] (by decide)
private def m36 : Value sourceTheory.sig := .pub "Artifact"
private def m37 : Value sourceTheory.sig := .fresh 126
private def m38 : Value sourceTheory.sig := .app "pair" [m6, m37] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m36, m38] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m39, m3] (by decide)
private def m41 : Value sourceTheory.sig := .app "https_response" [m26, m40] (by decide)
private def m42 : Value sourceTheory.sig := .fresh 87
private def m43 : Value sourceTheory.sig := .app "https_request" [m0, m42, m40] (by decide)
private def m44 : Value sourceTheory.sig := .fresh 62
private def m45 : Value sourceTheory.sig := .pub "ArtifactResolve"
private def m46 : Value sourceTheory.sig := .fresh 58
private def m47 : Value sourceTheory.sig := .app "pair" [m0, m39] (by decide)
private def m48 : Value sourceTheory.sig := .app "pair" [m46, m47] (by decide)
private def m49 : Value sourceTheory.sig := .app "pair" [m45, m48] (by decide)
private def m50 : Value sourceTheory.sig := .app "sign" [m49, m12] (by decide)
private def m51 : Value sourceTheory.sig := .app "pair" [m49, m50] (by decide)
private def m52 : Value sourceTheory.sig := .app "https_request" [m6, m44, m51] (by decide)
private def m53 : Value sourceTheory.sig := .pub "ArtifactResponse"
private def m54 : Value sourceTheory.sig := .pub "Response"
private def m55 : Value sourceTheory.sig := .fresh 83
private def m56 : Value sourceTheory.sig := .pub "Assertion"
private def m57 : Value sourceTheory.sig := .fresh 79
private def m58 : Value sourceTheory.sig := .pub "Subject"
private def m59 : Value sourceTheory.sig := .app "pair" [m28, m8] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m58, m59] (by decide)
private def m61 : Value sourceTheory.sig := .pub "Audience"
private def m62 : Value sourceTheory.sig := .app "pair" [m61, m0] (by decide)
private def m63 : Value sourceTheory.sig := .fresh 142
private def m64 : Value sourceTheory.sig := .app "pair" [m62, m63] (by decide)
private def m65 : Value sourceTheory.sig := .app "pair" [m60, m64] (by decide)
private def m66 : Value sourceTheory.sig := .app "pair" [m6, m65] (by decide)
private def m67 : Value sourceTheory.sig := .app "pair" [m57, m66] (by decide)
private def m68 : Value sourceTheory.sig := .app "pair" [m56, m67] (by decide)
private def m69 : Value sourceTheory.sig := .app "pair" [m8, m68] (by decide)
private def m70 : Value sourceTheory.sig := .app "pair" [m6, m69] (by decide)
private def m71 : Value sourceTheory.sig := .app "pair" [m55, m70] (by decide)
private def m72 : Value sourceTheory.sig := .app "pair" [m54, m71] (by decide)
private def m73 : Value sourceTheory.sig := .fresh 36
private def m74 : Value sourceTheory.sig := .app "sign" [m72, m73] (by decide)
private def m75 : Value sourceTheory.sig := .app "pair" [m72, m74] (by decide)
private def m76 : Value sourceTheory.sig := .app "pair" [m46, m75] (by decide)
private def m77 : Value sourceTheory.sig := .app "pair" [m6, m76] (by decide)
private def m78 : Value sourceTheory.sig := .app "pair" [m53, m77] (by decide)
private def m79 : Value sourceTheory.sig := .app "sign" [m78, m73] (by decide)
private def m80 : Value sourceTheory.sig := .app "pair" [m78, m79] (by decide)
private def m81 : Value sourceTheory.sig := .app "https_response" [m44, m80] (by decide)
private def m82 : Value sourceTheory.sig := .fresh 32
private def m83 : Value sourceTheory.sig := .fresh 147
private def m84 : Value sourceTheory.sig := .app "pair" [m3, m83] (by decide)
private def m85 : Value sourceTheory.sig := .app "pair" [m82, m84] (by decide)
private def m86 : Value sourceTheory.sig := .app "https_response" [m42, m85] (by decide)
private def m87 : Value sourceTheory.sig := .pub "$C"

def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    fresh sourceTheory 1,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 1), ("ltk", 0)],
        publicNames := [("Agent", "$C")] },
    -- Initialize_Client
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        publicNames := [("C", "$C")] },
    fresh sourceTheory 12,
    fresh sourceTheory 13,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 13), ("ltk", 12)],
        publicNames := [("Agent", "$SP")] },
    -- Initialize_SP
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        publicNames := [("SP", "$SP")] },
    fresh sourceTheory 24,
    -- Register_Resource_at_SP
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("clientID", 1), ("res", 24)],
        publicNames := [("C", "$C"), ("SP", "$SP"), ("url", "$url")] },
    fresh sourceTheory 28,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 28)],
        publicNames := [("Client", "$C"), ("Server", "$SP")] },
    fresh sourceTheory 32,
    -- Register_Resource_at_SP
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("clientID", 1), ("res", 32)],
        publicNames := [("C", "$C"), ("SP", "$SP"), ("url", "$url")] },
    fresh sourceTheory 36,
    fresh sourceTheory 37,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 37), ("ltk", 36)],
        publicNames := [("Agent", "$IdP")] },
    -- Initialize_IdP
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        publicNames := [("IdP", "$IdP")] },
    fresh sourceTheory 48,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 48)],
        publicNames := [("Client", "$C"), ("Server", "$IdP")] },
    -- Register_SP_at_IdP
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        publicNames := [("IdP", "$IdP"), ("SP", "$SP")] },
    fresh sourceTheory 54,
    -- Register_Resource_at_SP
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("clientID", 1), ("res", 54)],
        publicNames := [("C", "$C"), ("SP", "$SP"), ("url", "$url")] },
    fresh sourceTheory 58,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 58)] },
    fresh sourceTheory 62,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 62)],
        publicNames := [("Client", "$SP"), ("Server", "$IdP")] },
    fresh sourceTheory 66,
    -- Register_Resource_at_SP
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("clientID", 1), ("res", 66)],
        publicNames := [("C", "$C"), ("SP", "$SP"), ("url", "$url")] },
    -- Register_SP_at_IdP
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        publicNames := [("IdP", "$IdP"), ("SP", "$SP")] },
    fresh sourceTheory 72,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 72)] },
    fresh sourceTheory 76,
    -- Register_Client_at_IdP
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("clientID", 1), ("clientSecret", 76)],
        publicNames := [("C", "$C"), ("IdP", "$IdP")] },
    fresh sourceTheory 79,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 79)] },
    fresh sourceTheory 83,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 83)] },
    fresh sourceTheory 87,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 87)],
        publicNames := [("Client", "$C"), ("Server", "$SP")] },
    fresh sourceTheory 91,
    -- Register_Client_at_IdP
    GroundBindings.protocolStep sourceTheory 5 (by decide) {
        fresh := [("clientID", 1), ("clientSecret", 91)],
        publicNames := [("C", "$C"), ("IdP", "$IdP")] },
    fresh sourceTheory 94,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 94)],
        publicNames := [("Client", "$C"), ("Server", "$IdP")] },
    fresh sourceTheory 98,
    -- Client_Resource_Request
    GroundBindings.protocolStep sourceTheory 24 (by decide) {
        fresh := [("client_session_id", 98), ("tls_session_id_C_SP", 28)],
        publicNames := [("C", "$C"), ("SP", "$SP"), ("SP1", "$SP"), ("url", "$url")] },
    observe sourceTheory m5,
    send sourceTheory m5,
    fresh sourceTheory 104,
    -- SP_Resource_Request
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("id_authnrequest", 72), ("ltkSP", 12), ("rs", 104), ("tls_session_id_C_SP", 28)],
        publicNames := [("IdP", "$IdP"), ("SP", "$SP"), ("url", "$url")] },
    observe sourceTheory m17,
    send sourceTheory m17,
    -- Client_AuthnRequest_Redirect
    GroundBindings.protocolStep sourceTheory 25 (by decide) {
        fresh := [("client_session_id", 98), ("id_authnrequest", 72), ("ltkSP1", 12), ("tls_session_id_C_IdP", 48), ("tls_session_id_C_SP", 28)],
        publicNames := [("C", "$C"), ("IdP", "$IdP"), ("IdP1", "$IdP"), ("SP", "$SP"), ("SP1", "$SP"), ("url", "$url")] },
    observe sourceTheory m19,
    send sourceTheory m19,
    fresh sourceTheory 115,
    -- IdP_Receive_Authentication_Request
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
        fresh := [("auth_session", 115), ("id_authnrequest", 72), ("ltkSP", 12), ("tls_session_id_C_IdP", 48)],
        publicNames := [("IdP", "$IdP"), ("SP", "$SP"), ("url", "$url")] },
    observe sourceTheory m25,
    send sourceTheory m25,
    -- Client_Authentication_at_IdP
    GroundBindings.protocolStep sourceTheory 26 (by decide) {
        fresh := [("auth_session", 115), ("clientID", 1), ("clientSecret", 91), ("client_session_id", 98), ("tls_session_id_C_IdP", 48), ("tls_session_id_C_IdP_1", 94)],
        publicNames := [("C", "$C"), ("IdP", "$IdP"), ("SP", "$SP")] },
    observe sourceTheory m35,
    send sourceTheory m35,
    fresh sourceTheory 126,
    -- IdP_Client_Authentication
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
        fresh := [("auth_session", 115), ("clientID", 1), ("clientSecret", 91), ("client_ID_TLS_C_IdP", 94), ("id_authnrequest", 72), ("messageHandle", 126)],
        publicNames := [("IdP", "$IdP"), ("SP", "$SP"), ("url", "$url")] },
    observe sourceTheory m41,
    send sourceTheory m41,
    -- Client_Artifact_Redirect
    GroundBindings.protocolStep sourceTheory 27 (by decide) {
        fresh := [("client_session_id", 98), ("messageHandle", 126), ("tls_session_id_C_IdP", 94), ("tls_session_id_C_SP", 87)],
        publicNames := [("Agent", "$IdP"), ("C", "$C"), ("IdP", "$IdP"), ("SP", "$SP"), ("url", "$url")] },
    observe sourceTheory m43,
    send sourceTheory m43,
    -- SP_Resource_Request_With_Artifact
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("client_ID_TLS_C_SP", 87), ("client_ID_TLS_SP_IdP", 62), ("id_artifactresolve", 58), ("id_authnrequest", 72), ("ltkSP", 12), ("messageHandle", 126)],
        publicNames := [("IdP", "$IdP"), ("SP", "$SP"), ("url", "$url")] },
    observe sourceTheory m52,
    send sourceTheory m52,
    fresh sourceTheory 142,
    -- IdP_Artifact_Resolution
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
        fresh := [("assertion_secret", 142), ("clientID", 1), ("clientSecret", 76), ("client_ID_TLS_SP_IdP", 62), ("id_artifactresolve", 58), ("id_assertion", 79), ("id_authnrequest", 72), ("id_response", 83), ("ltkIdP", 36), ("ltkSP", 12), ("messageHandle", 126)],
        publicNames := [("C", "$C.2"), ("IdP", "$IdP"), ("SP", "$SP")] },
    observe sourceTheory m81,
    send sourceTheory m81,
    fresh sourceTheory 147,
    -- SP_Artifact_Resolution
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
        fresh := [("assertion_secret", 142), ("clientID", 1), ("client_ID_TLS_C_SP", 87), ("client_ID_TLS_SP_IdP", 62), ("id_artifactresolve", 58), ("id_assertion", 79), ("id_authnrequest", 72), ("id_response", 83), ("ltkIdP", 36), ("messageHandle", 126), ("res", 32), ("ts_res", 147)],
        messages := [("ResponseSignature", m74)],
        publicNames := [("C", "$C.1"), ("IdP", "$IdP"), ("SP", "$SP"), ("url", "$url")] },
    observe sourceTheory m86,
    send sourceTheory m86,
    -- Client_Receive_Resource
    GroundBindings.protocolStep sourceTheory 28 (by decide) {
        fresh := [("clientID", 1), ("client_session_id", 98), ("res", 32), ("tls_session_id_C_SP", 87), ("ts_res", 147)],
        publicNames := [("C", "$C"), ("IdP", "$IdP"), ("SP", "$SP"), ("url", "$url")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Client_Starts_TLS {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Client_Starts_TLS" xs q) :
    (q = 12 ∧ xs = [cls m87.term, cls m0.term, cls m1.term]) ∨
    (q = 20 ∧ xs = [cls m87.term, cls m6.term, cls m18.term]) ∨
    (q = 27 ∧ xs = [cls m0.term, cls m6.term, cls m44.term]) ∨
    (q = 40 ∧ xs = [cls m87.term, cls m0.term, cls m42.term]) ∨
    (q = 44 ∧ xs = [cls m87.term, cls m6.term, cls m26.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(12, [m87.term, m0.term, m1.term]), (20, [m87.term, m6.term, m18.term]), (27, [m0.term, m6.term, m44.term]), (40, [m87.term, m0.term, m42.term]), (44, [m87.term, m6.term, m26.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))

private theorem possibilities_Initialize_Agent {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Initialize_Agent" xs q) :
    (q = 3 ∧ xs = [cls m87.term]) ∨
    (q = 7 ∧ xs = [cls m0.term]) ∨
    (q = 17 ∧ xs = [cls m6.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(3, [m87.term]), (7, [m0.term]), (17, [m6.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (⟨hq, ha.symm⟩))

private theorem possibilities_Initialize_Client {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Initialize_Client" xs q) :
    (q = 4 ∧ xs = [cls m87.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(4, [m87.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Initialize_IdP {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Initialize_IdP" xs q) :
    (q = 18 ∧ xs = [cls m6.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(18, [m6.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Initialize_SP {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Initialize_SP" xs q) :
    (q = 8 ∧ xs = [cls m0.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(8, [m0.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Start_Client {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_Client" xs q) :
    (q = 46 ∧ xs = [cls m87.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(46, [m87.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Start_IdP {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_IdP" xs q) :
    (q = 57 ∧ xs = [cls m6.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(57, [m6.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Start_SP {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Start_SP" xs q) :
    (q = 50 ∧ xs = [cls m0.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(50, [m0.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_Agent_Initializes_Once : Models sourceTheory.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_Executables.Agent_Initializes_Once.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Initialize_Agent" [cls msg_A] time_i) ∧ (observed "Initialize_Agent" [cls msg_A] time_j)) → (time_i = time_j)))))
  intro msg_A _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Initialize_Agent h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Initialize_Agent h1
  simp only [List.cons.injEq, and_true] at rows_h1
  have apart0 : cls m87.term ≠ cls m6.term :=
    distinctMessages m87.term m6.term (by decide +kernel)
  have apart1 : cls m87.term ≠ cls m0.term :=
    distinctMessages m87.term m0.term (by decide +kernel)
  have apart2 : cls m6.term ≠ cls m0.term :=
    distinctMessages m6.term m0.term (by decide +kernel)
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_No_Corrupt_to_Corrupt_TLS : Models sourceTheory.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_Executables.No_Corrupt_to_Corrupt_TLS.deep := by
  intro θ _
  change (∀ (msg_C : Message), InDomain sourceTheory.sig .msg msg_C → (∀ (msg_S : Message), InDomain sourceTheory.sig .msg msg_S → (∀ (msg_id : Message), InDomain sourceTheory.sig .msg msg_id → (∀ (time_i : Rat), (∀ (time_j : Rat), (∀ (time_k : Rat), ((((observed "Client_Starts_TLS" [cls msg_C, cls msg_S, cls msg_id] time_i) ∧ (observed "Compromise_Agent" [cls msg_C] time_j)) ∧ (observed "Compromise_Agent" [cls msg_S] time_k)) → False)))))))
  intro msg_C _ msg_S _ msg_id _ time_i time_j time_k
  rintro ⟨⟨h0, h1⟩, h2⟩
  exact (absent (steps := witness) (f := _) (by rfl) h1).elim

private theorem law_One_Client : Models sourceTheory.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_Executables.One_Client.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (msg_B : Message), InDomain sourceTheory.sig .msg msg_B → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Initialize_Client" [cls msg_A] time_i) ∧ (observed "Initialize_Client" [cls msg_B] time_j)) → ((EqE sourceTheory.sig.equations msg_A msg_B) ∧ (time_i = time_j)))))))
  intro msg_A _ msg_B _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Initialize_Client h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Initialize_Client h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_One_SP : Models sourceTheory.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_Executables.One_SP.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (msg_B : Message), InDomain sourceTheory.sig .msg msg_B → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Initialize_SP" [cls msg_A] time_i) ∧ (observed "Initialize_SP" [cls msg_B] time_j)) → ((EqE sourceTheory.sig.equations msg_A msg_B) ∧ (time_i = time_j)))))))
  intro msg_A _ msg_B _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Initialize_SP h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Initialize_SP h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_One_IdP : Models sourceTheory.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_Executables.One_IdP.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (msg_B : Message), InDomain sourceTheory.sig .msg msg_B → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Initialize_IdP" [cls msg_A] time_i) ∧ (observed "Initialize_IdP" [cls msg_B] time_j)) → ((EqE sourceTheory.sig.equations msg_A msg_B) ∧ (time_i = time_j)))))))
  intro msg_A _ msg_B _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Initialize_IdP h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Initialize_IdP h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_One_Client_Session : Models sourceTheory.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_Executables.One_Client_Session.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Start_Client" [cls msg_A] time_i) ∧ (observed "Start_Client" [cls msg_A] time_j)) → (time_i = time_j)))))
  intro msg_A _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Start_Client h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Start_Client h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_One_SP_Session : Models sourceTheory.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_Executables.One_SP_Session.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Start_SP" [cls msg_A] time_i) ∧ (observed "Start_SP" [cls msg_A] time_j)) → (time_i = time_j)))))
  intro msg_A _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Start_SP h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Start_SP h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem law_One_IdP_Session : Models sourceTheory.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_Executables.One_IdP_Session.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Start_IdP" [cls msg_A] time_i) ∧ (observed "Start_IdP" [cls msg_A] time_j)) → (time_i = time_j)))))
  intro msg_A _ time_i time_j
  rintro ⟨h0, h1⟩
  have rows_h0 := possibilities_Start_IdP h0
  simp only [List.cons.injEq, and_true] at rows_h0
  have rows_h1 := possibilities_Start_IdP h1
  simp only [List.cons.injEq, and_true] at rows_h1
  try simp only [← Msg.cls_eq_iff] at *
  grind

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTrace witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [SAML_signed_norelaystate_weakid_Executables.Agent_Initializes_Once.deep, SAML_signed_norelaystate_weakid_Executables.No_Corrupt_to_Corrupt_TLS.deep, SAML_signed_norelaystate_weakid_Executables.One_Client.deep, SAML_signed_norelaystate_weakid_Executables.One_SP.deep, SAML_signed_norelaystate_weakid_Executables.One_IdP.deep, SAML_signed_norelaystate_weakid_Executables.One_Client_Session.deep, SAML_signed_norelaystate_weakid_Executables.One_SP_Session.deep, SAML_signed_norelaystate_weakid_Executables.One_IdP_Session.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact law_Agent_Initializes_Once
  · exact law_No_Corrupt_to_Corrupt_TLS
  · exact law_One_Client
  · exact law_One_SP
  · exact law_One_IdP
  · exact law_One_Client_Session
  · exact law_One_SP_Session
  · exact law_One_IdP_Session

theorem proof : SAML_signed_norelaystate_weakid.executable_honest_all := by
  refine ⟨actionsTrace witness, admissible, ?_⟩
  intro θ _
  exact ⟨m87.term, m87.built, m0.term, m0.built, m6.term, m6.built, 81, 4, 8, 18,
    ⟨⟨⟨⟨81, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨4, rfl, ⟨by decide, by decide⟩, (.head _)⟩⟩, ⟨8, rfl, ⟨by decide, by decide⟩, (.head _)⟩⟩, ⟨18, rfl, ⟨by decide, by decide⟩, (.head _)⟩⟩⟩

#tamarin_check_axioms proof

end SAML_signed_norelaystate_weakid.executable_honest_all
