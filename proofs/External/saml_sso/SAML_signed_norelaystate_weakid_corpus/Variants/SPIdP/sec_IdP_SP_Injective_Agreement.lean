import TamarinDyLean.ProtocolProofs.GroundSingle
import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.SPIdP.TraceSPIdP
import TamarinDyLean.ProtocolProofs.GroundAssembly
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace SAML_signed_norelaystate_weakid_SPIdP.sec_IdP_SP_Injective_Agreement
open Tamarin.Semantics GroundExecution
open SAML_signed_norelaystate_weakid_SPIdP

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev sourceTheory := SAML_signed_norelaystate_weakid_SPIdP.deep

private def m0 : Value sourceTheory.sig := .pub "ResourceRequest"
private def m1 : Value sourceTheory.sig := .pub "$url.2"
private def m2 : Value sourceTheory.sig := .app "pair" [m0, m1] (by decide)
private def m3 : Value sourceTheory.sig := .pub "$url.3"
private def m4 : Value sourceTheory.sig := .app "pair" [m0, m3] (by decide)
private def m5 : Value sourceTheory.sig := .pub "$SP"
private def m6 : Value sourceTheory.sig := .fresh 175
private def m7 : Value sourceTheory.sig := .app "https_request" [m5, m6, m2] (by decide)
private def m8 : Value sourceTheory.sig := .pub "$IdP"
private def m9 : Value sourceTheory.sig := .pub "AuthnRequest"
private def m10 : Value sourceTheory.sig := .fresh 114
private def m11 : Value sourceTheory.sig := .app "pair" [m5, m8] (by decide)
private def m12 : Value sourceTheory.sig := .app "pair" [m10, m11] (by decide)
private def m13 : Value sourceTheory.sig := .app "pair" [m9, m12] (by decide)
private def m14 : Value sourceTheory.sig := .fresh 141
private def m15 : Value sourceTheory.sig := .app "sign" [m13, m14] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m13, m15] (by decide)
private def m17 : Value sourceTheory.sig := .app "pair" [m1, m16] (by decide)
private def m18 : Value sourceTheory.sig := .app "pair" [m8, m17] (by decide)
private def m19 : Value sourceTheory.sig := .app "https_response" [m6, m18] (by decide)
private def m20 : Value sourceTheory.sig := .fresh 171
private def m21 : Value sourceTheory.sig := .app "https_request" [m5, m20, m4] (by decide)
private def m22 : Value sourceTheory.sig := .pub "$url"
private def m23 : Value sourceTheory.sig := .app "pair" [m22, m16] (by decide)
private def m24 : Value sourceTheory.sig := .app "pair" [m8, m23] (by decide)
private def m25 : Value sourceTheory.sig := .fresh 211
private def m26 : Value sourceTheory.sig := .app "https_request" [m8, m25, m24] (by decide)
private def m27 : Value sourceTheory.sig := .pub "PlsAuthAndConsent"
private def m28 : Value sourceTheory.sig := .fresh 220
private def m29 : Value sourceTheory.sig := .app "pair" [m8, m28] (by decide)
private def m30 : Value sourceTheory.sig := .app "pair" [m5, m29] (by decide)
private def m31 : Value sourceTheory.sig := .app "pair" [m27, m30] (by decide)
private def m32 : Value sourceTheory.sig := .app "https_response" [m25, m31] (by decide)
private def m33 : Value sourceTheory.sig := .fresh 229
private def m34 : Value sourceTheory.sig := .fresh 241
private def m35 : Value sourceTheory.sig := .app "pair" [m34, m28] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m8, m35] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m5, m36] (by decide)
private def m38 : Value sourceTheory.sig := .pub "IAuthAndConsent"
private def m39 : Value sourceTheory.sig := .app "pair" [m33, m37] (by decide)
private def m40 : Value sourceTheory.sig := .app "pair" [m38, m39] (by decide)
private def m41 : Value sourceTheory.sig := .fresh 67
private def m42 : Value sourceTheory.sig := .app "https_request" [m8, m41, m40] (by decide)
private def m43 : Value sourceTheory.sig := .pub "Artifact"
private def m44 : Value sourceTheory.sig := .fresh 252
private def m45 : Value sourceTheory.sig := .app "pair" [m8, m44] (by decide)
private def m46 : Value sourceTheory.sig := .app "pair" [m43, m45] (by decide)
private def m47 : Value sourceTheory.sig := .app "pair" [m46, m22] (by decide)
private def m48 : Value sourceTheory.sig := .app "https_response" [m41, m47] (by decide)
private def m49 : Value sourceTheory.sig := .pub "$url.1"
private def m50 : Value sourceTheory.sig := .app "pair" [m46, m49] (by decide)
private def m51 : Value sourceTheory.sig := .fresh 151
private def m52 : Value sourceTheory.sig := .app "https_request" [m5, m51, m50] (by decide)
private def m53 : Value sourceTheory.sig := .fresh 155
private def m54 : Value sourceTheory.sig := .pub "ArtifactResolve"
private def m55 : Value sourceTheory.sig := .fresh 37
private def m56 : Value sourceTheory.sig := .app "pair" [m5, m46] (by decide)
private def m57 : Value sourceTheory.sig := .app "pair" [m55, m56] (by decide)
private def m58 : Value sourceTheory.sig := .app "pair" [m54, m57] (by decide)
private def m59 : Value sourceTheory.sig := .app "sign" [m58, m14] (by decide)
private def m60 : Value sourceTheory.sig := .app "pair" [m58, m59] (by decide)
private def m61 : Value sourceTheory.sig := .app "https_request" [m8, m53, m60] (by decide)
private def m62 : Value sourceTheory.sig := .pub "$Client"
private def m63 : Value sourceTheory.sig := .pub "$Client.2"
private def m64 : Value sourceTheory.sig := .pub "$Client.3"
private def m65 : Value sourceTheory.sig := .pub "$Agent"
private def m66 : Value sourceTheory.sig := .pub "$Client.1"
private def m67 : Value sourceTheory.sig := .pub "$C.1"
private def m68 : Value sourceTheory.sig := .pub "$C.2"
private def m69 : Value sourceTheory.sig := .pub "$C.3"
private def m70 : Value sourceTheory.sig := .pub "$C.4"
private def m71 : Value sourceTheory.sig := .fresh 41

private def rep : Representatives sourceTheory.sig.equations :=
  (RootReducer.sourceRules sourceTheory.sig.rules (by decide +kernel)).representatives

private def witness : List (Application sourceTheory) :=
  [ publicName sourceTheory "ResourceRequest",
    publicName sourceTheory "$url.2",
    construct sourceTheory "pair" [m0, m1] (by decide +kernel),
    send sourceTheory m2,
    publicName sourceTheory "$url.3",
    construct sourceTheory "pair" [m0, m3] (by decide +kernel),
    send sourceTheory m4,
    fresh sourceTheory 4,
    fresh sourceTheory 5,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 5), ("ltk", 4)],
        publicNames := [("Agent", "$Client")] },
    fresh sourceTheory 14,
    fresh sourceTheory 15,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 15), ("ltk", 14)],
        publicNames := [("Agent", "$IdP")] },
    fresh sourceTheory 24,
    fresh sourceTheory 25,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 25), ("ltk", 24)],
        publicNames := [("Agent", "$Client.1")] },
    -- Compromise_Agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 4)],
        publicNames := [("Agent", "$Client")] },
    fresh sourceTheory 37,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 37)] },
    fresh sourceTheory 41,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 41)] },
    fresh sourceTheory 45,
    fresh sourceTheory 46,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 46), ("ltk", 45)],
        publicNames := [("Agent", "$C.2")] },
    -- Initialize_Client
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        publicNames := [("C", "$C.2")] },
    fresh sourceTheory 57,
    fresh sourceTheory 58,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 58), ("ltk", 57)],
        publicNames := [("Agent", "$Client.2")] },
    fresh sourceTheory 67,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 67)],
        publicNames := [("Client", "$Client"), ("Server", "$IdP")] },
    fresh sourceTheory 71,
    fresh sourceTheory 72,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 72), ("ltk", 71)],
        publicNames := [("Agent", "$C.3")] },
    -- Initialize_Client
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        publicNames := [("C", "$C.3")] },
    fresh sourceTheory 83,
    fresh sourceTheory 84,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 84), ("ltk", 83)],
        publicNames := [("Agent", "$Client.3")] },
    -- Compromise_Agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 57)],
        publicNames := [("Agent", "$Client.2")] },
    -- Compromise_Agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 24)],
        publicNames := [("Agent", "$Client.1")] },
    -- Initialize_IdP
    GroundBindings.protocolStep sourceTheory 3 (by decide) {
        publicNames := [("IdP", "$IdP")] },
    fresh sourceTheory 101,
    fresh sourceTheory 102,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 102), ("ltk", 101)],
        publicNames := [("Agent", "$Agent")] },
    -- Compromise_Agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 101)],
        publicNames := [("Agent", "$Agent")] },
    fresh sourceTheory 114,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 114)] },
    fresh sourceTheory 118,
    fresh sourceTheory 119,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 119), ("ltk", 118)],
        publicNames := [("Agent", "$C.4")] },
    -- Initialize_Client
    GroundBindings.protocolStep sourceTheory 4 (by decide) {
        publicNames := [("C", "$C.4")] },
    -- Compromise_Agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 83)],
        publicNames := [("Agent", "$Client.3")] },
    fresh sourceTheory 133,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 133)] },
    fresh sourceTheory 137,
    -- Generate_New_Id
    GroundBindings.protocolStep sourceTheory 17 (by decide) {
        fresh := [("id", 137)] },
    fresh sourceTheory 141,
    fresh sourceTheory 142,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 142), ("ltk", 141)],
        publicNames := [("Agent", "$SP")] },
    fresh sourceTheory 151,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 151)],
        publicNames := [("Client", "$Client.2"), ("Server", "$SP")] },
    fresh sourceTheory 155,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 155)],
        publicNames := [("Client", "$SP"), ("Server", "$IdP")] },
    -- Initialize_SP
    GroundBindings.protocolStep sourceTheory 2 (by decide) {
        publicNames := [("SP", "$SP")] },
    fresh sourceTheory 161,
    -- Register_Resource_at_SP
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("clientID", 46), ("res", 161)],
        publicNames := [("C", "$C.2"), ("SP", "$SP"), ("url", "$url.1")] },
    fresh sourceTheory 165,
    -- Register_Resource_at_SP
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("clientID", 72), ("res", 165)],
        publicNames := [("C", "$C.3"), ("SP", "$SP"), ("url", "$url.3")] },
    -- Register_SP_at_IdP
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        publicNames := [("IdP", "$IdP"), ("SP", "$SP")] },
    fresh sourceTheory 171,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 171)],
        publicNames := [("Client", "$Client.3"), ("Server", "$SP")] },
    fresh sourceTheory 175,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 175)],
        publicNames := [("Client", "$Agent"), ("Server", "$SP")] },
    -- Adversary_Sends_as_Client
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("tls_session_id", 175)],
        messages := [("message", m2)],
        publicNames := [("Agent", "$Agent"), ("Server", "$SP")] },
    observe sourceTheory m7,
    send sourceTheory m7,
    fresh sourceTheory 184,
    -- Register_Resource_at_SP
    GroundBindings.protocolStep sourceTheory 8 (by decide) {
        fresh := [("clientID", 119), ("res", 184)],
        publicNames := [("C", "$C.4"), ("SP", "$SP"), ("url", "$url.2")] },
    -- Register_SP_at_IdP
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        publicNames := [("IdP", "$IdP"), ("SP", "$SP")] },
    fresh sourceTheory 190,
    -- SP_Resource_Request
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("id_authnrequest", 114), ("ltkSP", 141), ("rs", 190), ("tls_session_id_C_SP", 175)],
        publicNames := [("IdP", "$IdP"), ("SP", "$SP"), ("url", "$url.2")] },
    observe sourceTheory m19,
    send sourceTheory m19,
    -- Adversary_Receives_as_Client
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("tls_session_id", 175)],
        messages := [("message", m18)] },
    -- Register_SP_at_IdP
    GroundBindings.protocolStep sourceTheory 11 (by decide) {
        publicNames := [("IdP", "$IdP"), ("SP", "$SP")] },
    -- Adversary_Sends_as_Client
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("tls_session_id", 171)],
        messages := [("message", m4)],
        publicNames := [("Agent", "$Client.3"), ("Server", "$SP")] },
    observe sourceTheory m21,
    send sourceTheory m21,
    fresh sourceTheory 205,
    -- SP_Resource_Request
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
        fresh := [("id_authnrequest", 41), ("ltkSP", 141), ("rs", 205), ("tls_session_id_C_SP", 171)],
        publicNames := [("IdP", "$IdP"), ("SP", "$SP"), ("url", "$url.3")] },
    publicName sourceTheory "$IdP",
    publicName sourceTheory "$url",
    publicName sourceTheory "AuthnRequest",
    observe sourceTheory m18,
    construct sourceTheory "snd" [m18] (by decide +kernel),
    construct sourceTheory "snd" [m17] (by decide +kernel),
    construct sourceTheory "fst" [m16] (by decide +kernel),
    construct sourceTheory "snd" [m13] (by decide +kernel),
    construct sourceTheory "fst" [m12] (by decide +kernel),
    publicName sourceTheory "$SP",
    construct sourceTheory "pair" [m5, m8] (by decide +kernel),
    construct sourceTheory "snd" [m16] (by decide +kernel),
    construct sourceTheory "pair" [m22, m16] (by decide +kernel),
    construct sourceTheory "pair" [m8, m23] (by decide +kernel),
    send sourceTheory m24,
    fresh sourceTheory 211,
    -- Client_Starts_TLS
    GroundBindings.protocolStep sourceTheory 12 (by decide) {
        fresh := [("tls_session_id", 211)],
        publicNames := [("Client", "$Client.1"), ("Server", "$IdP")] },
    -- Adversary_Sends_as_Client
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("tls_session_id", 211)],
        messages := [("message", m24)],
        publicNames := [("Agent", "$Client.1"), ("Server", "$IdP")] },
    observe sourceTheory m26,
    send sourceTheory m26,
    fresh sourceTheory 220,
    -- IdP_Receive_Authentication_Request
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
        fresh := [("auth_session", 220), ("id_authnrequest", 114), ("ltkSP", 141), ("tls_session_id_C_IdP", 211)],
        publicNames := [("IdP", "$IdP"), ("SP", "$SP"), ("url", "$url")] },
    observe sourceTheory m32,
    send sourceTheory m32,
    -- Adversary_Receives_as_Client
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("tls_session_id", 211)],
        messages := [("message", m31)] },
    fresh sourceTheory 228,
    fresh sourceTheory 229,
    -- Initialize_Agent
    GroundBindings.protocolStep sourceTheory 0 (by decide) {
        fresh := [("clientID", 229), ("ltk", 228)],
        publicNames := [("Agent", "$C.1")] },
    -- Compromise_Agent
    GroundBindings.protocolStep sourceTheory 1 (by decide) {
        fresh := [("ltk", 228)],
        publicNames := [("Agent", "$C.1")] },
    fresh sourceTheory 241,
    -- Adversary_Register_Client_at_IdP
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("clientID", 229), ("clientSecret", 241)],
        publicNames := [("C", "$C.1"), ("IdP", "$IdP")] },
    publicName sourceTheory "IAuthAndConsent",
    observe sourceTheory m33,
    observe sourceTheory m34,
    observe sourceTheory m31,
    construct sourceTheory "snd" [m31] (by decide +kernel),
    construct sourceTheory "snd" [m30] (by decide +kernel),
    construct sourceTheory "snd" [m29] (by decide +kernel),
    construct sourceTheory "pair" [m34, m28] (by decide +kernel),
    construct sourceTheory "pair" [m8, m35] (by decide +kernel),
    construct sourceTheory "pair" [m5, m36] (by decide +kernel),
    construct sourceTheory "pair" [m33, m37] (by decide +kernel),
    construct sourceTheory "pair" [m38, m39] (by decide +kernel),
    send sourceTheory m40,
    -- Adversary_Sends_as_Client
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("tls_session_id", 67)],
        messages := [("message", m40)],
        publicNames := [("Agent", "$Client"), ("Server", "$IdP")] },
    observe sourceTheory m42,
    send sourceTheory m42,
    fresh sourceTheory 252,
    -- IdP_Client_Authentication
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
        fresh := [("auth_session", 220), ("clientID", 229), ("clientSecret", 241), ("client_ID_TLS_C_IdP", 67), ("id_authnrequest", 114), ("messageHandle", 252)],
        publicNames := [("IdP", "$IdP"), ("SP", "$SP"), ("url", "$url")] },
    observe sourceTheory m48,
    send sourceTheory m48,
    fresh sourceTheory 258,
    -- Adversary_Register_Client_at_IdP
    GroundBindings.protocolStep sourceTheory 6 (by decide) {
        fresh := [("clientID", 229), ("clientSecret", 258)],
        publicNames := [("C", "$C.1"), ("IdP", "$IdP")] },
    -- Adversary_Receives_as_Client
    GroundBindings.protocolStep sourceTheory 14 (by decide) {
        fresh := [("tls_session_id", 67)],
        messages := [("message", m47)] },
    publicName sourceTheory "Artifact",
    observe sourceTheory m47,
    construct sourceTheory "fst" [m47] (by decide +kernel),
    construct sourceTheory "snd" [m46] (by decide +kernel),
    construct sourceTheory "snd" [m45] (by decide +kernel),
    publicName sourceTheory "$url.1",
    construct sourceTheory "pair" [m46, m49] (by decide +kernel),
    send sourceTheory m50,
    -- Adversary_Sends_as_Client
    GroundBindings.protocolStep sourceTheory 13 (by decide) {
        fresh := [("tls_session_id", 151)],
        messages := [("message", m50)],
        publicNames := [("Agent", "$Client.2"), ("Server", "$SP")] },
    observe sourceTheory m52,
    send sourceTheory m52,
    -- SP_Resource_Request_With_Artifact
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
        fresh := [("client_ID_TLS_C_SP", 151), ("client_ID_TLS_SP_IdP", 155), ("id_artifactresolve", 37), ("id_authnrequest", 41), ("ltkSP", 141), ("messageHandle", 252)],
        publicNames := [("IdP", "$IdP"), ("SP", "$SP"), ("url", "$url.1")] },
    observe sourceTheory m61,
    send sourceTheory m61,
    fresh sourceTheory 276,
    -- IdP_Artifact_Resolution
    GroundBindings.protocolStep sourceTheory 23 (by decide) {
        fresh := [("assertion_secret", 276), ("clientID", 229), ("clientSecret", 258), ("client_ID_TLS_SP_IdP", 155), ("id_artifactresolve", 37), ("id_assertion", 133), ("id_authnrequest", 114), ("id_response", 137), ("ltkIdP", 14), ("ltkSP", 141), ("messageHandle", 252)],
        publicNames := [("C", "$C"), ("IdP", "$IdP"), ("SP", "$SP")] } ]

private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sourceTheory.sig.equations
private def observed (name : String) (xs : List (MsgE FV PV sourceTheory.sig.equations)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name, false, xs⟩ q

private theorem possibilities_Client_Starts_TLS {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Client_Starts_TLS" xs q) :
    (q = 30 ∧ xs = [cls m62.term, cls m8.term, cls m41.term]) ∨
    (q = 60 ∧ xs = [cls m63.term, cls m5.term, cls m51.term]) ∨
    (q = 62 ∧ xs = [cls m5.term, cls m8.term, cls m53.term]) ∨
    (q = 70 ∧ xs = [cls m64.term, cls m5.term, cls m20.term]) ∨
    (q = 72 ∧ xs = [cls m65.term, cls m5.term, cls m6.term]) ∨
    (q = 106 ∧ xs = [cls m66.term, cls m8.term, cls m25.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(30, [m62.term, m8.term, m41.term]), (60, [m63.term, m5.term, m51.term]), (62, [m5.term, m8.term, m53.term]), (70, [m64.term, m5.term, m20.term]), (72, [m65.term, m5.term, m6.term]), (106, [m66.term, m8.term, m25.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))

private theorem possibilities_Compromise_Agent {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Compromise_Agent" xs q) :
    (q = 17 ∧ xs = [cls m62.term]) ∨
    (q = 38 ∧ xs = [cls m63.term]) ∨
    (q = 39 ∧ xs = [cls m66.term]) ∨
    (q = 44 ∧ xs = [cls m65.term]) ∨
    (q = 51 ∧ xs = [cls m64.term]) ∨
    (q = 118 ∧ xs = [cls m67.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(17, [m62.term]), (38, [m63.term]), (39, [m66.term]), (44, [m65.term]), (51, [m64.term]), (118, [m67.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩)))))

private theorem possibilities_IdP_Params {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "IdP_Params" xs q) :
    (q = 159 ∧ xs = [cls m8.term, cls m5.term, cls m33.term, cls m10.term, cls m44.term, cls m55.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(159, [m8.term, m5.term, m33.term, m10.term, m44.term, m55.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem possibilities_Initialize_Agent {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Initialize_Agent" xs q) :
    (q = 10 ∧ xs = [cls m62.term]) ∨
    (q = 13 ∧ xs = [cls m8.term]) ∨
    (q = 16 ∧ xs = [cls m66.term]) ∨
    (q = 24 ∧ xs = [cls m68.term]) ∨
    (q = 28 ∧ xs = [cls m63.term]) ∨
    (q = 33 ∧ xs = [cls m69.term]) ∨
    (q = 37 ∧ xs = [cls m64.term]) ∨
    (q = 43 ∧ xs = [cls m65.term]) ∨
    (q = 49 ∧ xs = [cls m70.term]) ∨
    (q = 58 ∧ xs = [cls m5.term]) ∨
    (q = 117 ∧ xs = [cls m67.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(10, [m62.term]), (13, [m8.term]), (16, [m66.term]), (24, [m68.term]), (28, [m63.term]), (33, [m69.term]), (37, [m64.term]), (43, [m65.term]), (49, [m70.term]), (58, [m5.term]), (117, [m67.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hq, ha.symm⟩
  · exact Or.inr (Or.inl ⟨hq, ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, ha.symm⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, ha.symm⟩))))))))))

private theorem possibilities_SP_Resource_Request_With_Artifact {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "SP_Resource_Request_With_Artifact" xs q) :
    (q = 155 ∧ xs = [cls m5.term, cls m8.term, cls m71.term, cls m44.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(155, [m5.term, m8.term, m71.term, m44.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem rowsA_Client_Starts_TLS {q : Rat} {a0 a1 a2 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Client_Starts_TLS" [a0, a1, a2] q) :
    (q = 30 ∧ a0 = cls m62.term ∧ a1 = cls m8.term ∧ a2 = cls m41.term) ∨
    (q = 60 ∧ a0 = cls m63.term ∧ a1 = cls m5.term ∧ a2 = cls m51.term) ∨
    (q = 62 ∧ a0 = cls m5.term ∧ a1 = cls m8.term ∧ a2 = cls m53.term) ∨
    (q = 70 ∧ a0 = cls m64.term ∧ a1 = cls m5.term ∧ a2 = cls m20.term) ∨
    (q = 72 ∧ a0 = cls m65.term ∧ a1 = cls m5.term ∧ a2 = cls m6.term) ∨
    (q = 106 ∧ a0 = cls m66.term ∧ a1 = cls m8.term ∧ a2 = cls m25.term) := by
  rcases possibilities_Client_Starts_TLS h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inl ⟨hq, e0, e1, e2⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inl ⟨hq, e0, e1, e2⟩)
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0, e1, e2⟩))
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1, e2⟩)))
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0, e1, e2⟩))))
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0, e1, e2⟩)))))

private theorem rowsA_Compromise_Agent {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Compromise_Agent" [a0] q) :
    (q = 17 ∧ a0 = cls m62.term) ∨
    (q = 38 ∧ a0 = cls m63.term) ∨
    (q = 39 ∧ a0 = cls m66.term) ∨
    (q = 44 ∧ a0 = cls m65.term) ∨
    (q = 51 ∧ a0 = cls m64.term) ∨
    (q = 118 ∧ a0 = cls m67.term) := by
  rcases possibilities_Compromise_Agent h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; exact Or.inl ⟨hq, e0⟩
  · injection hx with e0 hx; exact Or.inr (Or.inl ⟨hq, e0⟩)
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0⟩)))))

private theorem rowsA_Initialize_Agent {q : Rat} {a0 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "Initialize_Agent" [a0] q) :
    (q = 10 ∧ a0 = cls m62.term) ∨
    (q = 13 ∧ a0 = cls m8.term) ∨
    (q = 16 ∧ a0 = cls m66.term) ∨
    (q = 24 ∧ a0 = cls m68.term) ∨
    (q = 28 ∧ a0 = cls m63.term) ∨
    (q = 33 ∧ a0 = cls m69.term) ∨
    (q = 37 ∧ a0 = cls m64.term) ∨
    (q = 43 ∧ a0 = cls m65.term) ∨
    (q = 49 ∧ a0 = cls m70.term) ∨
    (q = 58 ∧ a0 = cls m5.term) ∨
    (q = 117 ∧ a0 = cls m67.term) := by
  rcases possibilities_Initialize_Agent h with ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩ | ⟨hq, hx⟩
  · injection hx with e0 hx; exact Or.inl ⟨hq, e0⟩
  · injection hx with e0 hx; exact Or.inr (Or.inl ⟨hq, e0⟩)
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, e0⟩)))))))))
  · injection hx with e0 hx; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hq, e0⟩))))))))))

private theorem rowsA_SP_Resource_Request_With_Artifact {q : Rat} {a0 a1 a2 a3 : MsgE FV PV sourceTheory.sig.equations}
    (h : observed "SP_Resource_Request_With_Artifact" [a0, a1, a2, a3] q) :
    (q = 155 ∧ a0 = cls m5.term ∧ a1 = cls m8.term ∧ a2 = cls m71.term ∧ a3 = cls m44.term) := by
  rcases possibilities_SP_Resource_Request_With_Artifact h with ⟨hq, hx⟩
  · injection hx with e0 hx; injection hx with e1 hx; injection hx with e2 hx; injection hx with e3 hx; exact ⟨hq, e0, e1, e2, e3⟩

private theorem law_Agent_Initializes_Once : Models sourceTheory.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_SPIdP.Agent_Initializes_Once.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (time_i : Rat), (∀ (time_j : Rat), (((observed "Initialize_Agent" [cls msg_A] time_i) ∧ (observed "Initialize_Agent" [cls msg_A] time_j)) → (time_i = time_j)))))
  intro x_0 _ t_1 t_2
  rintro ⟨h_3, h_4⟩
  rcases rowsA_Initialize_Agent h_3 with ⟨rfl, e_5⟩ | ⟨rfl, e_17⟩ | ⟨rfl, e_29⟩ | ⟨rfl, e_41⟩ | ⟨rfl, e_53⟩ | ⟨rfl, e_65⟩ | ⟨rfl, e_77⟩ | ⟨rfl, e_89⟩ | ⟨rfl, e_101⟩ | ⟨rfl, e_113⟩ | ⟨rfl, e_125⟩
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_6⟩ | ⟨rfl, e_7⟩ | ⟨rfl, e_8⟩ | ⟨rfl, e_9⟩ | ⟨rfl, e_10⟩ | ⟨rfl, e_11⟩ | ⟨rfl, e_12⟩ | ⟨rfl, e_13⟩ | ⟨rfl, e_14⟩ | ⟨rfl, e_15⟩ | ⟨rfl, e_16⟩
    · decide
    · exact absurd (e_5.symm.trans e_7) (distinctMessages m62.term m8.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_8) (distinctMessages m62.term m66.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_9) (distinctMessages m62.term m68.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_10) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_11) (distinctMessages m62.term m69.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_12) (distinctMessages m62.term m64.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_13) (distinctMessages m62.term m65.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_14) (distinctMessages m62.term m70.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_15) (distinctMessages m62.term m5.term (by decide +kernel))
    · exact absurd (e_5.symm.trans e_16) (distinctMessages m62.term m67.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_18⟩ | ⟨rfl, e_19⟩ | ⟨rfl, e_20⟩ | ⟨rfl, e_21⟩ | ⟨rfl, e_22⟩ | ⟨rfl, e_23⟩ | ⟨rfl, e_24⟩ | ⟨rfl, e_25⟩ | ⟨rfl, e_26⟩ | ⟨rfl, e_27⟩ | ⟨rfl, e_28⟩
    · exact absurd (e_17.symm.trans e_18) (distinctMessages m8.term m62.term (by decide +kernel))
    · decide
    · exact absurd (e_17.symm.trans e_20) (distinctMessages m8.term m66.term (by decide +kernel))
    · exact absurd (e_17.symm.trans e_21) (distinctMessages m8.term m68.term (by decide +kernel))
    · exact absurd (e_17.symm.trans e_22) (distinctMessages m8.term m63.term (by decide +kernel))
    · exact absurd (e_17.symm.trans e_23) (distinctMessages m8.term m69.term (by decide +kernel))
    · exact absurd (e_17.symm.trans e_24) (distinctMessages m8.term m64.term (by decide +kernel))
    · exact absurd (e_17.symm.trans e_25) (distinctMessages m8.term m65.term (by decide +kernel))
    · exact absurd (e_17.symm.trans e_26) (distinctMessages m8.term m70.term (by decide +kernel))
    · exact absurd (e_17.symm.trans e_27) (distinctMessages m8.term m5.term (by decide +kernel))
    · exact absurd (e_17.symm.trans e_28) (distinctMessages m8.term m67.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_30⟩ | ⟨rfl, e_31⟩ | ⟨rfl, e_32⟩ | ⟨rfl, e_33⟩ | ⟨rfl, e_34⟩ | ⟨rfl, e_35⟩ | ⟨rfl, e_36⟩ | ⟨rfl, e_37⟩ | ⟨rfl, e_38⟩ | ⟨rfl, e_39⟩ | ⟨rfl, e_40⟩
    · exact absurd (e_29.symm.trans e_30) (distinctMessages m66.term m62.term (by decide +kernel))
    · exact absurd (e_29.symm.trans e_31) (distinctMessages m66.term m8.term (by decide +kernel))
    · decide
    · exact absurd (e_29.symm.trans e_33) (distinctMessages m66.term m68.term (by decide +kernel))
    · exact absurd (e_29.symm.trans e_34) (distinctMessages m66.term m63.term (by decide +kernel))
    · exact absurd (e_29.symm.trans e_35) (distinctMessages m66.term m69.term (by decide +kernel))
    · exact absurd (e_29.symm.trans e_36) (distinctMessages m66.term m64.term (by decide +kernel))
    · exact absurd (e_29.symm.trans e_37) (distinctMessages m66.term m65.term (by decide +kernel))
    · exact absurd (e_29.symm.trans e_38) (distinctMessages m66.term m70.term (by decide +kernel))
    · exact absurd (e_29.symm.trans e_39) (distinctMessages m66.term m5.term (by decide +kernel))
    · exact absurd (e_29.symm.trans e_40) (distinctMessages m66.term m67.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_42⟩ | ⟨rfl, e_43⟩ | ⟨rfl, e_44⟩ | ⟨rfl, e_45⟩ | ⟨rfl, e_46⟩ | ⟨rfl, e_47⟩ | ⟨rfl, e_48⟩ | ⟨rfl, e_49⟩ | ⟨rfl, e_50⟩ | ⟨rfl, e_51⟩ | ⟨rfl, e_52⟩
    · exact absurd (e_41.symm.trans e_42) (distinctMessages m68.term m62.term (by decide +kernel))
    · exact absurd (e_41.symm.trans e_43) (distinctMessages m68.term m8.term (by decide +kernel))
    · exact absurd (e_41.symm.trans e_44) (distinctMessages m68.term m66.term (by decide +kernel))
    · decide
    · exact absurd (e_41.symm.trans e_46) (distinctMessages m68.term m63.term (by decide +kernel))
    · exact absurd (e_41.symm.trans e_47) (distinctMessages m68.term m69.term (by decide +kernel))
    · exact absurd (e_41.symm.trans e_48) (distinctMessages m68.term m64.term (by decide +kernel))
    · exact absurd (e_41.symm.trans e_49) (distinctMessages m68.term m65.term (by decide +kernel))
    · exact absurd (e_41.symm.trans e_50) (distinctMessages m68.term m70.term (by decide +kernel))
    · exact absurd (e_41.symm.trans e_51) (distinctMessages m68.term m5.term (by decide +kernel))
    · exact absurd (e_41.symm.trans e_52) (distinctMessages m68.term m67.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_54⟩ | ⟨rfl, e_55⟩ | ⟨rfl, e_56⟩ | ⟨rfl, e_57⟩ | ⟨rfl, e_58⟩ | ⟨rfl, e_59⟩ | ⟨rfl, e_60⟩ | ⟨rfl, e_61⟩ | ⟨rfl, e_62⟩ | ⟨rfl, e_63⟩ | ⟨rfl, e_64⟩
    · exact absurd (e_53.symm.trans e_54) (distinctMessages m63.term m62.term (by decide +kernel))
    · exact absurd (e_53.symm.trans e_55) (distinctMessages m63.term m8.term (by decide +kernel))
    · exact absurd (e_53.symm.trans e_56) (distinctMessages m63.term m66.term (by decide +kernel))
    · exact absurd (e_53.symm.trans e_57) (distinctMessages m63.term m68.term (by decide +kernel))
    · decide
    · exact absurd (e_53.symm.trans e_59) (distinctMessages m63.term m69.term (by decide +kernel))
    · exact absurd (e_53.symm.trans e_60) (distinctMessages m63.term m64.term (by decide +kernel))
    · exact absurd (e_53.symm.trans e_61) (distinctMessages m63.term m65.term (by decide +kernel))
    · exact absurd (e_53.symm.trans e_62) (distinctMessages m63.term m70.term (by decide +kernel))
    · exact absurd (e_53.symm.trans e_63) (distinctMessages m63.term m5.term (by decide +kernel))
    · exact absurd (e_53.symm.trans e_64) (distinctMessages m63.term m67.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_66⟩ | ⟨rfl, e_67⟩ | ⟨rfl, e_68⟩ | ⟨rfl, e_69⟩ | ⟨rfl, e_70⟩ | ⟨rfl, e_71⟩ | ⟨rfl, e_72⟩ | ⟨rfl, e_73⟩ | ⟨rfl, e_74⟩ | ⟨rfl, e_75⟩ | ⟨rfl, e_76⟩
    · exact absurd (e_65.symm.trans e_66) (distinctMessages m69.term m62.term (by decide +kernel))
    · exact absurd (e_65.symm.trans e_67) (distinctMessages m69.term m8.term (by decide +kernel))
    · exact absurd (e_65.symm.trans e_68) (distinctMessages m69.term m66.term (by decide +kernel))
    · exact absurd (e_65.symm.trans e_69) (distinctMessages m69.term m68.term (by decide +kernel))
    · exact absurd (e_65.symm.trans e_70) (distinctMessages m69.term m63.term (by decide +kernel))
    · decide
    · exact absurd (e_65.symm.trans e_72) (distinctMessages m69.term m64.term (by decide +kernel))
    · exact absurd (e_65.symm.trans e_73) (distinctMessages m69.term m65.term (by decide +kernel))
    · exact absurd (e_65.symm.trans e_74) (distinctMessages m69.term m70.term (by decide +kernel))
    · exact absurd (e_65.symm.trans e_75) (distinctMessages m69.term m5.term (by decide +kernel))
    · exact absurd (e_65.symm.trans e_76) (distinctMessages m69.term m67.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_78⟩ | ⟨rfl, e_79⟩ | ⟨rfl, e_80⟩ | ⟨rfl, e_81⟩ | ⟨rfl, e_82⟩ | ⟨rfl, e_83⟩ | ⟨rfl, e_84⟩ | ⟨rfl, e_85⟩ | ⟨rfl, e_86⟩ | ⟨rfl, e_87⟩ | ⟨rfl, e_88⟩
    · exact absurd (e_77.symm.trans e_78) (distinctMessages m64.term m62.term (by decide +kernel))
    · exact absurd (e_77.symm.trans e_79) (distinctMessages m64.term m8.term (by decide +kernel))
    · exact absurd (e_77.symm.trans e_80) (distinctMessages m64.term m66.term (by decide +kernel))
    · exact absurd (e_77.symm.trans e_81) (distinctMessages m64.term m68.term (by decide +kernel))
    · exact absurd (e_77.symm.trans e_82) (distinctMessages m64.term m63.term (by decide +kernel))
    · exact absurd (e_77.symm.trans e_83) (distinctMessages m64.term m69.term (by decide +kernel))
    · decide
    · exact absurd (e_77.symm.trans e_85) (distinctMessages m64.term m65.term (by decide +kernel))
    · exact absurd (e_77.symm.trans e_86) (distinctMessages m64.term m70.term (by decide +kernel))
    · exact absurd (e_77.symm.trans e_87) (distinctMessages m64.term m5.term (by decide +kernel))
    · exact absurd (e_77.symm.trans e_88) (distinctMessages m64.term m67.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_90⟩ | ⟨rfl, e_91⟩ | ⟨rfl, e_92⟩ | ⟨rfl, e_93⟩ | ⟨rfl, e_94⟩ | ⟨rfl, e_95⟩ | ⟨rfl, e_96⟩ | ⟨rfl, e_97⟩ | ⟨rfl, e_98⟩ | ⟨rfl, e_99⟩ | ⟨rfl, e_100⟩
    · exact absurd (e_89.symm.trans e_90) (distinctMessages m65.term m62.term (by decide +kernel))
    · exact absurd (e_89.symm.trans e_91) (distinctMessages m65.term m8.term (by decide +kernel))
    · exact absurd (e_89.symm.trans e_92) (distinctMessages m65.term m66.term (by decide +kernel))
    · exact absurd (e_89.symm.trans e_93) (distinctMessages m65.term m68.term (by decide +kernel))
    · exact absurd (e_89.symm.trans e_94) (distinctMessages m65.term m63.term (by decide +kernel))
    · exact absurd (e_89.symm.trans e_95) (distinctMessages m65.term m69.term (by decide +kernel))
    · exact absurd (e_89.symm.trans e_96) (distinctMessages m65.term m64.term (by decide +kernel))
    · decide
    · exact absurd (e_89.symm.trans e_98) (distinctMessages m65.term m70.term (by decide +kernel))
    · exact absurd (e_89.symm.trans e_99) (distinctMessages m65.term m5.term (by decide +kernel))
    · exact absurd (e_89.symm.trans e_100) (distinctMessages m65.term m67.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_102⟩ | ⟨rfl, e_103⟩ | ⟨rfl, e_104⟩ | ⟨rfl, e_105⟩ | ⟨rfl, e_106⟩ | ⟨rfl, e_107⟩ | ⟨rfl, e_108⟩ | ⟨rfl, e_109⟩ | ⟨rfl, e_110⟩ | ⟨rfl, e_111⟩ | ⟨rfl, e_112⟩
    · exact absurd (e_101.symm.trans e_102) (distinctMessages m70.term m62.term (by decide +kernel))
    · exact absurd (e_101.symm.trans e_103) (distinctMessages m70.term m8.term (by decide +kernel))
    · exact absurd (e_101.symm.trans e_104) (distinctMessages m70.term m66.term (by decide +kernel))
    · exact absurd (e_101.symm.trans e_105) (distinctMessages m70.term m68.term (by decide +kernel))
    · exact absurd (e_101.symm.trans e_106) (distinctMessages m70.term m63.term (by decide +kernel))
    · exact absurd (e_101.symm.trans e_107) (distinctMessages m70.term m69.term (by decide +kernel))
    · exact absurd (e_101.symm.trans e_108) (distinctMessages m70.term m64.term (by decide +kernel))
    · exact absurd (e_101.symm.trans e_109) (distinctMessages m70.term m65.term (by decide +kernel))
    · decide
    · exact absurd (e_101.symm.trans e_111) (distinctMessages m70.term m5.term (by decide +kernel))
    · exact absurd (e_101.symm.trans e_112) (distinctMessages m70.term m67.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_114⟩ | ⟨rfl, e_115⟩ | ⟨rfl, e_116⟩ | ⟨rfl, e_117⟩ | ⟨rfl, e_118⟩ | ⟨rfl, e_119⟩ | ⟨rfl, e_120⟩ | ⟨rfl, e_121⟩ | ⟨rfl, e_122⟩ | ⟨rfl, e_123⟩ | ⟨rfl, e_124⟩
    · exact absurd (e_113.symm.trans e_114) (distinctMessages m5.term m62.term (by decide +kernel))
    · exact absurd (e_113.symm.trans e_115) (distinctMessages m5.term m8.term (by decide +kernel))
    · exact absurd (e_113.symm.trans e_116) (distinctMessages m5.term m66.term (by decide +kernel))
    · exact absurd (e_113.symm.trans e_117) (distinctMessages m5.term m68.term (by decide +kernel))
    · exact absurd (e_113.symm.trans e_118) (distinctMessages m5.term m63.term (by decide +kernel))
    · exact absurd (e_113.symm.trans e_119) (distinctMessages m5.term m69.term (by decide +kernel))
    · exact absurd (e_113.symm.trans e_120) (distinctMessages m5.term m64.term (by decide +kernel))
    · exact absurd (e_113.symm.trans e_121) (distinctMessages m5.term m65.term (by decide +kernel))
    · exact absurd (e_113.symm.trans e_122) (distinctMessages m5.term m70.term (by decide +kernel))
    · decide
    · exact absurd (e_113.symm.trans e_124) (distinctMessages m5.term m67.term (by decide +kernel))
  · rcases rowsA_Initialize_Agent h_4 with ⟨rfl, e_126⟩ | ⟨rfl, e_127⟩ | ⟨rfl, e_128⟩ | ⟨rfl, e_129⟩ | ⟨rfl, e_130⟩ | ⟨rfl, e_131⟩ | ⟨rfl, e_132⟩ | ⟨rfl, e_133⟩ | ⟨rfl, e_134⟩ | ⟨rfl, e_135⟩ | ⟨rfl, e_136⟩
    · exact absurd (e_125.symm.trans e_126) (distinctMessages m67.term m62.term (by decide +kernel))
    · exact absurd (e_125.symm.trans e_127) (distinctMessages m67.term m8.term (by decide +kernel))
    · exact absurd (e_125.symm.trans e_128) (distinctMessages m67.term m66.term (by decide +kernel))
    · exact absurd (e_125.symm.trans e_129) (distinctMessages m67.term m68.term (by decide +kernel))
    · exact absurd (e_125.symm.trans e_130) (distinctMessages m67.term m63.term (by decide +kernel))
    · exact absurd (e_125.symm.trans e_131) (distinctMessages m67.term m69.term (by decide +kernel))
    · exact absurd (e_125.symm.trans e_132) (distinctMessages m67.term m64.term (by decide +kernel))
    · exact absurd (e_125.symm.trans e_133) (distinctMessages m67.term m65.term (by decide +kernel))
    · exact absurd (e_125.symm.trans e_134) (distinctMessages m67.term m70.term (by decide +kernel))
    · exact absurd (e_125.symm.trans e_135) (distinctMessages m67.term m5.term (by decide +kernel))
    · decide

private theorem law_No_Corrupt_to_Corrupt_TLS : Models sourceTheory.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_SPIdP.No_Corrupt_to_Corrupt_TLS.deep := by
  intro θ _
  change (∀ (msg_C : Message), InDomain sourceTheory.sig .msg msg_C → (∀ (msg_S : Message), InDomain sourceTheory.sig .msg msg_S → (∀ (msg_id : Message), InDomain sourceTheory.sig .msg msg_id → (∀ (time_i : Rat), (∀ (time_j : Rat), (∀ (time_k : Rat), ((((observed "Client_Starts_TLS" [cls msg_C, cls msg_S, cls msg_id] time_i) ∧ (observed "Compromise_Agent" [cls msg_C] time_j)) ∧ (observed "Compromise_Agent" [cls msg_S] time_k)) → False)))))))
  intro x_137 _ x_138 _ x_139 _ t_140 t_141 t_142
  rintro ⟨⟨h_143, h_144⟩, h_145⟩
  rcases rowsA_Client_Starts_TLS h_143 with ⟨rfl, e_146, e_147, e_148⟩ | ⟨rfl, e_161, e_162, e_163⟩ | ⟨rfl, e_176, e_177, e_178⟩ | ⟨rfl, e_185, e_186, e_187⟩ | ⟨rfl, e_200, e_201, e_202⟩ | ⟨rfl, e_215, e_216, e_217⟩
  · rcases rowsA_Compromise_Agent h_144 with ⟨rfl, e_149⟩ | ⟨rfl, e_156⟩ | ⟨rfl, e_157⟩ | ⟨rfl, e_158⟩ | ⟨rfl, e_159⟩ | ⟨rfl, e_160⟩
    · rcases rowsA_Compromise_Agent h_145 with ⟨rfl, e_150⟩ | ⟨rfl, e_151⟩ | ⟨rfl, e_152⟩ | ⟨rfl, e_153⟩ | ⟨rfl, e_154⟩ | ⟨rfl, e_155⟩
      · exact absurd (e_147.symm.trans e_150) (distinctMessages m8.term m62.term (by decide +kernel))
      · exact absurd (e_147.symm.trans e_151) (distinctMessages m8.term m63.term (by decide +kernel))
      · exact absurd (e_147.symm.trans e_152) (distinctMessages m8.term m66.term (by decide +kernel))
      · exact absurd (e_147.symm.trans e_153) (distinctMessages m8.term m65.term (by decide +kernel))
      · exact absurd (e_147.symm.trans e_154) (distinctMessages m8.term m64.term (by decide +kernel))
      · exact absurd (e_147.symm.trans e_155) (distinctMessages m8.term m67.term (by decide +kernel))
    · exact absurd (e_146.symm.trans e_156) (distinctMessages m62.term m63.term (by decide +kernel))
    · exact absurd (e_146.symm.trans e_157) (distinctMessages m62.term m66.term (by decide +kernel))
    · exact absurd (e_146.symm.trans e_158) (distinctMessages m62.term m65.term (by decide +kernel))
    · exact absurd (e_146.symm.trans e_159) (distinctMessages m62.term m64.term (by decide +kernel))
    · exact absurd (e_146.symm.trans e_160) (distinctMessages m62.term m67.term (by decide +kernel))
  · rcases rowsA_Compromise_Agent h_144 with ⟨rfl, e_164⟩ | ⟨rfl, e_165⟩ | ⟨rfl, e_172⟩ | ⟨rfl, e_173⟩ | ⟨rfl, e_174⟩ | ⟨rfl, e_175⟩
    · exact absurd (e_161.symm.trans e_164) (distinctMessages m63.term m62.term (by decide +kernel))
    · rcases rowsA_Compromise_Agent h_145 with ⟨rfl, e_166⟩ | ⟨rfl, e_167⟩ | ⟨rfl, e_168⟩ | ⟨rfl, e_169⟩ | ⟨rfl, e_170⟩ | ⟨rfl, e_171⟩
      · exact absurd (e_162.symm.trans e_166) (distinctMessages m5.term m62.term (by decide +kernel))
      · exact absurd (e_162.symm.trans e_167) (distinctMessages m5.term m63.term (by decide +kernel))
      · exact absurd (e_162.symm.trans e_168) (distinctMessages m5.term m66.term (by decide +kernel))
      · exact absurd (e_162.symm.trans e_169) (distinctMessages m5.term m65.term (by decide +kernel))
      · exact absurd (e_162.symm.trans e_170) (distinctMessages m5.term m64.term (by decide +kernel))
      · exact absurd (e_162.symm.trans e_171) (distinctMessages m5.term m67.term (by decide +kernel))
    · exact absurd (e_161.symm.trans e_172) (distinctMessages m63.term m66.term (by decide +kernel))
    · exact absurd (e_161.symm.trans e_173) (distinctMessages m63.term m65.term (by decide +kernel))
    · exact absurd (e_161.symm.trans e_174) (distinctMessages m63.term m64.term (by decide +kernel))
    · exact absurd (e_161.symm.trans e_175) (distinctMessages m63.term m67.term (by decide +kernel))
  · rcases rowsA_Compromise_Agent h_144 with ⟨rfl, e_179⟩ | ⟨rfl, e_180⟩ | ⟨rfl, e_181⟩ | ⟨rfl, e_182⟩ | ⟨rfl, e_183⟩ | ⟨rfl, e_184⟩
    · exact absurd (e_176.symm.trans e_179) (distinctMessages m5.term m62.term (by decide +kernel))
    · exact absurd (e_176.symm.trans e_180) (distinctMessages m5.term m63.term (by decide +kernel))
    · exact absurd (e_176.symm.trans e_181) (distinctMessages m5.term m66.term (by decide +kernel))
    · exact absurd (e_176.symm.trans e_182) (distinctMessages m5.term m65.term (by decide +kernel))
    · exact absurd (e_176.symm.trans e_183) (distinctMessages m5.term m64.term (by decide +kernel))
    · exact absurd (e_176.symm.trans e_184) (distinctMessages m5.term m67.term (by decide +kernel))
  · rcases rowsA_Compromise_Agent h_144 with ⟨rfl, e_188⟩ | ⟨rfl, e_189⟩ | ⟨rfl, e_190⟩ | ⟨rfl, e_191⟩ | ⟨rfl, e_192⟩ | ⟨rfl, e_199⟩
    · exact absurd (e_185.symm.trans e_188) (distinctMessages m64.term m62.term (by decide +kernel))
    · exact absurd (e_185.symm.trans e_189) (distinctMessages m64.term m63.term (by decide +kernel))
    · exact absurd (e_185.symm.trans e_190) (distinctMessages m64.term m66.term (by decide +kernel))
    · exact absurd (e_185.symm.trans e_191) (distinctMessages m64.term m65.term (by decide +kernel))
    · rcases rowsA_Compromise_Agent h_145 with ⟨rfl, e_193⟩ | ⟨rfl, e_194⟩ | ⟨rfl, e_195⟩ | ⟨rfl, e_196⟩ | ⟨rfl, e_197⟩ | ⟨rfl, e_198⟩
      · exact absurd (e_186.symm.trans e_193) (distinctMessages m5.term m62.term (by decide +kernel))
      · exact absurd (e_186.symm.trans e_194) (distinctMessages m5.term m63.term (by decide +kernel))
      · exact absurd (e_186.symm.trans e_195) (distinctMessages m5.term m66.term (by decide +kernel))
      · exact absurd (e_186.symm.trans e_196) (distinctMessages m5.term m65.term (by decide +kernel))
      · exact absurd (e_186.symm.trans e_197) (distinctMessages m5.term m64.term (by decide +kernel))
      · exact absurd (e_186.symm.trans e_198) (distinctMessages m5.term m67.term (by decide +kernel))
    · exact absurd (e_185.symm.trans e_199) (distinctMessages m64.term m67.term (by decide +kernel))
  · rcases rowsA_Compromise_Agent h_144 with ⟨rfl, e_203⟩ | ⟨rfl, e_204⟩ | ⟨rfl, e_205⟩ | ⟨rfl, e_206⟩ | ⟨rfl, e_213⟩ | ⟨rfl, e_214⟩
    · exact absurd (e_200.symm.trans e_203) (distinctMessages m65.term m62.term (by decide +kernel))
    · exact absurd (e_200.symm.trans e_204) (distinctMessages m65.term m63.term (by decide +kernel))
    · exact absurd (e_200.symm.trans e_205) (distinctMessages m65.term m66.term (by decide +kernel))
    · rcases rowsA_Compromise_Agent h_145 with ⟨rfl, e_207⟩ | ⟨rfl, e_208⟩ | ⟨rfl, e_209⟩ | ⟨rfl, e_210⟩ | ⟨rfl, e_211⟩ | ⟨rfl, e_212⟩
      · exact absurd (e_201.symm.trans e_207) (distinctMessages m5.term m62.term (by decide +kernel))
      · exact absurd (e_201.symm.trans e_208) (distinctMessages m5.term m63.term (by decide +kernel))
      · exact absurd (e_201.symm.trans e_209) (distinctMessages m5.term m66.term (by decide +kernel))
      · exact absurd (e_201.symm.trans e_210) (distinctMessages m5.term m65.term (by decide +kernel))
      · exact absurd (e_201.symm.trans e_211) (distinctMessages m5.term m64.term (by decide +kernel))
      · exact absurd (e_201.symm.trans e_212) (distinctMessages m5.term m67.term (by decide +kernel))
    · exact absurd (e_200.symm.trans e_213) (distinctMessages m65.term m64.term (by decide +kernel))
    · exact absurd (e_200.symm.trans e_214) (distinctMessages m65.term m67.term (by decide +kernel))
  · rcases rowsA_Compromise_Agent h_144 with ⟨rfl, e_218⟩ | ⟨rfl, e_219⟩ | ⟨rfl, e_220⟩ | ⟨rfl, e_227⟩ | ⟨rfl, e_228⟩ | ⟨rfl, e_229⟩
    · exact absurd (e_215.symm.trans e_218) (distinctMessages m66.term m62.term (by decide +kernel))
    · exact absurd (e_215.symm.trans e_219) (distinctMessages m66.term m63.term (by decide +kernel))
    · rcases rowsA_Compromise_Agent h_145 with ⟨rfl, e_221⟩ | ⟨rfl, e_222⟩ | ⟨rfl, e_223⟩ | ⟨rfl, e_224⟩ | ⟨rfl, e_225⟩ | ⟨rfl, e_226⟩
      · exact absurd (e_216.symm.trans e_221) (distinctMessages m8.term m62.term (by decide +kernel))
      · exact absurd (e_216.symm.trans e_222) (distinctMessages m8.term m63.term (by decide +kernel))
      · exact absurd (e_216.symm.trans e_223) (distinctMessages m8.term m66.term (by decide +kernel))
      · exact absurd (e_216.symm.trans e_224) (distinctMessages m8.term m65.term (by decide +kernel))
      · exact absurd (e_216.symm.trans e_225) (distinctMessages m8.term m64.term (by decide +kernel))
      · exact absurd (e_216.symm.trans e_226) (distinctMessages m8.term m67.term (by decide +kernel))
    · exact absurd (e_215.symm.trans e_227) (distinctMessages m66.term m65.term (by decide +kernel))
    · exact absurd (e_215.symm.trans e_228) (distinctMessages m66.term m64.term (by decide +kernel))
    · exact absurd (e_215.symm.trans e_229) (distinctMessages m66.term m67.term (by decide +kernel))

private theorem law_No_Client_Sessions : Models sourceTheory.sig (actionsTrace witness) SAML_signed_norelaystate_weakid_SPIdP.No_Client_Sessions.deep := by
  intro θ _
  change (∀ (msg_A : Message), InDomain sourceTheory.sig .msg msg_A → (∀ (time_i : Rat), ((observed "Start_Client" [cls msg_A] time_i) → False)))
  intro x_230 _ t_231
  rintro h_232
  exact (absent (steps := witness) (f := _) (by rfl) h_232).elim

private theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨scenarioTraceWith rep witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [SAML_signed_norelaystate_weakid_SPIdP.Agent_Initializes_Once.deep, SAML_signed_norelaystate_weakid_SPIdP.No_Corrupt_to_Corrupt_TLS.deep, SAML_signed_norelaystate_weakid_SPIdP.No_Client_Sessions.deep] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact law_Agent_Initializes_Once
  · exact law_No_Corrupt_to_Corrupt_TLS
  · exact law_No_Client_Sessions

theorem refutation : ¬ SAML_signed_norelaystate_weakid_SPIdP.sec_IdP_SP_Injective_Agreement := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have claimed := claim (actionsTrace witness) admissible θ b.sorted
  change (∀ (msg_I : Message), InDomain sourceTheory.sig .msg msg_I → (∀ (msg_S : Message), InDomain sourceTheory.sig .msg msg_S → (∀ (msg_cid : Message), InDomain sourceTheory.sig .msg msg_cid → (∀ (msg_ida : Message), InDomain sourceTheory.sig .msg msg_ida → (∀ (msg_mh : Message), InDomain sourceTheory.sig .msg msg_mh → (∀ (msg_idr : Message), InDomain sourceTheory.sig .msg msg_idr → (∀ (time_i : Rat), ((observed "IdP_Params" [cls msg_I, cls msg_S, cls msg_cid, cls msg_ida, cls msg_mh, cls msg_idr] time_i) → ((∃ (time_j : Rat), ((observed "SP_Resource_Request_With_Artifact" [cls msg_S, cls msg_I, cls msg_ida, cls msg_mh] time_j) ∧ (¬ (∃ (msg_I_1 : Message), InDomain sourceTheory.sig .msg msg_I_1 ∧ (∃ (msg_S1 : Message), InDomain sourceTheory.sig .msg msg_S1 ∧ (∃ (msg_cid1 : Message), InDomain sourceTheory.sig .msg msg_cid1 ∧ (∃ (msg_ida1 : Message), InDomain sourceTheory.sig .msg msg_ida1 ∧ (∃ (msg_idr1 : Message), InDomain sourceTheory.sig .msg msg_idr1 ∧ (∃ (time_i1 : Rat), ((observed "IdP_Params" [cls msg_I_1, cls msg_S1, cls msg_cid1, cls msg_ida1, cls msg_mh, cls msg_idr1] time_i1) ∧ (¬ (time_i = time_i1)))))))))))) ∨ (∃ (time_j : Rat), (observed "Compromise_Agent" [cls msg_S] time_j))))))))))) at claimed
  have h_233 := claimed m8.term m8.built m5.term m5.built m33.term m33.built m10.term m10.built m44.term m44.built m55.term m55.built 159
  have h_234 := h_233 (by
      exact (hasAction_sound (i := 158) (rep := rep) («as» := witness) (name := "IdP_Params") (args := [m8.term, m5.term, m33.term, m10.term, m44.term, m55.term]) (by decide +kernel)))
  rcases h_234 with h_235 | h_236
  · obtain ⟨t_237, ⟨h_238, h_239⟩⟩ := h_235
    rcases rowsA_SP_Resource_Request_With_Artifact h_238 with ⟨rfl, e_240, e_241, e_242, e_243⟩
    exact absurd e_242 (distinctMessages m10.term m71.term (by decide +kernel))
  · obtain ⟨t_244, h_245⟩ := h_236
    rcases rowsA_Compromise_Agent h_245 with ⟨rfl, e_246⟩ | ⟨rfl, e_247⟩ | ⟨rfl, e_248⟩ | ⟨rfl, e_249⟩ | ⟨rfl, e_250⟩ | ⟨rfl, e_251⟩
    · exact absurd e_246 (distinctMessages m5.term m62.term (by decide +kernel))
    · exact absurd e_247 (distinctMessages m5.term m63.term (by decide +kernel))
    · exact absurd e_248 (distinctMessages m5.term m66.term (by decide +kernel))
    · exact absurd e_249 (distinctMessages m5.term m65.term (by decide +kernel))
    · exact absurd e_250 (distinctMessages m5.term m64.term (by decide +kernel))
    · exact absurd e_251 (distinctMessages m5.term m67.term (by decide +kernel))

#tamarin_check_axioms refutation

end SAML_signed_norelaystate_weakid_SPIdP.sec_IdP_SP_Injective_Agreement
