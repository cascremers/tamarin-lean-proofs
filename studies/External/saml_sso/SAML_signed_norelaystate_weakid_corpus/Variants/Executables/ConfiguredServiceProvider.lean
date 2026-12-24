import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.Executables.ExecutionRestrictions
import TamarinDyLean.ProtocolProofs.GroundReduction

namespace SAML_signed_norelaystate_weakid.ConfiguredServiceProvider
open Tamarin.Semantics GroundExecution

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private abbrev T := SAML_signed_norelaystate_weakid_Executables.deep

/-
The client and identity provider run their source roles. The configured service signs its own authentication and artifact-resolution requests. The identity-provider finish action may name the client or a separately initialized agent.
-/
private def m0 : Value T.sig := .pub "Service"
private def m1 : Value T.sig := .fresh 9
private def m2 : Value T.sig := .pub "ResourceRequest"
private def m3 : Value T.sig := .pub "ResourceURL"
private def m4 : Value T.sig := .app "pair" [m2, m3] (by decide)
private def m5 : Value T.sig := .app "https_request" [m0, m1, m4] (by decide)
private def m6 : Value T.sig := .fresh 11
private def m7 : Value T.sig := .pub "Identity"
private def m8 : Value T.sig := .app "pair" [m0, m7] (by decide)
private def m9 : Value T.sig := .pub "AuthnRequest"
private def m10 : Value T.sig := .app "pair" [m6, m8] (by decide)
private def m11 : Value T.sig := .fresh 2
private def m12 : Value T.sig := .app "pair" [m9, m10] (by decide)
private def m13 : Value T.sig := .app "sign" [m12, m11] (by decide)
private def m14 : Value T.sig := .app "pair" [m12, m13] (by decide)
private def m15 : Value T.sig := .app "pair" [m3, m14] (by decide)
private def m16 : Value T.sig := .app "pair" [m7, m15] (by decide)
private def m17 : Value T.sig := .app "https_response" [m1, m16] (by decide)
private def m18 : Value T.sig := .fresh 12
private def m19 : Value T.sig := .app "https_request" [m7, m18, m16] (by decide)
private def m20 : Value T.sig := .pub "PlsAuthAndConsent"
private def m21 : Value T.sig := .fresh 13
private def m22 : Value T.sig := .app "pair" [m7, m21] (by decide)
private def m23 : Value T.sig := .app "pair" [m0, m22] (by decide)
private def m24 : Value T.sig := .app "pair" [m20, m23] (by decide)
private def m25 : Value T.sig := .app "https_response" [m18, m24] (by decide)
private def m26 : Value T.sig := .fresh 14
private def m27 : Value T.sig := .pub "IAuthAndConsent"
private def m28 : Value T.sig := .fresh 1
private def m29 : Value T.sig := .fresh 8
private def m30 : Value T.sig := .app "pair" [m29, m21] (by decide)
private def m31 : Value T.sig := .app "pair" [m7, m30] (by decide)
private def m32 : Value T.sig := .app "pair" [m0, m31] (by decide)
private def m33 : Value T.sig := .app "pair" [m28, m32] (by decide)
private def m34 : Value T.sig := .app "pair" [m27, m33] (by decide)
private def m35 : Value T.sig := .app "https_request" [m7, m26, m34] (by decide)
private def m36 : Value T.sig := .pub "Artifact"
private def m37 : Value T.sig := .fresh 15
private def m38 : Value T.sig := .app "pair" [m7, m37] (by decide)
private def m39 : Value T.sig := .app "pair" [m36, m38] (by decide)
private def m40 : Value T.sig := .app "pair" [m39, m3] (by decide)
private def m41 : Value T.sig := .app "https_response" [m26, m40] (by decide)
private def m42 : Value T.sig := .fresh 16
private def m43 : Value T.sig := .app "https_request" [m0, m42, m40] (by decide)
private def m44 : Value T.sig := .fresh 18
private def m45 : Value T.sig := .app "pair" [m0, m39] (by decide)
private def m46 : Value T.sig := .pub "ArtifactResolve"
private def m47 : Value T.sig := .app "pair" [m44, m45] (by decide)
private def m48 : Value T.sig := .app "pair" [m46, m47] (by decide)
private def m49 : Value T.sig := .app "sign" [m48, m11] (by decide)
private def m50 : Value T.sig := .app "pair" [m48, m49] (by decide)
private def m51 : Value T.sig := .fresh 17
private def m52 : Value T.sig := .app "https_request" [m7, m51, m50] (by decide)
private def m53 : Value T.sig := .pub "ArtifactResponse"
private def m54 : Value T.sig := .pub "Response"
private def m55 : Value T.sig := .fresh 20
private def m56 : Value T.sig := .pub "Assertion"
private def m57 : Value T.sig := .fresh 19
private def m58 : Value T.sig := .pub "Subject"
private def m59 : Value T.sig := .app "pair" [m28, m6] (by decide)
private def m60 : Value T.sig := .app "pair" [m58, m59] (by decide)
private def m61 : Value T.sig := .pub "Audience"
private def m62 : Value T.sig := .app "pair" [m61, m0] (by decide)
private def m63 : Value T.sig := .fresh 21
private def m64 : Value T.sig := .app "pair" [m62, m63] (by decide)
private def m65 : Value T.sig := .app "pair" [m60, m64] (by decide)
private def m66 : Value T.sig := .app "pair" [m7, m65] (by decide)
private def m67 : Value T.sig := .app "pair" [m57, m66] (by decide)
private def m68 : Value T.sig := .app "pair" [m56, m67] (by decide)
private def m69 : Value T.sig := .app "pair" [m6, m68] (by decide)
private def m70 : Value T.sig := .app "pair" [m7, m69] (by decide)
private def m71 : Value T.sig := .app "pair" [m55, m70] (by decide)
private def m72 : Value T.sig := .app "pair" [m54, m71] (by decide)
private def m73 : Value T.sig := .fresh 4
private def m74 : Value T.sig := .app "sign" [m72, m73] (by decide)
private def m75 : Value T.sig := .app "pair" [m72, m74] (by decide)
private def m76 : Value T.sig := .app "pair" [m44, m75] (by decide)
private def m77 : Value T.sig := .app "pair" [m7, m76] (by decide)
private def m78 : Value T.sig := .app "pair" [m53, m77] (by decide)
private def m79 : Value T.sig := .app "sign" [m78, m73] (by decide)
private def m80 : Value T.sig := .app "pair" [m78, m79] (by decide)
private def m81 : Value T.sig := .app "https_response" [m51, m80] (by decide)
private def m82 : Value T.sig := .fresh 22
private def m83 : Value T.sig := .fresh 23
private def m84 : Value T.sig := .app "pair" [m3, m83] (by decide)
private def m85 : Value T.sig := .app "pair" [m82, m84] (by decide)
private def m86 : Value T.sig := .app "https_response" [m42, m85] (by decide)

private def rep : Representatives T.sig.equations :=
  (RootReducer.pairing (by decide +kernel) (by decide +kernel)).representatives

def witness (separateFinishClient : Bool) : List (Application T) :=
  [ fresh T 0,
    fresh T 1,
    -- Initialize_Agent
    GroundBindings.protocolStep T 0 (by decide) {
      fresh := [("clientID", 1), ("ltk", 0)],
      publicNames := [("Agent", "Client")] },
    -- Initialize_Client
    GroundBindings.protocolStep T 4 (by decide) {
      publicNames := [("C", "Client")] },
    fresh T 2,
    fresh T 3,
    -- Initialize_Agent
    GroundBindings.protocolStep T 0 (by decide) {
      fresh := [("clientID", 3), ("ltk", 2)],
      publicNames := [("Agent", "Service")] },
    -- Compromise_Agent
    GroundBindings.protocolStep T 1 (by decide) {
      fresh := [("ltk", 2)],
      publicNames := [("Agent", "Service")] },
    fresh T 4,
    fresh T 5,
    -- Initialize_Agent
    GroundBindings.protocolStep T 0 (by decide) {
      fresh := [("clientID", 5), ("ltk", 4)],
      publicNames := [("Agent", "Identity")] },
    -- Initialize_IdP
    GroundBindings.protocolStep T 3 (by decide) {
      publicNames := [("IdP", "Identity")] },
    fresh T 6,
    fresh T 7,
    -- Initialize_Agent
    GroundBindings.protocolStep T 0 (by decide) {
      fresh := [("clientID", 7), ("ltk", 6)],
      publicNames := [("Agent", "FinishClient")] },
    -- Compromise_Agent
    GroundBindings.protocolStep T 1 (by decide) {
      fresh := [("ltk", 6)],
      publicNames := [("Agent", "FinishClient")] },
    fresh T 8,
    -- Register_Client_at_IdP
    GroundBindings.protocolStep T 5 (by decide) {
      fresh := [("clientID", 1), ("clientSecret", 8)],
      publicNames := [("C", "Client"), ("IdP", "Identity")] },
    -- Register_Resource_at_Compromised_SP
    GroundBindings.protocolStep T 10 (by decide) {
      publicNames := [("SP", "Service"), ("url", "ResourceURL")] },
    -- Register_SP_at_IdP
    GroundBindings.protocolStep T 11 (by decide) {
      publicNames := [("IdP", "Identity"), ("SP", "Service")] },
    fresh T 9,
    -- Client_Starts_TLS
    GroundBindings.protocolStep T 12 (by decide) {
      fresh := [("tls_session_id", 9)],
      publicNames := [("Client", "Client"), ("Server", "Service")] },
    fresh T 10,
    -- Client_Resource_Request
    GroundBindings.protocolStep T 24 (by decide) {
      fresh := [("client_session_id", 10), ("tls_session_id_C_SP", 9)],
      publicNames := [("C", "Client"), ("SP", "Service"), ("SP1", "Service"), ("url", "ResourceURL")] },
    fresh T 11,
    -- Generate_New_Id
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("id", 11)] },
    observe T m5,
    send T m5,
    -- Adversary_Receives_as_Server
    GroundBindings.protocolStep T 15 (by decide) {
      fresh := [("tls_session_id", 9)],
      messages := [("message", m4)],
      publicNames := [("Agent", "Service")] },
    publicName T "Identity",
    publicName T "ResourceURL",
    publicName T "AuthnRequest",
    observe T m6,
    publicName T "Service",
    construct T "pair" [m0, m7] (by decide +kernel),
    construct T "pair" [m6, m8] (by decide +kernel),
    construct T "pair" [m9, m10] (by decide +kernel),
    observe T m11,
    construct T "sign" [m12, m11] (by decide +kernel),
    construct T "pair" [m12, m13] (by decide +kernel),
    construct T "pair" [m3, m14] (by decide +kernel),
    construct T "pair" [m7, m15] (by decide +kernel),
    send T m16,
    -- Adversary_Sends_as_Server
    GroundBindings.protocolStep T 16 (by decide) {
      fresh := [("tls_session_id", 9)],
      messages := [("message", m16)],
      publicNames := [("Agent", "Service")] },
    fresh T 12,
    -- Client_Starts_TLS
    GroundBindings.protocolStep T 12 (by decide) {
      fresh := [("tls_session_id", 12)],
      publicNames := [("Client", "Client"), ("Server", "Identity")] },
    observe T m17,
    send T m17,
    -- Client_AuthnRequest_Redirect
    GroundBindings.protocolStep T 25 (by decide) {
      fresh := [("client_session_id", 10), ("id_authnrequest", 11), ("ltkSP1", 2), ("tls_session_id_C_IdP", 12), ("tls_session_id_C_SP", 9)],
      publicNames := [("C", "Client"), ("IdP", "Identity"), ("IdP1", "Identity"), ("SP", "Service"), ("SP1", "Service"), ("url", "ResourceURL")] },
    fresh T 13,
    observe T m19,
    send T m19,
    -- IdP_Receive_Authentication_Request
    GroundBindings.protocolStep T 21 (by decide) {
      fresh := [("auth_session", 13), ("id_authnrequest", 11), ("ltkSP", 2), ("tls_session_id_C_IdP", 12)],
      publicNames := [("IdP", "Identity"), ("SP", "Service"), ("url", "ResourceURL")] },
    fresh T 14,
    -- Client_Starts_TLS
    GroundBindings.protocolStep T 12 (by decide) {
      fresh := [("tls_session_id", 14)],
      publicNames := [("Client", "Client"), ("Server", "Identity")] },
    observe T m25,
    send T m25,
    -- Client_Authentication_at_IdP
    GroundBindings.protocolStep T 26 (by decide) {
      fresh := [("auth_session", 13), ("clientID", 1), ("clientSecret", 8), ("client_session_id", 10), ("tls_session_id_C_IdP", 12), ("tls_session_id_C_IdP_1", 14)],
      publicNames := [("C", "Client"), ("IdP", "Identity"), ("SP", "Service")] },
    fresh T 15,
    observe T m35,
    send T m35,
    -- IdP_Client_Authentication
    GroundBindings.protocolStep T 22 (by decide) {
      fresh := [("auth_session", 13), ("clientID", 1), ("clientSecret", 8), ("client_ID_TLS_C_IdP", 14), ("id_authnrequest", 11), ("messageHandle", 15)],
      publicNames := [("IdP", "Identity"), ("SP", "Service"), ("url", "ResourceURL")] },
    fresh T 16,
    -- Client_Starts_TLS
    GroundBindings.protocolStep T 12 (by decide) {
      fresh := [("tls_session_id", 16)],
      publicNames := [("Client", "Client"), ("Server", "Service")] },
    observe T m41,
    send T m41,
    -- Client_Artifact_Redirect
    GroundBindings.protocolStep T 27 (by decide) {
      fresh := [("client_session_id", 10), ("messageHandle", 15), ("tls_session_id_C_IdP", 14), ("tls_session_id_C_SP", 16)],
      publicNames := [("Agent", "Identity"), ("C", "Client"), ("IdP", "Identity"), ("SP", "Service"), ("url", "ResourceURL")] },
    fresh T 17,
    -- Client_Starts_TLS
    GroundBindings.protocolStep T 12 (by decide) {
      fresh := [("tls_session_id", 17)],
      publicNames := [("Client", "Service"), ("Server", "Identity")] },
    fresh T 18,
    -- Generate_New_Id
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("id", 18)] },
    observe T m43,
    send T m43,
    -- Adversary_Receives_as_Server
    GroundBindings.protocolStep T 15 (by decide) {
      fresh := [("tls_session_id", 16)],
      messages := [("message", m40)],
      publicNames := [("Agent", "Service")] },
    publicName T "ArtifactResolve",
    observe T m44,
    observe T m40,
    construct T "fst" [m40] (by decide +kernel),
    construct T "pair" [m0, m39] (by decide +kernel),
    construct T "pair" [m44, m45] (by decide +kernel),
    construct T "pair" [m46, m47] (by decide +kernel),
    construct T "sign" [m48, m11] (by decide +kernel),
    construct T "pair" [m48, m49] (by decide +kernel),
    send T m50,
    -- Adversary_Sends_as_Client
    GroundBindings.protocolStep T 13 (by decide) {
      fresh := [("tls_session_id", 17)],
      messages := [("message", m50)],
      publicNames := [("Agent", "Service"), ("Server", "Identity")] },
    fresh T 19,
    -- Generate_New_Id
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("id", 19)] },
    fresh T 20,
    -- Generate_New_Id
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("id", 20)] },
    fresh T 21,
    observe T m52,
    send T m52,
    -- IdP_Artifact_Resolution
    GroundBindings.protocolStep T 23 (by decide) {
      fresh := [("assertion_secret", 21), ("clientID", 1), ("clientSecret", 8), ("client_ID_TLS_SP_IdP", 17), ("id_artifactresolve", 18), ("id_assertion", 19), ("id_authnrequest", 11), ("id_response", 20), ("ltkIdP", 4), ("ltkSP", 2), ("messageHandle", 15)],
      publicNames := [("C", if separateFinishClient then "FinishClient" else "Client"), ("IdP", "Identity"), ("SP", "Service")] },
    observe T m81,
    send T m81,
    -- Adversary_Receives_as_Client
    GroundBindings.protocolStep T 14 (by decide) {
      fresh := [("tls_session_id", 17)],
      messages := [("message", m80)] },
    fresh T 22,
    -- Generate_New_Id
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("id", 22)] },
    fresh T 23,
    -- Generate_New_Id
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("id", 23)] },
    observe T m82,
    observe T m83,
    construct T "pair" [m3, m83] (by decide +kernel),
    construct T "pair" [m82, m84] (by decide +kernel),
    send T m85,
    -- Adversary_Sends_as_Server
    GroundBindings.protocolStep T 16 (by decide) {
      fresh := [("tls_session_id", 16)],
      messages := [("message", m85)],
      publicNames := [("Agent", "Service")] },
    observe T m86,
    send T m86,
    -- Client_Receive_Resource
    GroundBindings.protocolStep T 28 (by decide) {
      fresh := [("clientID", 1), ("client_session_id", 10), ("res", 22), ("tls_session_id_C_SP", 16), ("ts_res", 23)],
      publicNames := [("C", "Client"), ("IdP", "Identity"), ("SP", "Service"), ("url", "ResourceURL")] } ]

theorem admissible (separateFinishClient : Bool) : T.IsAdmissibleTrace (actionsTrace (witness separateFinishClient)) := by
  apply ExecutionRestrictions.admissible
  · apply scenarioTraceWith rep
    · cases separateFinishClient <;> decide +kernel
    · cases separateFinishClient <;> decide +kernel
  · cases separateFinishClient <;> decide +kernel
  · cases separateFinishClient <;> decide +kernel
  · cases separateFinishClient <;> decide +kernel

end SAML_signed_norelaystate_weakid.ConfiguredServiceProvider
