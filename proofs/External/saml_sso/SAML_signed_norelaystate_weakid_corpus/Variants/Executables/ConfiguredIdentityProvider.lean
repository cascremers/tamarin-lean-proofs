import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.Executables.ExecutionRestrictions
import TamarinDyLean.ProtocolProofs.GroundReduction

namespace SAML_signed_norelaystate_weakid.ConfiguredIdentityProvider
open Tamarin.Semantics GroundExecution

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private abbrev T := SAML_signed_norelaystate_weakid_Executables.deep

/-
The client and service run their source roles. The configured identity provider handles consent and signs the assertion with its registered key. The service finish action binds its premise-free client label to a separately initialized agent.
-/
private def m0 : Value T.sig := .pub "Service"
private def m1 : Value T.sig := .fresh 10
private def m2 : Value T.sig := .pub "ResourceRequest"
private def m3 : Value T.sig := .pub "ResourceURL"
private def m4 : Value T.sig := .app "pair" [m2, m3] (by decide)
private def m5 : Value T.sig := .app "https_request" [m0, m1, m4] (by decide)
private def m6 : Value T.sig := .pub "Identity"
private def m7 : Value T.sig := .pub "AuthnRequest"
private def m8 : Value T.sig := .fresh 12
private def m9 : Value T.sig := .app "pair" [m0, m6] (by decide)
private def m10 : Value T.sig := .app "pair" [m8, m9] (by decide)
private def m11 : Value T.sig := .app "pair" [m7, m10] (by decide)
private def m12 : Value T.sig := .fresh 2
private def m13 : Value T.sig := .app "sign" [m11, m12] (by decide)
private def m14 : Value T.sig := .app "pair" [m11, m13] (by decide)
private def m15 : Value T.sig := .app "pair" [m3, m14] (by decide)
private def m16 : Value T.sig := .app "pair" [m6, m15] (by decide)
private def m17 : Value T.sig := .app "https_response" [m1, m16] (by decide)
private def m18 : Value T.sig := .fresh 14
private def m19 : Value T.sig := .app "https_request" [m6, m18, m16] (by decide)
private def m20 : Value T.sig := .fresh 15
private def m21 : Value T.sig := .app "pair" [m6, m20] (by decide)
private def m22 : Value T.sig := .pub "PlsAuthAndConsent"
private def m23 : Value T.sig := .app "pair" [m0, m21] (by decide)
private def m24 : Value T.sig := .app "pair" [m22, m23] (by decide)
private def m25 : Value T.sig := .app "https_response" [m18, m24] (by decide)
private def m26 : Value T.sig := .fresh 16
private def m27 : Value T.sig := .pub "IAuthAndConsent"
private def m28 : Value T.sig := .fresh 1
private def m29 : Value T.sig := .fresh 8
private def m30 : Value T.sig := .app "pair" [m29, m20] (by decide)
private def m31 : Value T.sig := .app "pair" [m6, m30] (by decide)
private def m32 : Value T.sig := .app "pair" [m0, m31] (by decide)
private def m33 : Value T.sig := .app "pair" [m28, m32] (by decide)
private def m34 : Value T.sig := .app "pair" [m27, m33] (by decide)
private def m35 : Value T.sig := .app "https_request" [m6, m26, m34] (by decide)
private def m36 : Value T.sig := .fresh 17
private def m37 : Value T.sig := .pub "Artifact"
private def m38 : Value T.sig := .app "pair" [m6, m36] (by decide)
private def m39 : Value T.sig := .app "pair" [m37, m38] (by decide)
private def m40 : Value T.sig := .app "pair" [m39, m3] (by decide)
private def m41 : Value T.sig := .app "https_response" [m26, m40] (by decide)
private def m42 : Value T.sig := .fresh 18
private def m43 : Value T.sig := .app "https_request" [m0, m42, m40] (by decide)
private def m44 : Value T.sig := .fresh 19
private def m45 : Value T.sig := .pub "ArtifactResolve"
private def m46 : Value T.sig := .fresh 20
private def m47 : Value T.sig := .app "pair" [m0, m39] (by decide)
private def m48 : Value T.sig := .app "pair" [m46, m47] (by decide)
private def m49 : Value T.sig := .app "pair" [m45, m48] (by decide)
private def m50 : Value T.sig := .app "sign" [m49, m12] (by decide)
private def m51 : Value T.sig := .app "pair" [m49, m50] (by decide)
private def m52 : Value T.sig := .app "https_request" [m6, m44, m51] (by decide)
private def m53 : Value T.sig := .fresh 21
private def m54 : Value T.sig := .fresh 22
private def m55 : Value T.sig := .pub "Subject"
private def m56 : Value T.sig := .app "pair" [m28, m8] (by decide)
private def m57 : Value T.sig := .pub "Audience"
private def m58 : Value T.sig := .fresh 23
private def m59 : Value T.sig := .app "pair" [m57, m0] (by decide)
private def m60 : Value T.sig := .app "pair" [m55, m56] (by decide)
private def m61 : Value T.sig := .app "pair" [m59, m58] (by decide)
private def m62 : Value T.sig := .app "pair" [m60, m61] (by decide)
private def m63 : Value T.sig := .app "pair" [m6, m62] (by decide)
private def m64 : Value T.sig := .pub "Assertion"
private def m65 : Value T.sig := .app "pair" [m54, m63] (by decide)
private def m66 : Value T.sig := .app "pair" [m64, m65] (by decide)
private def m67 : Value T.sig := .app "pair" [m8, m66] (by decide)
private def m68 : Value T.sig := .app "pair" [m6, m67] (by decide)
private def m69 : Value T.sig := .pub "Response"
private def m70 : Value T.sig := .app "pair" [m53, m68] (by decide)
private def m71 : Value T.sig := .fresh 4
private def m72 : Value T.sig := .app "pair" [m69, m70] (by decide)
private def m73 : Value T.sig := .app "sign" [m72, m71] (by decide)
private def m74 : Value T.sig := .app "pair" [m72, m73] (by decide)
private def m75 : Value T.sig := .app "pair" [m46, m74] (by decide)
private def m76 : Value T.sig := .pub "ArtifactResponse"
private def m77 : Value T.sig := .app "pair" [m6, m75] (by decide)
private def m78 : Value T.sig := .app "pair" [m76, m77] (by decide)
private def m79 : Value T.sig := .app "sign" [m78, m71] (by decide)
private def m80 : Value T.sig := .app "pair" [m78, m79] (by decide)
private def m81 : Value T.sig := .app "https_response" [m44, m80] (by decide)
private def m82 : Value T.sig := .fresh 9
private def m83 : Value T.sig := .fresh 24
private def m84 : Value T.sig := .app "pair" [m3, m83] (by decide)
private def m85 : Value T.sig := .app "pair" [m82, m84] (by decide)
private def m86 : Value T.sig := .app "https_response" [m42, m85] (by decide)

def witness : List (Application T) :=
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
    -- Initialize_SP
    GroundBindings.protocolStep T 2 (by decide) {
      publicNames := [("SP", "Service")] },
    fresh T 4,
    fresh T 5,
    -- Initialize_Agent
    GroundBindings.protocolStep T 0 (by decide) {
      fresh := [("clientID", 5), ("ltk", 4)],
      publicNames := [("Agent", "Identity")] },
    -- Compromise_Agent
    GroundBindings.protocolStep T 1 (by decide) {
      fresh := [("ltk", 4)],
      publicNames := [("Agent", "Identity")] },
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
    -- Register_Client_at_Compromised_IdP
    GroundBindings.protocolStep T 7 (by decide) {
      fresh := [("clientID", 1), ("clientSecret", 8)],
      publicNames := [("C", "Client"), ("IdP", "Identity")] },
    fresh T 9,
    -- Register_Resource_at_SP
    GroundBindings.protocolStep T 8 (by decide) {
      fresh := [("clientID", 1), ("res", 9)],
      publicNames := [("C", "Client"), ("SP", "Service"), ("url", "ResourceURL")] },
    -- Register_SP_at_IdP
    GroundBindings.protocolStep T 11 (by decide) {
      publicNames := [("IdP", "Identity"), ("SP", "Service")] },
    fresh T 10,
    -- Client_Starts_TLS
    GroundBindings.protocolStep T 12 (by decide) {
      fresh := [("tls_session_id", 10)],
      publicNames := [("Client", "Client"), ("Server", "Service")] },
    fresh T 11,
    -- Client_Resource_Request
    GroundBindings.protocolStep T 24 (by decide) {
      fresh := [("client_session_id", 11), ("tls_session_id_C_SP", 10)],
      publicNames := [("C", "Client"), ("SP", "Service"), ("SP1", "Service"), ("url", "ResourceURL")] },
    fresh T 12,
    -- Generate_New_Id
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("id", 12)] },
    fresh T 13,
    observe T m5,
    send T m5,
    -- SP_Resource_Request
    GroundBindings.protocolStep T 18 (by decide) {
      fresh := [("id_authnrequest", 12), ("ltkSP", 2), ("rs", 13), ("tls_session_id_C_SP", 10)],
      publicNames := [("IdP", "Identity"), ("SP", "Service"), ("url", "ResourceURL")] },
    fresh T 14,
    -- Client_Starts_TLS
    GroundBindings.protocolStep T 12 (by decide) {
      fresh := [("tls_session_id", 14)],
      publicNames := [("Client", "Client"), ("Server", "Identity")] },
    observe T m17,
    send T m17,
    -- Client_AuthnRequest_Redirect
    GroundBindings.protocolStep T 25 (by decide) {
      fresh := [("client_session_id", 11), ("id_authnrequest", 12), ("ltkSP1", 2), ("tls_session_id_C_IdP", 14), ("tls_session_id_C_SP", 10)],
      publicNames := [("C", "Client"), ("IdP", "Identity"), ("IdP1", "Identity"), ("SP", "Service"), ("SP1", "Service"), ("url", "ResourceURL")] },
    observe T m19,
    send T m19,
    -- Adversary_Receives_as_Server
    GroundBindings.protocolStep T 15 (by decide) {
      fresh := [("tls_session_id", 14)],
      messages := [("message", m16)],
      publicNames := [("Agent", "Identity")] },
    fresh T 15,
    -- Generate_New_Id
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("id", 15)] },
    publicName T "PlsAuthAndConsent",
    publicName T "Service",
    publicName T "Identity",
    observe T m20,
    construct T "pair" [m6, m20] (by decide +kernel),
    construct T "pair" [m0, m21] (by decide +kernel),
    construct T "pair" [m22, m23] (by decide +kernel),
    send T m24,
    -- Adversary_Sends_as_Server
    GroundBindings.protocolStep T 16 (by decide) {
      fresh := [("tls_session_id", 14)],
      messages := [("message", m24)],
      publicNames := [("Agent", "Identity")] },
    fresh T 16,
    -- Client_Starts_TLS
    GroundBindings.protocolStep T 12 (by decide) {
      fresh := [("tls_session_id", 16)],
      publicNames := [("Client", "Client"), ("Server", "Identity")] },
    observe T m25,
    send T m25,
    -- Client_Authentication_at_IdP
    GroundBindings.protocolStep T 26 (by decide) {
      fresh := [("auth_session", 15), ("clientID", 1), ("clientSecret", 8), ("client_session_id", 11), ("tls_session_id_C_IdP", 14), ("tls_session_id_C_IdP_1", 16)],
      publicNames := [("C", "Client"), ("IdP", "Identity"), ("SP", "Service")] },
    observe T m35,
    send T m35,
    -- Adversary_Receives_as_Server
    GroundBindings.protocolStep T 15 (by decide) {
      fresh := [("tls_session_id", 16)],
      messages := [("message", m34)],
      publicNames := [("Agent", "Identity")] },
    fresh T 17,
    -- Generate_New_Id
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("id", 17)] },
    publicName T "Artifact",
    observe T m36,
    construct T "pair" [m6, m36] (by decide +kernel),
    construct T "pair" [m37, m38] (by decide +kernel),
    publicName T "ResourceURL",
    construct T "pair" [m39, m3] (by decide +kernel),
    send T m40,
    -- Adversary_Sends_as_Server
    GroundBindings.protocolStep T 16 (by decide) {
      fresh := [("tls_session_id", 16)],
      messages := [("message", m40)],
      publicNames := [("Agent", "Identity")] },
    fresh T 18,
    -- Client_Starts_TLS
    GroundBindings.protocolStep T 12 (by decide) {
      fresh := [("tls_session_id", 18)],
      publicNames := [("Client", "Client"), ("Server", "Service")] },
    observe T m41,
    send T m41,
    -- Client_Artifact_Redirect
    GroundBindings.protocolStep T 27 (by decide) {
      fresh := [("client_session_id", 11), ("messageHandle", 17), ("tls_session_id_C_IdP", 16), ("tls_session_id_C_SP", 18)],
      publicNames := [("Agent", "Identity"), ("C", "Client"), ("IdP", "Identity"), ("SP", "Service"), ("url", "ResourceURL")] },
    fresh T 19,
    -- Client_Starts_TLS
    GroundBindings.protocolStep T 12 (by decide) {
      fresh := [("tls_session_id", 19)],
      publicNames := [("Client", "Service"), ("Server", "Identity")] },
    fresh T 20,
    -- Generate_New_Id
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("id", 20)] },
    observe T m43,
    send T m43,
    -- SP_Resource_Request_With_Artifact
    GroundBindings.protocolStep T 19 (by decide) {
      fresh := [("client_ID_TLS_C_SP", 18), ("client_ID_TLS_SP_IdP", 19), ("id_artifactresolve", 20), ("id_authnrequest", 12), ("ltkSP", 2), ("messageHandle", 17)],
      publicNames := [("IdP", "Identity"), ("SP", "Service"), ("url", "ResourceURL")] },
    observe T m52,
    send T m52,
    -- Adversary_Receives_as_Server
    GroundBindings.protocolStep T 15 (by decide) {
      fresh := [("tls_session_id", 19)],
      messages := [("message", m51)],
      publicNames := [("Agent", "Identity")] },
    fresh T 21,
    -- Generate_New_Id
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("id", 21)] },
    fresh T 22,
    -- Generate_New_Id
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("id", 22)] },
    fresh T 23,
    -- Generate_New_Id
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("id", 23)] },
    publicName T "ArtifactResponse",
    observe T m46,
    publicName T "Response",
    observe T m53,
    observe T m8,
    publicName T "Assertion",
    observe T m54,
    publicName T "Subject",
    observe T m28,
    construct T "pair" [m28, m8] (by decide +kernel),
    construct T "pair" [m55, m56] (by decide +kernel),
    publicName T "Audience",
    construct T "pair" [m57, m0] (by decide +kernel),
    observe T m58,
    construct T "pair" [m59, m58] (by decide +kernel),
    construct T "pair" [m60, m61] (by decide +kernel),
    construct T "pair" [m6, m62] (by decide +kernel),
    construct T "pair" [m54, m63] (by decide +kernel),
    construct T "pair" [m64, m65] (by decide +kernel),
    construct T "pair" [m8, m66] (by decide +kernel),
    construct T "pair" [m6, m67] (by decide +kernel),
    construct T "pair" [m53, m68] (by decide +kernel),
    construct T "pair" [m69, m70] (by decide +kernel),
    observe T m71,
    construct T "sign" [m72, m71] (by decide +kernel),
    construct T "pair" [m72, m73] (by decide +kernel),
    construct T "pair" [m46, m74] (by decide +kernel),
    construct T "pair" [m6, m75] (by decide +kernel),
    construct T "pair" [m76, m77] (by decide +kernel),
    construct T "sign" [m78, m71] (by decide +kernel),
    construct T "pair" [m78, m79] (by decide +kernel),
    send T m80,
    -- Adversary_Sends_as_Server
    GroundBindings.protocolStep T 16 (by decide) {
      fresh := [("tls_session_id", 19)],
      messages := [("message", m80)],
      publicNames := [("Agent", "Identity")] },
    fresh T 24,
    observe T m81,
    send T m81,
    -- SP_Artifact_Resolution
    GroundBindings.protocolStep T 20 (by decide) {
      fresh := [("assertion_secret", 23), ("clientID", 1), ("client_ID_TLS_C_SP", 18), ("client_ID_TLS_SP_IdP", 19), ("id_artifactresolve", 20), ("id_assertion", 22), ("id_authnrequest", 12), ("id_response", 21), ("ltkIdP", 4), ("messageHandle", 17), ("res", 9), ("ts_res", 24)],
      messages := [("ResponseSignature", m73)],
      publicNames := [("C", "FinishClient"), ("IdP", "Identity"), ("SP", "Service"), ("url", "ResourceURL")] },
    observe T m86,
    send T m86,
    -- Client_Receive_Resource
    GroundBindings.protocolStep T 28 (by decide) {
      fresh := [("clientID", 1), ("client_session_id", 11), ("res", 9), ("tls_session_id_C_SP", 18), ("ts_res", 24)],
      publicNames := [("C", "Client"), ("IdP", "Identity"), ("SP", "Service"), ("url", "ResourceURL")] } ]

theorem admissible : T.IsAdmissibleTrace (actionsTrace witness) := by
  apply ExecutionRestrictions.admissible
  · apply scenarioTrace
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end SAML_signed_norelaystate_weakid.ConfiguredIdentityProvider
