import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.Executables.ExecutionRestrictions
import TamarinDyLean.ProtocolProofs.GroundReduction

namespace SAML_signed_norelaystate_weakid.ClientWithConfiguredServers
open Tamarin.Semantics GroundExecution

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private abbrev T := SAML_signed_norelaystate_weakid_Executables.deep

/-
The registered client completes its four TLS exchanges. Both configured servers return their own protocol responses. The client never connects the two servers to one another.
-/
private def m0 : Value T.sig := .pub "Service"
private def m1 : Value T.sig := .fresh 7
private def m2 : Value T.sig := .pub "ResourceRequest"
private def m3 : Value T.sig := .pub "ResourceURL"
private def m4 : Value T.sig := .app "pair" [m2, m3] (by decide)
private def m5 : Value T.sig := .app "https_request" [m0, m1, m4] (by decide)
private def m6 : Value T.sig := .fresh 9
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
private def m18 : Value T.sig := .fresh 10
private def m19 : Value T.sig := .app "https_request" [m7, m18, m16] (by decide)
private def m20 : Value T.sig := .fresh 11
private def m21 : Value T.sig := .app "pair" [m7, m20] (by decide)
private def m22 : Value T.sig := .pub "PlsAuthAndConsent"
private def m23 : Value T.sig := .app "pair" [m0, m21] (by decide)
private def m24 : Value T.sig := .app "pair" [m22, m23] (by decide)
private def m25 : Value T.sig := .app "https_response" [m18, m24] (by decide)
private def m26 : Value T.sig := .fresh 12
private def m27 : Value T.sig := .pub "IAuthAndConsent"
private def m28 : Value T.sig := .fresh 1
private def m29 : Value T.sig := .fresh 6
private def m30 : Value T.sig := .app "pair" [m29, m20] (by decide)
private def m31 : Value T.sig := .app "pair" [m7, m30] (by decide)
private def m32 : Value T.sig := .app "pair" [m0, m31] (by decide)
private def m33 : Value T.sig := .app "pair" [m28, m32] (by decide)
private def m34 : Value T.sig := .app "pair" [m27, m33] (by decide)
private def m35 : Value T.sig := .app "https_request" [m7, m26, m34] (by decide)
private def m36 : Value T.sig := .fresh 13
private def m37 : Value T.sig := .pub "Artifact"
private def m38 : Value T.sig := .app "pair" [m7, m36] (by decide)
private def m39 : Value T.sig := .app "pair" [m37, m38] (by decide)
private def m40 : Value T.sig := .app "pair" [m39, m3] (by decide)
private def m41 : Value T.sig := .app "https_response" [m26, m40] (by decide)
private def m42 : Value T.sig := .fresh 14
private def m43 : Value T.sig := .app "https_request" [m0, m42, m40] (by decide)
private def m44 : Value T.sig := .fresh 15
private def m45 : Value T.sig := .fresh 16
private def m46 : Value T.sig := .app "pair" [m3, m45] (by decide)
private def m47 : Value T.sig := .app "pair" [m44, m46] (by decide)
private def m48 : Value T.sig := .app "https_response" [m42, m47] (by decide)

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
    -- Compromise_Agent
    GroundBindings.protocolStep T 1 (by decide) {
      fresh := [("ltk", 4)],
      publicNames := [("Agent", "Identity")] },
    fresh T 6,
    -- Register_Client_at_Compromised_IdP
    GroundBindings.protocolStep T 7 (by decide) {
      fresh := [("clientID", 1), ("clientSecret", 6)],
      publicNames := [("C", "Client"), ("IdP", "Identity")] },
    -- Register_Resource_at_Compromised_SP
    GroundBindings.protocolStep T 10 (by decide) {
      publicNames := [("SP", "Service"), ("url", "ResourceURL")] },
    -- Register_SP_at_IdP
    GroundBindings.protocolStep T 11 (by decide) {
      publicNames := [("IdP", "Identity"), ("SP", "Service")] },
    fresh T 7,
    -- Client_Starts_TLS
    GroundBindings.protocolStep T 12 (by decide) {
      fresh := [("tls_session_id", 7)],
      publicNames := [("Client", "Client"), ("Server", "Service")] },
    fresh T 8,
    -- Client_Resource_Request
    GroundBindings.protocolStep T 24 (by decide) {
      fresh := [("client_session_id", 8), ("tls_session_id_C_SP", 7)],
      publicNames := [("C", "Client"), ("SP", "Service"), ("SP1", "Service"), ("url", "ResourceURL")] },
    fresh T 9,
    -- Generate_New_Id
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("id", 9)] },
    observe T m5,
    send T m5,
    -- Adversary_Receives_as_Server
    GroundBindings.protocolStep T 15 (by decide) {
      fresh := [("tls_session_id", 7)],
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
      fresh := [("tls_session_id", 7)],
      messages := [("message", m16)],
      publicNames := [("Agent", "Service")] },
    fresh T 10,
    -- Client_Starts_TLS
    GroundBindings.protocolStep T 12 (by decide) {
      fresh := [("tls_session_id", 10)],
      publicNames := [("Client", "Client"), ("Server", "Identity")] },
    observe T m17,
    send T m17,
    -- Client_AuthnRequest_Redirect
    GroundBindings.protocolStep T 25 (by decide) {
      fresh := [("client_session_id", 8), ("id_authnrequest", 9), ("ltkSP1", 2), ("tls_session_id_C_IdP", 10), ("tls_session_id_C_SP", 7)],
      publicNames := [("C", "Client"), ("IdP", "Identity"), ("IdP1", "Identity"), ("SP", "Service"), ("SP1", "Service"), ("url", "ResourceURL")] },
    observe T m19,
    send T m19,
    -- Adversary_Receives_as_Server
    GroundBindings.protocolStep T 15 (by decide) {
      fresh := [("tls_session_id", 10)],
      messages := [("message", m16)],
      publicNames := [("Agent", "Identity")] },
    fresh T 11,
    -- Generate_New_Id
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("id", 11)] },
    publicName T "PlsAuthAndConsent",
    observe T m20,
    construct T "pair" [m7, m20] (by decide +kernel),
    construct T "pair" [m0, m21] (by decide +kernel),
    construct T "pair" [m22, m23] (by decide +kernel),
    send T m24,
    -- Adversary_Sends_as_Server
    GroundBindings.protocolStep T 16 (by decide) {
      fresh := [("tls_session_id", 10)],
      messages := [("message", m24)],
      publicNames := [("Agent", "Identity")] },
    fresh T 12,
    -- Client_Starts_TLS
    GroundBindings.protocolStep T 12 (by decide) {
      fresh := [("tls_session_id", 12)],
      publicNames := [("Client", "Client"), ("Server", "Identity")] },
    observe T m25,
    send T m25,
    -- Client_Authentication_at_IdP
    GroundBindings.protocolStep T 26 (by decide) {
      fresh := [("auth_session", 11), ("clientID", 1), ("clientSecret", 6), ("client_session_id", 8), ("tls_session_id_C_IdP", 10), ("tls_session_id_C_IdP_1", 12)],
      publicNames := [("C", "Client"), ("IdP", "Identity"), ("SP", "Service")] },
    observe T m35,
    send T m35,
    -- Adversary_Receives_as_Server
    GroundBindings.protocolStep T 15 (by decide) {
      fresh := [("tls_session_id", 12)],
      messages := [("message", m34)],
      publicNames := [("Agent", "Identity")] },
    fresh T 13,
    -- Generate_New_Id
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("id", 13)] },
    publicName T "Artifact",
    observe T m36,
    construct T "pair" [m7, m36] (by decide +kernel),
    construct T "pair" [m37, m38] (by decide +kernel),
    construct T "pair" [m39, m3] (by decide +kernel),
    send T m40,
    -- Adversary_Sends_as_Server
    GroundBindings.protocolStep T 16 (by decide) {
      fresh := [("tls_session_id", 12)],
      messages := [("message", m40)],
      publicNames := [("Agent", "Identity")] },
    fresh T 14,
    -- Client_Starts_TLS
    GroundBindings.protocolStep T 12 (by decide) {
      fresh := [("tls_session_id", 14)],
      publicNames := [("Client", "Client"), ("Server", "Service")] },
    observe T m41,
    send T m41,
    -- Client_Artifact_Redirect
    GroundBindings.protocolStep T 27 (by decide) {
      fresh := [("client_session_id", 8), ("messageHandle", 13), ("tls_session_id_C_IdP", 12), ("tls_session_id_C_SP", 14)],
      publicNames := [("Agent", "Identity"), ("C", "Client"), ("IdP", "Identity"), ("SP", "Service"), ("url", "ResourceURL")] },
    observe T m43,
    send T m43,
    -- Adversary_Receives_as_Server
    GroundBindings.protocolStep T 15 (by decide) {
      fresh := [("tls_session_id", 14)],
      messages := [("message", m40)],
      publicNames := [("Agent", "Service")] },
    fresh T 15,
    -- Generate_New_Id
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("id", 15)] },
    fresh T 16,
    -- Generate_New_Id
    GroundBindings.protocolStep T 17 (by decide) {
      fresh := [("id", 16)] },
    observe T m44,
    observe T m45,
    construct T "pair" [m3, m45] (by decide +kernel),
    construct T "pair" [m44, m46] (by decide +kernel),
    send T m47,
    -- Adversary_Sends_as_Server
    GroundBindings.protocolStep T 16 (by decide) {
      fresh := [("tls_session_id", 14)],
      messages := [("message", m47)],
      publicNames := [("Agent", "Service")] },
    observe T m48,
    send T m48,
    -- Client_Receive_Resource
    GroundBindings.protocolStep T 28 (by decide) {
      fresh := [("clientID", 1), ("client_session_id", 8), ("res", 15), ("tls_session_id_C_SP", 14), ("ts_res", 16)],
      publicNames := [("C", "Client"), ("IdP", "Identity"), ("SP", "Service"), ("url", "ResourceURL")] } ]

theorem admissible : T.IsAdmissibleTrace (actionsTrace witness) := by
  apply ExecutionRestrictions.admissible
  · apply scenarioTrace
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end SAML_signed_norelaystate_weakid.ClientWithConfiguredServers
