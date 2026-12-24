import External.oauth_wim.OAuth_proof.ReplaySetup
import TamarinDyLean.ProtocolProofs.GroundDependency
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.GroundFreshness
import TamarinDyLean.ProtocolProofs.TupleTags
import TamarinDyLean.ProtocolProofs.GroundCrypto
import TamarinDyLean.ProtocolProofs.GroundEquality
import TamarinDyLean.ProtocolProofs.GroundRewrite

namespace OAuth.Login
open Tamarin.Semantics GroundExecution
open OAuth

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private abbrev sourceTheory := OAuth.deep

private def m0 : Value sourceTheory.sig := .pub "params"
private def m1 : Value sourceTheory.sig := .pub "honest"
private def m2 : Value sourceTheory.sig := .app "NoAuth" [] (by decide)
private def m3 : Value sourceTheory.sig := .app "NoBody" [] (by decide)
private def m4 : Value sourceTheory.sig := .pub "bot"
private def m5 : Value sourceTheory.sig := .app "NoOrigin" [] (by decide)
private def m6 : Value sourceTheory.sig := .app "NoReferrer" [] (by decide)
private def m7 : Value sourceTheory.sig := .app "NoRefPolicy" [] (by decide)
private def m8 : Value sourceTheory.sig := .pub "Tlw"
private def m9 : Value sourceTheory.sig := .app "NoCookies" [] (by decide)
private def m10 : Value sourceTheory.sig := .pub "REQ"
private def m11 : Value sourceTheory.sig := .pub "AuthenticateClient"
private def m12 : Value sourceTheory.sig := .pub "auth.example"
private def m13 : Value sourceTheory.sig := .pub "AuthEndPoint"
private def m14 : Value sourceTheory.sig := .pub "client.example"
private def m15 : Value sourceTheory.sig := .app "pair" [m13, m14] (by decide)
private def m16 : Value sourceTheory.sig := .app "pair" [m12, m15] (by decide)
private def m17 : Value sourceTheory.sig := .app "Container" [m16] (by decide)
private def m18 : Value sourceTheory.sig := .app "pair" [m11, m17] (by decide)
private def m19 : Value sourceTheory.sig := .app "NoLocation" [] (by decide)
private def m20 : Value sourceTheory.sig := .pub "top"
private def m21 : Value sourceTheory.sig := .pub "200"
private def m22 : Value sourceTheory.sig := .pub "GET"
private def m23 : Value sourceTheory.sig := .pub "/init"
private def m24 : Value sourceTheory.sig := .fresh 3
private def m25 : Value sourceTheory.sig := .pub "ScopeOfRequest"
private def m26 : Value sourceTheory.sig := .app "pair" [m14, m25] (by decide)
private def m27 : Value sourceTheory.sig := .app "pair" [m24, m26] (by decide)
private def m28 : Value sourceTheory.sig := .pub "https"
private def m29 : Value sourceTheory.sig := .app "pair" [m28, m14] (by decide)
private def m30 : Value sourceTheory.sig := .app "NoParams" [] (by decide)
private def m31 : Value sourceTheory.sig := .pub "RedirectEndPoint"
private def m32 : Value sourceTheory.sig := .pub "Authcode"
private def m33 : Value sourceTheory.sig := .fresh 13
private def m34 : Value sourceTheory.sig := .app "pair" [m32, m33] (by decide)
private def m35 : Value sourceTheory.sig := .app "union" [m30, m34] (by decide)
private def m36 : Value sourceTheory.sig := .app "pair" [m35, m4] (by decide)
private def m37 : Value sourceTheory.sig := .app "pair" [m31, m36] (by decide)
private def m38 : Value sourceTheory.sig := .app "pair" [m14, m37] (by decide)
private def m39 : Value sourceTheory.sig := .app "pair" [m28, m38] (by decide)
private def m40 : Value sourceTheory.sig := .pub "303"
private def m41 : Value sourceTheory.sig := .pub "POST"
private def m42 : Value sourceTheory.sig := .pub "TokenEndPoint"

def rep : Representatives sourceTheory.sig.equations :=
  (GroundAC.extend (RootReducer.pairing (by decide +kernel) (by decide +kernel)) "union" (by decide +kernel) (by decide +kernel) 24 GroundAC.ordered).representatives

/-- Browser login at the authorization server followed by its 303 redirect to the registered client. -/
def witness : List (Application sourceTheory) :=
  [ fresh sourceTheory 0,
    -- CreateBrowser
    GroundBindings.protocolStep sourceTheory 18 (by decide) {
      fresh := [("bid", 0)],
      publicNames := [("Browser", "Browser")] },
    fresh sourceTheory 1,
    -- CreateCookies
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
      fresh := [("bid", 0), ("cid", 1)],
      publicNames := [("Browser", "Browser"), ("Domain", "client.example")] },
    fresh sourceTheory 2,
    -- CreateCookies
    GroundBindings.protocolStep sourceTheory 19 (by decide) {
      fresh := [("bid", 0), ("cid", 2)],
      publicNames := [("Browser", "Browser"), ("Domain", "auth.example")] },
    -- ClaimDomain
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
      publicNames := [("Domain", "client.example"), ("Server", "Client")] },
    -- ClaimDomain
    GroundBindings.protocolStep sourceTheory 20 (by decide) {
      publicNames := [("Domain", "auth.example"), ("Server", "AuthServer")] },
    fresh sourceTheory 3,
    -- preShareLoginDetails
    GroundBindings.protocolStep sourceTheory 72 (by decide) {
      fresh := [("bid", 0), ("login", 3)],
      publicNames := [("Browser", "Browser"), ("Domain", "auth.example")] },
    -- SetupEndPointsAuth
    GroundBindings.protocolStep sourceTheory 73 (by decide) {
      publicNames := [("AuthDomain", "auth.example"), ("AuthEndPoint", "AuthEndPoint"), ("TokenEndPoint", "TokenEndPoint")] },
    fresh sourceTheory 4,
    -- RegisterClient
    GroundBindings.protocolStep sourceTheory 74 (by decide) {
      fresh := [("login", 4)],
      publicNames := [("AuthDomain", "auth.example"), ("ClientDomain", "client.example"), ("RedirectEndPoint", "RedirectEndPoint")] },
    fresh sourceTheory 5,
    fresh sourceTheory 6,
    publicName sourceTheory "params",
    send sourceTheory m0,
    -- OpenURL
    GroundBindings.protocolStep sourceTheory 21 (by decide) {
      fresh := [("bid", 0), ("msgnonce", 5), ("redirnonce", 6)],
      messages := [("parameters", m0)],
      publicNames := [("Browser", "Browser"), ("Domain", "client.example"), ("Path", "/init"), ("Scheme", "https"), ("Tlw", "Tlw"), ("fragment", "bot")] },
    -- RefPolChange
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
      fresh := [("msgnonce", 5), ("redirnonce", 6)],
      messages := [("adv", m1), ("auth", m2), ("body", m3), ("fragment", m4), ("origin", m5), ("parameters", m0), ("referrer", m6), ("referrerpolicy", m7), ("wid_or_did", m8)],
      publicNames := [("Browser", "Browser"), ("Domain", "client.example"), ("Path", "/init"), ("method", "GET"), ("scheme", "https"), ("type", "REQ")] },
    -- BrowserSendSec
    GroundBindings.protocolStep sourceTheory 24 (by decide) {
      fresh := [("bid", 0), ("cid", 1), ("msgnonce", 5), ("redirnonce", 6)],
      messages := [("adv", m1), ("auth", m2), ("body", m3), ("fragment", m4), ("origin", m5), ("parameters", m0), ("plainCookies", m9), ("referrer", m6), ("secCookies", m9), ("type", m10), ("wid_or_did", m8)],
      publicNames := [("Browser", "Browser"), ("Domain", "client.example"), ("Path", "/init"), ("method", "GET")] },
    -- SendRequest
    GroundBindings.protocolStep sourceTheory 44 (by decide) {
      fresh := [("nonce", 5), ("redirnonce", 6)],
      messages := [("adv", m1), ("auth", m2), ("body", m3), ("fragment", m4), ("origin", m5), ("parameters", m0), ("plaincookies", m9), ("referrer", m6), ("seccookies", m9), ("window_or_doc_reference", m8)],
      publicNames := [("Browser", "Browser"), ("Domain", "client.example"), ("Scheme", "https"), ("method", "GET"), ("path", "/init"), ("type", "REQ")] },
    -- GetRequest
    GroundBindings.protocolStep sourceTheory 45 (by decide) {
      fresh := [("nonce", 5)],
      messages := [("adv", m1), ("auth", m2), ("body", m3), ("origin", m5), ("parameters", m0), ("plaincookies", m9), ("referrer", m6), ("seccookies", m9)],
      publicNames := [("Browser", "Browser"), ("Domain", "client.example"), ("Scheme", "https"), ("method", "GET"), ("path", "/init")] },
    -- miniServerIn
    GroundBindings.protocolStep sourceTheory 75 (by decide) {
      fresh := [("nonce", 5)],
      messages := [("NewAuth", m2), ("NewReferer", m6), ("adv", m1), ("newPlain", m9), ("newSec", m9), ("newbody", m3), ("origin", m5), ("parameters", m0)],
      publicNames := [("AuthDomain", "auth.example"), ("AuthEndPoint", "AuthEndPoint"), ("Browser", "Browser"), ("ClientDomain", "client.example")] },
    -- SendResponse
    GroundBindings.protocolStep sourceTheory 46 (by decide) {
      fresh := [("nonce", 5)],
      messages := [("adv", m1), ("body", m18), ("location", m19), ("refpolicy", m7), ("setcookiesplain", m9), ("setcookiessec", m9), ("sts", m20)],
      publicNames := [("Browser", "Browser"), ("Domain", "client.example"), ("Scheme", "https"), ("status", "200")] },
    -- GetResponse
    GroundBindings.protocolStep sourceTheory 47 (by decide) {
      fresh := [("nonce", 5)],
      messages := [("adv", m1), ("body", m18), ("location", m19), ("refpolicy", m7), ("setcookiesplain", m9), ("setcookiessec", m9), ("status", m21), ("sts", m20)],
      publicNames := [("Browser", "Browser"), ("Domain", "client.example"), ("Scheme", "https")] },
    fresh sourceTheory 7,
    fresh sourceTheory 8,
    fresh sourceTheory 9,
    -- ProcessResponse
    GroundBindings.protocolStep sourceTheory 25 (by decide) {
      fresh := [("bid", 0), ("docprocessingnonce", 9), ("nonce", 5), ("plainprocessingnonce", 7), ("secprocessingnonce", 8)],
      messages := [("STS", m20), ("body", m18), ("location", m19), ("refpolicy", m7), ("setcookiesplain", m9), ("setcookiessec", m9)],
      publicNames := [("Browser", "Browser"), ("Domain", "client.example"), ("Scheme", "https"), ("status", "200")] },
    -- ProcessCookiesPlainEnd
    GroundBindings.protocolStep sourceTheory 29 (by decide) {
      fresh := [("processid", 7)],
      publicNames := [("Browser", "Browser"), ("Domain", "client.example")] },
    -- ProcessCookieSecEnd
    GroundBindings.protocolStep sourceTheory 31 (by decide) {
      fresh := [("processid", 8)],
      publicNames := [("Browser", "Browser"), ("Domain", "client.example")] },
    fresh sourceTheory 10,
    -- ProcessResponseREQ
    GroundBindings.protocolStep sourceTheory 32 (by decide) {
      fresh := [("did", 10), ("nonce", 5), ("processid", 9), ("redirnonce", 6)],
      messages := [("STS", m20), ("fragment", m4), ("location", m19), ("method", m22), ("origin", m5), ("params", m0), ("referrer", m6), ("refpolicy", m7), ("reqbody", m3), ("scriptstate", m17)],
      publicNames := [("Browser", "Browser"), ("Domain", "client.example"), ("Scheme", "https"), ("TLW", "Tlw"), ("path", "/init"), ("script", "AuthenticateClient"), ("status", "200")] },
    -- FinishProcessing
    GroundBindings.protocolStep sourceTheory 34 (by decide) {
      fresh := [("bid", 0), ("docprocessid", 9), ("plainprocessid", 7), ("secprocessid", 8)],
      publicNames := [("Browser", "Browser")] },
    -- InitiateAuth
    GroundBindings.protocolStep sourceTheory 76 (by decide) {
      fresh := [("did", 10), ("login", 3)],
      messages := [("fragment", m4), ("params", m0), ("path", m23), ("referer", m6), ("refpolicy", m7)],
      publicNames := [("AuthDomain", "auth.example"), ("AuthEndPoint", "AuthEndPoint"), ("Browser", "Browser"), ("ClientDomain", "client.example"), ("DocDomain", "client.example"), ("Scheme", "https"), ("TLW", "Tlw")] },
    fresh sourceTheory 11,
    fresh sourceTheory 12,
    -- BrowserOutUser
    GroundBindings.protocolStep sourceTheory 50 (by decide) {
      fresh := [("msgnonce", 12), ("redirnonce", 11)],
      messages := [("auth", m2), ("body", m27), ("fragment", m4), ("origin", m29), ("parameters", m30), ("referrer", m6), ("referrerpolicy", m7), ("wid_or_did", m8)],
      publicNames := [("Browser", "Browser"), ("Domain", "auth.example"), ("Path", "AuthEndPoint"), ("method", "POST"), ("scheme", "https"), ("type", "REQ")] },
    -- RefPolChange
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
      fresh := [("msgnonce", 12), ("redirnonce", 11)],
      messages := [("adv", m1), ("auth", m2), ("body", m27), ("fragment", m4), ("origin", m29), ("parameters", m30), ("referrer", m6), ("referrerpolicy", m7), ("wid_or_did", m8)],
      publicNames := [("Browser", "Browser"), ("Domain", "auth.example"), ("Path", "AuthEndPoint"), ("method", "POST"), ("scheme", "https"), ("type", "REQ")] },
    -- BrowserSendSec
    GroundBindings.protocolStep sourceTheory 24 (by decide) {
      fresh := [("bid", 0), ("cid", 2), ("msgnonce", 12), ("redirnonce", 11)],
      messages := [("adv", m1), ("auth", m2), ("body", m27), ("fragment", m4), ("origin", m29), ("parameters", m30), ("plainCookies", m9), ("referrer", m6), ("secCookies", m9), ("type", m10), ("wid_or_did", m8)],
      publicNames := [("Browser", "Browser"), ("Domain", "auth.example"), ("Path", "AuthEndPoint"), ("method", "POST")] },
    -- SendRequest
    GroundBindings.protocolStep sourceTheory 44 (by decide) {
      fresh := [("nonce", 12), ("redirnonce", 11)],
      messages := [("adv", m1), ("auth", m2), ("body", m27), ("fragment", m4), ("origin", m29), ("parameters", m30), ("plaincookies", m9), ("referrer", m6), ("seccookies", m9), ("window_or_doc_reference", m8)],
      publicNames := [("Browser", "Browser"), ("Domain", "auth.example"), ("Scheme", "https"), ("method", "POST"), ("path", "AuthEndPoint"), ("type", "REQ")] },
    -- GetRequest
    GroundBindings.protocolStep sourceTheory 45 (by decide) {
      fresh := [("nonce", 12)],
      messages := [("adv", m1), ("auth", m2), ("body", m27), ("origin", m29), ("parameters", m30), ("plaincookies", m9), ("referrer", m6), ("seccookies", m9)],
      publicNames := [("Browser", "Browser"), ("Domain", "auth.example"), ("Scheme", "https"), ("method", "POST"), ("path", "AuthEndPoint")] },
    fresh sourceTheory 13,
    -- SuccessfulAuth303
    GroundBindings.protocolStep sourceTheory 77 (by decide) {
      fresh := [("authcode", 13), ("login", 3), ("nonce", 12)],
      messages := [("NewAuth", m2), ("NewReferer", m6), ("adv", m1), ("newPlain", m9), ("newSec", m9), ("origin", m29), ("parameters", m30)],
      publicNames := [("AuthDomain", "auth.example"), ("AuthEndPoint", "AuthEndPoint"), ("Browser", "Browser"), ("ClientDomain", "client.example"), ("RedirectEndPoint", "RedirectEndPoint")] },
    -- SendResponse
    GroundBindings.protocolStep sourceTheory 46 (by decide) {
      fresh := [("nonce", 12)],
      messages := [("adv", m1), ("body", m3), ("location", m39), ("refpolicy", m7), ("setcookiesplain", m9), ("setcookiessec", m9), ("sts", m4)],
      publicNames := [("Browser", "Browser"), ("Domain", "auth.example"), ("Scheme", "https"), ("status", "303")] },
    -- GetResponse
    GroundBindings.protocolStep sourceTheory 47 (by decide) {
      fresh := [("nonce", 12)],
      messages := [("adv", m1), ("body", m3), ("location", m39), ("refpolicy", m7), ("setcookiesplain", m9), ("setcookiessec", m9), ("status", m40), ("sts", m4)],
      publicNames := [("Browser", "Browser"), ("Domain", "auth.example"), ("Scheme", "https")] },
    fresh sourceTheory 14,
    fresh sourceTheory 15,
    fresh sourceTheory 16,
    -- ProcessResponse
    GroundBindings.protocolStep sourceTheory 25 (by decide) {
      fresh := [("bid", 0), ("docprocessingnonce", 16), ("nonce", 12), ("plainprocessingnonce", 14), ("secprocessingnonce", 15)],
      messages := [("STS", m4), ("body", m3), ("location", m39), ("refpolicy", m7), ("setcookiesplain", m9), ("setcookiessec", m9)],
      publicNames := [("Browser", "Browser"), ("Domain", "auth.example"), ("Scheme", "https"), ("status", "303")] },
    -- ProcessCookiesPlainEnd
    GroundBindings.protocolStep sourceTheory 29 (by decide) {
      fresh := [("processid", 14)],
      publicNames := [("Browser", "Browser"), ("Domain", "auth.example")] },
    -- ProcessCookieSecEnd
    GroundBindings.protocolStep sourceTheory 31 (by decide) {
      fresh := [("processid", 15)],
      publicNames := [("Browser", "Browser"), ("Domain", "auth.example")] },
    -- ProcessRedirect
    GroundBindings.protocolStep sourceTheory 35 (by decide) {
      fresh := [("nonce", 12), ("processid", 16), ("redirnonce", 11)],
      messages := [("STS", m4), ("body", m3), ("params", m30), ("path", m13), ("referrer", m6), ("refpolicy", m7), ("reqbody", m27), ("requestfragment", m4), ("requestorigin", m29), ("respfragment", m4), ("respparams", m35), ("resppath", m31)],
      publicNames := [("Browser", "Browser"), ("TLW", "Tlw"), ("method", "POST"), ("requestDomain", "auth.example"), ("requestScheme", "https"), ("respDomain", "client.example"), ("respScheme", "https"), ("status", "303")] },
    -- ProcessRedirectFragmentEmpty
    GroundBindings.protocolStep sourceTheory 36 (by decide) {
      fresh := [("nonce", 12), ("processid", 16), ("redirnonce", 11)],
      messages := [("body", m27), ("referrer", m6), ("refpolicy", m7), ("requestfragment", m4), ("requestorigin", m29), ("respparams", m35), ("resppath", m31)],
      publicNames := [("Browser", "Browser"), ("method", "POST"), ("requestDomain", "auth.example"), ("requestScheme", "https"), ("respDomain", "client.example"), ("respScheme", "https"), ("status", "303")] },
    -- ProcessRedirectOriginFail
    GroundBindings.protocolStep sourceTheory 39 (by decide) {
      fresh := [("nonce", 12), ("processid", 16), ("redirnonce", 11)],
      messages := [("body", m27), ("finalfragment", m4), ("referrer", m6), ("refpolicy", m7), ("requestorigin", m29), ("respparams", m35), ("resppath", m31)],
      publicNames := [("Browser", "Browser"), ("method", "POST"), ("requestDomain", "auth.example"), ("requestScheme", "https"), ("respDomain", "client.example"), ("respScheme", "https"), ("status", "303")] },
    -- ProcessRedirect303BadMethod
    GroundBindings.protocolStep sourceTheory 40 (by decide) {
      fresh := [("nonce", 12), ("processid", 16), ("redirnonce", 11)],
      messages := [("body", m27), ("finalfragment", m4), ("finalorigin", m5), ("referrer", m6), ("refpolicy", m7), ("respparams", m35), ("resppath", m31)],
      publicNames := [("Browser", "Browser"), ("method", "POST"), ("respDomain", "client.example"), ("respScheme", "https")] },
    fresh sourceTheory 17,
    -- ProcessRedirectFinish
    GroundBindings.protocolStep sourceTheory 43 (by decide) {
      fresh := [("msgnonce", 17), ("nonce", 12), ("processid", 16), ("redirnonce", 11)],
      messages := [("body", m3), ("finalfragment", m4), ("finalorigin", m5), ("referrer", m6), ("refpolicy", m7), ("respparams", m35), ("resppath", m31)],
      publicNames := [("Browser", "Browser"), ("Tlw", "Tlw"), ("method", "GET"), ("respDomain", "client.example"), ("respScheme", "https"), ("status", "303")] },
    -- FinishProcessing
    GroundBindings.protocolStep sourceTheory 34 (by decide) {
      fresh := [("bid", 0), ("docprocessid", 16), ("plainprocessid", 14), ("secprocessid", 15)],
      publicNames := [("Browser", "Browser")] },
    -- RefPolChange
    GroundBindings.protocolStep sourceTheory 22 (by decide) {
      fresh := [("msgnonce", 17), ("redirnonce", 11)],
      messages := [("adv", m1), ("auth", m2), ("body", m3), ("fragment", m4), ("origin", m5), ("parameters", m35), ("referrer", m6), ("referrerpolicy", m7), ("wid_or_did", m8)],
      publicNames := [("Browser", "Browser"), ("Domain", "client.example"), ("Path", "RedirectEndPoint"), ("method", "GET"), ("scheme", "https"), ("type", "REQ")] },
    -- BrowserSendSec
    GroundBindings.protocolStep sourceTheory 24 (by decide) {
      fresh := [("bid", 0), ("cid", 1), ("msgnonce", 17), ("redirnonce", 11)],
      messages := [("adv", m1), ("auth", m2), ("body", m3), ("fragment", m4), ("origin", m5), ("parameters", m35), ("plainCookies", m9), ("referrer", m6), ("secCookies", m9), ("type", m10), ("wid_or_did", m8)],
      publicNames := [("Browser", "Browser"), ("Domain", "client.example"), ("Path", "RedirectEndPoint"), ("method", "GET")] },
    -- SendRequest
    GroundBindings.protocolStep sourceTheory 44 (by decide) {
      fresh := [("nonce", 17), ("redirnonce", 11)],
      messages := [("adv", m1), ("auth", m2), ("body", m3), ("fragment", m4), ("origin", m5), ("parameters", m35), ("plaincookies", m9), ("referrer", m6), ("seccookies", m9), ("window_or_doc_reference", m8)],
      publicNames := [("Browser", "Browser"), ("Domain", "client.example"), ("Scheme", "https"), ("method", "GET"), ("path", "RedirectEndPoint"), ("type", "REQ")] },
    -- GetRequest
    GroundBindings.protocolStep sourceTheory 45 (by decide) {
      fresh := [("nonce", 17)],
      messages := [("adv", m1), ("auth", m2), ("body", m3), ("origin", m5), ("parameters", m35), ("plaincookies", m9), ("referrer", m6), ("seccookies", m9)],
      publicNames := [("Browser", "Browser"), ("Domain", "client.example"), ("Scheme", "https"), ("method", "GET"), ("path", "RedirectEndPoint")] },
    fresh sourceTheory 18,
    -- GotRedirected
    GroundBindings.protocolStep sourceTheory 78 (by decide) {
      fresh := [("ClientCredentials", 4), ("authcode", 13), ("nonce", 18), ("recvnonce", 17)],
      messages := [("NewAuth", m2), ("NewReferer", m6), ("adv", m1), ("newPlain", m9), ("newSec", m9), ("newbody", m3), ("origin", m5), ("parameters", m30)],
      publicNames := [("AuthDomain", "auth.example"), ("Browser", "Browser"), ("ClientDomain", "client.example"), ("RedirectEndPoint", "RedirectEndPoint"), ("TokenEndPoint", "TokenEndPoint")] } ]

private abbrev E := sourceTheory.sig.equations
private abbrev M := Message
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
private abbrev lit (s : String) : M := .pub s.toUTF8
private def observed (name : String) (xs : List (MsgE FV PV E)) (q : Rat) :=
  (actionsTrace witness).actionOccursAt ⟨name,false,xs⟩ q

theorem ok : TamarinDyLean.SigOK sourceTheory.sig :=
  .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

private theorem litInj {s t : String} (same : cls (lit s) = cls (lit t)) : s = t :=
  String.toByteArray_inj.mp (Term.pub.inj (TamarinDyLean.freeMessage_injective ok rfl rfl rfl same))

private theorem law_NoUninit : Models sourceTheory.sig (actionsTrace witness) OAuth.NoUninit.deep := by
  intro θ _ v0 seen
  exact (absent (steps := witness) (f := _) (by rfl) seen).elim

private theorem law_AdhereToSTS : Models sourceTheory.sig (actionsTrace witness) OAuth.AdhereToSTS.deep := by
  intro θ _ v0 _ v1 _ v2 seen
  exact (absent (steps := witness) (f := _) (by rfl) seen).elim

private theorem law_Restr_ProcessCookiesPlainLoopReplace_1 : Models sourceTheory.sig (actionsTrace witness) OAuth.Restr_ProcessCookiesPlainLoopReplace_1.deep := by
  intro θ _ v0 _ v1 seen
  exact (absent (steps := witness) (f := _) (by rfl) seen).elim

private theorem possibilities_Restr_ProcessResponseREQ_1 {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Restr_ProcessResponseREQ_1" xs q) :
    (q = 33 ∧ xs = [cls m21.term, cls m21.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(33, [m21.term, m21.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_Restr_ProcessResponseREQ_1 : Models sourceTheory.sig (actionsTrace witness) OAuth.Restr_ProcessResponseREQ_1.deep := by
  intro θ _ v0 _ v1 v2 _ seen
  obtain ⟨_,fields⟩ := possibilities_Restr_ProcessResponseREQ_1 seen
  change [cls v0,cls v2] = [cls (lit "200"), cls (lit "200")] at fields
  simp only [List.cons.injEq,and_true] at fields
  rintro (eq | eq)
  · exact (by decide : "200" ≠ "303") (litInj (fields.1.symm.trans (Msg.cls_eq_iff.mpr eq)))
  · exact (by decide : "200" ≠ "307") (litInj (fields.2.symm.trans (Msg.cls_eq_iff.mpr eq)))

private theorem law_Restr_ProcessResponseXHR_1 : Models sourceTheory.sig (actionsTrace witness) OAuth.Restr_ProcessResponseXHR_1.deep := by
  intro θ _ v0 _ v1 v2 _ seen
  exact (absent (steps := witness) (f := _) (by rfl) seen).elim

private theorem possibilities_Restr_ProcessRedirect_1 {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Restr_ProcessRedirect_1" xs q) :
    (q = 53 ∧ xs = [cls m40.term, cls m40.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(53, [m40.term, m40.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_Restr_ProcessRedirect_1 : Models sourceTheory.sig (actionsTrace witness) OAuth.Restr_ProcessRedirect_1.deep := by
  intro θ _ v0 _ v1 v2 _ seen
  obtain ⟨_,fields⟩ := possibilities_Restr_ProcessRedirect_1 seen
  change [cls v0,cls v2] = [cls (lit "303"), cls (lit "303")] at fields
  simp only [List.cons.injEq,and_true] at fields
  exact Or.inl (Msg.cls_eq_iff.mp fields.1)

private theorem law_Restr_ProcessRedirectFragmentGiven_1 : Models sourceTheory.sig (actionsTrace witness) OAuth.Restr_ProcessRedirectFragmentGiven_1.deep := by
  intro θ _ v0 _ v1 seen
  exact (absent (steps := witness) (f := _) (by rfl) seen).elim

private theorem possibilities_Restr_ProcessRedirect303BadMethod_1 {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Restr_ProcessRedirect303BadMethod_1" xs q) :
    (q = 56 ∧ xs = [cls m41.term, cls m41.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(56, [m41.term, m41.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_Restr_ProcessRedirect303BadMethod_1 : Models sourceTheory.sig (actionsTrace witness) OAuth.Restr_ProcessRedirect303BadMethod_1.deep := by
  intro θ _ v0 _ v1 v2 _ seen
  obtain ⟨_,fields⟩ := possibilities_Restr_ProcessRedirect303BadMethod_1 seen
  change [cls v0,cls v2] = [cls (lit "POST"), cls (lit "POST")] at fields
  simp only [List.cons.injEq,and_true] at fields
  rintro (eq | eq)
  · exact (by decide : "POST" ≠ "GET") (litInj (fields.1.symm.trans (Msg.cls_eq_iff.mpr eq)))
  · exact (by decide : "POST" ≠ "HEAD") (litInj (fields.2.symm.trans (Msg.cls_eq_iff.mpr eq)))

private theorem law_Restr_ProcessRedirect303_1 : Models sourceTheory.sig (actionsTrace witness) OAuth.Restr_ProcessRedirect303_1.deep := by
  intro θ _ v0 _ v1 v2 _ seen
  exact (absent (steps := witness) (f := _) (by rfl) seen).elim

private theorem law_OriginRedirect : Models sourceTheory.sig (actionsTrace witness) OAuth.OriginRedirect.deep := by
  intro θ _ v0 _ v1 _ v2 _ v3 _ v4 _ v5 _ v6 seen
  exact (absent (steps := witness) (f := _) (by rfl) seen).elim

private theorem possibilities_OriginRedirectRestrictionFail {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "OriginRedirectRestrictionFail" xs q) :
    (q = 55 ∧ xs = [cls m29.term, cls m12.term, cls m28.term, cls m14.term, cls m28.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(55, [m29.term, m12.term, m28.term, m14.term, m28.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_OriginRedirectFail : Models sourceTheory.sig (actionsTrace witness) OAuth.OriginRedirectFail.deep := by
  intro θ _ v0 _ v1 _ v2 _ v3 _ v4 _ v5 _ v6 seen
  obtain ⟨_,fields⟩ := possibilities_OriginRedirectRestrictionFail seen
  change [cls (.app "pair" [v0,v1]),cls v2,cls v3,cls v4,cls v5] =
    [cls (.app "pair" [lit "https",lit "client.example"]),cls (lit "auth.example"),cls (lit "https"),cls (lit "client.example"),cls (lit "https")] at fields
  simp only [List.cons.injEq,and_true] at fields
  have domain := congrArg (fun x => MsgE.applySym "snd" [x]) fields.1
  simp only [TupleTags.right_pair (by decide : Tamarin.Semantics.Signature.pairing.rules[1] ∈ E)] at domain
  rintro (⟨_,deq⟩ | ⟨_,deq⟩)
  · exact (by decide : "client.example" ≠ "auth.example") (litInj (domain.symm.trans ((Msg.cls_eq_iff.mpr deq).trans fields.2.1)))
  · exact (by decide : "client.example" ≠ "auth.example") (litInj (fields.2.2.2.1.symm.trans ((Msg.cls_eq_iff.mpr deq).trans fields.2.1)))

private theorem law_Restr_AdversaryRunScriptHrefIframe_1 : Models sourceTheory.sig (actionsTrace witness) OAuth.Restr_AdversaryRunScriptHrefIframe_1.deep := by
  intro θ _ v0 _ v1 v2 _ v3 _ seen
  exact (absent (steps := witness) (f := _) (by rfl) seen).elim

private theorem law_Restr_AdversaryRunScriptXHRGetHead_1 : Models sourceTheory.sig (actionsTrace witness) OAuth.Restr_AdversaryRunScriptXHRGetHead_1.deep := by
  intro θ _ v0 _ v1 v2 _ seen
  exact (absent (steps := witness) (f := _) (by rfl) seen).elim

private theorem law_Restr_AdversaryRunScriptXHROther_1 : Models sourceTheory.sig (actionsTrace witness) OAuth.Restr_AdversaryRunScriptXHROther_1.deep := by
  intro θ _ v0 _ v1 v2 _ v3 _ v4 _ v5 _ seen
  exact (absent (steps := witness) (f := _) (by rfl) seen).elim

private theorem law_Restr_AdversaryRunScriptPostMsg_1 : Models sourceTheory.sig (actionsTrace witness) OAuth.Restr_AdversaryRunScriptPostMsg_1.deep := by
  intro θ _ v0 _ v1 seen
  exact (absent (steps := witness) (f := _) (by rfl) seen).elim

private theorem law_OnlyOnce : Models sourceTheory.sig (actionsTrace witness) OAuth.OnlyOnce.deep := by
  intro θ _ v0 _ v1 v2 seen
  exact (dependency_sound ok rfl rep witness "OnlyOnce" [0] [] true (by decide +kernel) seen.1 seen.2 rfl).1 rfl

private theorem law_Equality : Models sourceTheory.sig (actionsTrace witness) OAuth.Equality.deep := by
  intro θ _ v0 _ v1 _ v2 seen
  exact (absent (steps := witness) (f := _) (by rfl) seen).elim

private theorem law_Init : Models sourceTheory.sig (actionsTrace witness) OAuth.Init.deep := by
  intro θ _ v0 _ v1 seen
  exact (absent (steps := witness) (f := _) (by rfl) seen).elim

private theorem possibilities_Restr_SetupEndPointsAuth_1 {q : Rat} {xs : List (MsgE FV PV sourceTheory.sig.equations)}
    (h : observed "Restr_SetupEndPointsAuth_1" xs q) :
    (q = 11 ∧ xs = [cls m13.term, cls m42.term]) := by
  obtain ⟨row, hr, hq, ha⟩ := row_of_occurs h
  change row ∈ [(11, [m13.term, m42.term])] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  · exact ⟨hq, ha.symm⟩

private theorem law_Restr_SetupEndPointsAuth_1 : Models sourceTheory.sig (actionsTrace witness) OAuth.Restr_SetupEndPointsAuth_1.deep := by
  intro θ _ v0 _ v1 v2 _ seen
  obtain ⟨_,fields⟩ := possibilities_Restr_SetupEndPointsAuth_1 seen
  change [cls v0,cls v2] = [cls (lit "AuthEndPoint"), cls (lit "TokenEndPoint")] at fields
  simp only [List.cons.injEq,and_true] at fields
  intro eq
  exact (by decide : "AuthEndPoint" ≠ "TokenEndPoint") (litInj (fields.1.symm.trans ((Msg.cls_eq_iff.mpr eq).trans fields.2)))

theorem admissible : sourceTheory.IsAdmissibleTrace (actionsTrace witness) := by
  refine ⟨isTraceWith_distinctFresh (rep := rep) («as» := witness) (by decide +kernel) (by decide +kernel) (TamarinDyLean.fresh_cls_inj ok), ?_⟩
  intro r hr
  change r ∈ [OAuth.NoUninit.deep, OAuth.AdhereToSTS.deep, OAuth.Restr_ProcessCookiesPlainLoopReplace_1.deep, OAuth.Restr_ProcessResponseREQ_1.deep, OAuth.Restr_ProcessResponseXHR_1.deep, OAuth.Restr_ProcessRedirect_1.deep, OAuth.Restr_ProcessRedirectFragmentGiven_1.deep, OAuth.Restr_ProcessRedirect303BadMethod_1.deep, OAuth.Restr_ProcessRedirect303_1.deep, OAuth.OriginRedirect.deep, OAuth.OriginRedirectFail.deep, OAuth.Restr_AdversaryRunScriptHrefIframe_1.deep, OAuth.Restr_AdversaryRunScriptXHRGetHead_1.deep, OAuth.Restr_AdversaryRunScriptXHROther_1.deep, OAuth.Restr_AdversaryRunScriptPostMsg_1.deep, OAuth.OnlyOnce.deep, OAuth.Equality.deep, OAuth.Init.deep, OAuth.Restr_SetupEndPointsAuth_1.deep] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact law_NoUninit
  · exact law_AdhereToSTS
  · exact law_Restr_ProcessCookiesPlainLoopReplace_1
  · exact law_Restr_ProcessResponseREQ_1
  · exact law_Restr_ProcessResponseXHR_1
  · exact law_Restr_ProcessRedirect_1
  · exact law_Restr_ProcessRedirectFragmentGiven_1
  · exact law_Restr_ProcessRedirect303BadMethod_1
  · exact law_Restr_ProcessRedirect303_1
  · exact law_OriginRedirect
  · exact law_OriginRedirectFail
  · exact law_Restr_AdversaryRunScriptHrefIframe_1
  · exact law_Restr_AdversaryRunScriptXHRGetHead_1
  · exact law_Restr_AdversaryRunScriptXHROther_1
  · exact law_Restr_AdversaryRunScriptPostMsg_1
  · exact law_OnlyOnce
  · exact law_Equality
  · exact law_Init
  · exact law_Restr_SetupEndPointsAuth_1

end OAuth.Login
