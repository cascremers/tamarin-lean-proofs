-- The replay of Tamarin's trace for lemma `executable` of `examples/thesis-SvenHammann-POIDC/OIDC_CodeFlow_with_ClientSecret.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_SvenHammann_POIDC.OIDC_CodeFlow_with_ClientSecret.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_SvenHammann_POIDC.OIDC_CodeFlow_with_ClientSecret.ReplayModel

set_option tamarin.corpusLemmas true

namespace OIDC_CodeFlow_with_ClientSecret.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"userSecret", .fresh⟩, .fresh 0), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"User", .pub⟩, .pub "$User"), (⟨"userID", .pub⟩, .pub "$userID")]
def i1 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 3), (⟨"User", .pub⟩, .pub "$User")]
def i2 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 3), (⟨"client_ID_TLS_Browser", .fresh⟩, .fresh 6), (⟨"Server", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User")]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [5])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 3), (⟨"client_ID_TLS_Browser", .fresh⟩, .fresh 6), (⟨"Server", .pub⟩, .pub "$RP")]
def i4 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [8])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 3), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User")]
def i5 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [5])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 3), (⟨"client_ID_TLS_Browser", .fresh⟩, .fresh 6), (⟨"message", .msg⟩, .app "pair" [.pub "loginWith", .pub "$IdP"]), (⟨"Server", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User")]
def i6 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [13, 5, 8])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 16), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"authEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP"), (⟨"tokenEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP")]
def i7 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"client_Secret", .fresh⟩, .fresh 24), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"authEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP"), (⟨"tokenEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP")]
def i8 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [18])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"client_ID_TLS_Browser", .fresh⟩, .fresh 6), (⟨"client_Secret", .fresh⟩, .fresh 24), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"authEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP"), (⟨"tokenEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP")]
def i9 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [15, 10, 26])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"client_ID_TLS", .fresh⟩, .fresh 32), (⟨"Client", .pub⟩, .pub "$RP"), (⟨"Server", .pub⟩, .pub "$IdP")]
def i10 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"client_ID_TLS", .fresh⟩, .fresh 32), (⟨"Client", .pub⟩, .pub "$RP"), (⟨"Server", .pub⟩, .pub "$IdP")]
def i11 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [34])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 3), (⟨"client_ID_TLS_Browser", .fresh⟩, .fresh 37), (⟨"Server", .pub⟩, .pub "$IdP"), (⟨"User", .pub⟩, .pub "$User")]
def i12 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [5])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 3), (⟨"client_ID_TLS_Browser", .fresh⟩, .fresh 37), (⟨"Server", .pub⟩, .pub "$IdP")]
def i13 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [39])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"client_ID_TLS_Browser1", .fresh⟩, .fresh 6), (⟨"client_ID_TLS_Browser2", .fresh⟩, .fresh 37), (⟨"browserID", .msg⟩, .fresh 3), (⟨"message", .msg⟩, .app "pair" [.pub "authRequest", .app "pair" [.pub "$client_id", .app "pair" [.pub "$redirect_uri_RP", .pub "$authEP_uri_IdP"]]]), (⟨"Server1", .pub⟩, .pub "$RP"), (⟨"Server2", .pub⟩, .pub "$IdP"), (⟨"uri", .pub⟩, .pub "$authEP_uri_IdP")]
def i14 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [30, 8, 39, 19])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"client_ID_TLS_Browser", .fresh⟩, .fresh 37), (⟨"client_Secret", .fresh⟩, .fresh 24), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"authEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP"), (⟨"tokenEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP")]
def i15 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [43, 41, 26])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 3), (⟨"client_ID_TLS_Browser", .fresh⟩, .fresh 37), (⟨"message", .msg⟩, .app "pair" [.pub "pleaseAuthenticate", .pub "$IdP"]), (⟨"Server", .pub⟩, .pub "$IdP"), (⟨"User", .pub⟩, .pub "$User")]
def i16 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [46, 39, 5])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 3), (⟨"userSecret", .fresh⟩, .fresh 0), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User"), (⟨"userID", .pub⟩, .pub "$userID")]
def i17 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [48, 12, 2])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 3), (⟨"client_ID_TLS_Browser", .fresh⟩, .fresh 37), (⟨"message", .msg⟩, .app "pair" [.pub "IAuthenticate", .app "pair" [.pub "$User", .fresh 0]]), (⟨"Server", .pub⟩, .pub "$IdP"), (⟨"User", .pub⟩, .pub "$User")]
def i18 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [50, 5, 39])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"client_ID_TLS_Browser", .fresh⟩, .fresh 37), (⟨"client_Secret", .fresh⟩, .fresh 24), (⟨"consent_nonce", .fresh⟩, .fresh 54), (⟨"userSecret", .fresh⟩, .fresh 0), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User"), (⟨"authEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP"), (⟨"tokenEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP"), (⟨"userID", .pub⟩, .pub "$userID")]
def i19 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [53, 45, 2])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 3), (⟨"client_ID_TLS_Browser", .fresh⟩, .fresh 37), (⟨"message", .msg⟩, .app "pair" [.pub "pleaseGiveConsent", .app "pair" [.pub "$IdP", .app "pair" [.pub "$RP", .app "pair" [.pub "$User", .fresh 54]]]]), (⟨"Server", .pub⟩, .pub "$IdP"), (⟨"User", .pub⟩, .pub "$User")]
def i20 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [56, 39, 5])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 3), (⟨"userSecret", .fresh⟩, .fresh 0), (⟨"consent_nonce", .msg⟩, .fresh 54), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User")]
def i21 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [59, 51])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 3), (⟨"client_ID_TLS_Browser", .fresh⟩, .fresh 37), (⟨"message", .msg⟩, .app "pair" [.pub "Consent", .app "pair" [.pub "$IdP", .app "pair" [.pub "$RP", .app "pair" [.pub "$User", .fresh 54]]]]), (⟨"Server", .pub⟩, .pub "$IdP"), (⟨"User", .pub⟩, .pub "$User")]
def i22 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [61, 5, 39])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"client_ID_TLS_Browser", .fresh⟩, .fresh 37), (⟨"client_Secret", .fresh⟩, .fresh 24), (⟨"code", .fresh⟩, .fresh 64), (⟨"consent_nonce", .fresh⟩, .fresh 54), (⟨"userSecret", .fresh⟩, .fresh 0), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User"), (⟨"authEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP"), (⟨"tokenEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP"), (⟨"userID", .pub⟩, .pub "$userID")]
def i23 : transition.Input := ⟨.rule ⟨28, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [63, 57])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"client_ID_TLS_Browser1", .fresh⟩, .fresh 37), (⟨"client_ID_TLS_Browser2", .fresh⟩, .fresh 6), (⟨"browserID", .msg⟩, .fresh 3), (⟨"message", .msg⟩, .app "pair" [.pub "AuthResponse", .app "pair" [.fresh 64, .pub "$IdP"]]), (⟨"Server1", .pub⟩, .pub "$IdP"), (⟨"Server2", .pub⟩, .pub "$RP"), (⟨"uri", .pub⟩, .pub "$redirect_uri_RP")]
def i24 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [66, 39, 8, 27])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"client_ID_TLS_Browser", .fresh⟩, .fresh 6), (⟨"client_ID_TLS_RP", .fresh⟩, .fresh 32), (⟨"client_Secret", .fresh⟩, .fresh 24), (⟨"code", .msg⟩, .fresh 64), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"authEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP"), (⟨"tokenEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP")]
def i25 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [69, 31, 19, 34])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"client_ID_TLS_Browser", .fresh⟩, .fresh 37), (⟨"client_ID_TLS_RP", .fresh⟩, .fresh 32), (⟨"client_Secret", .fresh⟩, .fresh 24), (⟨"code", .fresh⟩, .fresh 64), (⟨"consent_nonce", .fresh⟩, .fresh 54), (⟨"ltk", .fresh⟩, .fresh 16), (⟨"userSecret", .fresh⟩, .fresh 0), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"Server", .pub⟩, .pub "$IdP"), (⟨"User", .pub⟩, .pub "$User"), (⟨"authEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP"), (⟨"userID", .pub⟩, .pub "$userID")]
def i26 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [71, 67, 21, 36])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"client_ID_TLS_Browser", .fresh⟩, .fresh 6), (⟨"client_ID_TLS_IdP", .fresh⟩, .fresh 32), (⟨"client_Secret", .fresh⟩, .fresh 24), (⟨"code", .msg⟩, .fresh 64), (⟨"id_token_sig", .msg⟩, .app "sign_u" [.app "pair" [.pub "idToken", .app "pair" [.app "pair" [.pub "iss", .pub "$IdP"], .app "pair" [.app "pair" [.pub "sub", .pub "$userID"], .app "pair" [.pub "aud", .pub "$client_id"]]]], .pub "0", .fresh 16]), (⟨"pk_idp", .msg⟩, .app "pk" [.fresh 16]), (⟨"userID", .msg⟩, .pub "$userID"), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"authEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP"), (⟨"tokenEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP")]
def i27 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [74, 72, 22])⟩
def s27 : ExecTrace := runStep transition s26 i27

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.User_registers_at_IdP.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Init_Browser.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Hello_Browser_TLS.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Hello_Server_TLS_with_Browser.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.User_starts_Session.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Browser_Redirects_to_name.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Initialization_IdP.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Registration_RP.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.AuthRequest_RP.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Hello_Client_TLS.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Hello_Server_TLS_with_Server.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Hello_Browser_TLS.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Hello_Server_TLS_with_Browser.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Browser_Redirects_to_uri.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.AuthRequest_IdP.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Browser_Shows.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.User_Authenticates.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Browser_Redirects_to_name.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.IdP_asks_for_Consent.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Browser_Shows.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.User_Gives_Consent.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Browser_Redirects_to_name.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Authentication_Response_IdP.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Browser_Redirects_to_uri.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Token_Request_RP.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.Token_Response_IdP.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig OIDC_CodeFlow_with_ClientSecret.RP_gets_idToken.deep bs27 (by native_decide) (by native_decide))

theorem reachable : s27.Reachable transition := r27

theorem linear : Linear TamarinDyLean.DFact s27 := linear_of_nodup s27 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s27).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s27 OIDC_CodeFlow_with_ClientSecret.executable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s27))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s27 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : OIDC_CodeFlow_with_ClientSecret.executable := (semantics_iff OIDC_CodeFlow_with_ClientSecret.executable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s27, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s27) (by native_decide)⟩
end OIDC_CodeFlow_with_ClientSecret.Replay
