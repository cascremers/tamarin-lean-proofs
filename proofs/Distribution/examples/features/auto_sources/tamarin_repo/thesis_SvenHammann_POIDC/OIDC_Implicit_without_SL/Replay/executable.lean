-- The replay of Tamarin's trace for lemma `executable` of `examples/features/auto-sources/tamarin-repo/thesis-SvenHammann-POIDC/OIDC_Implicit-without-SL.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.tamarin_repo.thesis_SvenHammann_POIDC.OIDC_Implicit_without_SL.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.tamarin_repo.thesis_SvenHammann_POIDC.OIDC_Implicit_without_SL.ReplayModel

set_option tamarin.corpusLemmas true

namespace OIDC_Implicit.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 0), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"authEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP")]
def i1 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"authEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP")]
def i2 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 9), (⟨"User", .pub⟩, .pub "$User")]
def i3 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 9), (⟨"browser_ID_TLS", .fresh⟩, .fresh 12), (⟨"Server", .pub⟩, .pub "$IdP"), (⟨"User", .pub⟩, .pub "$User")]
def i4 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [11])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 9), (⟨"browser_ID_TLS", .fresh⟩, .fresh 16), (⟨"Server", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User")]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [11])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"userSecret", .fresh⟩, .fresh 20), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"User", .pub⟩, .pub "$User"), (⟨"userID", .pub⟩, .pub "$userID")]
def i6 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 9), (⟨"userSecret", .fresh⟩, .fresh 20), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User"), (⟨"userID", .pub⟩, .pub "$userID")]
def i7 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [11, 22])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 9), (⟨"browser_ID_TLS", .fresh⟩, .fresh 16), (⟨"message", .msg⟩, .app "pair" [.pub "loginWith", .pub "$IdP"]), (⟨"Server", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User")]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [25, 11, 18])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"browser_ID_TLS", .fresh⟩, .fresh 16), (⟨"nonce", .fresh⟩, .fresh 28), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"authEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP")]
def i9 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [27, 19, 7])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"browser_ID_TLS1", .fresh⟩, .fresh 16), (⟨"browser_ID_TLS2", .fresh⟩, .fresh 12), (⟨"browserID", .msg⟩, .fresh 9), (⟨"message", .msg⟩, .app "pair" [.pub "authRequest", .app "pair" [.pub "$client_id", .app "pair" [.pub "$redirect_uri_RP", .app "pair" [.pub "$authEP_uri_IdP", .fresh 28]]]]), (⟨"Server1", .pub⟩, .pub "$RP"), (⟨"Server2", .pub⟩, .pub "$IdP"), (⟨"uri", .pub⟩, .pub "$authEP_uri_IdP")]
def i10 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [30, 18, 14, 3])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"browser_ID_TLS", .fresh⟩, .fresh 12), (⟨"nonce", .msg⟩, .fresh 28), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"authEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP")]
def i11 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [33, 15, 7])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 9), (⟨"browser_ID_TLS", .fresh⟩, .fresh 12), (⟨"message", .msg⟩, .app "pair" [.pub "pleaseAuthenticate", .pub "$IdP"]), (⟨"Server", .pub⟩, .pub "$IdP"), (⟨"User", .pub⟩, .pub "$User")]
def i12 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [36, 14, 11])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 9), (⟨"userSecret", .fresh⟩, .fresh 20), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User"), (⟨"userID", .pub⟩, .pub "$userID")]
def i13 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [38, 24, 22])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 9), (⟨"browser_ID_TLS", .fresh⟩, .fresh 12), (⟨"message", .msg⟩, .app "pair" [.pub "IAuthenticate", .app "pair" [.pub "$User", .fresh 20]]), (⟨"Server", .pub⟩, .pub "$IdP"), (⟨"User", .pub⟩, .pub "$User")]
def i14 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [40, 11, 14])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"browser_ID_TLS", .fresh⟩, .fresh 12), (⟨"consent_nonce", .fresh⟩, .fresh 44), (⟨"userSecret", .fresh⟩, .fresh 20), (⟨"nonce", .msg⟩, .fresh 28), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User"), (⟨"authEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP"), (⟨"userID", .pub⟩, .pub "$userID")]
def i15 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [43, 35, 22])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 9), (⟨"browser_ID_TLS", .fresh⟩, .fresh 12), (⟨"message", .msg⟩, .app "pair" [.pub "pleaseGiveConsent", .app "pair" [.pub "$IdP", .app "pair" [.pub "$RP", .app "pair" [.pub "$User", .fresh 44]]]]), (⟨"Server", .pub⟩, .pub "$IdP"), (⟨"User", .pub⟩, .pub "$User")]
def i16 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [46, 14, 11])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 9), (⟨"userSecret", .fresh⟩, .fresh 20), (⟨"consent_nonce", .msg⟩, .fresh 44), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User")]
def i17 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [49, 41])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 9), (⟨"browser_ID_TLS", .fresh⟩, .fresh 12), (⟨"message", .msg⟩, .app "pair" [.pub "Consent", .app "pair" [.pub "$IdP", .app "pair" [.pub "$RP", .app "pair" [.pub "$User", .fresh 44]]]]), (⟨"Server", .pub⟩, .pub "$IdP"), (⟨"User", .pub⟩, .pub "$User")]
def i18 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [51, 11, 14])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"browser_ID_TLS", .fresh⟩, .fresh 12), (⟨"consent_nonce", .fresh⟩, .fresh 44), (⟨"ltk", .fresh⟩, .fresh 0), (⟨"userSecret", .fresh⟩, .fresh 20), (⟨"nonce", .msg⟩, .fresh 28), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User"), (⟨"authEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP"), (⟨"userID", .pub⟩, .pub "$userID")]
def i19 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [53, 47, 4])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"browser_ID_TLS1", .fresh⟩, .fresh 12), (⟨"browser_ID_TLS2", .fresh⟩, .fresh 16), (⟨"browserID", .msg⟩, .fresh 9), (⟨"message", .msg⟩, .app "pair" [.pub "AuthResponse", .app "pair" [.app "pair" [.pub "id_token", .app "pair" [.app "pair" [.pub "iss", .pub "$IdP"], .app "pair" [.app "pair" [.pub "sub", .pub "$userID"], .app "pair" [.app "pair" [.pub "aud", .pub "$client_id"], .app "pair" [.pub "nonce", .fresh 28]]]]], .app "sign_u" [.app "pair" [.pub "id_token", .app "pair" [.app "pair" [.pub "iss", .pub "$IdP"], .app "pair" [.app "pair" [.pub "sub", .pub "$userID"], .app "pair" [.app "pair" [.pub "aud", .pub "$client_id"], .app "pair" [.pub "nonce", .fresh 28]]]]], .pub "0", .fresh 0]]]), (⟨"Server1", .pub⟩, .pub "$IdP"), (⟨"Server2", .pub⟩, .pub "$RP"), (⟨"uri", .pub⟩, .pub "$redirect_uri_RP")]
def i20 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [55, 14, 18, 8])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"browser_ID_TLS", .fresh⟩, .fresh 16), (⟨"nonce", .fresh⟩, .fresh 28), (⟨"id_token_sig", .msg⟩, .app "sign_u" [.app "pair" [.pub "id_token", .app "pair" [.app "pair" [.pub "iss", .pub "$IdP"], .app "pair" [.app "pair" [.pub "sub", .pub "$userID"], .app "pair" [.app "pair" [.pub "aud", .pub "$client_id"], .app "pair" [.pub "nonce", .fresh 28]]]]], .pub "0", .fresh 0]), (⟨"pk_idp", .msg⟩, .app "pk" [.fresh 0]), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"authEP_uri_IdP", .pub⟩, .pub "$authEP_uri_IdP"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP"), (⟨"userID", .pub⟩, .pub "$userID")]
def i21 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [57, 31, 5])⟩
def s21 : ExecTrace := runStep transition s20 i21

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig OIDC_Implicit.Initialization_IdP.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig OIDC_Implicit.Registration_RP.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig OIDC_Implicit.Init_Browser.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig OIDC_Implicit.Init_TLS_Session.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig OIDC_Implicit.Init_TLS_Session.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig OIDC_Implicit.User_registers_at_IdP.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig OIDC_Implicit.User_starts_Session.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig OIDC_Implicit.Browser_Performs_User_Action.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig OIDC_Implicit.AuthRequest_RP.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig OIDC_Implicit.Browser_Redirects_To_URI.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig OIDC_Implicit.AuthRequest_IdP.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig OIDC_Implicit.Browser_Shows.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig OIDC_Implicit.User_Authenticates.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig OIDC_Implicit.Browser_Performs_User_Action.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig OIDC_Implicit.IdP_asks_for_Consent.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig OIDC_Implicit.Browser_Shows.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig OIDC_Implicit.User_Gives_Consent.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig OIDC_Implicit.Browser_Performs_User_Action.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig OIDC_Implicit.Authentication_Response_IdP.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig OIDC_Implicit.Browser_Redirects_To_URI.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig OIDC_Implicit.RP_gets_idToken.deep bs21 (by native_decide) (by native_decide))

theorem reachable : s21.Reachable transition := r21

theorem linear : Linear TamarinDyLean.DFact s21 := linear_of_nodup s21 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s21).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s21 OIDC_Implicit.executable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s21))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s21 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : OIDC_Implicit.executable := (semantics_iff OIDC_Implicit.executable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s21, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s21) (by native_decide)⟩
end OIDC_Implicit.Replay
