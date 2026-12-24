-- The replay of Tamarin's trace for lemma `executable` of `examples/thesis-SvenHammann-POIDC/POIDC_CMB.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_SvenHammann_POIDC.POIDC_CMB.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_SvenHammann_POIDC.POIDC_CMB.ReplayModel

set_option tamarin.corpusLemmas true

namespace POIDC_CMB.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 0), (⟨"User", .pub⟩, .pub "$User")]
def i1 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 0), (⟨"browser_ID_TLS", .fresh⟩, .fresh 3), (⟨"Server", .pub⟩, .pub "$IdP"), (⟨"User", .pub⟩, .pub "$User")]
def i2 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 0), (⟨"browser_ID_TLS", .fresh⟩, .fresh 7), (⟨"Server", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User")]
def i3 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"skU", .fresh⟩, .fresh 12), (⟨"userSecret", .fresh⟩, .fresh 11), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"User", .pub⟩, .pub "$User"), (⟨"userID", .pub⟩, .pub "$userID")]
def i4 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 0), (⟨"userSecret", .fresh⟩, .fresh 11), (⟨"pkU", .msg⟩, .app "pk" [.fresh 12]), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User"), (⟨"userID", .pub⟩, .pub "$userID")]
def i5 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [2, 14])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 0), (⟨"browser_ID_TLS", .fresh⟩, .fresh 7), (⟨"message", .msg⟩, .app "pair" [.pub "loginWith", .pub "$IdP"]), (⟨"Server", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User")]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [19, 2, 9])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ltkIdP", .fresh⟩, .fresh 22), (⟨"skAggr", .fresh⟩, .fresh 23), (⟨"IdP", .pub⟩, .pub "$IdP")]
def i7 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 22), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP")]
def i8 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [25, 26])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"browser_ID_TLS", .fresh⟩, .fresh 7), (⟨"nonce", .fresh⟩, .fresh 35), (⟨"binding_sig", .msg⟩, .app "sign_u" [.app "pair" [.pub "client_id_binding", .app "pair" [.pub "$RP", .app "pair" [.pub "$client_id", .pub "$redirect_uri_RP"]]], .pub "0", .fresh 22]), (⟨"client_id_binding", .msg⟩, .app "pair" [.pub "client_id_binding", .app "pair" [.pub "$RP", .app "pair" [.pub "$client_id", .pub "$redirect_uri_RP"]]]), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP")]
def i9 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [21, 10, 32])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 0), (⟨"browser_ID_TLS_RP", .fresh⟩, .fresh 7), (⟨"binding_sig", .msg⟩, .app "sign_u" [.app "pair" [.pub "client_id_binding", .app "pair" [.pub "$RP", .app "pair" [.pub "$client_id", .pub "$redirect_uri_RP"]]], .pub "0", .fresh 22]), (⟨"clientID", .msg⟩, .pub "$client_id"), (⟨"nonce", .msg⟩, .fresh 35), (⟨"pk_idp", .msg⟩, .app "pk" [.fresh 22]), (⟨"redirect_uri_RP", .msg⟩, .pub "$redirect_uri_RP"), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"RPFromBinding", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User")]
def i10 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [37, 2, 9, 27])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 0), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User")]
def i11 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [40, 18])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 0), (⟨"browser_ID_TLS_IdP", .fresh⟩, .fresh 3), (⟨"rndA", .fresh⟩, .fresh 46), (⟨"rndU", .fresh⟩, .fresh 45), (⟨"userSecret", .fresh⟩, .fresh 11), (⟨"nonce", .msg⟩, .fresh 35), (⟨"pkAggr", .msg⟩, .app "pk" [.fresh 23]), (⟨"pkU", .msg⟩, .app "pk" [.fresh 12]), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RPFromBinding", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP"), (⟨"userID", .pub⟩, .pub "$userID")]
def i12 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [43, 2, 5, 41, 14, 28])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"browser_ID_TLS", .fresh⟩, .fresh 3), (⟨"ltk", .fresh⟩, .fresh 22), (⟨"userSecret", .fresh⟩, .fresh 11), (⟨"masked_client_id", .msg⟩, .app "pair" [.app "raenc" [.app "pair" [.pub "$client_id", .fresh 35], .fresh 45, .app "pk" [.fresh 12]], .app "raenc" [.app "pair" [.pub "$client_id", .fresh 35], .fresh 46, .app "pk" [.fresh 23]]]), (⟨"pkAggr", .msg⟩, .app "pk" [.fresh 23]), (⟨"pkU", .msg⟩, .app "pk" [.fresh 12]), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"User", .pub⟩, .pub "$User"), (⟨"userID", .pub⟩, .pub "$userID")]
def i13 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [48, 14, 25, 6, 26, 28])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"browserID", .fresh⟩, .fresh 0), (⟨"browser_ID_TLS_IdP", .fresh⟩, .fresh 3), (⟨"browser_ID_TLS_RP", .fresh⟩, .fresh 7), (⟨"rndA", .fresh⟩, .fresh 46), (⟨"rndU", .fresh⟩, .fresh 45), (⟨"id_token_sig", .msg⟩, .app "sign_u" [.app "pair" [.pub "private_id_token", .app "pair" [.app "pair" [.pub "iss", .pub "$IdP"], .app "pair" [.app "pair" [.pub "sub", .pub "$userID"], .app "pair" [.app "pair" [.pub "private_aud", .app "pair" [.app "raenc" [.app "pair" [.pub "$client_id", .fresh 35], .fresh 45, .app "pk" [.fresh 12]], .app "raenc" [.app "pair" [.pub "$client_id", .fresh 35], .fresh 46, .app "pk" [.fresh 23]]]], .app "pair" [.app "pair" [.pub "user_pk", .app "pk" [.fresh 12]], .app "pair" [.pub "aggregator_pk", .app "pk" [.fresh 23]]]]]]], .pub "0", .fresh 22]), (⟨"iss", .msg⟩, .pub "$IdP"), (⟨"masked_client_id", .msg⟩, .app "pair" [.app "raenc" [.app "pair" [.pub "$client_id", .fresh 35], .fresh 45, .app "pk" [.fresh 12]], .app "raenc" [.app "pair" [.pub "$client_id", .fresh 35], .fresh 46, .app "pk" [.fresh 23]]]), (⟨"pkAggr", .msg⟩, .app "pk" [.fresh 23]), (⟨"pkU", .msg⟩, .app "pk" [.fresh 12]), (⟨"sub", .msg⟩, .pub "$userID"), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"RPFromBinding", .pub⟩, .pub "$RP"), (⟨"User", .pub⟩, .pub "$User"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP")]
def i14 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [52, 5, 2, 9, 33, 49])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"browser_ID_TLS", .fresh⟩, .fresh 7), (⟨"nonce", .fresh⟩, .fresh 35), (⟨"client_id_binding", .msg⟩, .app "pair" [.pub "client_id_binding", .app "pair" [.pub "$RP", .app "pair" [.pub "$client_id", .pub "$redirect_uri_RP"]]]), (⟨"id_token_sig", .msg⟩, .app "sign_u" [.app "pair" [.pub "private_id_token", .app "pair" [.app "pair" [.pub "iss", .pub "$IdP"], .app "pair" [.app "pair" [.pub "sub", .pub "$userID"], .app "pair" [.app "pair" [.pub "private_aud", .app "pair" [.app "raenc" [.app "pair" [.pub "$client_id", .fresh 35], .fresh 45, .app "pk" [.fresh 12]], .app "raenc" [.app "pair" [.pub "$client_id", .fresh 35], .fresh 46, .app "pk" [.fresh 23]]]], .app "pair" [.app "pair" [.pub "user_pk", .app "pk" [.fresh 12]], .app "pair" [.pub "aggregator_pk", .app "pk" [.fresh 23]]]]]]], .pub "0", .fresh 22]), (⟨"pkA", .msg⟩, .app "pk" [.fresh 23]), (⟨"pkAggr", .msg⟩, .app "pk" [.fresh 23]), (⟨"pkU", .msg⟩, .app "pk" [.fresh 12]), (⟨"pk_idp", .msg⟩, .app "pk" [.fresh 22]), (⟨"rndA", .msg⟩, .fresh 46), (⟨"rndU", .msg⟩, .fresh 45), (⟨"IdP", .pub⟩, .pub "$IdP"), (⟨"RP", .pub⟩, .pub "$RP"), (⟨"client_id", .pub⟩, .pub "$client_id"), (⟨"redirect_uri_RP", .pub⟩, .pub "$redirect_uri_RP"), (⟨"userID", .pub⟩, .pub "$userID")]
def i15 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [54, 38, 27])⟩
def s15 : ExecTrace := runStep transition s14 i15

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig POIDC_CMB.Init_Browser.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig POIDC_CMB.Init_TLS_Session.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig POIDC_CMB.Init_TLS_Session.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig POIDC_CMB.User_registers_at_IdP.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig POIDC_CMB.User_starts_Session.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig POIDC_CMB.Browser_Performs_User_Action.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig POIDC_CMB.Initialization_IdP_and_Aggregator.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig POIDC_CMB.Registration_RP.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig POIDC_CMB.AuthRequest_RP.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig POIDC_CMB.Browser_POIDC_Show_Consent_Dialogue.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig POIDC_CMB.User_Gives_Consent.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig POIDC_CMB.Browser_POIDC_Auth_at_IdP_and_Send_AuthRequest.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig POIDC_CMB.Authentication_Response_IdP.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig POIDC_CMB.Browser_POIDC_Send_IdToken_to_URI_from_Binding.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig POIDC_CMB.RP_gets_idToken.deep bs15 (by native_decide) (by native_decide))

theorem reachable : s15.Reachable transition := r15

theorem linear : Linear TamarinDyLean.DFact s15 := linear_of_nodup s15 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s15).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s15 POIDC_CMB.executable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s15))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s15 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : POIDC_CMB.executable := (semantics_iff POIDC_CMB.executable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s15, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s15) (by native_decide)⟩
end POIDC_CMB.Replay
