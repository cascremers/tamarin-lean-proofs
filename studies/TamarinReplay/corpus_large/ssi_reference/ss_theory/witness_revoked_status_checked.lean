-- The replay of Tamarin's trace for lemma `witness_revoked_status_checked` of `corpus-large/ssi-reference/ss_theory.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.ssi_reference.ss_theory`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.ssi_reference.ss_theory

set_option tamarin.corpusLemmas true

namespace Reference_SSI.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"pdata", .fresh⟩, .fresh 0), (⟨"skI", .fresh⟩, .fresh 1)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"skI", .msg⟩, .fresh 1)]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [5, 8, 10, 9])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"pkI", .msg⟩, .app "pk" [.fresh 1])]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [12, 5, 9, 10])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"iid", .fresh⟩, .fresh 15), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer")]
def i4 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [3, 5])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "cred_req" [.pub "holder", .pub "issuer", .fresh 15, .pub "credentialType"] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 15)]
def i6 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [17, 20, 3, 5])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"reqAttrs", .fresh⟩, .fresh 23), (⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 15)]
def i7 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [22, 5, 3])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "data_req" [.pub "issuer", .pub "holder", .fresh 15, .pub "credentialType", .fresh 23] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 15), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 23)]
def i9 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [25, 28, 7, 3, 5])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 15), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 23)]
def i10 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [30, 3, 5, 7])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "secure_data_msg" [.pub "issuer", .pub "holder", .fresh 15, .pub "credentialType", .fresh 23, .fresh 0] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"pid", .fresh⟩, .fresh 36), (⟨"h", .msg⟩, .pub "holder"), (⟨"v", .msg⟩, .pub "verifier")]
def i12 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [3, 6])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 40), (⟨"reqAttrs", .fresh⟩, .fresh 39), (⟨"h", .msg⟩, .pub "holder"), (⟨"pid", .msg⟩, .fresh 36), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i13 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [38, 3, 4, 6])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 39, .fresh 40] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"h", .msg⟩, .pub "holder"), (⟨"pid", .msg⟩, .fresh 36), (⟨"req", .msg⟩, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 39, .fresh 40]), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i15 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [43, 46, 3, 4, 6])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"h", .msg⟩, .pub "holder"), (⟨"pid", .msg⟩, .fresh 36), (⟨"req", .msg⟩, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 39, .fresh 40]), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i16 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [48, 3, 4, 6])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 15), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 23)]
def i17 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [32, 35, 5, 3])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"meta", .fresh⟩, .fresh 53), (⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 15), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 23), (⟨"skI", .msg⟩, .fresh 1), (⟨"w", .msg⟩, .pub "wallet")]
def i18 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [52, 5, 3, 4, 8, 14])⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.app "secure_cred_msg" [.pub "issuer", .pub "wallet", .pub "holder", .fresh 15, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 15), (⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]]), (⟨"w", .msg⟩, .pub "wallet")]
def i20 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [58, 61, 5, 3, 4])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]])]
def i21 : transition.Input := ⟨.rule ⟨40, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [57])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"selAttrs", .fresh⟩, .fresh 66), (⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"meta", .msg⟩, .fresh 53), (⟨"n", .msg⟩, .fresh 40), (⟨"pdata", .msg⟩, .fresh 0), (⟨"pid", .msg⟩, .fresh 36), (⟨"reqAttrs", .msg⟩, .fresh 39), (⟨"sig", .msg⟩, .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i22 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [50, 63, 3, 4, 6])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"h", .msg⟩, .pub "holder"), (⟨"pid", .msg⟩, .fresh 36), (⟨"req", .msg⟩, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 39, .fresh 40]), (⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]]), (⟨"selAttrs", .msg⟩, .fresh 66), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i23 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [68, 3, 6])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"n", .msg⟩, .fresh 40), (⟨"pid", .msg⟩, .fresh 36), (⟨"reqAttrs", .msg⟩, .fresh 39), (⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]]), (⟨"selAttrs", .msg⟩, .fresh 66), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i24 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [71, 63, 69, 3, 4, 6])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"firstItem", .msg⟩, .app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 66, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 66, .pub "verifier", .fresh 40]]), (⟨"h", .msg⟩, .pub "holder"), (⟨"pid", .msg⟩, .fresh 36), (⟨"remainingItems", .msg⟩, .app "nil" []), (⟨"req", .msg⟩, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 39, .fresh 40]), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i25 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [73, 3, 4, 6])⟩
def s25 : ExecTrace := runStep transition s24 i25
def i26 : transition.Input := ⟨.isend, (.app "pres" [.pub "holder", .pub "verifier", .fresh 36, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 39, .fresh 40], .app "cons" [.app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 66, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 66, .pub "verifier", .fresh 40]], .app "nil" []], .app "binding_proof" [.pub "holder", .pub "verifier", .fresh 36, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 39, .fresh 40], .app "cons" [.app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 66, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 66, .pub "verifier", .fresh 40]], .app "nil" []]]] : GTerm).eval sig⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"h", .msg⟩, .pub "holder"), (⟨"items", .msg⟩, .app "cons" [.app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 66, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 66, .pub "verifier", .fresh 40]], .app "nil" []]), (⟨"pid", .msg⟩, .fresh 36), (⟨"req", .msg⟩, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 39, .fresh 40]), (⟨"v", .msg⟩, .pub "verifier")]
def i27 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [42, 77, 3, 6])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"meta", .msg⟩, .fresh 53), (⟨"n", .msg⟩, .fresh 40), (⟨"pdata", .msg⟩, .fresh 0), (⟨"pid", .msg⟩, .fresh 36), (⟨"presentation", .msg⟩, .app "pres" [.pub "holder", .pub "verifier", .fresh 36, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 39, .fresh 40], .app "cons" [.app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 66, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 66, .pub "verifier", .fresh 40]], .app "nil" []], .app "binding_proof" [.pub "holder", .pub "verifier", .fresh 36, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 39, .fresh 40], .app "cons" [.app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 66, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 66, .pub "verifier", .fresh 40]], .app "nil" []]]]), (⟨"remainingItems", .msg⟩, .app "nil" []), (⟨"reqAttrs", .msg⟩, .fresh 39), (⟨"selAttrs", .msg⟩, .fresh 66), (⟨"sig", .msg⟩, .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]), (⟨"v", .msg⟩, .pub "verifier")]
def i28 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [80, 3, 6])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"pid", .msg⟩, .fresh 36), (⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]]), (⟨"v", .msg⟩, .pub "verifier")]
def i29 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [84, 65, 6])⟩
def s29 : ExecTrace := runStep transition s28 i29

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Reference_SSI.Setup_System.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Reference_SSI.P7_Request_Issuer_Registration.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Reference_SSI.P7_Register_Issuer.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Request_Credential.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 18) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Receive_Credential_Request.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Request_Personal_Data.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.sent 26) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Select_Requested_Personal_Data.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Present_Selected_Personal_Data.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.sent 33) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Request_Service.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Create_Presentation_Request.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.sent 44) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Receive_Presentation_Request_At_Wallet.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Initialize_Presentation_Build.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Receive_Selected_Personal_Data.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Issue_Credential.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.sent 59) _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Receive_And_Store_Credential.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig Reference_SSI.Aux_Revoke_Credential.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Select_First_Credential_And_Attributes.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Give_First_Credential_Specific_Consent.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Add_First_Credential_To_Presentation.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Generate_And_Send_One_Credential_Presentation.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (Deriv.sound sig s25 (.sent 75) _ (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig Reference_SSI.P3_Receive_Presentation_For_Verification.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig Reference_SSI.P3_Begin_First_Credential_Item_Verification.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig Reference_SSI.P3_Check_Revoked_Credential_Status.deep bs29 (by native_decide) (by native_decide))

theorem reachable : s29.Reachable transition := r29

theorem linear : Linear TamarinDyLean.DFact s29 := linear_of_nodup s29 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s29).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s29 Reference_SSI.witness_revoked_status_checked.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s29))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s29 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Reference_SSI.witness_revoked_status_checked := (semantics_iff Reference_SSI.witness_revoked_status_checked.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s29, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s29) (by native_decide)⟩
end Reference_SSI.Replay
