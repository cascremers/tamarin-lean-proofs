-- The replay of Tamarin's trace for lemma `executable_P2_send_two_credential_presentation` of `corpus-large/ssi-reference/ss_theory.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.ssi_reference.ss_theory`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.ssi_reference.ss_theory

set_option tamarin.corpusLemmas true

namespace Reference_SSI.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"pdata", .fresh⟩, .fresh 0), (⟨"skI", .fresh⟩, .fresh 1)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"iid", .fresh⟩, .fresh 11), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer")]
def i2 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [3, 5])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "cred_req" [.pub "holder", .pub "issuer", .fresh 11, .pub "credentialType"] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 11)]
def i4 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [13, 16, 3, 5])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"reqAttrs", .fresh⟩, .fresh 19), (⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 11)]
def i5 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [18, 5, 3])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "data_req" [.pub "issuer", .pub "holder", .fresh 11, .pub "credentialType", .fresh 19] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 11), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 19)]
def i7 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [21, 24, 7, 3, 5])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"pid", .fresh⟩, .fresh 27), (⟨"h", .msg⟩, .pub "holder"), (⟨"v", .msg⟩, .pub "verifier")]
def i8 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [3, 6])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 31), (⟨"reqAttrs", .fresh⟩, .fresh 30), (⟨"h", .msg⟩, .pub "holder"), (⟨"pid", .msg⟩, .fresh 27), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i9 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [29, 3, 4, 6])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 30, .fresh 31] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"h", .msg⟩, .pub "holder"), (⟨"pid", .msg⟩, .fresh 27), (⟨"req", .msg⟩, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 30, .fresh 31]), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i11 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [34, 37, 3, 4, 6])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"h", .msg⟩, .pub "holder"), (⟨"pid", .msg⟩, .fresh 27), (⟨"req", .msg⟩, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 30, .fresh 31]), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i12 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [39, 3, 4, 6])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"skI", .msg⟩, .fresh 1)]
def i13 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [5, 8, 10, 9])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"pkI", .msg⟩, .app "pk" [.fresh 1])]
def i14 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [43, 5, 9, 10])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"iid", .fresh⟩, .fresh 46), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer")]
def i15 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [3, 5])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "cred_req" [.pub "holder", .pub "issuer", .fresh 46, .pub "credentialType"] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 46)]
def i17 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [48, 51, 3, 5])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"reqAttrs", .fresh⟩, .fresh 54), (⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 46)]
def i18 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [53, 5, 3])⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.app "data_req" [.pub "issuer", .pub "holder", .fresh 46, .pub "credentialType", .fresh 54] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 46), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 54)]
def i20 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [56, 59, 7, 3, 5])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 46), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 54)]
def i21 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [61, 3, 5, 7])⟩
def s21 : ExecTrace := runStep transition s20 i21
def i22 : transition.Input := ⟨.isend, (.app "secure_data_msg" [.pub "issuer", .pub "holder", .fresh 46, .pub "credentialType", .fresh 54, .fresh 0] : GTerm).eval sig⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 46), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 54)]
def i23 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [63, 66, 5, 3])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"meta", .fresh⟩, .fresh 69), (⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 46), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 54), (⟨"skI", .msg⟩, .fresh 1), (⟨"w", .msg⟩, .pub "wallet")]
def i24 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [68, 5, 3, 4, 8, 45])⟩
def s24 : ExecTrace := runStep transition s23 i24
def i25 : transition.Input := ⟨.isend, (.app "secure_cred_msg" [.pub "issuer", .pub "wallet", .pub "holder", .fresh 46, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .fresh 1]]] : GTerm).eval sig⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 46), (⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .fresh 1]]), (⟨"w", .msg⟩, .pub "wallet")]
def i26 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [74, 77, 5, 3, 4])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"selAttrs", .fresh⟩, .fresh 80), (⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"meta", .msg⟩, .fresh 69), (⟨"n", .msg⟩, .fresh 31), (⟨"pdata", .msg⟩, .fresh 0), (⟨"pid", .msg⟩, .fresh 27), (⟨"reqAttrs", .msg⟩, .fresh 30), (⟨"sig", .msg⟩, .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .fresh 1]), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i27 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [41, 79, 3, 4, 6])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"h", .msg⟩, .pub "holder"), (⟨"pid", .msg⟩, .fresh 27), (⟨"req", .msg⟩, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 30, .fresh 31]), (⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .fresh 1]]), (⟨"selAttrs", .msg⟩, .fresh 80), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i28 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [82, 3, 6])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"n", .msg⟩, .fresh 31), (⟨"pid", .msg⟩, .fresh 27), (⟨"reqAttrs", .msg⟩, .fresh 30), (⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .fresh 1]]), (⟨"selAttrs", .msg⟩, .fresh 80), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i29 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [85, 79, 83, 3, 4, 6])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 11), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 19)]
def i30 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [26, 3, 5, 7])⟩
def s30 : ExecTrace := runStep transition s29 i30
def i31 : transition.Input := ⟨.isend, (.app "secure_data_msg" [.pub "issuer", .pub "holder", .fresh 11, .pub "credentialType", .fresh 19, .fresh 0] : GTerm).eval sig⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 11), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 19)]
def i32 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [89, 92, 5, 3])⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"meta", .fresh⟩, .fresh 95), (⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 11), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 19), (⟨"skI", .msg⟩, .fresh 1), (⟨"w", .msg⟩, .pub "wallet")]
def i33 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [94, 5, 3, 4, 8, 45])⟩
def s33 : ExecTrace := runStep transition s32 i33
def i34 : transition.Input := ⟨.isend, (.app "secure_cred_msg" [.pub "issuer", .pub "wallet", .pub "holder", .fresh 11, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 95], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 95], .fresh 1]]] : GTerm).eval sig⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 11), (⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 95], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 95], .fresh 1]]), (⟨"w", .msg⟩, .pub "wallet")]
def i35 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [100, 103, 5, 3, 4])⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"selAttrs", .fresh⟩, .fresh 106), (⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"items", .msg⟩, .app "cons" [.app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .fresh 1]], .fresh 80, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .fresh 1]], .fresh 80, .pub "verifier", .fresh 31]], .app "nil" []]), (⟨"meta", .msg⟩, .fresh 95), (⟨"n", .msg⟩, .fresh 31), (⟨"pdata", .msg⟩, .fresh 0), (⟨"pid", .msg⟩, .fresh 27), (⟨"reqAttrs", .msg⟩, .fresh 30), (⟨"sig", .msg⟩, .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 95], .fresh 1]), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i36 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [87, 105, 3, 4, 6])⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"h", .msg⟩, .pub "holder"), (⟨"items", .msg⟩, .app "cons" [.app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .fresh 1]], .fresh 80, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .fresh 1]], .fresh 80, .pub "verifier", .fresh 31]], .app "nil" []]), (⟨"pid", .msg⟩, .fresh 27), (⟨"req", .msg⟩, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 30, .fresh 31]), (⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 95], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 95], .fresh 1]]), (⟨"selAttrs", .msg⟩, .fresh 106), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i37 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [108, 3, 6])⟩
def s37 : ExecTrace := runStep transition s36 i37
def bs38 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"items", .msg⟩, .app "cons" [.app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .fresh 1]], .fresh 80, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .fresh 1]], .fresh 80, .pub "verifier", .fresh 31]], .app "nil" []]), (⟨"n", .msg⟩, .fresh 31), (⟨"pid", .msg⟩, .fresh 27), (⟨"reqAttrs", .msg⟩, .fresh 30), (⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 95], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 95], .fresh 1]]), (⟨"selAttrs", .msg⟩, .fresh 106), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i38 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [111, 105, 109, 3, 4, 6])⟩
def s38 : ExecTrace := runStep transition s37 i38
def bs39 : TamarinDyLean.Replay.Bindings := [(⟨"firstItem", .msg⟩, .app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 95], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 95], .fresh 1]], .fresh 106, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 95], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 95], .fresh 1]], .fresh 106, .pub "verifier", .fresh 31]]), (⟨"h", .msg⟩, .pub "holder"), (⟨"pid", .msg⟩, .fresh 27), (⟨"remainingItems", .msg⟩, .app "cons" [.app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .fresh 1]], .fresh 80, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 69], .fresh 1]], .fresh 80, .pub "verifier", .fresh 31]], .app "nil" []]), (⟨"req", .msg⟩, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 30, .fresh 31]), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i39 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs39, [113, 3, 4, 6])⟩
def s39 : ExecTrace := runStep transition s38 i39

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Reference_SSI.Setup_System.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Request_Credential.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.sent 14) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Receive_Credential_Request.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Request_Personal_Data.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.sent 22) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Select_Requested_Personal_Data.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Request_Service.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Create_Presentation_Request.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.sent 35) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Receive_Presentation_Request_At_Wallet.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Initialize_Presentation_Build.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Reference_SSI.P7_Request_Issuer_Registration.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig Reference_SSI.P7_Register_Issuer.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Request_Credential.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.sent 49) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Receive_Credential_Request.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Request_Personal_Data.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.sent 57) _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Select_Requested_Personal_Data.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Present_Selected_Personal_Data.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (Deriv.sound sig s21 (.sent 64) _ (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Receive_Selected_Personal_Data.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Issue_Credential.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (Deriv.sound sig s24 (.sent 75) _ (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Receive_And_Store_Credential.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Select_First_Credential_And_Attributes.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Give_First_Credential_Specific_Consent.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Add_First_Credential_To_Presentation.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Present_Selected_Personal_Data.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (Deriv.sound sig s30 (.sent 90) _ (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Receive_Selected_Personal_Data.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Issue_Credential.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (Deriv.sound sig s33 (.sent 101) _ (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Receive_And_Store_Credential.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Select_Second_Credential_And_Attributes.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Give_Second_Credential_Specific_Consent.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Add_Second_Credential_To_Presentation.deep bs38 (by native_decide) (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Generate_And_Send_Two_Credential_Presentation.deep bs39 (by native_decide) (by native_decide))

theorem reachable : s39.Reachable transition := r39

theorem linear : Linear TamarinDyLean.DFact s39 := linear_of_nodup s39 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s39).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s39 Reference_SSI.executable_P2_send_two_credential_presentation.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s39))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s39 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Reference_SSI.executable_P2_send_two_credential_presentation := (semantics_iff Reference_SSI.executable_P2_send_two_credential_presentation.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s39, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s39) (by native_decide)⟩
end Reference_SSI.Replay
