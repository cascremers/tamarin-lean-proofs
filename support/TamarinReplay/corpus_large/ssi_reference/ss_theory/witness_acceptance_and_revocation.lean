-- The replay of Tamarin's trace for lemma `witness_acceptance_and_revocation` of `corpus-large/ssi-reference/ss_theory.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `TamarinCorpus.corpus_large.ssi_reference.ss_theory`. Regenerate instead of editing.
import TamarinCorpus.corpus_large.ssi_reference.ss_theory

set_option tamarin.corpusLemmas true

namespace Reference_SSI.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"pdata", .fresh⟩, .fresh 0), (⟨"skI", .fresh⟩, .fresh 1)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"pid", .fresh⟩, .fresh 11), (⟨"h", .msg⟩, .pub "holder"), (⟨"v", .msg⟩, .pub "verifier")]
def i2 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [3, 6])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 15), (⟨"reqAttrs", .fresh⟩, .fresh 14), (⟨"h", .msg⟩, .pub "holder"), (⟨"pid", .msg⟩, .fresh 11), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i3 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [13, 3, 4, 6])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 14, .fresh 15] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"h", .msg⟩, .pub "holder"), (⟨"pid", .msg⟩, .fresh 11), (⟨"req", .msg⟩, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 14, .fresh 15]), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i5 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [18, 21, 3, 4, 6])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"h", .msg⟩, .pub "holder"), (⟨"pid", .msg⟩, .fresh 11), (⟨"req", .msg⟩, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 14, .fresh 15]), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i6 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [23, 3, 4, 6])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"skI", .msg⟩, .fresh 1)]
def i7 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [5, 8, 10, 9])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"pkI", .msg⟩, .app "pk" [.fresh 1])]
def i8 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [27, 5, 9, 10])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"iid", .fresh⟩, .fresh 30), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer")]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [3, 5])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "cred_req" [.pub "holder", .pub "issuer", .fresh 30, .pub "credentialType"] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 30)]
def i11 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [32, 35, 3, 5])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"reqAttrs", .fresh⟩, .fresh 38), (⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 30)]
def i12 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [37, 5, 3])⟩
def s12 : ExecTrace := runStep transition s11 i12
def i13 : transition.Input := ⟨.isend, (.app "data_req" [.pub "issuer", .pub "holder", .fresh 30, .pub "credentialType", .fresh 38] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 30), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 38)]
def i14 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [40, 43, 7, 3, 5])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 30), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 38)]
def i15 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [45, 3, 5, 7])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "secure_data_msg" [.pub "issuer", .pub "holder", .fresh 30, .pub "credentialType", .fresh 38, .fresh 0] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 30), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 38)]
def i17 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [47, 50, 5, 3])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"meta", .fresh⟩, .fresh 53), (⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 30), (⟨"pdata", .msg⟩, .fresh 0), (⟨"reqAttrs", .msg⟩, .fresh 38), (⟨"skI", .msg⟩, .fresh 1), (⟨"w", .msg⟩, .pub "wallet")]
def i18 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [52, 5, 3, 4, 8, 29])⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.app "secure_cred_msg" [.pub "issuer", .pub "wallet", .pub "holder", .fresh 30, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"iid", .msg⟩, .fresh 30), (⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]]), (⟨"w", .msg⟩, .pub "wallet")]
def i20 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [58, 61, 5, 3, 4])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"selAttrs", .fresh⟩, .fresh 64), (⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"meta", .msg⟩, .fresh 53), (⟨"n", .msg⟩, .fresh 15), (⟨"pdata", .msg⟩, .fresh 0), (⟨"pid", .msg⟩, .fresh 11), (⟨"reqAttrs", .msg⟩, .fresh 14), (⟨"sig", .msg⟩, .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i21 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [25, 63, 3, 4, 6])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"h", .msg⟩, .pub "holder"), (⟨"pid", .msg⟩, .fresh 11), (⟨"req", .msg⟩, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 14, .fresh 15]), (⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]]), (⟨"selAttrs", .msg⟩, .fresh 64), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i22 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [66, 3, 6])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"n", .msg⟩, .fresh 15), (⟨"pid", .msg⟩, .fresh 11), (⟨"reqAttrs", .msg⟩, .fresh 14), (⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]]), (⟨"selAttrs", .msg⟩, .fresh 64), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i23 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [69, 63, 67, 3, 4, 6])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"firstItem", .msg⟩, .app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 64, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 64, .pub "verifier", .fresh 15]]), (⟨"h", .msg⟩, .pub "holder"), (⟨"pid", .msg⟩, .fresh 11), (⟨"remainingItems", .msg⟩, .app "nil" []), (⟨"req", .msg⟩, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 14, .fresh 15]), (⟨"v", .msg⟩, .pub "verifier"), (⟨"w", .msg⟩, .pub "wallet")]
def i24 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [71, 3, 4, 6])⟩
def s24 : ExecTrace := runStep transition s23 i24
def i25 : transition.Input := ⟨.isend, (.app "pres" [.pub "holder", .pub "verifier", .fresh 11, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 14, .fresh 15], .app "cons" [.app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 64, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 64, .pub "verifier", .fresh 15]], .app "nil" []], .app "binding_proof" [.pub "holder", .pub "verifier", .fresh 11, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 14, .fresh 15], .app "cons" [.app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 64, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 64, .pub "verifier", .fresh 15]], .app "nil" []]]] : GTerm).eval sig⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"h", .msg⟩, .pub "holder"), (⟨"items", .msg⟩, .app "cons" [.app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 64, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 64, .pub "verifier", .fresh 15]], .app "nil" []]), (⟨"pid", .msg⟩, .fresh 11), (⟨"req", .msg⟩, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 14, .fresh 15]), (⟨"v", .msg⟩, .pub "verifier")]
def i26 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [17, 75, 3, 6])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"meta", .msg⟩, .fresh 53), (⟨"n", .msg⟩, .fresh 15), (⟨"pdata", .msg⟩, .fresh 0), (⟨"pid", .msg⟩, .fresh 11), (⟨"presentation", .msg⟩, .app "pres" [.pub "holder", .pub "verifier", .fresh 11, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 14, .fresh 15], .app "cons" [.app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 64, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 64, .pub "verifier", .fresh 15]], .app "nil" []], .app "binding_proof" [.pub "holder", .pub "verifier", .fresh 11, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 14, .fresh 15], .app "cons" [.app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 64, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 64, .pub "verifier", .fresh 15]], .app "nil" []]]]), (⟨"remainingItems", .msg⟩, .app "nil" []), (⟨"reqAttrs", .msg⟩, .fresh 14), (⟨"selAttrs", .msg⟩, .fresh 64), (⟨"sig", .msg⟩, .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]), (⟨"v", .msg⟩, .pub "verifier")]
def i27 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [78, 3, 6])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"pid", .msg⟩, .fresh 11), (⟨"pkI", .msg⟩, .app "pk" [.fresh 1]), (⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]]), (⟨"v", .msg⟩, .pub "verifier")]
def i28 : transition.Input := ⟨.rule ⟨33, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [81, 10, 6])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"pid", .msg⟩, .fresh 11), (⟨"pkI", .msg⟩, .app "pk" [.fresh 1]), (⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]]), (⟨"v", .msg⟩, .pub "verifier")]
def i29 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [85, 29, 6])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"h", .msg⟩, .pub "holder"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"meta", .msg⟩, .fresh 53), (⟨"pdata", .msg⟩, .fresh 0), (⟨"pid", .msg⟩, .fresh 11), (⟨"pkI", .msg⟩, .app "pk" [.fresh 1]), (⟨"sig", .msg⟩, .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]), (⟨"v", .msg⟩, .pub "verifier")]
def i30 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [84, 10, 29, 6])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"pid", .msg⟩, .fresh 11), (⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]]), (⟨"v", .msg⟩, .pub "verifier")]
def i31 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [82, 56, 6])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"ctype", .msg⟩, .pub "credentialType"), (⟨"i", .msg⟩, .pub "issuer"), (⟨"pid", .msg⟩, .fresh 11), (⟨"pkI", .msg⟩, .app "pk" [.fresh 1]), (⟨"presentation", .msg⟩, .app "pres" [.pub "holder", .pub "verifier", .fresh 11, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 14, .fresh 15], .app "cons" [.app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 64, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 64, .pub "verifier", .fresh 15]], .app "nil" []], .app "binding_proof" [.pub "holder", .pub "verifier", .fresh 11, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 14, .fresh 15], .app "cons" [.app "item" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 64, .app "pres_proof" [.app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]], .fresh 64, .pub "verifier", .fresh 15]], .app "nil" []]]]), (⟨"remainingItems", .msg⟩, .app "nil" []), (⟨"req", .msg⟩, .app "pres_req" [.pub "verifier", .pub "holder", .pub "credentialType", .fresh 14, .fresh 15]), (⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]]), (⟨"v", .msg⟩, .pub "verifier")]
def i32 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [80, 89, 87, 91, 56, 6])⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"scred", .msg⟩, .app "scred" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .app "sign" [.app "cred" [.pub "issuer", .pub "holder", .pub "credentialType", .fresh 0, .fresh 53], .fresh 1]])]
def i33 : transition.Input := ⟨.rule ⟨40, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [57])⟩
def s33 : ExecTrace := runStep transition s32 i33

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Reference_SSI.Setup_System.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Request_Service.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Create_Presentation_Request.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.sent 19) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Receive_Presentation_Request_At_Wallet.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Initialize_Presentation_Build.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Reference_SSI.P7_Request_Issuer_Registration.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Reference_SSI.P7_Register_Issuer.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Request_Credential.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.sent 33) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Receive_Credential_Request.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Request_Personal_Data.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.sent 41) _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Select_Requested_Personal_Data.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Present_Selected_Personal_Data.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.sent 48) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig Reference_SSI.P1_Receive_Selected_Personal_Data.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Issue_Credential.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.sent 59) _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig Reference_SSI.P5_Receive_And_Store_Credential.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Select_First_Credential_And_Attributes.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Give_First_Credential_Specific_Consent.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Add_First_Credential_To_Presentation.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig Reference_SSI.P2_Generate_And_Send_One_Credential_Presentation.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (Deriv.sound sig s24 (.sent 73) _ (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig Reference_SSI.P3_Receive_Presentation_For_Verification.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig Reference_SSI.P3_Begin_First_Credential_Item_Verification.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig Reference_SSI.P3_Resolve_Issuer_Verification_Method.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig Reference_SSI.P3_Verify_Issuer_Authorization.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig Reference_SSI.P4_Verify_Issuer_Signature.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig Reference_SSI.P3_Verify_Valid_Credential_Status.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig Reference_SSI.P3_Accept_First_Verified_Credential.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig Reference_SSI.Aux_Revoke_Credential.deep bs33 (by native_decide) (by native_decide))

theorem reachable : s33.Reachable transition := r33

theorem linear : Linear TamarinDyLean.DFact s33 := linear_of_nodup s33 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s33).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s33 Reference_SSI.witness_acceptance_and_revocation.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s33))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s33 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Reference_SSI.witness_acceptance_and_revocation := (semantics_iff Reference_SSI.witness_acceptance_and_revocation.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s33, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s33) (by native_decide)⟩
end Reference_SSI.Replay
