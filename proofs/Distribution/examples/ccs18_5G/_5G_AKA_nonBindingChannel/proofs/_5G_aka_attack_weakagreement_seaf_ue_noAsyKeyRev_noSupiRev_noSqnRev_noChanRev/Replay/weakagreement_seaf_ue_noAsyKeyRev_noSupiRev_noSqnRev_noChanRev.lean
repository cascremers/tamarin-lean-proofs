-- The replay of Tamarin's trace for lemma `weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/proofs/5G_aka_attack_weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.ReplayModel

set_option tamarin.corpusLemmas true

namespace «5G_aka».Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "1" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.pub "1" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 4)]
def i3 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 9), (⟨"sk_HN", .fresh⟩, .fresh 8)]
def i4 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 9), (⟨"k", .fresh⟩, .fresh 15), (⟨"sk_HN", .fresh⟩, .fresh 8), (⟨"sqn_root", .fresh⟩, .fresh 16), (⟨"supi", .fresh⟩, .fresh 14)]
def i5 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [11])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 9), (⟨"k", .fresh⟩, .fresh 15), (⟨"sqn_root", .fresh⟩, .fresh 16), (⟨"supi", .fresh⟩, .fresh 14)]
def i6 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [18])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"R", .fresh⟩, .fresh 23), (⟨"idHN", .fresh⟩, .fresh 9), (⟨"k", .fresh⟩, .fresh 15), (⟨"sqn_root", .fresh⟩, .fresh 16), (⟨"supi", .fresh⟩, .fresh 14), (⟨"tid", .fresh⟩, .fresh 24), (⟨"pk_HN", .msg⟩, .app "pk" [.fresh 8])]
def i7 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [18, 12])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.app "aenc" [.app "pair" [.fresh 14, .fresh 23], .app "pk" [.fresh 8]], .fresh 9] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "pair" [.pub "?conc_supi", .fresh 9] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 4), (⟨"tid", .fresh⟩, .fresh 32), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 4]), (⟨"conc_supi", .msg⟩, .pub "?conc_supi"), (⟨"idHN", .msg⟩, .fresh 9)]
def i10 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [6, 31])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 4), (⟨"tid", .fresh⟩, .fresh 36), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 4]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 14, .fresh 23], .app "pk" [.fresh 8]]), (⟨"idHN", .msg⟩, .fresh 9)]
def i11 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [6, 29])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 4), (⟨"B", .msg⟩, .fresh 9), (⟨"m", .msg⟩, .app "pair" [.pub "air", .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 14, .fresh 23], .app "pk" [.fresh 8]], .fresh 9], .app "pair" [.pub "5G", .fresh 4]]])]
def i12 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [39])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 4), (⟨"B", .msg⟩, .fresh 9), (⟨"m", .msg⟩, .app "pair" [.pub "air", .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 14, .fresh 23], .app "pk" [.fresh 8]], .fresh 9], .app "pair" [.pub "5G", .fresh 4]]])]
def i13 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [41])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"R", .fresh⟩, .fresh 23), (⟨"RAND", .fresh⟩, .fresh 44), (⟨"idHN", .fresh⟩, .fresh 9), (⟨"k", .fresh⟩, .fresh 15), (⟨"sk_HN", .fresh⟩, .fresh 8), (⟨"sqn_root", .fresh⟩, .fresh 16), (⟨"supi", .fresh⟩, .fresh 14), (⟨"tid", .fresh⟩, .fresh 45), (⟨"SqnHSS", .msg⟩, .app "union" [.fresh 16, .pub "1"]), (⟨"count", .msg⟩, .pub "1"), (⟨"idSN", .msg⟩, .fresh 4)]
def i14 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [11, 43, 18, 20, 1])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 9), (⟨"B", .msg⟩, .fresh 4), (⟨"m", .msg⟩, .app "pair" [.pub "aia", .app "pair" [.fresh 44, .app "pair" [.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 44], .app "f4" [.fresh 15, .fresh 44]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "pair" [.app "f2" [.fresh 15, .fresh 44], .fresh 44]]], .fresh 44], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 44], .app "f4" [.fresh 15, .fresh 44]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "xor" [.app "f5" [.fresh 15, .fresh 44], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 4]], .app "pair" [.app "xor" [.app "f5" [.fresh 15, .fresh 44], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 15, .app "pair" [.app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]], .fresh 44]]]]]]])]
def i15 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [49])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 9), (⟨"B", .msg⟩, .fresh 4), (⟨"m", .msg⟩, .app "pair" [.pub "aia", .app "pair" [.fresh 44, .app "pair" [.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 44], .app "f4" [.fresh 15, .fresh 44]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "pair" [.app "f2" [.fresh 15, .fresh 44], .fresh 44]]], .fresh 44], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 44], .app "f4" [.fresh 15, .fresh 44]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "xor" [.app "f5" [.fresh 15, .fresh 44], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 4]], .app "pair" [.app "xor" [.app "f5" [.fresh 15, .fresh 44], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 15, .app "pair" [.app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]], .fresh 44]]]]]]])]
def i16 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [51])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 4), (⟨"tid", .fresh⟩, .fresh 32), (⟨"AUTN", .msg⟩, .app "pair" [.app "xor" [.app "f5" [.fresh 15, .fresh 44], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 15, .app "pair" [.app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]], .fresh 44]]]), (⟨"HXRES_star", .msg⟩, .app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 44], .app "f4" [.fresh 15, .fresh 44]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "pair" [.app "f2" [.fresh 15, .fresh 44], .fresh 44]]], .fresh 44]), (⟨"K_seaf", .msg⟩, .app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 44], .app "f4" [.fresh 15, .fresh 44]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "xor" [.app "f5" [.fresh 15, .fresh 44], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 4]]), (⟨"RAND", .msg⟩, .fresh 44), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 4]), (⟨"conc_supi", .msg⟩, .pub "?conc_supi"), (⟨"idHN", .msg⟩, .fresh 9)]
def i17 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [34, 53])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 44], .app "f4" [.fresh 15, .fresh 44]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "pair" [.app "f2" [.fresh 15, .fresh 44], .fresh 44]]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 4), (⟨"tid", .fresh⟩, .fresh 32), (⟨"K_seaf", .msg⟩, .app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 44], .app "f4" [.fresh 15, .fresh 44]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "xor" [.app "f5" [.fresh 15, .fresh 44], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 4]]), (⟨"RAND", .msg⟩, .fresh 44), (⟨"RES_star", .msg⟩, .app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 44], .app "f4" [.fresh 15, .fresh 44]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "pair" [.app "f2" [.fresh 15, .fresh 44], .fresh 44]]]), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 4]), (⟨"conc_supi", .msg⟩, .pub "?conc_supi"), (⟨"idHN", .msg⟩, .fresh 9)]
def i19 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [55, 58])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 9), (⟨"k", .fresh⟩, .fresh 63), (⟨"sk_HN", .fresh⟩, .fresh 8), (⟨"sqn_root", .fresh⟩, .fresh 64), (⟨"supi", .fresh⟩, .fresh 62)]
def i20 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [11])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"idHN", .fresh⟩, .fresh 9), (⟨"k", .fresh⟩, .fresh 63), (⟨"sqn_root", .fresh⟩, .fresh 64), (⟨"supi", .fresh⟩, .fresh 62)]
def i21 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [66])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"R", .fresh⟩, .fresh 71), (⟨"idHN", .fresh⟩, .fresh 9), (⟨"k", .fresh⟩, .fresh 63), (⟨"sqn_root", .fresh⟩, .fresh 64), (⟨"supi", .fresh⟩, .fresh 62), (⟨"tid", .fresh⟩, .fresh 72), (⟨"pk_HN", .msg⟩, .app "pk" [.fresh 8])]
def i22 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [66, 12])⟩
def s22 : ExecTrace := runStep transition s21 i22
def i23 : transition.Input := ⟨.isend, (.app "pair" [.app "aenc" [.app "pair" [.fresh 62, .fresh 71], .app "pk" [.fresh 8]], .fresh 9] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
def i24 : transition.Input := ⟨.isend, (.app "pair" [.app "aenc" [.app "pair" [.fresh 62, .fresh 71], .app "pk" [.fresh 8]], .fresh 9] : GTerm).eval sig⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 4), (⟨"tid", .fresh⟩, .fresh 80), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 4]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 62, .fresh 71], .app "pk" [.fresh 8]]), (⟨"idHN", .msg⟩, .fresh 9)]
def i25 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [6, 77])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 4), (⟨"tid", .fresh⟩, .fresh 84), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 4]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 62, .fresh 71], .app "pk" [.fresh 8]]), (⟨"idHN", .msg⟩, .fresh 9)]
def i26 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [6, 79])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 4), (⟨"B", .msg⟩, .fresh 9), (⟨"m", .msg⟩, .app "pair" [.pub "air", .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 62, .fresh 71], .app "pk" [.fresh 8]], .fresh 9], .app "pair" [.pub "5G", .fresh 4]]])]
def i27 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [87])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 4), (⟨"B", .msg⟩, .fresh 9), (⟨"m", .msg⟩, .app "pair" [.pub "air", .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 62, .fresh 71], .app "pk" [.fresh 8]], .fresh 9], .app "pair" [.pub "5G", .fresh 4]]])]
def i28 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [89])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"R", .fresh⟩, .fresh 71), (⟨"RAND", .fresh⟩, .fresh 92), (⟨"idHN", .fresh⟩, .fresh 9), (⟨"k", .fresh⟩, .fresh 63), (⟨"sk_HN", .fresh⟩, .fresh 8), (⟨"sqn_root", .fresh⟩, .fresh 64), (⟨"supi", .fresh⟩, .fresh 62), (⟨"tid", .fresh⟩, .fresh 93), (⟨"SqnHSS", .msg⟩, .app "union" [.fresh 64, .pub "1"]), (⟨"count", .msg⟩, .pub "1"), (⟨"idSN", .msg⟩, .fresh 4)]
def i29 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [11, 91, 66, 68, 3])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 9), (⟨"B", .msg⟩, .fresh 4), (⟨"m", .msg⟩, .app "pair" [.pub "aia", .app "pair" [.fresh 92, .app "pair" [.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 63, .fresh 92], .app "f4" [.fresh 63, .fresh 92]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "pair" [.app "f2" [.fresh 63, .fresh 92], .fresh 92]]], .fresh 92], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 63, .fresh 92], .app "f4" [.fresh 63, .fresh 92]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "xor" [.app "f5" [.fresh 63, .fresh 92], .app "union" [.fresh 64, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 4]], .app "pair" [.app "xor" [.app "f5" [.fresh 63, .fresh 92], .app "union" [.fresh 64, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 63, .app "pair" [.app "union" [.fresh 64, .app "union" [.pub "1", .pub "1"]], .fresh 92]]]]]]])]
def i30 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [97])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 9), (⟨"B", .msg⟩, .fresh 4), (⟨"m", .msg⟩, .app "pair" [.pub "aia", .app "pair" [.fresh 92, .app "pair" [.app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 63, .fresh 92], .app "f4" [.fresh 63, .fresh 92]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "pair" [.app "f2" [.fresh 63, .fresh 92], .fresh 92]]], .fresh 92], .app "pair" [.app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 63, .fresh 92], .app "f4" [.fresh 63, .fresh 92]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "xor" [.app "f5" [.fresh 63, .fresh 92], .app "union" [.fresh 64, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 4]], .app "pair" [.app "xor" [.app "f5" [.fresh 63, .fresh 92], .app "union" [.fresh 64, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 63, .app "pair" [.app "union" [.fresh 64, .app "union" [.pub "1", .pub "1"]], .fresh 92]]]]]]])]
def i31 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [99])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 4), (⟨"tid", .fresh⟩, .fresh 80), (⟨"AUTN", .msg⟩, .app "pair" [.app "xor" [.app "f5" [.fresh 63, .fresh 92], .app "union" [.fresh 64, .app "union" [.pub "1", .pub "1"]]], .app "f1" [.fresh 63, .app "pair" [.app "union" [.fresh 64, .app "union" [.pub "1", .pub "1"]], .fresh 92]]]), (⟨"HXRES_star", .msg⟩, .app "SHA256" [.app "KDF" [.app "pair" [.app "f3" [.fresh 63, .fresh 92], .app "f4" [.fresh 63, .fresh 92]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "pair" [.app "f2" [.fresh 63, .fresh 92], .fresh 92]]], .fresh 92]), (⟨"K_seaf", .msg⟩, .app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 63, .fresh 92], .app "f4" [.fresh 63, .fresh 92]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "xor" [.app "f5" [.fresh 63, .fresh 92], .app "union" [.fresh 64, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 4]]), (⟨"RAND", .msg⟩, .fresh 92), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 4]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 62, .fresh 71], .app "pk" [.fresh 8]]), (⟨"idHN", .msg⟩, .fresh 9)]
def i32 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [82, 101])⟩
def s32 : ExecTrace := runStep transition s31 i32
def i33 : transition.Input := ⟨.isend, (.app "KDF" [.app "pair" [.app "f3" [.fresh 63, .fresh 92], .app "f4" [.fresh 63, .fresh 92]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "pair" [.app "f2" [.fresh 63, .fresh 92], .fresh 92]]] : GTerm).eval sig⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"idSN", .fresh⟩, .fresh 4), (⟨"tid", .fresh⟩, .fresh 80), (⟨"K_seaf", .msg⟩, .app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 63, .fresh 92], .app "f4" [.fresh 63, .fresh 92]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "xor" [.app "f5" [.fresh 63, .fresh 92], .app "union" [.fresh 64, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 4]]), (⟨"RAND", .msg⟩, .fresh 92), (⟨"RES_star", .msg⟩, .app "KDF" [.app "pair" [.app "f3" [.fresh 63, .fresh 92], .app "f4" [.fresh 63, .fresh 92]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "pair" [.app "f2" [.fresh 63, .fresh 92], .fresh 92]]]), (⟨"SNID", .msg⟩, .app "pair" [.pub "5G", .fresh 4]), (⟨"conc_supi", .msg⟩, .app "aenc" [.app "pair" [.fresh 62, .fresh 71], .app "pk" [.fresh 8]]), (⟨"idHN", .msg⟩, .fresh 9)]
def i34 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [103, 106])⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 4), (⟨"B", .msg⟩, .fresh 9), (⟨"m", .msg⟩, .app "pair" [.pub "ac", .app "pair" [.app "KDF" [.app "pair" [.app "f3" [.fresh 63, .fresh 92], .app "f4" [.fresh 63, .fresh 92]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "pair" [.app "f2" [.fresh 63, .fresh 92], .fresh 92]]], .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 62, .fresh 71], .app "pk" [.fresh 8]], .fresh 9], .app "pair" [.pub "5G", .fresh 4]]]])]
def i35 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [109])⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 4), (⟨"B", .msg⟩, .fresh 9), (⟨"m", .msg⟩, .app "pair" [.pub "ac", .app "pair" [.app "KDF" [.app "pair" [.app "f3" [.fresh 63, .fresh 92], .app "f4" [.fresh 63, .fresh 92]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "pair" [.app "f2" [.fresh 63, .fresh 92], .fresh 92]]], .app "pair" [.app "pair" [.app "aenc" [.app "pair" [.fresh 62, .fresh 71], .app "pk" [.fresh 8]], .fresh 9], .app "pair" [.pub "5G", .fresh 4]]]])]
def i36 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [111])⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"RAND", .fresh⟩, .fresh 92), (⟨"idHN", .fresh⟩, .fresh 9), (⟨"k", .fresh⟩, .fresh 63), (⟨"sk_HN", .fresh⟩, .fresh 8), (⟨"sqn_root", .fresh⟩, .fresh 64), (⟨"supi", .fresh⟩, .fresh 62), (⟨"tid", .fresh⟩, .fresh 93), (⟨"Sqn", .msg⟩, .app "union" [.fresh 64, .app "union" [.pub "1", .pub "1"]]), (⟨"XRES_star", .msg⟩, .app "KDF" [.app "pair" [.app "f3" [.fresh 63, .fresh 92], .app "f4" [.fresh 63, .fresh 92]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "pair" [.app "f2" [.fresh 63, .fresh 92], .fresh 92]]]), (⟨"idSN", .msg⟩, .fresh 4), (⟨"suci", .msg⟩, .app "pair" [.app "aenc" [.app "pair" [.fresh 62, .fresh 71], .app "pk" [.fresh 8]], .fresh 9])]
def i37 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [95, 113])⟩
def s37 : ExecTrace := runStep transition s36 i37
def bs38 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 9), (⟨"B", .msg⟩, .fresh 4), (⟨"m", .msg⟩, .app "pair" [.pub "aca", .app "pair" [.pub "confirm", .fresh 62]])]
def i38 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [115])⟩
def s38 : ExecTrace := runStep transition s37 i38
def bs39 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .fresh 9), (⟨"B", .msg⟩, .fresh 4), (⟨"m", .msg⟩, .app "pair" [.pub "aca", .app "pair" [.pub "confirm", .fresh 62]])]
def i39 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs39, [117])⟩
def s39 : ExecTrace := runStep transition s38 i39
def bs40 : TamarinDyLean.Replay.Bindings := [(⟨"RAND", .fresh⟩, .fresh 44), (⟨"idSN", .fresh⟩, .fresh 4), (⟨"tid", .fresh⟩, .fresh 32), (⟨"K_seaf", .msg⟩, .app "KDF" [.app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 44], .app "f4" [.fresh 15, .fresh 44]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "xor" [.app "f5" [.fresh 15, .fresh 44], .app "union" [.fresh 16, .app "union" [.pub "1", .pub "1"]]]]], .app "pair" [.pub "5G", .fresh 4]]), (⟨"RES_star", .msg⟩, .app "KDF" [.app "pair" [.app "f3" [.fresh 15, .fresh 44], .app "f4" [.fresh 15, .fresh 44]], .app "pair" [.app "pair" [.pub "5G", .fresh 4], .app "pair" [.app "f2" [.fresh 15, .fresh 44], .fresh 44]]]), (⟨"conc_supi", .msg⟩, .pub "?conc_supi"), (⟨"idHN", .msg⟩, .fresh 9), (⟨"supi", .msg⟩, .fresh 62)]
def i40 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs40, [60, 119])⟩
def s40 : ExecTrace := runStep transition s39 i40

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "1") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "1") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig «5G_aka».init_servNet.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig «5G_aka».init_homeNet.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig «5G_aka».add_subscription.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig «5G_aka».reveal_Ltk_Sym.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig «5G_aka».ue_send_attachReq.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.app "fst" [.sent 27], .app "fst" [.sent 13]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "pair" [.pub "?conc_supi", .app "fst" [.sent 13]]) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_attachReq_send_air.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_attachReq_send_air.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig «5G_aka».send_secure.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig «5G_aka».hss_receive_air_send_aia.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig «5G_aka».send_secure.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_aia_send_authReq.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "KDF" [.app "pair" [.app "f3" [.sent 22, .app "fst" [.sent 56]], .app "f4" [.sent 22, .app "fst" [.sent 56]]], .app "pair" [.app "pair" [.pub "5G", .app "snd" [.sent 7]], .app "pair" [.app "f2" [.sent 22, .app "fst" [.sent 56]], .app "fst" [.sent 56]]]]) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_authResp_send_ac.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig «5G_aka».add_subscription.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig «5G_aka».reveal_Ltk_Sym.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig «5G_aka».ue_send_attachReq.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.app "pair" [.app "fst" [.sent 75], .app "fst" [.sent 13]]) _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (Deriv.sound sig s23 (.app "pair" [.app "fst" [.sent 75], .app "fst" [.sent 13]]) _ (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_attachReq_send_air.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_attachReq_send_air.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig «5G_aka».send_secure.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig «5G_aka».hss_receive_air_send_aia.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig «5G_aka».send_secure.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_aia_send_authReq.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (Deriv.sound sig s32 (.app "KDF" [.app "pair" [.app "f3" [.sent 70, .app "fst" [.sent 104]], .app "f4" [.sent 70, .app "fst" [.sent 104]]], .app "pair" [.app "pair" [.pub "5G", .app "snd" [.sent 7]], .app "pair" [.app "f2" [.sent 70, .app "fst" [.sent 104]], .app "fst" [.sent 104]]]]) _ (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_authResp_send_ac.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig «5G_aka».send_secure.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig «5G_aka».hss_receive_ac_send_aca.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig «5G_aka».send_secure.deep bs38 (by native_decide) (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (TamarinDyLean.Replay.wf sig «5G_aka».receive_secure.deep bs39 (by native_decide) (by native_decide))
theorem r40 : s40.Reachable transition := reachable_step r39 i40 (TamarinDyLean.Replay.wf sig «5G_aka».seaf_receive_aca.deep bs40 (by native_decide) (by native_decide))

theorem reachable : s40.Reachable transition := r40

theorem linear : Linear TamarinDyLean.DFact s40 := linear_of_nodup s40 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s40).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s40 «5G_aka».weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s40))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s40 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ «5G_aka».weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev := fun h => TamarinDyLean.ev_false (actionAt_iff s40) (by native_decide) (((semantics_iff «5G_aka».weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s40 reachable linear restrictions_hold)
end «5G_aka».Replay
