-- The replay of Tamarin's trace for lemma `secrecy_cre` of `examples/eurosp19-eccDAA/analysed/ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.analysed.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.eurosp19_eccDAA.analysed.ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY_analysed.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.eurosp19_eccDAA.analysed.ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY_analysed.ReplayModel

set_option tamarin.corpusLemmas true

namespace ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"Ki", .fresh⟩, .fresh 0), (⟨"P1", .fresh⟩, .fresh 1), (⟨"bsn", .fresh⟩, .fresh 3), (⟨"isk", .fresh⟩, .fresh 2), (⟨"I", .pub⟩, .pub "$I")]
def i1 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"sk_ek", .fresh⟩, .fresh 11), (⟨"AS", .pub⟩, .pub "$AS"), (⟨"PS", .pub⟩, .pub "$PS")]
def i2 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"sk_ek", .fresh⟩, .fresh 19), (⟨"AS", .pub⟩, .pub "$AS.1"), (⟨"PS", .pub⟩, .pub "$PS.1")]
def i3 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"km", .fresh⟩, .fresh 28), (⟨"ni", .fresh⟩, .fresh 27), (⟨"ipk", .msg⟩, .app "pk" [.fresh 2]), (⟨"pk_ek", .msg⟩, .app "pk" [.fresh 19]), (⟨"AS", .pub⟩, .pub "$AS.1"), (⟨"I", .pub⟩, .pub "$I"), (⟨"PS", .pub⟩, .pub "$PS.1")]
def i4 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [22, 6, 25])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"pk_ek", .msg⟩, .app "pk" [.fresh 19]), (⟨"sk_ek", .msg⟩, .fresh 19), (⟨"PS", .pub⟩, .pub "$PS.1")]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [21, 22])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "ISSUER_REQ", .app "pair" [.fresh 28, .fresh 27]], .app "pk" [.fresh 11]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"km", .msg⟩, .fresh 28), (⟨"ni", .msg⟩, .fresh 27), (⟨"pk_ek", .msg⟩, .app "pk" [.fresh 11]), (⟨"AS", .pub⟩, .pub "$AS"), (⟨"PS", .pub⟩, .pub "$PS")]
def i7 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [35])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "aenc" [.app "pair" [.pub "ISSUER_REQ", .app "pair" [.fresh 28, .fresh 27]], .app "pk" [.fresh 11]]), (⟨"A", .pub⟩, .pub "$AS"), (⟨"B", .pub⟩, .pub "$PS")]
def i8 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [37, 16])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "aenc" [.app "pair" [.pub "ISSUER_REQ", .app "pair" [.fresh 28, .fresh 27]], .app "pk" [.fresh 11]]), (⟨"A", .pub⟩, .pub "$AS"), (⟨"B", .pub⟩, .pub "$PS")]
def i9 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [39])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"DAASeed", .fresh⟩, .fresh 42), (⟨"cnt", .fresh⟩, .fresh 43), (⟨"u", .fresh⟩, .fresh 44), (⟨"Ki", .msg⟩, .fresh 0), (⟨"P1", .msg⟩, .fresh 1), (⟨"ipk", .msg⟩, .app "pk" [.fresh 2]), (⟨"km", .msg⟩, .fresh 28), (⟨"ni", .msg⟩, .fresh 27), (⟨"sk_ek", .msg⟩, .fresh 11), (⟨"AS", .pub⟩, .pub "$AS"), (⟨"I", .pub⟩, .pub "$I"), (⟨"PS", .pub⟩, .pub "$PS")]
def i10 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [41, 7, 13, 6, 8])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "PS_RESP_OUT", .app "pair" [.app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "pair" [.app "H2" [.fresh 1, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "U" [.fresh 44, .fresh 1], .app "pk" [.fresh 2], .fresh 27], .app "pair" [.app "plus" [.fresh 44, .app "multp" [.app "H2" [.fresh 1, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "U" [.fresh 44, .fresh 1], .app "pk" [.fresh 2], .fresh 27], .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]], .app "MAC" [.app "pair" [.pub "gamma", .app "pair" [.fresh 1, .app "pair" [.app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "pair" [.app "H2" [.fresh 1, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "U" [.fresh 44, .fresh 1], .app "pk" [.fresh 2], .fresh 27], .app "plus" [.fresh 44, .app "multp" [.app "H2" [.fresh 1, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "U" [.fresh 44, .fresh 1], .app "pk" [.fresh 2], .fresh 27], .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]]]]]], .fresh 28]]]]]), (⟨"A", .pub⟩, .pub "$PS"), (⟨"B", .pub⟩, .pub "$AS")]
def i11 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [46, 15])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "PS_RESP_OUT", .app "pair" [.app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "pair" [.app "H2" [.fresh 1, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "U" [.fresh 44, .fresh 1], .app "pk" [.fresh 2], .fresh 27], .app "pair" [.app "plus" [.fresh 44, .app "multp" [.app "H2" [.fresh 1, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "U" [.fresh 44, .fresh 1], .app "pk" [.fresh 2], .fresh 27], .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]], .app "MAC" [.app "pair" [.pub "gamma", .app "pair" [.fresh 1, .app "pair" [.app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "pair" [.app "H2" [.fresh 1, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "U" [.fresh 44, .fresh 1], .app "pk" [.fresh 2], .fresh 27], .app "plus" [.fresh 44, .app "multp" [.app "H2" [.fresh 1, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "U" [.fresh 44, .fresh 1], .app "pk" [.fresh 2], .fresh 27], .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]]]]]], .fresh 28]]]]]), (⟨"A", .pub⟩, .pub "$PS"), (⟨"B", .pub⟩, .pub "$AS")]
def i12 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [51])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"Q2", .msg⟩, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]), (⟨"gamma", .msg⟩, .app "MAC" [.app "pair" [.pub "gamma", .app "pair" [.fresh 1, .app "pair" [.app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "pair" [.app "H2" [.fresh 1, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "U" [.fresh 44, .fresh 1], .app "pk" [.fresh 2], .fresh 27], .app "plus" [.fresh 44, .app "multp" [.app "H2" [.fresh 1, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "U" [.fresh 44, .fresh 1], .app "pk" [.fresh 2], .fresh 27], .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]]]]]], .fresh 28]), (⟨"v", .msg⟩, .app "H2" [.fresh 1, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "U" [.fresh 44, .fresh 1], .app "pk" [.fresh 2], .fresh 27]), (⟨"w", .msg⟩, .app "plus" [.fresh 44, .app "multp" [.app "H2" [.fresh 1, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "U" [.fresh 44, .fresh 1], .app "pk" [.fresh 2], .fresh 27], .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]]), (⟨"AS", .pub⟩, .pub "$AS"), (⟨"PS", .pub⟩, .pub "$PS")]
def i13 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [53])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "pair" [.pub "PS_RESP", .app "pair" [.app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "pair" [.app "H2" [.fresh 1, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "U" [.fresh 44, .fresh 1], .app "pk" [.fresh 2], .fresh 27], .app "pair" [.app "plus" [.fresh 44, .app "multp" [.app "H2" [.fresh 1, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "U" [.fresh 44, .fresh 1], .app "pk" [.fresh 2], .fresh 27], .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]], .app "MAC" [.app "pair" [.pub "gamma", .app "pair" [.fresh 1, .app "pair" [.app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "pair" [.app "H2" [.fresh 1, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "U" [.fresh 44, .fresh 1], .app "pk" [.fresh 2], .fresh 27], .app "plus" [.fresh 44, .app "multp" [.app "H2" [.fresh 1, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "U" [.fresh 44, .fresh 1], .app "pk" [.fresh 2], .fresh 27], .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]]]]]], .fresh 28]]]]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"creRandom", .fresh⟩, .fresh 58), (⟨"P1", .msg⟩, .fresh 1), (⟨"Q2", .msg⟩, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]), (⟨"ipk", .msg⟩, .app "pk" [.fresh 2]), (⟨"isk", .msg⟩, .fresh 2), (⟨"km", .msg⟩, .fresh 28), (⟨"ni", .msg⟩, .fresh 27), (⟨"pk_ek", .msg⟩, .app "pk" [.fresh 19]), (⟨"v", .msg⟩, .app "H2" [.fresh 1, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "U" [.fresh 44, .fresh 1], .app "pk" [.fresh 2], .fresh 27]), (⟨"w", .msg⟩, .app "plus" [.fresh 44, .app "multp" [.app "H2" [.fresh 1, .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]], .app "U" [.fresh 44, .fresh 1], .app "pk" [.fresh 2], .fresh 27], .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]]), (⟨"I", .pub⟩, .pub "$I"), (⟨"PS", .pub⟩, .pub "$PS.1")]
def i15 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [57, 30, 5, 6, 8, 22])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "pair" [.app "multp" [.fresh 58, .fresh 1], .app "pair" [.app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]], .app "plus" [.app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]], .app "multp" [.app "multp" [.fresh 58, .fresh 2], .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]]]]] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "creI", .app "pair" [.app "multp" [.fresh 58, .fresh 1], .app "pair" [.app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]], .app "plus" [.app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]], .app "multp" [.app "multp" [.fresh 58, .fresh 2], .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]]]]]], .app "pk" [.fresh 11]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"cre", .msg⟩, .app "pair" [.app "multp" [.fresh 58, .fresh 1], .app "pair" [.app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]], .app "plus" [.app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]], .app "multp" [.app "multp" [.fresh 58, .fresh 2], .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]]]]]), (⟨"pk_ek", .msg⟩, .app "pk" [.fresh 11]), (⟨"AS", .pub⟩, .pub "$AS"), (⟨"PS", .pub⟩, .pub "$PS")]
def i18 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [64])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "aenc" [.app "pair" [.pub "creI", .app "pair" [.app "multp" [.fresh 58, .fresh 1], .app "pair" [.app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]], .app "plus" [.app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]], .app "multp" [.app "multp" [.fresh 58, .fresh 2], .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]]]]]], .app "pk" [.fresh 11]]), (⟨"A", .pub⟩, .pub "$AS"), (⟨"B", .pub⟩, .pub "$PS")]
def i19 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [66, 16])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "aenc" [.app "pair" [.pub "creI", .app "pair" [.app "multp" [.fresh 58, .fresh 1], .app "pair" [.app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]], .app "plus" [.app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]], .app "multp" [.app "multp" [.fresh 58, .fresh 2], .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]]]]]], .app "pk" [.fresh 11]]), (⟨"A", .pub⟩, .pub "$AS"), (⟨"B", .pub⟩, .pub "$PS")]
def i20 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [68])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .app "multp" [.fresh 58, .fresh 1]), (⟨"B", .msg⟩, .app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]]), (⟨"C", .msg⟩, .app "plus" [.app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]], .app "multp" [.app "multp" [.fresh 58, .fresh 2], .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]]]), (⟨"DAASeed", .msg⟩, .fresh 42), (⟨"Ki", .msg⟩, .fresh 0), (⟨"cnt", .msg⟩, .fresh 43), (⟨"sk_ek", .msg⟩, .fresh 11), (⟨"AS", .pub⟩, .pub "$AS"), (⟨"PS", .pub⟩, .pub "$PS")]
def i21 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [70, 13, 49])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "cre", .app "pair" [.app "multp" [.fresh 58, .fresh 1], .app "pair" [.app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]], .app "pair" [.app "plus" [.app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]], .app "multp" [.app "multp" [.fresh 58, .fresh 2], .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]]], .app "multp" [.app "PRF" [.fresh 42, .fresh 0, .fresh 43], .app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]]]]]]]), (⟨"A", .pub⟩, .pub "$PS"), (⟨"B", .pub⟩, .pub "$AS")]
def i22 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [72, 15])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "cre", .app "pair" [.app "multp" [.fresh 58, .fresh 1], .app "pair" [.app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]], .app "pair" [.app "plus" [.app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]], .app "multp" [.app "multp" [.fresh 58, .fresh 2], .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]]], .app "multp" [.app "PRF" [.fresh 42, .fresh 0, .fresh 43], .app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]]]]]]]), (⟨"A", .pub⟩, .pub "$PS"), (⟨"B", .pub⟩, .pub "$AS")]
def i23 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [74])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .app "multp" [.fresh 58, .fresh 1]), (⟨"B", .msg⟩, .app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]]), (⟨"C", .msg⟩, .app "plus" [.app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]], .app "multp" [.app "multp" [.fresh 58, .fresh 2], .app "multp" [.fresh 1, .app "PRF" [.fresh 42, .fresh 0, .fresh 43]]]]), (⟨"D", .msg⟩, .app "multp" [.app "PRF" [.fresh 42, .fresh 0, .fresh 43], .app "multp" [.fresh 2, .app "multp" [.fresh 58, .fresh 1]]]), (⟨"ipk", .msg⟩, .app "pk" [.fresh 2]), (⟨"AS", .pub⟩, .pub "$AS"), (⟨"I", .pub⟩, .pub "$I"), (⟨"PS", .pub⟩, .pub "$PS")]
def i24 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [76, 6])⟩
def s24 : ExecTrace := runStep transition s23 i24

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.ISSUER_SETUP.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.PLATFORM_SETUP.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.PLATFORM_SETUP.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.ISSUER_JOIN_ONE.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.PLATFORM_CORRUPT.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "aenc" [.app "pair" [.pub "ISSUER_REQ", .app "pair" [.app "fst" [.app "snd" [.app "adec" [.sent 31, .app "fst" [.sent 33]]]], .app "snd" [.app "snd" [.app "adec" [.sent 31, .app "fst" [.sent 33]]]]]], .sent 18]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.AS_JOIN_ONE.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.ChanOut_S.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.ChanIn_S.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.PS_JOIN_ONE.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.ChanOut_S.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.ChanIn_S.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.AS_JOIN_TWO.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "pair" [.pub "PS_RESP", .app "pair" [.app "fst" [.app "snd" [.sent 55]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 55]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 55]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 55]]]]]]]]) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.ISSUER_JOIN_TWO.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.app "pair" [.app "fst" [.app "snd" [.app "adec" [.sent 60, .app "fst" [.sent 33]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "adec" [.sent 60, .app "fst" [.sent 33]]]]], .app "snd" [.app "snd" [.app "snd" [.app "adec" [.sent 60, .app "fst" [.sent 33]]]]]]]) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "aenc" [.app "pair" [.pub "creI", .app "pair" [.app "fst" [.app "snd" [.app "adec" [.sent 60, .app "fst" [.sent 33]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "adec" [.sent 60, .app "fst" [.sent 33]]]]], .app "snd" [.app "snd" [.app "snd" [.app "adec" [.sent 60, .app "fst" [.sent 33]]]]]]]], .sent 18]) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.AS_JOIN_THREE.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.ChanOut_S.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.ChanIn_S.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.PS_JOIN_TWO.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.ChanOut_S.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.ChanIn_S.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.AS_JOIN_FOUR.deep bs24 (by native_decide) (by native_decide))

theorem reachable : s24.Reachable transition := r24

theorem linear : Linear TamarinDyLean.DFact s24 := linear_of_nodup s24 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s24).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s24 ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.secrecy_cre.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s24))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s24 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.secrecy_cre := fun h => TamarinDyLean.ev_false (actionAt_iff s24) (by native_decide) (((semantics_iff ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.secrecy_cre.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s24 reachable linear restrictions_hold)
end ISOIEC_20008_2013_2_ECC_DAA_LINKABILITY.Replay
