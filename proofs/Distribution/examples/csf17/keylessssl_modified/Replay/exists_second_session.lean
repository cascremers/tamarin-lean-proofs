-- The replay of Tamarin's trace for lemma `exists_second_session` of `examples/csf17/keylessssl-modified.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf17.keylessssl_modified.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf17.keylessssl_modified.ReplayModel

set_option tamarin.corpusLemmas true

namespace Keyless_SSL_Modified.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 4)]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 8), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ltkB", .fresh⟩, .fresh 4)]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2, 6])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 11)]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 15), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ltkB", .fresh⟩, .fresh 11)]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [2, 13])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 15), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"nc", .fresh⟩, .fresh 18), (⟨"cc", .msg⟩, .pub "0"), (⟨"pkB", .msg⟩, .app "pk" [.fresh 11])]
def i6 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [17])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 22)]
def i7 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 26), (⟨"ltkA", .fresh⟩, .fresh 4), (⟨"ltkB", .fresh⟩, .fresh 22)]
def i8 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [6, 24])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 26), (⟨"ltkA", .fresh⟩, .fresh 4), (⟨"nc", .fresh⟩, .fresh 29), (⟨"cc", .msg⟩, .pub "0"), (⟨"pkB", .msg⟩, .app "pk" [.fresh 22])]
def i9 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [28])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 33), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ltkB", .fresh⟩, .fresh 4)]
def i10 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [2, 6])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 8), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"nc", .fresh⟩, .fresh 36), (⟨"cc", .msg⟩, .pub "0"), (⟨"pkB", .msg⟩, .app "pk" [.fresh 4])]
def i11 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [10])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 33), (⟨"ltkB", .fresh⟩, .fresh 4), (⟨"nw", .fresh⟩, .fresh 42), (⟨"cw", .msg⟩, .pub "0"), (⟨"nc", .msg⟩, .fresh 36), (⟨"pkA", .msg⟩, .app "pk" [.fresh 0])]
def i13 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [35, 41])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]], .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]], .fresh 4]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 8), (⟨"inj", .fresh⟩, .fresh 48), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"cc", .msg⟩, .pub "0"), (⟨"nc", .msg⟩, .fresh 36), (⟨"nw", .msg⟩, .fresh 42), (⟨"pkB", .msg⟩, .app "pk" [.fresh 4]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]], .fresh 4])]
def i15 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [38, 47])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "3", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]], .app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]]]], .app "S" [.pub "0"]]]]], .app "sign" [.app "pair" [.pub "3", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]], .app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]]]], .app "S" [.pub "0"]]]]], .fresh 0]] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 33), (⟨"ltkB", .fresh⟩, .fresh 4), (⟨"cw", .msg⟩, .pub "0"), (⟨"nc", .msg⟩, .fresh 36), (⟨"nw", .msg⟩, .fresh 42), (⟨"pkA", .msg⟩, .app "pk" [.fresh 0]), (⟨"scc", .msg⟩, .app "S" [.pub "0"]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "3", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]], .app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]]]], .app "S" [.pub "0"]]]]], .fresh 0])]
def i17 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [44, 53])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "4", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]], .app "pair" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]], .app "pair" [.pub "3", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]], .app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]]]], .app "S" [.pub "0"]]]]]]]]]]], .app "sign" [.app "pair" [.pub "4", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]], .app "pair" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]], .app "pair" [.pub "3", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]], .app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]]]], .app "S" [.pub "0"]]]]]]]]]]], .fresh 4]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 8), (⟨"inj", .fresh⟩, .fresh 48), (⟨"injc", .fresh⟩, .fresh 59), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"nc", .msg⟩, .fresh 36), (⟨"nw", .msg⟩, .fresh 42), (⟨"pkB", .msg⟩, .app "pk" [.fresh 4]), (⟨"scc", .msg⟩, .app "S" [.pub "0"]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "4", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]], .app "pair" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]], .app "pair" [.pub "3", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]], .app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]]]], .app "S" [.pub "0"]]]]]]]]]]], .fresh 4])]
def i19 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [50, 58])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 8), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"nc", .fresh⟩, .fresh 62), (⟨"cc", .msg⟩, .app "S" [.pub "0"]), (⟨"pkB", .msg⟩, .app "pk" [.fresh 4])]
def i20 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [61])⟩
def s20 : ExecTrace := runStep transition s19 i20
def i21 : transition.Input := ⟨.isend, (.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 62]]] : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 33), (⟨"ltkB", .fresh⟩, .fresh 4), (⟨"nw", .fresh⟩, .fresh 68), (⟨"cw", .msg⟩, .app "S" [.pub "0"]), (⟨"nc", .msg⟩, .fresh 62), (⟨"pkA", .msg⟩, .app "pk" [.fresh 0])]
def i22 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [55, 67])⟩
def s22 : ExecTrace := runStep transition s21 i22
def i23 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 62, .fresh 68]]]], .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 62, .fresh 68]]]], .fresh 4]] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 8), (⟨"inj", .fresh⟩, .fresh 74), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"cc", .msg⟩, .app "S" [.pub "0"]), (⟨"nc", .msg⟩, .fresh 62), (⟨"nw", .msg⟩, .fresh 68), (⟨"pkB", .msg⟩, .app "pk" [.fresh 4]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 62, .fresh 68]]]], .fresh 4])]
def i24 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [64, 73])⟩
def s24 : ExecTrace := runStep transition s23 i24
def i25 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "3", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 62]]], .app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 62, .fresh 68]]]]]], .app "S" [.app "S" [.pub "0"]]]]]], .app "sign" [.app "pair" [.pub "3", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 62]]], .app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 62, .fresh 68]]]]]], .app "S" [.app "S" [.pub "0"]]]]]], .fresh 0]] : GTerm).eval sig⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 33), (⟨"ltkB", .fresh⟩, .fresh 4), (⟨"cw", .msg⟩, .app "S" [.pub "0"]), (⟨"nc", .msg⟩, .fresh 62), (⟨"nw", .msg⟩, .fresh 68), (⟨"pkA", .msg⟩, .app "pk" [.fresh 0]), (⟨"scc", .msg⟩, .app "S" [.app "S" [.pub "0"]]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "3", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 62]]], .app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 62, .fresh 68]]]]]], .app "S" [.app "S" [.pub "0"]]]]]], .fresh 0])]
def i26 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [70, 79])⟩
def s26 : ExecTrace := runStep transition s25 i26
def i27 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "4", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 62]]], .app "pair" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 62, .fresh 68]]]], .app "pair" [.pub "3", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 62]]], .app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 62, .fresh 68]]]]]], .app "S" [.app "S" [.pub "0"]]]]]]]]]]]], .app "sign" [.app "pair" [.pub "4", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 62]]], .app "pair" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 62, .fresh 68]]]], .app "pair" [.pub "3", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 62]]], .app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 62, .fresh 68]]]]]], .app "S" [.app "S" [.pub "0"]]]]]]]]]]]], .fresh 4]] : GTerm).eval sig⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 8), (⟨"inj", .fresh⟩, .fresh 74), (⟨"injc", .fresh⟩, .fresh 85), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"nc", .msg⟩, .fresh 62), (⟨"nw", .msg⟩, .fresh 68), (⟨"pkB", .msg⟩, .app "pk" [.fresh 4]), (⟨"scc", .msg⟩, .app "S" [.app "S" [.pub "0"]]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "4", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 62]]], .app "pair" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 62, .fresh 68]]]], .app "pair" [.pub "3", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 62]]], .app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 62, .fresh 68]]]]]], .app "S" [.app "S" [.pub "0"]]]]]]]]]]]], .fresh 4])]
def i28 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [76, 84])⟩
def s28 : ExecTrace := runStep transition s27 i28

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.RegisterKey.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.RegisterKey.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.BindState_C.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.RegisterKey.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.BindState_C.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.C_0.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.RegisterKey.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.BindState_C.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.C_0.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.BindState_W.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.C_0.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "pair" [.pub "1", .app "pair" [.app "fst" [.app "snd" [.sent 21]], .app "pair" [.app "fst" [.app "snd" [.sent 32]], .app "snd" [.app "snd" [.app "snd" [.sent 39]]]]]]) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.W_0.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "pair" [.app "pair" [.pub "2", .app "pair" [.app "fst" [.app "snd" [.sent 32]], .app "pair" [.app "fst" [.app "snd" [.sent 21]], .app "pair" [.app "snd" [.app "snd" [.app "snd" [.sent 39]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 45]]]]]]]]], .app "snd" [.sent 45]]) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.C_1.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.app "pair" [.app "pair" [.pub "3", .app "pair" [.app "fst" [.app "snd" [.sent 21]], .app "pair" [.app "fst" [.app "snd" [.sent 32]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 51]]]]], .app "S" [.pub "0"]]]]], .app "snd" [.sent 51]]) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.W_session.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "pair" [.app "pair" [.pub "4", .app "pair" [.app "fst" [.app "snd" [.sent 32]], .app "pair" [.app "fst" [.app "snd" [.sent 21]], .app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 56]]]]]]], .app "snd" [.sent 56]]) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.C_2.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.C_0.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.app "pair" [.pub "1", .app "pair" [.app "fst" [.app "snd" [.sent 21]], .app "pair" [.app "fst" [.app "snd" [.sent 32]], .app "snd" [.app "snd" [.app "snd" [.sent 65]]]]]]) _ (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.W_0.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.app "pair" [.app "pair" [.pub "2", .app "pair" [.app "fst" [.app "snd" [.sent 32]], .app "pair" [.app "fst" [.app "snd" [.sent 21]], .app "pair" [.app "snd" [.app "snd" [.app "snd" [.sent 65]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 71]]]]]]]]], .app "snd" [.sent 71]]) _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.C_1.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (Deriv.sound sig s24 (.app "pair" [.app "pair" [.pub "3", .app "pair" [.app "fst" [.app "snd" [.sent 21]], .app "pair" [.app "fst" [.app "snd" [.sent 32]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 77]]]]], .app "S" [.app "S" [.pub "0"]]]]]], .app "snd" [.sent 77]]) _ (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.W_session.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (Deriv.sound sig s26 (.app "pair" [.app "pair" [.pub "4", .app "pair" [.app "fst" [.app "snd" [.sent 32]], .app "pair" [.app "fst" [.app "snd" [.sent 21]], .app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 82]]]]]]], .app "snd" [.sent 82]]) _ (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.C_2.deep bs28 (by native_decide) (by native_decide))

theorem reachable : s28.Reachable transition := r28

theorem linear : Linear TamarinDyLean.DFact s28 := linear_of_nodup s28 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s28).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s28 Keyless_SSL_Modified.exists_second_session.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s28))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s28 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Keyless_SSL_Modified.exists_second_session := (semantics_iff Keyless_SSL_Modified.exists_second_session.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s28, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s28) (by native_decide)⟩
end Keyless_SSL_Modified.Replay
