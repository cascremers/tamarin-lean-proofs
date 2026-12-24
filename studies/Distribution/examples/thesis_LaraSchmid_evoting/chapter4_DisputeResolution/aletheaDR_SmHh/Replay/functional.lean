-- The replay of Tamarin's trace for lemma `functional` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/aletheaDR_SmHh.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_SmHh.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.aletheaDR_SmHh.ReplayModel

set_option tamarin.corpusLemmas true

namespace aletheaDR_SmHh.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "v", .pub "$v"]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 2), (⟨"X", .pub⟩, .pub "S")]
def i2 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 7), (⟨"X", .pub⟩, .pub "D1")]
def i3 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"skS", .fresh⟩, .fresh 2), (⟨"sskD1", .fresh⟩, .fresh 7), (⟨"v1", .pub⟩, .pub "$v")]
def i4 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [4, 9])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "P"), (⟨"v", .pub⟩, .pub "$v")]
def i5 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [13])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkD", .app "pk" [.fresh 7]]), (⟨"A", .pub⟩, .pub "BB")]
def i6 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [19])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkD", .app "pk" [.fresh 7]]), (⟨"A", .pub⟩, .pub "BB")]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [28])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "$v"), (⟨"A", .pub⟩, .pub "H1"), (⟨"B", .pub⟩, .pub "D1")]
def i8 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [26])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "$v"), (⟨"A", .pub⟩, .pub "H1"), (⟨"B", .pub⟩, .pub "D1")]
def i9 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [33])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"r", .fresh⟩, .fresh 36), (⟨"sskD", .fresh⟩, .fresh 7), (⟨"pkS", .msg⟩, .app "pk" [.fresh 2]), (⟨"v", .msg⟩, .pub "$v"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"S", .pub⟩, .pub "S")]
def i10 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [14, 35])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i11 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [38])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i12 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [40])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"b", .msg⟩, .app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "P"), (⟨"S", .pub⟩, .pub "$S"), (⟨"v", .pub⟩, .pub "$v")]
def i13 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [25, 42])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7]), (⟨"A", .pub⟩, .pub "H1"), (⟨"B", .pub⟩, .pub "P")]
def i14 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [45])⟩
def s14 : ExecTrace := runStep transition s13 i14
def i15 : transition.Input := ⟨.isend, (.app "pair" [.pub "P", .app "pair" [.pub "S", .app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7]]] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7]]] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.app "pair" [.pub "H1", .app "pair" [.pub "P", .app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7]]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "bPrime", .app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]]]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "zkp", .app "zkp" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .pub "$v", .fresh 2]]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"Ha", .msg⟩, .pub "H1"), (⟨"bPrimea", .msg⟩, .app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]]), (⟨"ba", .msg⟩, .app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7]), (⟨"p", .msg⟩, .app "zkp" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .pub "$v", .fresh 2]), (⟨"pkS", .msg⟩, .app "pk" [.fresh 2]), (⟨"spkDa", .msg⟩, .app "pk" [.fresh 7]), (⟨"va", .msg⟩, .pub "$v"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i20 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [18, 51, 55, 1, 57])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7]]), (⟨"A", .pub⟩, .pub "BB")]
def i21 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [59])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7]]), (⟨"A", .pub⟩, .pub "BB")]
def i22 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [64])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bPrime", .app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]]]), (⟨"A", .pub⟩, .pub "BB")]
def i23 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [60])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bPrime", .app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]]]), (⟨"A", .pub⟩, .pub "BB")]
def i24 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [69])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "v", .pub "$v"]), (⟨"A", .pub⟩, .pub "BB")]
def i25 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [61])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "v", .pub "$v"]), (⟨"A", .pub⟩, .pub "BB")]
def i26 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [74])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "zkp", .app "zkp" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .pub "$v", .fresh 2]]), (⟨"A", .pub⟩, .pub "BB")]
def i27 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [62])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "zkp", .app "zkp" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .pub "$v", .fresh 2]]), (⟨"A", .pub⟩, .pub "BB")]
def i28 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [79])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"bPrimea", .msg⟩, .app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]]), (⟨"p", .msg⟩, .app "zkp" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .pub "$v", .fresh 2]), (⟨"pkS", .msg⟩, .app "pk" [.fresh 2]), (⟨"sskDa", .msg⟩, .fresh 7), (⟨"va", .msg⟩, .pub "$v"), (⟨"A", .pub⟩, .pub "A"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i29 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [15, 67, 72, 77, 82, 31])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7]), (⟨"A", .pub⟩, .pub "H1"), (⟨"B", .pub⟩, .pub "P")]
def i30 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [53])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"b", .msg⟩, .app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7]), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "P"), (⟨"S", .pub⟩, .pub "S")]
def i31 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [16, 85])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7]), (⟨"A", .pub⟩, .pub "P"), (⟨"B", .pub⟩, .pub "S")]
def i32 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [49])⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"skS", .fresh⟩, .fresh 2), (⟨"sskDa", .fresh⟩, .fresh 7), (⟨"ra", .msg⟩, .fresh 36), (⟨"va", .msg⟩, .pub "$v"), (⟨"P", .pub⟩, .pub "P"), (⟨"S", .pub⟩, .pub "S")]
def i33 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [22, 89])⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "sg" [.app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7], .fresh 2]), (⟨"A", .pub⟩, .pub "S"), (⟨"B", .pub⟩, .pub "P")]
def i34 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [91])⟩
def s34 : ExecTrace := runStep transition s33 i34
def i35 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "P", .app "sg" [.app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7], .fresh 2]]] : GTerm).eval sig⟩
def s35 : ExecTrace := runStep transition s34 i35
def i36 : transition.Input := ⟨.isend, (.app "pair" [.pub "P", .app "pair" [.pub "H1", .app "sg" [.app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7], .fresh 2]]] : GTerm).eval sig⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "sg" [.app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7], .fresh 2]), (⟨"A", .pub⟩, .pub "S"), (⟨"B", .pub⟩, .pub "P")]
def i37 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [95])⟩
def s37 : ExecTrace := runStep transition s36 i37
def bs38 : TamarinDyLean.Replay.Bindings := [(⟨"c", .msg⟩, .app "sg" [.app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7], .fresh 2]), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "P"), (⟨"S", .pub⟩, .pub "S")]
def i38 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [17, 99])⟩
def s38 : ExecTrace := runStep transition s37 i38
def bs39 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "sg" [.app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7], .fresh 2]), (⟨"A", .pub⟩, .pub "P"), (⟨"B", .pub⟩, .pub "H1")]
def i39 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs39, [97])⟩
def s39 : ExecTrace := runStep transition s38 i39
def bs40 : TamarinDyLean.Replay.Bindings := [(⟨"b", .msg⟩, .app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7]), (⟨"c", .msg⟩, .app "sg" [.app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7], .fresh 2]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "P"), (⟨"v", .pub⟩, .pub "$v")]
def i40 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs40, [44, 103])⟩
def s40 : ExecTrace := runStep transition s39 i40
def bs41 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7]]), (⟨"A", .pub⟩, .pub "BB")]
def i41 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs41, [64])⟩
def s41 : ExecTrace := runStep transition s40 i41
def bs42 : TamarinDyLean.Replay.Bindings := [(⟨"b", .msg⟩, .app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7]), (⟨"ba", .msg⟩, .app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7]), (⟨"c", .msg⟩, .app "sg" [.app "sg" [.app "encp" [.pub "$v", .fresh 36, .app "pk" [.fresh 2]], .fresh 7], .fresh 2]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "P"), (⟨"v", .pub⟩, .pub "$v")]
def i42 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs42, [105, 107])⟩
def s42 : ExecTrace := runStep transition s41 i42

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "S", .app "pair" [.pub "v", .pub "$v"]]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.publickeyinfrastructure.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.publickeyinfrastructure.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.Setup.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.H_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanOut_A.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanIn_A.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanOut_S.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanIn_S.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.D_1.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanOut_S.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanIn_S.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.H_2.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanOut_IR_HP.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.app "pair" [.pub "P", .app "pair" [.pub "S", .app "snd" [.app "snd" [.sent 47]]]]) _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.app "pair" [.pub "S", .app "pair" [.pub "b", .app "snd" [.app "snd" [.sent 47]]]]) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.pub "H1", .app "pair" [.pub "P", .app "snd" [.app "snd" [.sent 47]]]]) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "pair" [.pub "S", .app "pair" [.pub "bPrime", .app "ver" [.app "snd" [.app "snd" [.sent 47]], .app "snd" [.app "snd" [.sent 29]]]]]) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.app "pair" [.pub "S", .app "pair" [.pub "zkp", .app "zkp" [.app "ver" [.app "snd" [.app "snd" [.sent 47]], .app "snd" [.app "snd" [.sent 29]]], .pub "$v", .app "fst" [.app "snd" [.sent 23]]]]]) _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.BB.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanOut_A.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanIn_A.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanOut_A.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanIn_A.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanOut_A.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanIn_A.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanOut_A.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanIn_A.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.A_1.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanIn_IR_HP.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.P.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanIn_IR_PS.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.S_1a.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanOut_IR_SP.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (Deriv.sound sig s34 (.app "pair" [.pub "S", .app "pair" [.pub "P", .app "snd" [.app "snd" [.sent 93]]]]) _ (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (Deriv.sound sig s35 (.app "pair" [.pub "P", .app "pair" [.pub "H1", .app "snd" [.app "snd" [.sent 93]]]]) _ (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanIn_IR_SP.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.P_2.deep bs38 (by native_decide) (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanIn_IR_PH.deep bs39 (by native_decide) (by native_decide))
theorem r40 : s40.Reachable transition := reachable_step r39 i40 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.H_3.deep bs40 (by native_decide) (by native_decide))
theorem r41 : s41.Reachable transition := reachable_step r40 i41 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.ChanIn_A.deep bs41 (by native_decide) (by native_decide))
theorem r42 : s42.Reachable transition := reachable_step r41 i42 (TamarinDyLean.Replay.wf sig aletheaDR_SmHh.H_4.deep bs42 (by native_decide) (by native_decide))

theorem reachable : s42.Reachable transition := r42

theorem linear : Linear TamarinDyLean.DFact s42 := linear_of_nodup s42 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s42).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s42 aletheaDR_SmHh.functional.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s42))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s42 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : aletheaDR_SmHh.functional := (semantics_iff aletheaDR_SmHh.functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s42, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s42) (by native_decide)⟩
end aletheaDR_SmHh.Replay
