import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a1b1.ReplayModel

set_option tamarin.corpusLemmas true

namespace GJMLocks.Replay
open DY Tamarin

-- The third party handles the abort first. Both parties receive the abort certificate.
def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i2 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i3 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i4 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [7])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "c", .app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.app "pair" [.pub "TTP", .pub "TTP"], .pub "TEXT"]]]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [9, 11])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i7 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [14])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i8 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [16])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i9 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [18])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i10 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [21])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i11 : transition.Input := ⟨.rule ⟨81, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [19])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i12 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [24])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i13 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [31])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.pub "c" : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i15 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [33, 35])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "pair" [.pub "c", .app "pcs" [.app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .pub "1"], .app "sk" [.pub "A"]], .app "pk" [.pub "B"], .app "pk" [.app "pair" [.pub "TTP", .pub "TTP"]]]] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111121", .fresh⟩, .fresh 41), (⟨"m1", .msg⟩, .app "pcs" [.app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .pub "1"], .app "sk" [.pub "A"]], .app "pk" [.pub "B"], .app "pk" [.app "pair" [.pub "TTP", .pub "TTP"]]]), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i17 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [25, 40])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111121", .fresh⟩, .fresh 41), (⟨"m1", .msg⟩, .app "pcs" [.app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .pub "1"], .app "sk" [.pub "A"]], .app "pk" [.pub "B"], .app "pk" [.app "pair" [.pub "TTP", .pub "TTP"]]]), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i18 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [43])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111121", .fresh⟩, .fresh 41), (⟨"m1", .msg⟩, .app "pcs" [.app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .pub "1"], .app "sk" [.pub "A"]], .app "pk" [.pub "B"], .app "pk" [.app "pair" [.pub "TTP", .pub "TTP"]]]), (⟨"sidb", .msg⟩, .fresh 46), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i19 : transition.Input := ⟨.rule ⟨39, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [45])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111121", .fresh⟩, .fresh 41), (⟨"m1", .msg⟩, .app "pcs" [.app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .pub "1"], .app "sk" [.pub "A"]], .app "pk" [.pub "B"], .app "pk" [.app "pair" [.pub "TTP", .pub "TTP"]]]), (⟨"sidb", .msg⟩, .fresh 46), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i20 : transition.Input := ⟨.rule ⟨40, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [48])⟩
def s20 : ExecTrace := runStep transition s19 i20
def i21 : transition.Input := ⟨.isend, (.pub "c" : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111121", .fresh⟩, .fresh 41), (⟨"m1", .msg⟩, .app "pcs" [.app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .pub "1"], .app "sk" [.pub "A"]], .app "pk" [.pub "B"], .app "pk" [.app "pair" [.pub "TTP", .pub "TTP"]]]), (⟨"sidb", .msg⟩, .fresh 46), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i22 : transition.Input := ⟨.rule ⟨41, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [50, 52])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 56)]
def i23 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"mid_11111111112", .msg⟩, .fresh 56), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i24 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [58, 37])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 63)]
def i25 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111121", .fresh⟩, .fresh 41), (⟨"m1", .msg⟩, .app "pcs" [.app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .pub "1"], .app "sk" [.pub "A"]], .app "pk" [.pub "B"], .app "pk" [.app "pair" [.pub "TTP", .pub "TTP"]]]), (⟨"mid_1111112111112", .msg⟩, .fresh 63), (⟨"sidb", .msg⟩, .fresh 46), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i26 : transition.Input := ⟨.rule ⟨47, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [65, 54])⟩
def s26 : ExecTrace := runStep transition s25 i26
def i27 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "TTP", .pub "TTP"], .app "pair" [.fresh 29, .app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .app "pair" [.pub "A", .app "pair" [.pub "B", .pub "abort"]]], .app "sk" [.pub "A"]]]] : GTerm).eval sig⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111211", .fresh⟩, .fresh 72), (⟨"mid_1111121", .msg⟩, .fresh 56), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i28 : transition.Input := ⟨.rule ⟨57, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [22, 71, 59])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"lock6", .fresh⟩, .fresh 75), (⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111211", .fresh⟩, .fresh 72), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i29 : transition.Input := ⟨.rule ⟨58, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [74])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 78)]
def i30 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"lock6", .fresh⟩, .fresh 75), (⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111211", .fresh⟩, .fresh 72), (⟨"mid_111112111", .msg⟩, .fresh 78), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i31 : transition.Input := ⟨.rule ⟨59, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [80, 77])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"lock6", .fresh⟩, .fresh 75), (⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111211", .fresh⟩, .fresh 72), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i32 : transition.Input := ⟨.rule ⟨60, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [83])⟩
def s32 : ExecTrace := runStep transition s31 i32
def i33 : transition.Input := ⟨.isend, (.app "pair" [.pub "A", .app "pair" [.fresh 29, .app "sign_u" [.app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .app "pair" [.pub "A", .app "pair" [.pub "B", .pub "abort"]]], .app "sk" [.pub "A"]], .app "sk" [.app "pair" [.pub "TTP", .pub "TTP"]]]]] : GTerm).eval sig⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111111112111", .fresh⟩, .fresh 89), (⟨"mid_1111111111211", .msg⟩, .fresh 78), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i34 : transition.Input := ⟨.rule ⟨28, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [61, 88, 81])⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111111112111", .fresh⟩, .fresh 89), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i35 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [91])⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111111112111", .fresh⟩, .fresh 89), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i36 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [93])⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111111112111", .fresh⟩, .fresh 89), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i37 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [95])⟩
def s37 : ExecTrace := runStep transition s36 i37
def i38 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "TTP", .pub "TTP"], .app "pair" [.fresh 46, .app "aenc_u" [.app "pair" [.app "pcs" [.app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .pub "1"], .app "sk" [.pub "A"]], .app "pk" [.pub "B"], .app "pk" [.app "pair" [.pub "TTP", .pub "TTP"]]], .app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .pub "2"], .app "sk" [.pub "B"]]], .app "pk" [.app "pair" [.pub "TTP", .pub "TTP"]]]]] : GTerm).eval sig⟩
def s38 : ExecTrace := runStep transition s37 i38
def bs39 : TamarinDyLean.Replay.Bindings := [(⟨"lock6", .fresh⟩, .fresh 75), (⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111211", .fresh⟩, .fresh 72), (⟨"prog_111112111111", .fresh⟩, .fresh 99), (⟨"mid_11111211111", .msg⟩, .fresh 63), (⟨"sida", .msg⟩, .fresh 29), (⟨"sidb", .msg⟩, .fresh 46), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i39 : transition.Input := ⟨.rule ⟨61, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs39, [86, 98, 66])⟩
def s39 : ExecTrace := runStep transition s38 i39
def bs40 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 102)]
def i40 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs40, [])⟩
def s40 : ExecTrace := runStep transition s39 i40
def bs41 : TamarinDyLean.Replay.Bindings := [(⟨"lock6", .fresh⟩, .fresh 75), (⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111211", .fresh⟩, .fresh 72), (⟨"prog_111112111111", .fresh⟩, .fresh 99), (⟨"mid_111112111111", .msg⟩, .fresh 102), (⟨"sida", .msg⟩, .fresh 29), (⟨"sidb", .msg⟩, .fresh 46), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i41 : transition.Input := ⟨.rule ⟨62, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs41, [104, 101])⟩
def s41 : ExecTrace := runStep transition s40 i41
def bs42 : TamarinDyLean.Replay.Bindings := [(⟨"lock6", .fresh⟩, .fresh 75), (⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111211", .fresh⟩, .fresh 72), (⟨"prog_111112111111", .fresh⟩, .fresh 99), (⟨"sida", .msg⟩, .fresh 29), (⟨"sidb", .msg⟩, .fresh 46), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i42 : transition.Input := ⟨.rule ⟨63, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs42, [107])⟩
def s42 : ExecTrace := runStep transition s41 i42
def i43 : transition.Input := ⟨.isend, (.app "pair" [.pub "B", .app "pair" [.fresh 46, .app "sign_u" [.app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .app "pair" [.pub "A", .app "pair" [.pub "B", .pub "abort"]]], .app "sk" [.pub "A"]], .app "sk" [.app "pair" [.pub "TTP", .pub "TTP"]]]]] : GTerm).eval sig⟩
def s43 : ExecTrace := runStep transition s42 i43
def bs44 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111121", .fresh⟩, .fresh 41), (⟨"prog_1111112111112111", .fresh⟩, .fresh 112), (⟨"m1", .msg⟩, .app "pcs" [.app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .pub "1"], .app "sk" [.pub "A"]], .app "pk" [.pub "B"], .app "pk" [.app "pair" [.pub "TTP", .pub "TTP"]]]), (⟨"mid_111111211111211", .msg⟩, .fresh 102), (⟨"sidb", .msg⟩, .fresh 46), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i44 : transition.Input := ⟨.rule ⟨48, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs44, [68, 111, 105])⟩
def s44 : ExecTrace := runStep transition s43 i44
def bs45 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111121", .fresh⟩, .fresh 41), (⟨"prog_1111112111112111", .fresh⟩, .fresh 112), (⟨"m1", .msg⟩, .app "pcs" [.app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .pub "1"], .app "sk" [.pub "A"]], .app "pk" [.pub "B"], .app "pk" [.app "pair" [.pub "TTP", .pub "TTP"]]]), (⟨"sidb", .msg⟩, .fresh 46), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i45 : transition.Input := ⟨.rule ⟨49, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs45, [114])⟩
def s45 : ExecTrace := runStep transition s44 i45
def bs46 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111121", .fresh⟩, .fresh 41), (⟨"prog_1111112111112111", .fresh⟩, .fresh 112), (⟨"m1", .msg⟩, .app "pcs" [.app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .pub "1"], .app "sk" [.pub "A"]], .app "pk" [.pub "B"], .app "pk" [.app "pair" [.pub "TTP", .pub "TTP"]]]), (⟨"sidb", .msg⟩, .fresh 46), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i46 : transition.Input := ⟨.rule ⟨50, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs46, [116])⟩
def s46 : ExecTrace := runStep transition s45 i46
def bs47 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_11111121", .fresh⟩, .fresh 41), (⟨"prog_1111112111112111", .fresh⟩, .fresh 112), (⟨"m1", .msg⟩, .app "pcs" [.app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .pub "1"], .app "sk" [.pub "A"]], .app "pk" [.pub "B"], .app "pk" [.app "pair" [.pub "TTP", .pub "TTP"]]]), (⟨"sidb", .msg⟩, .fresh 46), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i47 : transition.Input := ⟨.rule ⟨51, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs47, [118])⟩
def s47 : ExecTrace := runStep transition s46 i47

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Par.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Rep_01.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Rep_11.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.pub "c", .app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.app "pair" [.pub "TTP", .pub "TTP"], .pub "TEXT"]]]]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig in_c_A_B_TTP_TTP_TEXT_11.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig event_TTP_TTP_TTP_111.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Par1111.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Par11111.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Par111111.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Par11112.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig new_sida1111111.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig event_StartA_A_B_A_B_TEXT_TTP_TTP_sida11111111.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.pub "c") _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig out_c_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP_111111111.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.app "pair" [.pub "c", .sent 38]) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig in_c_m11111112.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig if_eqcheckpcs_A_B_TEXT_TTP_TTP_1_pk_A_pk_B_pk_TTP_TTP__m1_true_011111121.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig new_sidb111111211.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112111.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.pub "c") _ (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig out_c_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_11111121111.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig MessageID_rule.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig out_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__11111111112.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig MessageID_rule.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig out_r_TTP_TTP_sidb_aenc_m1_sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__1111112111112.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (Deriv.sound sig s26 (.sent 62) _ (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_1111121.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig lock_A_B_TEXT_TTP_TTP_11111211.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig MessageID_rule.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig out_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_sk_TTP_TTP__111112111.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig event_AbortCert_A_B_A_B_TEXT_TTP_TTP_1111121111.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (Deriv.sound sig s32 (.sent 84) _ (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig in_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111111111211.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig event_AbortA_A_B_A_B_TEXT_TTP_TTP_sida11111111112111.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig event_EndA1_A_B_A_B_TEXT_TTP_TTP_sida111111111121111.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig Zero1111111111211111.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (Deriv.sound sig s37 (.sent 69) _ (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (TamarinDyLean.Replay.wf sig in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111211111.deep bs39 (by native_decide) (by native_decide))
theorem r40 : s40.Reachable transition := reachable_step r39 i40 (TamarinDyLean.Replay.wf sig MessageID_rule.deep bs40 (by native_decide) (by native_decide))
theorem r41 : s41.Reachable transition := reachable_step r40 i41 (TamarinDyLean.Replay.wf sig out_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_sk_TTP_TTP__111112111111.deep bs41 (by native_decide) (by native_decide))
theorem r42 : s42.Reachable transition := reachable_step r41 i42 (TamarinDyLean.Replay.wf sig Zero1111121111111.deep bs42 (by native_decide) (by native_decide))
theorem r43 : s43.Reachable transition := reachable_step r42 i43 (Deriv.sound sig s42 (.sent 108) _ (by native_decide))
theorem r44 : s44.Reachable transition := reachable_step r43 i44 (TamarinDyLean.Replay.wf sig in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__111111211111211.deep bs44 (by native_decide) (by native_decide))
theorem r45 : s45.Reachable transition := reachable_step r44 i45 (TamarinDyLean.Replay.wf sig event_AbortB_A_B_A_B_TEXT_TTP_TTP_sidb1111112111112111.deep bs45 (by native_decide) (by native_decide))
theorem r46 : s46.Reachable transition := reachable_step r45 i46 (TamarinDyLean.Replay.wf sig event_EndB1_A_B_A_B_TEXT_TTP_TTP_sidb11111121111121111.deep bs46 (by native_decide) (by native_decide))
theorem r47 : s47.Reachable transition := reachable_step r46 i47 (TamarinDyLean.Replay.wf sig Zero111111211111211111.deep bs47 (by native_decide) (by native_decide))

theorem reachable : s47.Reachable transition := r47

theorem linear : Linear TamarinDyLean.DFact s47 := linear_of_nodup s47 (by native_decide)

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s47 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem sanity_a1b1_proof : sanity_a1b1 := by
  apply (semantics_iff sanity_a1b1.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s47, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s47) (by native_decide)⟩

end GJMLocks.Replay
