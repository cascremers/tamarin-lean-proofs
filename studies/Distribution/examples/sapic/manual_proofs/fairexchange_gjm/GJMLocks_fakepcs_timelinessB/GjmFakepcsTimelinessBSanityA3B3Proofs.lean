import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.ReplayModel

set_option tamarin.corpusLemmas true

namespace GJMLocks.Replay
open DY Tamarin

-- B completes directly. A obtains the contract through the third party.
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
def i11 : transition.Input := ⟨.rule ⟨107, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [19])⟩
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
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_111111211", .fresh⟩, .fresh 41), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i17 : transition.Input := ⟨.rule ⟨44, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [25, 40])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_111111211", .fresh⟩, .fresh 41), (⟨"sidb", .msg⟩, .fresh 44), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i18 : transition.Input := ⟨.rule ⟨45, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [43])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_111111211", .fresh⟩, .fresh 41), (⟨"sidb", .msg⟩, .fresh 44), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i19 : transition.Input := ⟨.rule ⟨46, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [46])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_111111211", .fresh⟩, .fresh 41), (⟨"sidb", .msg⟩, .fresh 44), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i20 : transition.Input := ⟨.rule ⟨47, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [48])⟩
def s20 : ExecTrace := runStep transition s19 i20
def i21 : transition.Input := ⟨.isend, (.pub "c" : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_111111211", .fresh⟩, .fresh 41), (⟨"sidb", .msg⟩, .fresh 44), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i22 : transition.Input := ⟨.rule ⟨48, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [50, 52])⟩
def s22 : ExecTrace := runStep transition s21 i22
def i23 : transition.Input := ⟨.isend, (.app "pair" [.pub "c", .app "pcs" [.app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .pub "2"], .app "sk" [.pub "B"]], .app "pk" [.pub "A"], .app "pk" [.app "pair" [.pub "TTP", .pub "TTP"]]]] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i24 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [37, 57])⟩
def s24 : ExecTrace := runStep transition s23 i24
def i25 : transition.Input := ⟨.isend, (.pub "c" : GTerm).eval sig⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i26 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [59, 61])⟩
def s26 : ExecTrace := runStep transition s25 i26
def i27 : transition.Input := ⟨.isend, (.app "pair" [.pub "c", .app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .pub "1"], .app "sk" [.pub "A"]]] : GTerm).eval sig⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_111111211", .fresh⟩, .fresh 41), (⟨"sidb", .msg⟩, .fresh 44), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i28 : transition.Input := ⟨.rule ⟨49, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [54, 66])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_111111211", .fresh⟩, .fresh 41), (⟨"sidb", .msg⟩, .fresh 44), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i29 : transition.Input := ⟨.rule ⟨50, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [68])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_111111211", .fresh⟩, .fresh 41), (⟨"sidb", .msg⟩, .fresh 44), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i30 : transition.Input := ⟨.rule ⟨51, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [70])⟩
def s30 : ExecTrace := runStep transition s29 i30
def i31 : transition.Input := ⟨.isend, (.pub "c" : GTerm).eval sig⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_111111211", .fresh⟩, .fresh 41), (⟨"sidb", .msg⟩, .fresh 44), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i32 : transition.Input := ⟨.rule ⟨52, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [72, 74])⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_111111211", .fresh⟩, .fresh 41), (⟨"sidb", .msg⟩, .fresh 44), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i33 : transition.Input := ⟨.rule ⟨53, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [76])⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 79)]
def i34 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [])⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"mid_11111111111112", .msg⟩, .fresh 79), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i35 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [81, 63])⟩
def s35 : ExecTrace := runStep transition s34 i35
def i36 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "TTP", .pub "TTP"], .app "pair" [.fresh 29, .app "pair" [.app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .pub "1"], .app "sk" [.pub "A"]], .app "pcs" [.app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .pub "2"], .app "sk" [.pub "B"]], .app "pk" [.pub "A"], .app "pk" [.app "pair" [.pub "TTP", .pub "TTP"]]]]]] : GTerm).eval sig⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_111112211", .fresh⟩, .fresh 88), (⟨"mid_11111221", .msg⟩, .fresh 79), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i37 : transition.Input := ⟨.rule ⟨89, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [22, 87, 82])⟩
def s37 : ExecTrace := runStep transition s36 i37
def bs38 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 91), (⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_111112211", .fresh⟩, .fresh 88), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i38 : transition.Input := ⟨.rule ⟨90, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [90])⟩
def s38 : ExecTrace := runStep transition s37 i38
def bs39 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 91), (⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_111112211", .fresh⟩, .fresh 88), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i39 : transition.Input := ⟨.rule ⟨91, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs39, [93])⟩
def s39 : ExecTrace := runStep transition s38 i39
def bs40 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 96)]
def i40 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs40, [])⟩
def s40 : ExecTrace := runStep transition s39 i40
def bs41 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 91), (⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_111112211", .fresh⟩, .fresh 88), (⟨"mid_11111221111", .msg⟩, .fresh 96), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i41 : transition.Input := ⟨.rule ⟨92, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs41, [98, 95])⟩
def s41 : ExecTrace := runStep transition s40 i41
def i42 : transition.Input := ⟨.isend, (.app "pair" [.pub "A", .app "pair" [.fresh 29, .app "convertpcs" [.app "sk" [.app "pair" [.pub "TTP", .pub "TTP"]], .app "pcs" [.app "sign_u" [.app "pair" [.app "pair" [.pub "A", .app "pair" [.pub "B", .app "pair" [.pub "TEXT", .app "pair" [.pub "TTP", .pub "TTP"]]]], .pub "2"], .app "sk" [.pub "B"]], .app "pk" [.pub "A"], .app "pk" [.app "pair" [.pub "TTP", .pub "TTP"]]]]]] : GTerm).eval sig⟩
def s42 : ExecTrace := runStep transition s41 i42
def bs43 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_1111111111111211", .fresh⟩, .fresh 105), (⟨"mid_111111111111121", .msg⟩, .fresh 96), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i43 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs43, [84, 104, 99])⟩
def s43 : ExecTrace := runStep transition s42 i43
def bs44 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_1111111111111211", .fresh⟩, .fresh 105), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i44 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs44, [107])⟩
def s44 : ExecTrace := runStep transition s43 i44
def bs45 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_1111111111111211", .fresh⟩, .fresh 105), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i45 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs45, [109])⟩
def s45 : ExecTrace := runStep transition s44 i45
def bs46 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 12), (⟨"prog_1111111111111211", .fresh⟩, .fresh 105), (⟨"sida", .msg⟩, .fresh 29), (⟨"A", .pub⟩, .pub "A"), (⟨"B", .pub⟩, .pub "B"), (⟨"TEXT", .pub⟩, .pub "TEXT"), (⟨"TTP", .pub⟩, .pub "TTP")]
def i46 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs46, [111])⟩
def s46 : ExecTrace := runStep transition s45 i46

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
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig in_c_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP_11111121.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig new_sidb111111211.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112111.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig event_Bstarted_A_B_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_11111121111.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.pub "c") _ (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig out_c_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_111111211111.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.app "pair" [.pub "c", .sent 55]) _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig in_c_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_11111111111.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (Deriv.sound sig s24 (.pub "c") _ (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig out_c_sign_A_B_TEXT_TTP_TTP_1_sk_A111111111111.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (Deriv.sound sig s26 (.app "pair" [.pub "c", .sent 64]) _ (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig in_c_sign_A_B_TEXT_TTP_TTP_1_sk_A11111121111111.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig event_ContractB_A_B_A_B_TEXT_TTP_TTP_sidb111111211111111.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig event_EndB3_A_B_A_B_TEXT_TTP_TTP_sidb1111112111111111.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (Deriv.sound sig s30 (.pub "c") _ (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig out_c_sign_A_B_TEXT_TTP_TTP_2_sk_B11111121111111111.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig Zero111111211111111111.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig MessageID_rule.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig out_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__11111111111112.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (Deriv.sound sig s35 (.sent 85) _ (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__11111221.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig lock_A_B_TEXT_TTP_TTP_111112211.deep bs38 (by native_decide) (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (TamarinDyLean.Replay.wf sig event_AtriesResolve_A_B_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_1111122111.deep bs39 (by native_decide) (by native_decide))
theorem r40 : s40.Reachable transition := reachable_step r39 i40 (TamarinDyLean.Replay.wf sig MessageID_rule.deep bs40 (by native_decide) (by native_decide))
theorem r41 : s41.Reachable transition := reachable_step r40 i41 (TamarinDyLean.Replay.wf sig out_r_A_sida_convertpcssk_TTP_TTP__pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__11111221111.deep bs41 (by native_decide) (by native_decide))
theorem r42 : s42.Reachable transition := reachable_step r41 i42 (Deriv.sound sig s41 (.sent 102) _ (by native_decide))
theorem r43 : s43.Reachable transition := reachable_step r42 i43 (TamarinDyLean.Replay.wf sig in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_111111111111121.deep bs43 (by native_decide) (by native_decide))
theorem r44 : s44.Reachable transition := reachable_step r43 i44 (TamarinDyLean.Replay.wf sig event_ContractA_A_B_A_B_TEXT_TTP_TTP_sida1111111111111211.deep bs44 (by native_decide) (by native_decide))
theorem r45 : s45.Reachable transition := reachable_step r44 i45 (TamarinDyLean.Replay.wf sig event_EndA3_A_B_A_B_TEXT_TTP_TTP_sida11111111111112111.deep bs45 (by native_decide) (by native_decide))
theorem r46 : s46.Reachable transition := reachable_step r45 i46 (TamarinDyLean.Replay.wf sig Zero111111111111121111.deep bs46 (by native_decide) (by native_decide))

theorem reachable : s46.Reachable transition := r46

theorem linear : Linear TamarinDyLean.DFact s46 := linear_of_nodup s46 (by native_decide)

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s46 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem sanity_a3b3_proof : sanity_a3b3 := by
  apply (semantics_iff sanity_a3b3.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s46, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s46) (by native_decide)⟩

end GJMLocks.Replay
