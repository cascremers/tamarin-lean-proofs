import Distribution.examples.sp14.group_joux.Variants.executable_generationtest.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "executable,generationtest"
set_option tamarin.namespaceSuffix "_executable_generationtest"

namespace group_joux_executable_generationtest.Replay
open DY Tamarin

-- Cluster members in triples, then generate the participants in index order.
def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"P1", .pub⟩, .pub "Member1")]
def i1 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"num", .msg⟩, .app "one" []),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"resps", .msg⟩, .app "union" [.app "pair" [.app "union" [.pub "nil", .app "one" []], .pub "Member1"], .pub "nil"]),
  (⟨"P", .pub⟩, .pub "Member2")]
def i2 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"num", .msg⟩, .app "union" [.app "one" [], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"resps", .msg⟩, .app "union" [.app "pair" [.app "union" [.pub "nil", .app "union" [.app "one" [], .app "one" []]], .pub "Member2"], .app "union" [.app "pair" [.app "union" [.pub "nil", .app "one" []], .pub "Member1"], .pub "nil"]]),
  (⟨"P", .pub⟩, .pub "Member3")]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [5])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"num", .msg⟩, .app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"resps", .msg⟩, .app "union" [.app "pair" [.app "union" [.pub "nil", .app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []]], .pub "Member3"], .app "union" [.app "pair" [.app "union" [.pub "nil", .app "union" [.app "one" [], .app "one" []]], .pub "Member2"], .app "union" [.app "pair" [.app "union" [.pub "nil", .app "one" []], .pub "Member1"], .pub "nil"]]])]
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [7])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"A", .msg⟩, .pub "Member1"),
  (⟨"B", .msg⟩, .pub "Member2"),
  (⟨"C", .msg⟩, .pub "Member3"),
  (⟨"cutList", .msg⟩, .pub "nil"),
  (⟨"indA", .msg⟩, .app "union" [.pub "nil", .app "one" []]),
  (⟨"indB", .msg⟩, .app "one" []),
  (⟨"indC", .msg⟩, .app "one" []),
  (⟨"nextCL", .msg⟩, .pub "nil"),
  (⟨"nextElemCut", .msg⟩, .app "one" []),
  (⟨"num", .msg⟩, .app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"passNumber", .msg⟩, .app "one" []),
  (⟨"resps", .msg⟩, .pub "nil"),
  (⟨"subGMS", .msg⟩, .pub "nil"),
  (⟨"subNum", .msg⟩, .pub "nil")]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"anyName", .msg⟩, .pub "Member1"),
  (⟨"anyNum", .msg⟩, .app "union" [.pub "nil", .app "one" []]),
  (⟨"nextCL", .msg⟩, .pub "nil"),
  (⟨"nextElemCut", .msg⟩, .app "union" [.app "one" [], .app "one" []]),
  (⟨"num", .msg⟩, .app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"passNumber", .msg⟩, .app "one" []),
  (⟨"resps", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.pub "nil", .app "one" []], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "union" [.app "union" [.pub "nil", .app "one" []], .app "union" [.app "one" [], .app "one" []]], .pub "Member3"], .app "union" [.app "pair" [.app "union" [.pub "nil", .app "one" []], .pub "Member1"], .pub "nil"]]]),
  (⟨"subGMS", .msg⟩, .app "union" [.app "pair" [.app "one" [], .app "union" [.pub "Member1", .app "union" [.pub "Member2", .pub "Member3"]]], .pub "nil"]),
  (⟨"subNum", .msg⟩, .app "union" [.app "one" [], .app "union" [.app "one" [], .pub "nil"]])]
def i6 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [11])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"A", .msg⟩, .pub "Member1"),
  (⟨"indA", .msg⟩, .app "union" [.pub "nil", .app "one" []]),
  (⟨"nextElemCut", .msg⟩, .app "one" []),
  (⟨"num", .msg⟩, .app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"passNumber", .msg⟩, .app "one" []),
  (⟨"resps", .msg⟩, .app "union" [.pub "nil", .app "union" [.app "pair" [.app "union" [.pub "nil", .app "union" [.app "one" [], .app "one" []]], .pub "Member2"], .app "pair" [.app "union" [.pub "nil", .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member3"]]]),
  (⟨"subGMS", .msg⟩, .app "union" [.app "pair" [.app "one" [], .app "union" [.pub "Member1", .app "union" [.pub "Member2", .pub "Member3"]]], .pub "nil"]),
  (⟨"subNum", .msg⟩, .pub "nil")]
def i7 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [13])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"num", .msg⟩, .app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"passNumber", .msg⟩, .app "one" []),
  (⟨"resps", .msg⟩, .app "union" [.app "pair" [.app "union" [.pub "nil", .app "one" []], .pub "Member1"], .app "union" [.pub "nil", .app "union" [.app "pair" [.app "union" [.pub "nil", .app "union" [.app "one" [], .app "one" []]], .pub "Member2"], .app "pair" [.app "union" [.pub "nil", .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member3"]]]]),
  (⟨"subGMS", .msg⟩, .app "union" [.app "pair" [.app "one" [], .app "union" [.pub "Member1", .app "union" [.pub "Member2", .pub "Member3"]]], .pub "nil"])]
def i8 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [15])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"A", .msg⟩, .pub "Member1"),
  (⟨"generated", .msg⟩, .pub "nil"),
  (⟨"num", .msg⟩, .app "union" [.pub "nil", .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"pN", .msg⟩, .app "one" []),
  (⟨"resps", .msg⟩, .app "union" [.pub "nil", .app "union" [.app "pair" [.app "union" [.pub "nil", .app "union" [.app "one" [], .app "one" []]], .pub "Member2"], .app "pair" [.app "union" [.pub "nil", .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member3"]]]),
  (⟨"subGMS", .msg⟩, .app "union" [.app "pair" [.app "one" [], .app "union" [.pub "Member1", .app "union" [.pub "Member2", .pub "Member3"]]], .pub "nil"]),
  (⟨"total", .msg⟩, .app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []])]
def i9 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [17])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"A", .msg⟩, .pub "Member2"),
  (⟨"generated", .msg⟩, .app "union" [.app "pair" [.app "union" [.pub "nil", .app "one" []], .pub "Member1"], .pub "nil"]),
  (⟨"num", .msg⟩, .app "union" [.app "union" [.pub "nil", .app "one" []], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"pN", .msg⟩, .app "one" []),
  (⟨"resps", .msg⟩, .app "union" [.pub "nil", .app "pair" [.app "union" [.pub "nil", .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member3"]]),
  (⟨"subGMS", .msg⟩, .app "union" [.app "pair" [.app "one" [], .app "union" [.pub "Member1", .app "union" [.pub "Member2", .pub "Member3"]]], .pub "nil"]),
  (⟨"total", .msg⟩, .app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []])]
def i10 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [19])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"A", .msg⟩, .pub "Member3"),
  (⟨"generated", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.pub "nil", .app "one" []], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "union" [.pub "nil", .app "one" []], .pub "Member1"], .pub "nil"]]),
  (⟨"num", .msg⟩, .app "union" [.app "union" [.app "union" [.pub "nil", .app "one" []], .app "one" []], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"pN", .msg⟩, .app "one" []),
  (⟨"resps", .msg⟩, .pub "nil"),
  (⟨"subGMS", .msg⟩, .app "union" [.app "pair" [.app "one" [], .app "union" [.pub "Member1", .app "union" [.pub "Member2", .pub "Member3"]]], .pub "nil"]),
  (⟨"total", .msg⟩, .app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []])]
def i11 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [22])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"ekA", .fresh⟩, .fresh 27),
  (⟨"gid", .fresh⟩, .fresh 0),
  (⟨"A", .msg⟩, .pub "Member1"),
  (⟨"GMS", .msg⟩, .app "union" [.app "pair" [.app "one" [], .app "union" [.pub "Member1", .app "union" [.pub "Member2", .pub "Member3"]]], .pub "nil"]),
  (⟨"num", .msg⟩, .app "union" [.pub "nil", .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"particList", .msg⟩, .app "union" [.app "pair" [.app "union" [.pub "nil", .app "one" []], .pub "Member1"], .app "union" [.pub "nil", .app "union" [.pub "nil", .app "union" [.app "pair" [.app "union" [.pub "nil", .app "union" [.app "one" [], .app "one" []]], .pub "Member2"], .app "pair" [.app "union" [.pub "nil", .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member3"]]]]]),
  (⟨"totalPassN", .msg⟩, .app "one" [])]
def i12 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [20])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"A", .msg⟩, .pub "Member1"),
  (⟨"B", .msg⟩, .pub "Member2"),
  (⟨"C", .msg⟩, .pub "Member3"),
  (⟨"GMS", .msg⟩, .pub "nil"),
  (⟨"currPassN", .msg⟩, .app "one" []),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"secret", .msg⟩, .fresh 27),
  (⟨"sharedPartners", .msg⟩, .pub "Member1"),
  (⟨"totalPassN", .msg⟩, .app "one" [])]
def i13 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [29])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"A", .msg⟩, .pub "Member1"),
  (⟨"X", .msg⟩, .app "union" [.pub "Member2", .pub "Member3"]),
  (⟨"currPassN", .msg⟩, .app "one" []),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"secret", .msg⟩, .fresh 27)]
def i14 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [32])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"ekA", .fresh⟩, .fresh 35),
  (⟨"gid", .fresh⟩, .fresh 0),
  (⟨"A", .msg⟩, .pub "Member2"),
  (⟨"GMS", .msg⟩, .app "union" [.app "pair" [.app "one" [], .app "union" [.pub "Member1", .app "union" [.pub "Member2", .pub "Member3"]]], .pub "nil"]),
  (⟨"num", .msg⟩, .app "union" [.app "union" [.pub "nil", .app "one" []], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"particList", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.pub "nil", .app "one" []], .app "one" []], .pub "Member2"], .app "union" [.app "union" [.app "pair" [.app "union" [.pub "nil", .app "one" []], .pub "Member1"], .pub "nil"], .app "union" [.pub "nil", .app "pair" [.app "union" [.pub "nil", .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member3"]]]]),
  (⟨"totalPassN", .msg⟩, .app "one" [])]
def i15 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [23])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"A", .msg⟩, .pub "Member2"),
  (⟨"B", .msg⟩, .pub "Member3"),
  (⟨"C", .msg⟩, .pub "Member1"),
  (⟨"GMS", .msg⟩, .pub "nil"),
  (⟨"currPassN", .msg⟩, .app "one" []),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"secret", .msg⟩, .fresh 35),
  (⟨"sharedPartners", .msg⟩, .pub "Member2"),
  (⟨"totalPassN", .msg⟩, .app "one" [])]
def i16 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [37])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"A", .msg⟩, .pub "Member2"),
  (⟨"X", .msg⟩, .app "union" [.pub "Member3", .pub "Member1"]),
  (⟨"currPassN", .msg⟩, .app "one" []),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"secret", .msg⟩, .fresh 35)]
def i17 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [40])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"ekA", .fresh⟩, .fresh 43),
  (⟨"gid", .fresh⟩, .fresh 0),
  (⟨"A", .msg⟩, .pub "Member3"),
  (⟨"GMS", .msg⟩, .app "union" [.app "pair" [.app "one" [], .app "union" [.pub "Member1", .app "union" [.pub "Member2", .pub "Member3"]]], .pub "nil"]),
  (⟨"num", .msg⟩, .app "union" [.app "union" [.app "union" [.pub "nil", .app "one" []], .app "one" []], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"particList", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.app "union" [.pub "nil", .app "one" []], .app "one" []], .app "one" []], .pub "Member3"], .app "union" [.app "union" [.app "pair" [.app "union" [.app "union" [.pub "nil", .app "one" []], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "union" [.pub "nil", .app "one" []], .pub "Member1"], .pub "nil"]], .pub "nil"]]),
  (⟨"totalPassN", .msg⟩, .app "one" [])]
def i18 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [26])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"A", .msg⟩, .pub "Member3"),
  (⟨"B", .msg⟩, .pub "Member1"),
  (⟨"C", .msg⟩, .pub "Member2"),
  (⟨"GMS", .msg⟩, .pub "nil"),
  (⟨"currPassN", .msg⟩, .app "one" []),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"secret", .msg⟩, .fresh 43),
  (⟨"sharedPartners", .msg⟩, .pub "Member3"),
  (⟨"totalPassN", .msg⟩, .app "one" [])]
def i19 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [45])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"A", .msg⟩, .pub "Member3"),
  (⟨"X", .msg⟩, .app "union" [.pub "Member1", .pub "Member2"]),
  (⟨"currPassN", .msg⟩, .app "one" []),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"secret", .msg⟩, .fresh 43)]
def i20 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [48])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"A", .msg⟩, .pub "Member1"),
  (⟨"B", .msg⟩, .pub "Member2"),
  (⟨"C", .msg⟩, .pub "Member3"),
  (⟨"GMS", .msg⟩, .app "union" [.app "pair" [.app "one" [], .app "union" [.pub "Member1", .app "union" [.pub "Member2", .pub "Member3"]]], .pub "nil"]),
  (⟨"X1", .msg⟩, .pub "Member3"),
  (⟨"X2", .msg⟩, .pub "Member2"),
  (⟨"XB", .msg⟩, .app "pmult" [.app "h" [.fresh 35], .pub "P"]),
  (⟨"XC", .msg⟩, .app "pmult" [.app "h" [.fresh 43], .pub "P"]),
  (⟨"currPassN", .msg⟩, .app "one" []),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"secret", .msg⟩, .fresh 27),
  (⟨"sharedPartners", .msg⟩, .pub "Member1"),
  (⟨"totalPassN", .msg⟩, .app "one" [])]
def i21 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [31, 42, 50])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"A", .msg⟩, .pub "Member2"),
  (⟨"B", .msg⟩, .pub "Member3"),
  (⟨"C", .msg⟩, .pub "Member1"),
  (⟨"GMS", .msg⟩, .app "union" [.app "pair" [.app "one" [], .app "union" [.pub "Member2", .app "union" [.pub "Member3", .pub "Member1"]]], .pub "nil"]),
  (⟨"X1", .msg⟩, .pub "Member1"),
  (⟨"X2", .msg⟩, .pub "Member3"),
  (⟨"XB", .msg⟩, .app "pmult" [.app "h" [.fresh 43], .pub "P"]),
  (⟨"XC", .msg⟩, .app "pmult" [.app "h" [.fresh 27], .pub "P"]),
  (⟨"currPassN", .msg⟩, .app "one" []),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"secret", .msg⟩, .fresh 35),
  (⟨"sharedPartners", .msg⟩, .pub "Member2"),
  (⟨"totalPassN", .msg⟩, .app "one" [])]
def i22 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [39, 50, 34])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"A", .msg⟩, .pub "Member3"),
  (⟨"B", .msg⟩, .pub "Member1"),
  (⟨"C", .msg⟩, .pub "Member2"),
  (⟨"GMS", .msg⟩, .app "union" [.app "pair" [.app "one" [], .app "union" [.pub "Member3", .app "union" [.pub "Member1", .pub "Member2"]]], .pub "nil"]),
  (⟨"X1", .msg⟩, .pub "Member2"),
  (⟨"X2", .msg⟩, .pub "Member1"),
  (⟨"XB", .msg⟩, .app "pmult" [.app "h" [.fresh 27], .pub "P"]),
  (⟨"XC", .msg⟩, .app "pmult" [.app "h" [.fresh 35], .pub "P"]),
  (⟨"currPassN", .msg⟩, .app "one" []),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"secret", .msg⟩, .fresh 43),
  (⟨"sharedPartners", .msg⟩, .pub "Member3"),
  (⟨"totalPassN", .msg⟩, .app "one" [])]
def i23 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [47, 34, 42])⟩
def s23 : ExecTrace := runStep transition s22 i23

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig GenerateParticipants_1.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig StartGroup_2.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig StartGroup_2.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig ClusterParticipantsStart_1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig ClusterParticipants_3.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig ClusterParticipants_0.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig ClusterParticipants_final_1.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig startGeneration.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig GenerateGroup_0.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig GenerateGroup_0.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig GenerateGroup_0.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig PickNonce_0.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig SendGroup_3.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig ComputeToAuthChan.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig PickNonce_0.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig SendGroup_3.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig ComputeToAuthChan.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig PickNonce_0.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig SendGroup_3.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig ComputeToAuthChan.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig ReceiveGroup.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig ReceiveGroup.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig ReceiveGroup.deep bs23 (by native_decide) (by native_decide))

theorem reachable : s23.Reachable transition := r23

theorem linear : Linear TamarinDyLean.DFact s23 := linear_of_nodup s23 (by native_decide)

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s23 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem key_reachable_3_proof : key_reachable_3 := by
  apply (semantics_iff key_reachable_3.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s23, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s23) (by native_decide)⟩

end group_joux_executable_generationtest.Replay
