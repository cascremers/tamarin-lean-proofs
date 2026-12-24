import Distribution.examples.sp14.STR_signed.Variants.executable_secure.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "executable,secure"
set_option tamarin.namespaceSuffix "_executable_secure"

namespace STR_signed_executable_secure.Replay
open DY Tamarin

-- The initiator and the responders exchange signed group contributions.
def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R", .pub⟩, .pub "Member1")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"num", .msg⟩, .app "one" []),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"resps", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R", .pub⟩, .pub "Member2")]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"num", .msg⟩, .app "union" [.app "one" [], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"resps", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R", .pub⟩, .pub "Member3")]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [5])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"num", .msg⟩, .app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"resps", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .pub "Member3"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]]),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R", .pub⟩, .pub "Member4")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [7])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"num", .msg⟩, .app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"resps", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .pub "Member4"], .app "union" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .pub "Member3"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]]]),
  (⟨"I", .pub⟩, .pub "Member0")]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"j", .msg⟩, .app "one" []),
  (⟨"notStarted", .msg⟩, .app "union" [.pub "nil", .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]], .pub "Member3"], .app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member4"]]]]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"started", .msg⟩, .pub "nil"),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R", .pub⟩, .pub "Member1")]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [12])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"r", .fresh⟩, .fresh 16),
  (⟨"above", .msg⟩, .app "union" [.pub "nil", .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]], .pub "Member3"], .app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member4"]]]]),
  (⟨"below", .msg⟩, .pub "nil"),
  (⟨"j", .msg⟩, .app "one" []),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member1")]
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [15])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"j", .msg⟩, .app "union" [.app "one" [], .app "one" []]),
  (⟨"notStarted", .msg⟩, .app "union" [.pub "nil", .app "union" [.app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]], .pub "Member3"], .app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member4"]]]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"started", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R", .pub⟩, .pub "Member2")]
def i8 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [14])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"r", .fresh⟩, .fresh 23),
  (⟨"above", .msg⟩, .app "union" [.pub "nil", .app "union" [.app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]], .pub "Member3"], .app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member4"]]]),
  (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]),
  (⟨"j", .msg⟩, .app "union" [.app "one" [], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member2")]
def i9 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [22])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"j", .msg⟩, .app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []]),
  (⟨"notStarted", .msg⟩, .app "union" [.pub "nil", .app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member4"]]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"started", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R", .pub⟩, .pub "Member3")]
def i10 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [21])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"r", .fresh⟩, .fresh 30),
  (⟨"above", .msg⟩, .app "union" [.pub "nil", .app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member4"]]),
  (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]),
  (⟨"j", .msg⟩, .app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member3")]
def i11 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [29])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"j", .msg⟩, .app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []]),
  (⟨"notStarted", .msg⟩, .pub "nil"),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"started", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .pub "Member3"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]]),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R", .pub⟩, .pub "Member4")]
def i12 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [28])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"r", .fresh⟩, .fresh 37),
  (⟨"above", .msg⟩, .pub "nil"),
  (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .pub "Member3"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]]),
  (⟨"j", .msg⟩, .app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member4")]
def i13 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [36])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "Member1"], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "one" [], .fresh 0]], .app "exp" [.pub "g", .fresh 16]]], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "one" [], .fresh 0]], .app "exp" [.pub "g", .fresh 16]]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"r", .fresh⟩, .fresh 43),
  (⟨"br", .msg⟩, .app "exp" [.pub "g", .fresh 16]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"resps", .msg⟩, .app "union" [.pub "nil", .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]], .pub "Member3"], .app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member4"]]]]),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member1")]
def i15 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [11, 42])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "Member2"], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 23]]], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 23]]] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"br", .msg⟩, .app "exp" [.pub "g", .fresh 23]),
  (⟨"handled", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]),
  (⟨"j", .msg⟩, .app "union" [.app "one" [], .app "one" []]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]),
  (⟨"notHandled", .msg⟩, .app "union" [.pub "nil", .app "union" [.app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]], .pub "Member3"], .app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member4"]]]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member2")]
def i17 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [45, 48])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "Member3"], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 30]]], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 30]]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"br", .msg⟩, .app "exp" [.pub "g", .fresh 30]),
  (⟨"handled", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]),
  (⟨"j", .msg⟩, .app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .fresh 23], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]]]),
  (⟨"notHandled", .msg⟩, .app "union" [.pub "nil", .app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member4"]]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member3")]
def i19 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [50, 53])⟩
def s19 : ExecTrace := runStep transition s18 i19
def i20 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "Member4"], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 37]]], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 37]]] : GTerm).eval sig⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"br", .msg⟩, .app "exp" [.pub "g", .fresh 37]),
  (⟨"handled", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .pub "Member3"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]]),
  (⟨"j", .msg⟩, .app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .fresh 30], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 23], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]]]]]),
  (⟨"notHandled", .msg⟩, .pub "nil"),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member4")]
def i21 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [55, 58])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"handled", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .pub "Member4"], .app "union" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .pub "Member3"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]]]),
  (⟨"j_", .msg⟩, .app "union" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .app "one" []]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .fresh 37], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 30], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 23], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]]]]]]]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0")]
def i22 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [60])⟩
def s22 : ExecTrace := runStep transition s21 i22
def i23 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "Member0"], .app "pair" [.app "blindedKeyFor" [.app "pair" [.app "one" [], .fresh 0]], .app "exp" [.pub "g", .fresh 43]]], .app "pair" [.app "blindedKeyFor" [.app "pair" [.app "one" [], .fresh 0]], .app "exp" [.pub "g", .fresh 43]]] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"r", .fresh⟩, .fresh 16),
  (⟨"above", .msg⟩, .app "union" [.pub "nil", .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]], .pub "Member3"], .app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member4"]]]]),
  (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]),
  (⟨"bk", .msg⟩, .app "exp" [.pub "g", .fresh 43]),
  (⟨"j", .msg⟩, .app "one" []),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member1")]
def i24 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [18, 64])⟩
def s24 : ExecTrace := runStep transition s23 i24
def i25 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "Member2"], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 23]]], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 23]]] : GTerm).eval sig⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"above", .msg⟩, .app "union" [.pub "nil", .app "union" [.app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]], .pub "Member3"], .app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member4"]]]),
  (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]),
  (⟨"br", .msg⟩, .app "exp" [.pub "g", .fresh 23]),
  (⟨"j", .msg⟩, .app "one" []),
  (⟨"k", .msg⟩, .app "union" [.app "one" [], .app "one" []]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .fresh 43], .fresh 16]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member1"),
  (⟨"R2", .pub⟩, .pub "Member2")]
def i26 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [66, 68])⟩
def s26 : ExecTrace := runStep transition s25 i26
def i27 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "Member3"], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 30]]], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 30]]] : GTerm).eval sig⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"above", .msg⟩, .app "union" [.pub "nil", .app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member4"]]),
  (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]),
  (⟨"br", .msg⟩, .app "exp" [.pub "g", .fresh 30]),
  (⟨"j", .msg⟩, .app "one" []),
  (⟨"k", .msg⟩, .app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .fresh 23], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 43], .fresh 16]]]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member1"),
  (⟨"R2", .pub⟩, .pub "Member3")]
def i28 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [70, 72])⟩
def s28 : ExecTrace := runStep transition s27 i28
def i29 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "Member4"], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 37]]], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 37]]] : GTerm).eval sig⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"above", .msg⟩, .pub "nil"),
  (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .pub "Member3"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]]),
  (⟨"br", .msg⟩, .app "exp" [.pub "g", .fresh 37]),
  (⟨"j", .msg⟩, .app "one" []),
  (⟨"k", .msg⟩, .app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .fresh 30], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 23], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 43], .fresh 16]]]]]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member1"),
  (⟨"R2", .pub⟩, .pub "Member4")]
def i30 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [74, 76])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .pub "Member4"], .app "union" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .pub "Member3"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]]]),
  (⟨"j", .msg⟩, .app "one" []),
  (⟨"k_", .msg⟩, .app "union" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .app "one" []]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .fresh 37], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 30], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 23], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 43], .fresh 16]]]]]]]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member1")]
def i31 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [78])⟩
def s31 : ExecTrace := runStep transition s30 i31
def i32 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "Member0"], .app "pair" [.app "blindedKeyFor" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]]]]], .app "pair" [.app "blindedKeyFor" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]]]]] : GTerm).eval sig⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"r", .fresh⟩, .fresh 23),
  (⟨"above", .msg⟩, .app "union" [.pub "nil", .app "union" [.app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]], .pub "Member3"], .app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member4"]]]),
  (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]),
  (⟨"bk", .msg⟩, .app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]]]),
  (⟨"j", .msg⟩, .app "union" [.app "one" [], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member2")]
def i33 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [25, 81])⟩
def s33 : ExecTrace := runStep transition s32 i33
def i34 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "Member3"], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 30]]], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 30]]] : GTerm).eval sig⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"above", .msg⟩, .app "union" [.pub "nil", .app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member4"]]),
  (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]),
  (⟨"br", .msg⟩, .app "exp" [.pub "g", .fresh 30]),
  (⟨"j", .msg⟩, .app "union" [.app "one" [], .app "one" []]),
  (⟨"k", .msg⟩, .app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]]], .fresh 23]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member2"),
  (⟨"R2", .pub⟩, .pub "Member3")]
def i35 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [83, 85])⟩
def s35 : ExecTrace := runStep transition s34 i35
def i36 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "Member4"], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 37]]], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 37]]] : GTerm).eval sig⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"above", .msg⟩, .pub "nil"),
  (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .pub "Member3"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]]),
  (⟨"br", .msg⟩, .app "exp" [.pub "g", .fresh 37]),
  (⟨"j", .msg⟩, .app "union" [.app "one" [], .app "one" []]),
  (⟨"k", .msg⟩, .app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .fresh 30], .app "te" [.app "exp" [.app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]]], .fresh 23]]]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member2"),
  (⟨"R2", .pub⟩, .pub "Member4")]
def i37 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [87, 89])⟩
def s37 : ExecTrace := runStep transition s36 i37
def bs38 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .pub "Member4"], .app "union" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .pub "Member3"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]]]),
  (⟨"j", .msg⟩, .app "union" [.app "one" [], .app "one" []]),
  (⟨"k_", .msg⟩, .app "union" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .app "one" []]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .fresh 37], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 30], .app "te" [.app "exp" [.app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]]], .fresh 23]]]]]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member2")]
def i38 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [91])⟩
def s38 : ExecTrace := runStep transition s37 i38
def i39 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "Member0"], .app "pair" [.app "blindedKeyFor" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 23], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]]]]]]], .app "pair" [.app "blindedKeyFor" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 23], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]]]]]]] : GTerm).eval sig⟩
def s39 : ExecTrace := runStep transition s38 i39
def bs40 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"r", .fresh⟩, .fresh 30),
  (⟨"above", .msg⟩, .app "union" [.pub "nil", .app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .app "union" [.app "one" [], .app "one" []]]], .pub "Member4"]]),
  (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .pub "Member3"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]]),
  (⟨"bk", .msg⟩, .app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 23], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]]]]]),
  (⟨"j", .msg⟩, .app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member3")]
def i40 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs40, [32, 94])⟩
def s40 : ExecTrace := runStep transition s39 i40
def i41 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "Member4"], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 37]]], .app "pair" [.app "blindedRandomOf" [.app "pair" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .fresh 37]]] : GTerm).eval sig⟩
def s41 : ExecTrace := runStep transition s40 i41
def bs42 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"above", .msg⟩, .pub "nil"),
  (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .pub "Member3"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]]),
  (⟨"br", .msg⟩, .app "exp" [.pub "g", .fresh 37]),
  (⟨"j", .msg⟩, .app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []]),
  (⟨"k", .msg⟩, .app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 23], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]]]]], .fresh 30]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member3"),
  (⟨"R2", .pub⟩, .pub "Member4")]
def i42 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs42, [96, 98])⟩
def s42 : ExecTrace := runStep transition s41 i42
def bs43 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .pub "Member4"], .app "union" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .pub "Member3"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]]]),
  (⟨"j", .msg⟩, .app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []]),
  (⟨"k_", .msg⟩, .app "union" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .app "one" []]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .fresh 37], .app "te" [.app "exp" [.app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 23], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]]]]], .fresh 30]]]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member3")]
def i43 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs43, [100])⟩
def s43 : ExecTrace := runStep transition s42 i43
def i44 : transition.Input := ⟨.isend, (.app "pair" [.app "sign" [.app "sk" [.pub "Member0"], .app "pair" [.app "blindedKeyFor" [.app "pair" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 30], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 23], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]]]]]]]]], .app "pair" [.app "blindedKeyFor" [.app "pair" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .fresh 0]], .app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 30], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 23], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]]]]]]]]] : GTerm).eval sig⟩
def s44 : ExecTrace := runStep transition s43 i44
def bs45 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"r", .fresh⟩, .fresh 37),
  (⟨"above", .msg⟩, .pub "nil"),
  (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .pub "Member4"], .app "union" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .pub "Member3"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]]]),
  (⟨"bk", .msg⟩, .app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 30], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 23], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]]]]]]]),
  (⟨"j", .msg⟩, .app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member4")]
def i45 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs45, [39, 103])⟩
def s45 : ExecTrace := runStep transition s44 i45
def bs46 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0),
  (⟨"below", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .pub "Member4"], .app "union" [.app "pair" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .pub "Member3"], .app "union" [.app "pair" [.app "union" [.app "one" [], .app "one" []], .pub "Member2"], .app "union" [.app "pair" [.app "one" [], .pub "Member1"], .pub "nil"]]]]),
  (⟨"j", .msg⟩, .app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []]),
  (⟨"k_", .msg⟩, .app "union" [.app "union" [.app "union" [.app "union" [.app "one" [], .app "one" []], .app "one" []], .app "one" []], .app "one" []]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 30], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 23], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 16], .fresh 43]]]]]]], .fresh 37]),
  (⟨"one", .msg⟩, .app "one" []),
  (⟨"I", .pub⟩, .pub "Member0"),
  (⟨"R1", .pub⟩, .pub "Member4")]
def i46 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs46, [105])⟩
def s46 : ExecTrace := runStep transition s45 i46

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig StartGroup_1.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig StartGroup_2.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig StartGroup_2.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig StartGroup_2.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig StartGroup_0.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig StartGroup_3.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Responder_0.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig StartGroup_3.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Responder_0.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig StartGroup_3.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Responder_0.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig StartGroup_3.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Responder_0.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.sent 19) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig Initiator_0.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.sent 26) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig Initiator_1.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.sent 33) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig Initiator_1.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (Deriv.sound sig s19 (.sent 40) _ (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig Initiator_1.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig Initiator_2.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.sent 46) _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig Responder_1.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (Deriv.sound sig s24 (.sent 26) _ (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig Responder_2.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (Deriv.sound sig s26 (.sent 33) _ (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig Responder_2.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (Deriv.sound sig s28 (.sent 40) _ (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig Responder_2.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig Responder_3.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (Deriv.sound sig s31 (.sent 51) _ (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig Responder_1.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (Deriv.sound sig s33 (.sent 33) _ (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig Responder_2.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (Deriv.sound sig s35 (.sent 40) _ (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig Responder_2.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig Responder_3.deep bs38 (by native_decide) (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (Deriv.sound sig s38 (.sent 56) _ (by native_decide))
theorem r40 : s40.Reachable transition := reachable_step r39 i40 (TamarinDyLean.Replay.wf sig Responder_1.deep bs40 (by native_decide) (by native_decide))
theorem r41 : s41.Reachable transition := reachable_step r40 i41 (Deriv.sound sig s40 (.sent 40) _ (by native_decide))
theorem r42 : s42.Reachable transition := reachable_step r41 i42 (TamarinDyLean.Replay.wf sig Responder_2.deep bs42 (by native_decide) (by native_decide))
theorem r43 : s43.Reachable transition := reachable_step r42 i43 (TamarinDyLean.Replay.wf sig Responder_3.deep bs43 (by native_decide) (by native_decide))
theorem r44 : s44.Reachable transition := reachable_step r43 i44 (Deriv.sound sig s43 (.sent 61) _ (by native_decide))
theorem r45 : s45.Reachable transition := reachable_step r44 i45 (TamarinDyLean.Replay.wf sig Responder_1.deep bs45 (by native_decide) (by native_decide))
theorem r46 : s46.Reachable transition := reachable_step r45 i46 (TamarinDyLean.Replay.wf sig Responder_3.deep bs46 (by native_decide) (by native_decide))

theorem reachable : s46.Reachable transition := r46

theorem linear : Linear TamarinDyLean.DFact s46 := linear_of_nodup s46 (by native_decide)

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s46 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem key_reachable_5_proof : key_reachable_5 := by
  apply (semantics_iff key_reachable_5.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s46, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s46) (by native_decide)⟩

end STR_signed_executable_secure.Replay
