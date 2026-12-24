import Distribution.examples.sp14.STR.Variants.executable2_executable3_executable4_executable5_secure.ReplayModel
import Distribution.examples.sp14.STR.Variants.executable2_executable3_executable4_executable5_secure.StrBounds

set_option tamarin.corpusLemmas true
set_option tamarin.flags "executable2,executable3,executable4,executable5,secure"
set_option tamarin.namespaceSuffix "_executable2_executable3_executable4_executable5_secure"

namespace STR_executable2_executable3_executable4_executable5_secure.Replay
open DY Tamarin

-- Create the group and introduce each subsequent participant in turn.
-- After the leader and newcomer accept, all earlier members advance.
def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "CreateGroup", .app "pair" [.pub "group", .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .app "union" [.pub "empty", .app "union" [.app "pair" [.pub "1", .pub "Alice1"], .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .pub "Alice3"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .pub "Alice4"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .pub "Alice5"]]]]]]]]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"pM", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.pub "1", .pub "Alice1"], .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .pub "Alice3"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .pub "Alice4"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .pub "Alice5"]]]]]]),
  (⟨"gid", .pub⟩, .pub "group")]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "StartOther", .app "pair" [.pub "group", .app "union" [.pub "1", .pub "1"]]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 6),
  (⟨"i", .msg⟩, .app "union" [.pub "1", .pub "1"]),
  (⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"pM_rest", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.pub "1", .pub "Alice1"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .pub "Alice3"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .pub "Alice4"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .pub "Alice5"]]]]]),
  (⟨"A", .pub⟩, .pub "Alice2"),
  (⟨"gid", .pub⟩, .pub "group")]
def i4 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [5, 3])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "StartLeader", .pub "group"] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 12),
  (⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 6]),
  (⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"pM_rest", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .pub "Alice3"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .pub "Alice4"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .pub "Alice5"]]]]),
  (⟨"A", .pub⟩, .pub "Alice1"),
  (⟨"B", .pub⟩, .pub "Alice2"),
  (⟨"gid", .pub⟩, .pub "group")]
def i6 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [11, 3, 9])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pair" [.pub "RecvOther", .app "pair" [.pub "group", .app "union" [.pub "1", .pub "1"]]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 6),
  (⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 12]),
  (⟨"i", .msg⟩, .app "union" [.pub "1", .pub "1"]),
  (⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"pM_rest", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .pub "Alice3"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .pub "Alice4"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .pub "Alice5"]]]]]),
  (⟨"A", .pub⟩, .pub "Alice2"),
  (⟨"B", .pub⟩, .pub "Alice1"),
  (⟨"gid", .pub⟩, .pub "group")]
def i8 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [17, 3, 8, 15])⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "pair" [.pub "StartOther", .app "pair" [.pub "group", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 22),
  (⟨"i", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]),
  (⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"pM_rest", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.pub "1", .pub "Alice1"], .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .pub "Alice4"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .pub "Alice5"]]]]]),
  (⟨"A", .pub⟩, .pub "Alice3"),
  (⟨"gid", .pub⟩, .pub "group")]
def i10 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [21, 3])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "pair" [.pub "StepLeader", .app "pair" [.pub "group", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 22]),
  (⟨"j", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]),
  (⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .fresh 6], .fresh 12]),
  (⟨"pM_rest", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.pub "1", .pub "Alice1"], .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .pub "Alice4"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .pub "Alice5"]]]]]),
  (⟨"A", .pub⟩, .pub "Alice1"),
  (⟨"B", .pub⟩, .pub "Alice3"),
  (⟨"gid", .pub⟩, .pub "group")]
def i12 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [27, 14, 3, 25])⟩
def s12 : ExecTrace := runStep transition s11 i12
def i13 : transition.Input := ⟨.isend, (.app "pair" [.pub "RecvOther", .app "pair" [.pub "group", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 22),
  (⟨"Y", .msg⟩, .app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 6], .fresh 12]]]),
  (⟨"i", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]),
  (⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"pM_rest", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .pub "Alice3"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .pub "Alice4"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .pub "Alice5"]]]]]),
  (⟨"A", .pub⟩, .pub "Alice3"),
  (⟨"B", .pub⟩, .pub "Alice1"),
  (⟨"gid", .pub⟩, .pub "group")]
def i14 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [32, 3, 24, 30])⟩
def s14 : ExecTrace := runStep transition s13 i14
def i15 : transition.Input := ⟨.isend, (.app "pair" [.pub "StepOther", .app "pair" [.pub "group", .app "pair" [.app "union" [.pub "1", .pub "1"], .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 22]),
  (⟨"i", .msg⟩, .app "union" [.pub "1", .pub "1"]),
  (⟨"j", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]),
  (⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .fresh 12], .fresh 6]),
  (⟨"pM_rest", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.pub "1", .pub "Alice1"], .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .pub "Alice4"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .pub "Alice5"]]]]]),
  (⟨"A", .pub⟩, .pub "Alice2"),
  (⟨"B", .pub⟩, .pub "Alice3"),
  (⟨"gid", .pub⟩, .pub "group")]
def i16 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [36, 19, 3, 25])⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.app "pair" [.pub "StartOther", .app "pair" [.pub "group", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 41),
  (⟨"i", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]),
  (⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"pM_rest", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.pub "1", .pub "Alice1"], .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .pub "Alice3"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .pub "Alice5"]]]]]),
  (⟨"A", .pub⟩, .pub "Alice4"),
  (⟨"gid", .pub⟩, .pub "group")]
def i18 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [40, 3])⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.app "pair" [.pub "StepLeader", .app "pair" [.pub "group", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
  (⟨"j", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]),
  (⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .fresh 22], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 6], .fresh 12]]]),
  (⟨"pM_rest", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.pub "1", .pub "Alice1"], .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .pub "Alice3"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .pub "Alice5"]]]]]),
  (⟨"A", .pub⟩, .pub "Alice1"),
  (⟨"B", .pub⟩, .pub "Alice4"),
  (⟨"gid", .pub⟩, .pub "group")]
def i20 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [46, 29, 3, 44])⟩
def s20 : ExecTrace := runStep transition s19 i20
def i21 : transition.Input := ⟨.isend, (.app "pair" [.pub "RecvOther", .app "pair" [.pub "group", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]] : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 41),
  (⟨"Y", .msg⟩, .app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 22], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 6], .fresh 12]]]]]),
  (⟨"i", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]),
  (⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"pM_rest", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .pub "Alice3"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .pub "Alice4"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .pub "Alice5"]]]]]),
  (⟨"A", .pub⟩, .pub "Alice4"),
  (⟨"B", .pub⟩, .pub "Alice1"),
  (⟨"gid", .pub⟩, .pub "group")]
def i22 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [51, 3, 43, 49])⟩
def s22 : ExecTrace := runStep transition s21 i22
def i23 : transition.Input := ⟨.isend, (.app "pair" [.pub "StepOther", .app "pair" [.pub "group", .app "pair" [.app "union" [.pub "1", .pub "1"], .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
  (⟨"i", .msg⟩, .app "union" [.pub "1", .pub "1"]),
  (⟨"j", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]),
  (⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .fresh 22], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 12], .fresh 6]]]),
  (⟨"pM_rest", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.pub "1", .pub "Alice1"], .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .pub "Alice3"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .pub "Alice5"]]]]]),
  (⟨"A", .pub⟩, .pub "Alice2"),
  (⟨"B", .pub⟩, .pub "Alice4"),
  (⟨"gid", .pub⟩, .pub "group")]
def i24 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [55, 38, 3, 44])⟩
def s24 : ExecTrace := runStep transition s23 i24
def i25 : transition.Input := ⟨.isend, (.app "pair" [.pub "StepOther", .app "pair" [.pub "group", .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]] : GTerm).eval sig⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 41]),
  (⟨"i", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]),
  (⟨"j", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]),
  (⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 6], .fresh 12]]], .fresh 22]),
  (⟨"pM_rest", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.pub "1", .pub "Alice1"], .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .pub "Alice3"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .pub "Alice5"]]]]]),
  (⟨"A", .pub⟩, .pub "Alice3"),
  (⟨"B", .pub⟩, .pub "Alice4"),
  (⟨"gid", .pub⟩, .pub "group")]
def i26 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [59, 34, 3, 44])⟩
def s26 : ExecTrace := runStep transition s25 i26
def i27 : transition.Input := ⟨.isend, (.app "pair" [.pub "StartOther", .app "pair" [.pub "group", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]] : GTerm).eval sig⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 64),
  (⟨"i", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"pM_rest", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.pub "1", .pub "Alice1"], .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .pub "Alice3"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .pub "Alice4"]]]]]),
  (⟨"A", .pub⟩, .pub "Alice5"),
  (⟨"gid", .pub⟩, .pub "group")]
def i28 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [63, 3])⟩
def s28 : ExecTrace := runStep transition s27 i28
def i29 : transition.Input := ⟨.isend, (.app "pair" [.pub "StepLeader", .app "pair" [.pub "group", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]] : GTerm).eval sig⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 64]),
  (⟨"j", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .fresh 41], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 22], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 6], .fresh 12]]]]]),
  (⟨"pM_rest", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.pub "1", .pub "Alice1"], .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .pub "Alice3"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .pub "Alice4"]]]]]),
  (⟨"A", .pub⟩, .pub "Alice1"),
  (⟨"B", .pub⟩, .pub "Alice5"),
  (⟨"gid", .pub⟩, .pub "group")]
def i30 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [69, 48, 3, 67])⟩
def s30 : ExecTrace := runStep transition s29 i30
def i31 : transition.Input := ⟨.isend, (.app "pair" [.pub "RecvOther", .app "pair" [.pub "group", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]] : GTerm).eval sig⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 64),
  (⟨"Y", .msg⟩, .app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 41], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 22], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 6], .fresh 12]]]]]]]),
  (⟨"i", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"pM_rest", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .pub "Alice3"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .pub "Alice4"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .pub "Alice5"]]]]]),
  (⟨"A", .pub⟩, .pub "Alice5"),
  (⟨"B", .pub⟩, .pub "Alice1"),
  (⟨"gid", .pub⟩, .pub "group")]
def i32 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [74, 3, 66, 72])⟩
def s32 : ExecTrace := runStep transition s31 i32
def i33 : transition.Input := ⟨.isend, (.app "pair" [.pub "StepOther", .app "pair" [.pub "group", .app "pair" [.app "union" [.pub "1", .pub "1"], .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]]] : GTerm).eval sig⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 64]),
  (⟨"i", .msg⟩, .app "union" [.pub "1", .pub "1"]),
  (⟨"j", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .fresh 41], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 22], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 12], .fresh 6]]]]]),
  (⟨"pM_rest", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.pub "1", .pub "Alice1"], .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .pub "Alice3"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .pub "Alice4"]]]]]),
  (⟨"A", .pub⟩, .pub "Alice2"),
  (⟨"B", .pub⟩, .pub "Alice5"),
  (⟨"gid", .pub⟩, .pub "group")]
def i34 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [78, 57, 3, 67])⟩
def s34 : ExecTrace := runStep transition s33 i34
def i35 : transition.Input := ⟨.isend, (.app "pair" [.pub "StepOther", .app "pair" [.pub "group", .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]]] : GTerm).eval sig⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 64]),
  (⟨"i", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]),
  (⟨"j", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .fresh 41], .app "te" [.app "exp" [.app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 6], .fresh 12]]], .fresh 22]]]),
  (⟨"pM_rest", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.pub "1", .pub "Alice1"], .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .pub "Alice3"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .pub "Alice4"]]]]]),
  (⟨"A", .pub⟩, .pub "Alice3"),
  (⟨"B", .pub⟩, .pub "Alice5"),
  (⟨"gid", .pub⟩, .pub "group")]
def i36 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [82, 61, 3, 67])⟩
def s36 : ExecTrace := runStep transition s35 i36
def i37 : transition.Input := ⟨.isend, (.app "pair" [.pub "StepOther", .app "pair" [.pub "group", .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]]] : GTerm).eval sig⟩
def s37 : ExecTrace := runStep transition s36 i37
def bs38 : TamarinDyLean.Replay.Bindings := [(⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 64]),
  (⟨"i", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]),
  (⟨"j", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"k", .msg⟩, .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]),
  (⟨"key", .msg⟩, .app "exp" [.app "exp" [.pub "g", .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 22], .app "te" [.app "exp" [.app "exp" [.pub "g", .fresh 6], .fresh 12]]]]], .fresh 41]),
  (⟨"pM_rest", .msg⟩, .app "union" [.pub "empty", .app "union" [.app "pair" [.pub "1", .pub "Alice1"], .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .pub "Alice3"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .pub "Alice4"]]]]]),
  (⟨"A", .pub⟩, .pub "Alice4"),
  (⟨"B", .pub⟩, .pub "Alice5"),
  (⟨"gid", .pub⟩, .pub "group")]
def i38 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [86, 53, 3, 67])⟩
def s38 : ExecTrace := runStep transition s37 i38

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "CreateGroup", .app "pair" [.pub "group", .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .app "union" [.pub "empty", .app "union" [.app "pair" [.pub "1", .pub "Alice1"], .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "Alice2"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .pub "Alice3"], .app "union" [.app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .pub "Alice4"], .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]], .pub "Alice5"]]]]]]]]]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig CreateGroup.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "StartOther", .app "pair" [.pub "group", .app "union" [.pub "1", .pub "1"]]]) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig StartOther.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.pub "StartLeader", .pub "group"]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig StartLeader.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.pub "RecvOther", .app "pair" [.pub "group", .app "union" [.pub "1", .pub "1"]]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig RecvOther.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "pair" [.pub "StartOther", .app "pair" [.pub "group", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig StartOther.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "pair" [.pub "StepLeader", .app "pair" [.pub "group", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig StepLeader.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.app "pair" [.pub "RecvOther", .app "pair" [.pub "group", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]) _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig RecvOther.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.app "pair" [.pub "StepOther", .app "pair" [.pub "group", .app "pair" [.app "union" [.pub "1", .pub "1"], .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]) _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig StepOther.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.pub "StartOther", .app "pair" [.pub "group", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig StartOther.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.app "pair" [.pub "StepLeader", .app "pair" [.pub "group", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]) _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig StepLeader.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.app "pair" [.pub "RecvOther", .app "pair" [.pub "group", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]) _ (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig RecvOther.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.app "pair" [.pub "StepOther", .app "pair" [.pub "group", .app "pair" [.app "union" [.pub "1", .pub "1"], .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]]) _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig StepOther.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (Deriv.sound sig s24 (.app "pair" [.pub "StepOther", .app "pair" [.pub "group", .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]]) _ (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig StepOther.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (Deriv.sound sig s26 (.app "pair" [.pub "StartOther", .app "pair" [.pub "group", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]]) _ (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig StartOther.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (Deriv.sound sig s28 (.app "pair" [.pub "StepLeader", .app "pair" [.pub "group", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]]) _ (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig StepLeader.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (Deriv.sound sig s30 (.app "pair" [.pub "RecvOther", .app "pair" [.pub "group", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]]) _ (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig RecvOther.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (Deriv.sound sig s32 (.app "pair" [.pub "StepOther", .app "pair" [.pub "group", .app "pair" [.app "union" [.pub "1", .pub "1"], .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]]]) _ (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig StepOther.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (Deriv.sound sig s34 (.app "pair" [.pub "StepOther", .app "pair" [.pub "group", .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]], .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]]]) _ (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig StepOther.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (Deriv.sound sig s36 (.app "pair" [.pub "StepOther", .app "pair" [.pub "group", .app "pair" [.app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]], .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .app "union" [.pub "1", .pub "1"]]]]]]]) _ (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig StepOther.deep bs38 (by native_decide) (by native_decide))

theorem reachable : s38.Reachable transition := r38

theorem linear : Linear TamarinDyLean.DFact s38 := linear_of_nodup s38 (by native_decide)

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s38 :=
  restrictions_of_order s38 (by native_decide) (by native_decide) (by native_decide)

theorem key_reachable_5_proof : key_reachable_5 := by
  apply (semantics_iff key_reachable_5.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s38, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s38) (by native_decide)⟩

end STR_executable2_executable3_executable4_executable5_secure.Replay
