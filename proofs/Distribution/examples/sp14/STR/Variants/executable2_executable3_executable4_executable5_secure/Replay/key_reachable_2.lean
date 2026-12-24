-- The replay of Tamarin's trace for lemma `key_reachable_2` of `examples/sp14/STR+executable2+executable3+executable4+executable5+secure.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sp14.STR.Variants.executable2_executable3_executable4_executable5_secure.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sp14.STR.Variants.executable2_executable3_executable4_executable5_secure.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "executable2,executable3,executable4,executable5,secure"
set_option tamarin.namespaceSuffix "_executable2_executable3_executable4_executable5_secure"

namespace STR_executable2_executable3_executable4_executable5_secure.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "StartLeader", .pub "$gid"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "StartOther", .app "pair" [.pub "$gid", .app "union" [.pub "1", .pub "1"]]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "RecvOther", .app "pair" [.pub "$gid", .app "union" [.pub "1", .pub "1"]]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "CreateGroup", .app "pair" [.pub "$gid", .app "pair" [.app "union" [.pub "1", .pub "1"], .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "$B"], .app "union" [.app "pair" [.pub "1", .pub "$A"], .app "pair" [.pub "1", .pub "$A"]]]]]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"k", .msg⟩, .app "union" [.pub "1", .pub "1"]), (⟨"pM", .msg⟩, .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "$B"], .app "union" [.app "pair" [.pub "1", .pub "$A"], .app "pair" [.pub "1", .pub "$A"]]]), (⟨"gid", .pub⟩, .pub "$gid")]
def i5 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [7])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 10), (⟨"i", .msg⟩, .app "union" [.pub "1", .pub "1"]), (⟨"k", .msg⟩, .app "union" [.pub "1", .pub "1"]), (⟨"pM_rest", .msg⟩, .app "union" [.app "pair" [.pub "1", .pub "$A"], .app "pair" [.pub "1", .pub "$A"]]), (⟨"A", .pub⟩, .pub "$B"), (⟨"gid", .pub⟩, .pub "$gid")]
def i6 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [3, 9])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 14), (⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 10]), (⟨"k", .msg⟩, .app "union" [.pub "1", .pub "1"]), (⟨"pM_rest", .msg⟩, .app "pair" [.pub "1", .pub "$A"]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"gid", .pub⟩, .pub "$gid")]
def i7 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [1, 9, 13])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 10), (⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 14]), (⟨"i", .msg⟩, .app "union" [.pub "1", .pub "1"]), (⟨"k", .msg⟩, .app "union" [.pub "1", .pub "1"]), (⟨"pM_rest", .msg⟩, .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "$B"], .app "pair" [.pub "1", .pub "$A"]]), (⟨"A", .pub⟩, .pub "$B"), (⟨"B", .pub⟩, .pub "$A"), (⟨"gid", .pub⟩, .pub "$gid")]
def i8 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [5, 9, 12, 17])⟩
def s8 : ExecTrace := runStep transition s7 i8

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "StartLeader", .pub "$gid"]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "StartOther", .app "pair" [.pub "$gid", .app "union" [.pub "1", .pub "1"]]]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "RecvOther", .app "pair" [.pub "$gid", .app "union" [.pub "1", .pub "1"]]]) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "CreateGroup", .app "pair" [.pub "$gid", .app "pair" [.app "union" [.pub "1", .pub "1"], .app "union" [.app "pair" [.app "union" [.pub "1", .pub "1"], .pub "$B"], .app "union" [.app "pair" [.pub "1", .pub "$A"], .app "pair" [.pub "1", .pub "$A"]]]]]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig STR_executable2_executable3_executable4_executable5_secure.CreateGroup.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig STR_executable2_executable3_executable4_executable5_secure.StartOther.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig STR_executable2_executable3_executable4_executable5_secure.StartLeader.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig STR_executable2_executable3_executable4_executable5_secure.RecvOther.deep bs8 (by native_decide) (by native_decide))

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear TamarinDyLean.DFact s8 := linear_of_nodup s8 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s8).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s8 STR_executable2_executable3_executable4_executable5_secure.key_reachable_2.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s8))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s8 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : STR_executable2_executable3_executable4_executable5_secure.key_reachable_2 := (semantics_iff STR_executable2_executable3_executable4_executable5_secure.key_reachable_2.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s8, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s8) (by native_decide)⟩
end STR_executable2_executable3_executable4_executable5_secure.Replay
