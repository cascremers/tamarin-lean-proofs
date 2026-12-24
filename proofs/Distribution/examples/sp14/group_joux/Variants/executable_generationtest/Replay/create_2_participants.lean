-- The replay of Tamarin's trace for lemma `create_2_participants` of `examples/sp14/group_joux+executable+generationtest.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sp14.group_joux.Variants.executable_generationtest.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sp14.group_joux.Variants.executable_generationtest.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "executable,generationtest"
set_option tamarin.namespaceSuffix "_executable_generationtest"

namespace group_joux_executable_generationtest.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"one", .msg⟩, .app "one" []), (⟨"P1", .pub⟩, .pub "$E")]
def i1 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"num", .msg⟩, .app "one" []), (⟨"one", .msg⟩, .app "one" []), (⟨"resps", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "one" [], .pub "nil"], .pub "$E"], .pub "nil"]), (⟨"P", .pub⟩, .pub "$D")]
def i2 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"num", .msg⟩, .app "union" [.app "one" [], .app "one" []]), (⟨"one", .msg⟩, .app "one" []), (⟨"resps", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .pub "nil"]], .pub "$D"], .app "union" [.app "pair" [.app "union" [.app "one" [], .pub "nil"], .pub "$E"], .pub "nil"]])]
def i3 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [5])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"A", .msg⟩, .pub "$E"), (⟨"B", .msg⟩, .pub "$D"), (⟨"indA", .msg⟩, .app "union" [.app "one" [], .pub "nil"]), (⟨"indB", .msg⟩, .app "one" []), (⟨"nextCL", .msg⟩, .pub "nil"), (⟨"nextElemCut", .msg⟩, .app "one" []), (⟨"num", .msg⟩, .app "union" [.app "one" [], .app "one" []]), (⟨"one", .msg⟩, .app "one" []), (⟨"passNumber", .msg⟩, .app "one" []), (⟨"resps", .msg⟩, .pub "nil"), (⟨"subGMS", .msg⟩, .pub "nil"), (⟨"subNum", .msg⟩, .pub "nil")]
def i4 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [7])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"A", .msg⟩, .pub "$E"), (⟨"indA", .msg⟩, .app "union" [.app "one" [], .pub "nil"]), (⟨"nextElemCut", .msg⟩, .app "one" []), (⟨"num", .msg⟩, .app "union" [.app "one" [], .app "one" []]), (⟨"one", .msg⟩, .app "one" []), (⟨"passNumber", .msg⟩, .app "one" []), (⟨"resps", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .pub "nil"]], .pub "$D"], .pub "nil"]), (⟨"subGMS", .msg⟩, .app "union" [.app "pair" [.app "one" [], .app "pair" [.pub "$E", .pub "$D"]], .pub "nil"]), (⟨"subNum", .msg⟩, .pub "nil")]
def i5 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"num", .msg⟩, .app "union" [.app "one" [], .app "one" []]), (⟨"one", .msg⟩, .app "one" []), (⟨"passNumber", .msg⟩, .app "one" []), (⟨"resps", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .pub "nil"]], .pub "$D"], .app "union" [.app "pair" [.app "union" [.app "one" [], .pub "nil"], .pub "$E"], .pub "nil"]]), (⟨"subGMS", .msg⟩, .app "union" [.app "pair" [.app "one" [], .app "pair" [.pub "$E", .pub "$D"]], .pub "nil"])]
def i6 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [11])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"A", .msg⟩, .pub "$E"), (⟨"generated", .msg⟩, .pub "nil"), (⟨"num", .msg⟩, .app "union" [.app "one" [], .pub "nil"]), (⟨"one", .msg⟩, .app "one" []), (⟨"pN", .msg⟩, .app "one" []), (⟨"resps", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "one" [], .app "union" [.app "one" [], .pub "nil"]], .pub "$D"], .pub "nil"]), (⟨"subGMS", .msg⟩, .app "union" [.app "pair" [.app "one" [], .app "pair" [.pub "$E", .pub "$D"]], .pub "nil"]), (⟨"total", .msg⟩, .app "union" [.app "one" [], .app "one" []])]
def i7 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [13])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"gid", .fresh⟩, .fresh 0), (⟨"A", .msg⟩, .pub "$D"), (⟨"generated", .msg⟩, .app "union" [.app "pair" [.app "union" [.app "one" [], .pub "nil"], .pub "$E"], .pub "nil"]), (⟨"num", .msg⟩, .app "union" [.app "one" [], .app "union" [.app "one" [], .pub "nil"]]), (⟨"one", .msg⟩, .app "one" []), (⟨"pN", .msg⟩, .app "one" []), (⟨"resps", .msg⟩, .pub "nil"), (⟨"subGMS", .msg⟩, .app "union" [.app "pair" [.app "one" [], .app "pair" [.pub "$E", .pub "$D"]], .pub "nil"]), (⟨"total", .msg⟩, .app "union" [.app "one" [], .app "one" []])]
def i8 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [15])⟩
def s8 : ExecTrace := runStep transition s7 i8

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig group_joux_executable_generationtest.GenerateParticipants_1.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig group_joux_executable_generationtest.StartGroup_2.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig group_joux_executable_generationtest.ClusterParticipantsStart_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig group_joux_executable_generationtest.ClusterParticipants_2.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig group_joux_executable_generationtest.ClusterParticipants_final_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig group_joux_executable_generationtest.startGeneration.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig group_joux_executable_generationtest.GenerateGroup_0.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig group_joux_executable_generationtest.GenerateGroup_0.deep bs8 (by native_decide) (by native_decide))

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear TamarinDyLean.DFact s8 := linear_of_nodup s8 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s8).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s8 group_joux_executable_generationtest.create_2_participants.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s8))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s8 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : group_joux_executable_generationtest.create_2_participants := (semantics_iff group_joux_executable_generationtest.create_2_participants.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s8, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s8) (by native_decide)⟩
end group_joux_executable_generationtest.Replay
