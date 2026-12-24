-- The replay of Tamarin's trace for lemma `key_agreement_reachable` of `examples/sp14/RYY+attack+executable+secure.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sp14.RYY.Variants.attack_executable_secure.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sp14.RYY.Variants.attack_executable_secure.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "attack,executable,secure"
set_option tamarin.namespaceSuffix "_attack_executable_secure"

namespace RYY_attack_executable_secure.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i1 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "exp" [.pub "g", .fresh 0] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"msk", .msg⟩, .fresh 6)]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"s", .msg⟩, .fresh 6), (⟨"ID", .pub⟩, .pub "$A")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [8])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"s", .msg⟩, .fresh 6), (⟨"ID", .pub⟩, .pub "$B")]
def i5 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [8])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"ey", .fresh⟩, .fresh 13), (⟨"X", .msg⟩, .app "exp" [.pub "g", .fresh 0]), (⟨"skB", .msg⟩, .app "pmult" [.fresh 6, .app "hp" [.pub "$B"]]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i6 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [12, 5])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "exp" [.pub "g", .fresh 13] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 0), (⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 13]), (⟨"skA", .msg⟩, .app "pmult" [.fresh 6, .app "hp" [.pub "$A"]]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [2, 10, 18])⟩
def s8 : ExecTrace := runStep transition s7 i8

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig RYY_attack_executable_secure.Init_1.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.sent 3) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig RYY_attack_executable_secure.KGC_Setup.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig RYY_attack_executable_secure.KGC_request.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig RYY_attack_executable_secure.KGC_request.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig RYY_attack_executable_secure.Resp_1.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 16) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig RYY_attack_executable_secure.Init_2.deep bs8 (by native_decide) (by native_decide))

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear TamarinDyLean.DFact s8 := linear_of_nodup s8 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s8).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s8 RYY_attack_executable_secure.key_agreement_reachable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s8))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s8 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : RYY_attack_executable_secure.key_agreement_reachable := (semantics_iff RYY_attack_executable_secure.key_agreement_reachable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s8, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s8) (by native_decide)⟩
end RYY_attack_executable_secure.Replay
