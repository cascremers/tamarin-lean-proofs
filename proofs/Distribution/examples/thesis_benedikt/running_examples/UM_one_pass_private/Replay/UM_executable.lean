-- The replay of Tamarin's trace for lemma `UM_executable` of `examples/thesis-benedikt/running-examples/UM_one_pass_private.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_benedikt.running_examples.UM_one_pass_private.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_benedikt.running_examples.UM_one_pass_private.ReplayModel

set_option tamarin.corpusLemmas true

namespace UM_one_pass_private.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 0), (⟨"eb", .fresh⟩, .fresh 0), (⟨"ex", .fresh⟩, .fresh 5), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$A")]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2, 3])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 0), (⟨"eb", .fresh⟩, .fresh 0), (⟨"X", .msg⟩, .app "exp" [.pub "g", .fresh 5]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$A")]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [7, 2, 3])⟩
def s3 : ExecTrace := runStep transition s2 i3

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig UM_one_pass_private.Generate_key.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig UM_one_pass_private.Initiator.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig UM_one_pass_private.Responder.deep bs3 (by native_decide) (by native_decide))

theorem reachable : s3.Reachable transition := r3

theorem linear : Linear TamarinDyLean.DFact s3 := linear_of_nodup s3 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s3).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s3 UM_one_pass_private.UM_executable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s3))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s3 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : UM_one_pass_private.UM_executable := (semantics_iff UM_one_pass_private.UM_executable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s3, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s3) (by native_decide)⟩
end UM_one_pass_private.Replay
