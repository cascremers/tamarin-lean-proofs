-- The replay of Tamarin's trace for lemma `functional` of `manual/code/FirstTimeUser.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.manual.code.FirstTimeUser.ReplayModel`. Regenerate instead of editing.
import Distribution.manual.code.FirstTimeUser.ReplayModel

set_option tamarin.corpusLemmas true

namespace FirstTimeUser.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"m", .fresh⟩, .fresh 1), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"m", .fresh⟩, .fresh 1), (⟨"I", .pub⟩, .pub "$I")]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [3])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "senc" [.fresh 1, .fresh 0] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"m", .msg⟩, .fresh 1), (⟨"R", .pub⟩, .pub "$R")]
def i4 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [4, 8])⟩
def s4 : ExecTrace := runStep transition s3 i4

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig FirstTimeUser.setup.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig FirstTimeUser.I_1.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.sent 6) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig FirstTimeUser.R_1.deep bs4 (by native_decide) (by native_decide))

theorem reachable : s4.Reachable transition := r4

theorem linear : Linear TamarinDyLean.DFact s4 := linear_of_nodup s4 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s4).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s4 FirstTimeUser.functional.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s4))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s4 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : FirstTimeUser.functional := (semantics_iff FirstTimeUser.functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s4, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s4) (by native_decide)⟩
end FirstTimeUser.Replay
