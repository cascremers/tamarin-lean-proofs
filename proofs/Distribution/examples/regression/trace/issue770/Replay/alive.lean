-- The replay of Tamarin's trace for lemma `alive` of `examples/regression/trace/issue770.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.issue770.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.issue770.ReplayModel

set_option tamarin.corpusLemmas true

namespace Issue770.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"n0", .fresh⟩, .fresh 0), (⟨"n1", .fresh⟩, .fresh 1), (⟨"n2", .fresh⟩, .fresh 2), (⟨"n3", .fresh⟩, .fresh 3)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "xor" [.fresh 0, .app "xor" [.fresh 1, .app "xor" [.fresh 2, .fresh 3]]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "h" [.app "xor" [.fresh 2, .fresh 3]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"n0", .fresh⟩, .fresh 0), (⟨"n1", .fresh⟩, .fresh 1), (⟨"n2", .fresh⟩, .fresh 2), (⟨"n3", .fresh⟩, .fresh 3), (⟨"x", .msg⟩, .app "xor" [.fresh 2, .fresh 3])]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [5, 10, 12])⟩
def s4 : ExecTrace := runStep transition s3 i4

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Issue770.rule0.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "xor" [.sent 6, .sent 7]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.sent 8) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Issue770.rule1.deep bs4 (by native_decide) (by native_decide))

theorem reachable : s4.Reachable transition := r4

theorem linear : Linear TamarinDyLean.DFact s4 := linear_of_nodup s4 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s4).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s4 Issue770.alive.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s4))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s4 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ Issue770.alive := fun h => TamarinDyLean.ev_false (actionAt_iff s4) (by native_decide) (((semantics_iff Issue770.alive.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s4 reachable linear restrictions_hold)
end Issue770.Replay
