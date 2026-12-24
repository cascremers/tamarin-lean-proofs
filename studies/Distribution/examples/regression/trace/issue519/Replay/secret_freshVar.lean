-- The replay of Tamarin's trace for lemma `secret_freshVar` of `examples/regression/trace/issue519.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.issue519.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.issue519.ReplayModel

set_option tamarin.corpusLemmas true

namespace issue519.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "?y" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 2)]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 2), (⟨"y", .msg⟩, .pub "?y")]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4, 1])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.fresh 2 : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?y") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig issue519.CreateAndStoreFresh.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig issue519.Send_multiset_freshVar.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.elem (.sent 6) (.fresh 2)) _ (by native_decide))

theorem reachable : s4.Reachable transition := r4

theorem linear : Linear TamarinDyLean.DFact s4 := linear_of_nodup s4 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s4).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s4 issue519.secret_freshVar.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s4))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s4 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ issue519.secret_freshVar := fun h => TamarinDyLean.ev_false (actionAt_iff s4) (by native_decide) (((semantics_iff issue519.secret_freshVar.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s4 reachable linear restrictions_hold)
end issue519.Replay
