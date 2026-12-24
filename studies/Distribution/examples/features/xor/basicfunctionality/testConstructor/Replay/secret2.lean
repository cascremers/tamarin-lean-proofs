-- The replay of Tamarin's trace for lemma `secret2` of `examples/features/xor/basicfunctionality/testConstructor.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.xor.basicfunctionality.testConstructor.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.xor.basicfunctionality.testConstructor.ReplayModel

set_option tamarin.corpusLemmas true

namespace testConstructor.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"k1", .fresh⟩, .fresh 0), (⟨"k2", .fresh⟩, .fresh 1), (⟨"k3", .fresh⟩, .fresh 2), (⟨"k4", .fresh⟩, .fresh 3)]
def i1 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "xor" [.fresh 0, .app "xor" [.fresh 1, .app "xor" [.fresh 2, .fresh 3]]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig testConstructor.Test2.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "xor" [.sent 5, .app "xor" [.sent 6, .app "xor" [.sent 7, .sent 8]]]) _ (by native_decide))

theorem reachable : s2.Reachable transition := r2

theorem linear : Linear TamarinDyLean.DFact s2 := linear_of_nodup s2 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s2).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s2 testConstructor.secret2.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s2))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s2 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ testConstructor.secret2 := fun h => TamarinDyLean.ev_false (actionAt_iff s2) (by native_decide) (((semantics_iff testConstructor.secret2.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s2 reachable linear restrictions_hold)
end testConstructor.Replay
