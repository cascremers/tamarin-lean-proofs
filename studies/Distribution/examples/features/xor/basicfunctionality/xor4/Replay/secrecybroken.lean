-- The replay of Tamarin's trace for lemma `secrecybroken` of `examples/features/xor/basicfunctionality/xor4.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.xor.basicfunctionality.xor4.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.xor.basicfunctionality.xor4.ReplayModel

set_option tamarin.corpusLemmas true

namespace xor4.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"a", .fresh⟩, .fresh 0), (⟨"b", .fresh⟩, .fresh 1), (⟨"c", .fresh⟩, .fresh 2), (⟨"d", .fresh⟩, .fresh 3), (⟨"e", .fresh⟩, .fresh 4)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.fresh 0 : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig xor4.testsend.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "xor" [.app "fst" [.sent 6], .app "xor" [.app "fst" [.app "snd" [.sent 6]], .app "xor" [.app "fst" [.app "snd" [.app "snd" [.sent 6]]], .app "snd" [.app "snd" [.app "snd" [.sent 6]]]]]]) _ (by native_decide))

theorem reachable : s2.Reachable transition := r2

theorem linear : Linear TamarinDyLean.DFact s2 := linear_of_nodup s2 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s2).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s2 xor4.secrecybroken.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s2))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s2 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ xor4.secrecybroken := fun h => TamarinDyLean.ev_false (actionAt_iff s2) (by native_decide) (((semantics_iff xor4.secrecybroken.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s2 reachable linear restrictions_hold)
end xor4.Replay
