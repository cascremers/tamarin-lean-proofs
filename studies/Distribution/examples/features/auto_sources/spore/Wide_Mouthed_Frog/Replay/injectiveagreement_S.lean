-- The replay of Tamarin's trace for lemma `injectiveagreement_S` of `examples/features/auto-sources/spore/Wide_Mouthed_Frog.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.ReplayModel

set_option tamarin.corpusLemmas true

namespace WmFrog.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 0), (⟨"X", .pub⟩, .pub "$X")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 3), (⟨"X", .pub⟩, .pub "$X.1")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"kab", .fresh⟩, .fresh 7), (⟨"kas", .fresh⟩, .fresh 0), (⟨"ta", .fresh⟩, .fresh 6), (⟨"A", .pub⟩, .pub "$X"), (⟨"B", .pub⟩, .pub "$X.1")]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "$X", .app "senc" [.app "pair" [.pub "1", .app "pair" [.fresh 6, .app "pair" [.pub "$X.1", .fresh 7]]], .fresh 0]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "$X", .app "senc" [.app "pair" [.pub "1", .app "pair" [.fresh 6, .app "pair" [.pub "$X.1", .fresh 7]]], .fresh 0]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 14), (⟨"X", .pub⟩, .pub "$X.1")]
def i6 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"kas", .fresh⟩, .fresh 0), (⟨"kbs", .fresh⟩, .fresh 14), (⟨"ts", .fresh⟩, .fresh 17), (⟨"a", .msg⟩, .pub "$X"), (⟨"b", .msg⟩, .pub "$X.1"), (⟨"kab", .msg⟩, .fresh 7), (⟨"ta", .msg⟩, .fresh 6)]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [13, 2, 16])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"kas", .fresh⟩, .fresh 0), (⟨"kbs", .fresh⟩, .fresh 3), (⟨"ts", .fresh⟩, .fresh 20), (⟨"a", .msg⟩, .pub "$X"), (⟨"b", .msg⟩, .pub "$X.1"), (⟨"kab", .msg⟩, .fresh 7), (⟨"ta", .msg⟩, .fresh 6)]
def i8 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [11, 2, 5])⟩
def s8 : ExecTrace := runStep transition s7 i8

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig WmFrog.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig WmFrog.Init.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig WmFrog.A_to_S.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "$X", .app "snd" [.sent 9]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.pub "$X", .app "snd" [.sent 9]]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig WmFrog.Init.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig WmFrog.S_to_B.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig WmFrog.S_to_B.deep bs8 (by native_decide) (by native_decide))

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear TamarinDyLean.DFact s8 := linear_of_nodup s8 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s8).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s8 WmFrog.injectiveagreement_S.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s8))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s8 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ WmFrog.injectiveagreement_S := fun h => TamarinDyLean.ev_false (actionAt_iff s8) (by native_decide) (((semantics_iff WmFrog.injectiveagreement_S.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s8 reachable linear restrictions_hold)
end WmFrog.Replay
