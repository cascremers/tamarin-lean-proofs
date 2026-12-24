-- The replay of Tamarin's trace for lemma `injectiveagreement_S` of `examples/features/auto-sources/spore/Otway-Rees.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.spore.Otway_Rees.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.spore.Otway_Rees.ReplayModel

set_option tamarin.corpusLemmas true

namespace Otway_Rees.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 0), (⟨"X", .pub⟩, .pub "$X")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 3), (⟨"X", .pub⟩, .pub "$X.1")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"kas", .fresh⟩, .fresh 0), (⟨"m", .fresh⟩, .fresh 6), (⟨"na", .fresh⟩, .fresh 7), (⟨"A", .pub⟩, .pub "$X"), (⟨"B", .pub⟩, .pub "$X.1")]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.fresh 6, .app "pair" [.pub "$X", .app "pair" [.pub "$X.1", .pub "?c"]]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.fresh 6, .app "pair" [.pub "$X", .app "pair" [.pub "$X.1", .pub "?c.1"]]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 15), (⟨"X", .pub⟩, .pub "$X.1")]
def i6 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"kbs", .fresh⟩, .fresh 15), (⟨"nb", .fresh⟩, .fresh 18), (⟨"a", .msg⟩, .pub "$X"), (⟨"c", .msg⟩, .pub "?c.1"), (⟨"m", .msg⟩, .fresh 6), (⟨"B", .pub⟩, .pub "$X.1")]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [14, 17])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.fresh 6, .app "pair" [.pub "$X", .app "pair" [.pub "$X.1", .app "pair" [.app "senc" [.app "pair" [.pub "1", .app "pair" [.fresh 7, .app "pair" [.fresh 6, .app "pair" [.pub "$X", .pub "$X.1"]]]], .fresh 0], .app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 18, .app "pair" [.fresh 6, .app "pair" [.pub "$X", .pub "$X.1"]]]], .fresh 15]]]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"kab", .fresh⟩, .fresh 24), (⟨"kas", .fresh⟩, .fresh 0), (⟨"kbs", .fresh⟩, .fresh 15), (⟨"a", .msg⟩, .pub "$X"), (⟨"b", .msg⟩, .pub "$X.1"), (⟨"m", .msg⟩, .fresh 6), (⟨"na", .msg⟩, .fresh 7), (⟨"nb", .msg⟩, .fresh 18)]
def i9 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [2, 17, 23])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"kbs", .fresh⟩, .fresh 3), (⟨"nb", .fresh⟩, .fresh 27), (⟨"a", .msg⟩, .pub "$X"), (⟨"c", .msg⟩, .pub "?c"), (⟨"m", .msg⟩, .fresh 6), (⟨"B", .pub⟩, .pub "$X.1")]
def i10 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [12, 5])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "pair" [.fresh 6, .app "pair" [.pub "$X", .app "pair" [.pub "$X.1", .app "pair" [.app "senc" [.app "pair" [.pub "1", .app "pair" [.fresh 7, .app "pair" [.fresh 6, .app "pair" [.pub "$X", .pub "$X.1"]]]], .fresh 0], .app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 27, .app "pair" [.fresh 6, .app "pair" [.pub "$X", .pub "$X.1"]]]], .fresh 3]]]]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"kab", .fresh⟩, .fresh 33), (⟨"kas", .fresh⟩, .fresh 0), (⟨"kbs", .fresh⟩, .fresh 3), (⟨"a", .msg⟩, .pub "$X"), (⟨"b", .msg⟩, .pub "$X.1"), (⟨"m", .msg⟩, .fresh 6), (⟨"na", .msg⟩, .fresh 7), (⟨"nb", .msg⟩, .fresh 27)]
def i12 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [2, 5, 32])⟩
def s12 : ExecTrace := runStep transition s11 i12

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Otway_Rees.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Otway_Rees.Init.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Otway_Rees.A_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.app "fst" [.sent 10], .app "pair" [.pub "$X", .app "pair" [.pub "$X.1", .pub "?c"]]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.app "fst" [.sent 10], .app "pair" [.pub "$X", .app "pair" [.pub "$X.1", .pub "?c.1"]]]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Otway_Rees.Init.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Otway_Rees.B_1.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.app "fst" [.sent 10], .app "pair" [.pub "$X", .app "pair" [.pub "$X.1", .app "pair" [.app "snd" [.app "snd" [.app "snd" [.sent 10]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 21]]]]]]]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Otway_Rees.S.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Otway_Rees.B_1.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "pair" [.app "fst" [.sent 10], .app "pair" [.pub "$X", .app "pair" [.pub "$X.1", .app "pair" [.app "snd" [.app "snd" [.app "snd" [.sent 10]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 30]]]]]]]]) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Otway_Rees.S.deep bs12 (by native_decide) (by native_decide))

theorem reachable : s12.Reachable transition := r12

theorem linear : Linear TamarinDyLean.DFact s12 := linear_of_nodup s12 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s12).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s12 Otway_Rees.injectiveagreement_S.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s12))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s12 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ Otway_Rees.injectiveagreement_S := fun h => TamarinDyLean.ev_false (actionAt_iff s12) (by native_decide) (((semantics_iff Otway_Rees.injectiveagreement_S.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s12 reachable linear restrictions_hold)
end Otway_Rees.Replay
