-- The replay of Tamarin's trace for lemma `noninjectiveagreement_A` of `examples/features/auto-sources/spore/Yahalom_BAN.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.spore.Yahalom_BAN.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.spore.Yahalom_BAN.ReplayModel

set_option tamarin.corpusLemmas true

namespace Yahalom_BAN.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"na", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i1 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 4), (⟨"X", .pub⟩, .pub "$A")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 7), (⟨"X", .pub⟩, .pub "$B")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .fresh 0] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"nb", .fresh⟩, .fresh 12), (⟨"yA", .msg⟩, .pub "$A"), (⟨"yB", .msg⟩, .pub "$B"), (⟨"ykbs", .msg⟩, .fresh 7), (⟨"yna", .msg⟩, .fresh 0)]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [11, 9])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.pub "$B", .app "pair" [.pub "?znb", .app "senc" [.app "pair" [.pub "1", .app "pair" [.pub "$A", .fresh 0]], .fresh 7]]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"kab", .fresh⟩, .fresh 18), (⟨"zA", .msg⟩, .pub "$A"), (⟨"zB", .msg⟩, .pub "$B"), (⟨"zkas", .msg⟩, .fresh 4), (⟨"zkbs", .msg⟩, .fresh 7), (⟨"zna", .msg⟩, .fresh 0), (⟨"znb", .msg⟩, .pub "?znb")]
def i7 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [17, 9, 6])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "?xnb", .app "pair" [.app "senc" [.app "pair" [.pub "2", .app "pair" [.pub "$B", .app "pair" [.fresh 18, .fresh 0]]], .fresh 4], .pub "?xcfw"]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"na", .msg⟩, .fresh 0), (⟨"xA", .msg⟩, .pub "$A"), (⟨"xB", .msg⟩, .pub "$B"), (⟨"xcfw", .msg⟩, .pub "?xcfw"), (⟨"xkab", .msg⟩, .fresh 18), (⟨"xkas", .msg⟩, .fresh 4), (⟨"xnb", .msg⟩, .pub "?xnb")]
def i9 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [2, 6, 22])⟩
def s9 : ExecTrace := runStep transition s8 i9

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Yahalom_BAN.A_1.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Yahalom_BAN.Init.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Yahalom_BAN.Init.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "$A", .app "snd" [.sent 3]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Yahalom_BAN.B_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.pub "$B", .app "pair" [.pub "?znb", .app "snd" [.app "snd" [.sent 15]]]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Yahalom_BAN.S_1.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "?xnb", .app "pair" [.app "fst" [.app "snd" [.sent 20]], .pub "?xcfw"]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Yahalom_BAN.A_2.deep bs9 (by native_decide) (by native_decide))

theorem reachable : s9.Reachable transition := r9

theorem linear : Linear TamarinDyLean.DFact s9 := linear_of_nodup s9 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s9).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s9 Yahalom_BAN.noninjectiveagreement_A.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s9))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s9 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ Yahalom_BAN.noninjectiveagreement_A := fun h => TamarinDyLean.ev_false (actionAt_iff s9) (by native_decide) (((semantics_iff Yahalom_BAN.noninjectiveagreement_A.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s9 reachable linear restrictions_hold)
end Yahalom_BAN.Replay
