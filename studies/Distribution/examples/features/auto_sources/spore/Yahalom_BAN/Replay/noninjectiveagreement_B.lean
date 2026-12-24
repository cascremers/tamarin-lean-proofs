-- The replay of Tamarin's trace for lemma `noninjectiveagreement_B` of `examples/features/auto-sources/spore/Yahalom_BAN.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.spore.Yahalom_BAN.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.spore.Yahalom_BAN.ReplayModel

set_option tamarin.corpusLemmas true

namespace Yahalom_BAN.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .pub "?yna"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 2), (⟨"X", .pub⟩, .pub "$B")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"nb", .fresh⟩, .fresh 5), (⟨"yA", .msg⟩, .pub "$A"), (⟨"yB", .msg⟩, .pub "$B"), (⟨"ykbs", .msg⟩, .fresh 2), (⟨"yna", .msg⟩, .pub "?yna")]
def i3 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [1, 4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 9), (⟨"X", .pub⟩, .pub "$A")]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"na", .fresh⟩, .fresh 12), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .fresh 12] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"nb", .fresh⟩, .fresh 18), (⟨"yA", .msg⟩, .pub "$A"), (⟨"yB", .msg⟩, .pub "$B"), (⟨"ykbs", .msg⟩, .fresh 2), (⟨"yna", .msg⟩, .fresh 12)]
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [17, 4])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "$B", .app "pair" [.fresh 5, .app "senc" [.app "pair" [.pub "1", .app "pair" [.pub "$A", .fresh 12]], .fresh 2]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"kab", .fresh⟩, .fresh 24), (⟨"zA", .msg⟩, .pub "$A"), (⟨"zB", .msg⟩, .pub "$B"), (⟨"zkas", .msg⟩, .fresh 9), (⟨"zkbs", .msg⟩, .fresh 2), (⟨"zna", .msg⟩, .fresh 12), (⟨"znb", .msg⟩, .fresh 5)]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [23, 4, 11])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.fresh 5, .app "pair" [.app "senc" [.app "pair" [.pub "2", .app "pair" [.pub "$B", .app "pair" [.fresh 24, .fresh 12]]], .fresh 9], .pub "?xcfw"]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"na", .msg⟩, .fresh 12), (⟨"xA", .msg⟩, .pub "$A"), (⟨"xB", .msg⟩, .pub "$B"), (⟨"xcfw", .msg⟩, .pub "?xcfw"), (⟨"xkab", .msg⟩, .fresh 24), (⟨"xkas", .msg⟩, .fresh 9), (⟨"xnb", .msg⟩, .fresh 5)]
def i11 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [14, 11, 28])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "pair" [.app "senc" [.app "pair" [.pub "3", .app "pair" [.pub "$A", .app "pair" [.fresh 24, .fresh 5]]], .fresh 2], .app "senc" [.app "pair" [.pub "4", .fresh 5], .fresh 24]] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"nb", .msg⟩, .fresh 5), (⟨"yA", .msg⟩, .pub "$A"), (⟨"yB", .msg⟩, .pub "$B"), (⟨"ykab", .msg⟩, .fresh 24), (⟨"ykbs", .msg⟩, .fresh 2), (⟨"yna", .msg⟩, .pub "?yna")]
def i13 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [7, 4, 32])⟩
def s13 : ExecTrace := runStep transition s12 i13

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "$A", .pub "?yna"]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Yahalom_BAN.Init.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Yahalom_BAN.B_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Yahalom_BAN.Init.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Yahalom_BAN.A_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.pub "$A", .app "snd" [.sent 15]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Yahalom_BAN.B_1.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "$B", .app "pair" [.app "fst" [.app "snd" [.sent 8]], .app "snd" [.app "snd" [.sent 21]]]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Yahalom_BAN.S_1.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.app "fst" [.app "snd" [.sent 8]], .app "pair" [.app "fst" [.app "snd" [.sent 26]], .pub "?xcfw"]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Yahalom_BAN.A_2.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "pair" [.app "snd" [.app "snd" [.sent 26]], .app "snd" [.sent 30]]) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Yahalom_BAN.B_2.deep bs13 (by native_decide) (by native_decide))

theorem reachable : s13.Reachable transition := r13

theorem linear : Linear TamarinDyLean.DFact s13 := linear_of_nodup s13 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s13).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s13 Yahalom_BAN.noninjectiveagreement_B.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s13))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s13 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ Yahalom_BAN.noninjectiveagreement_B := fun h => TamarinDyLean.ev_false (actionAt_iff s13) (by native_decide) (((semantics_iff Yahalom_BAN.noninjectiveagreement_B.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s13 reachable linear restrictions_hold)
end Yahalom_BAN.Replay
