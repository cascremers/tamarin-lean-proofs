-- The replay of Tamarin's trace for lemma `executability` of `examples/features/auto-sources/spore/Yahalom_BAN.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.spore.Yahalom_BAN.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.spore.Yahalom_BAN.ReplayModel

set_option tamarin.corpusLemmas true

namespace Yahalom_BAN.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 0), (⟨"X", .pub⟩, .pub "$B")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"na", .fresh⟩, .fresh 3), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i2 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 7), (⟨"X", .pub⟩, .pub "$A")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .fresh 3] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .fresh 3] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"nb", .fresh⟩, .fresh 14), (⟨"yA", .msg⟩, .pub "$A"), (⟨"yB", .msg⟩, .pub "$B"), (⟨"ykbs", .msg⟩, .fresh 0), (⟨"yna", .msg⟩, .fresh 3)]
def i6 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [11, 2])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"nb", .fresh⟩, .fresh 18), (⟨"yA", .msg⟩, .pub "$A"), (⟨"yB", .msg⟩, .pub "$B"), (⟨"ykbs", .msg⟩, .fresh 0), (⟨"yna", .msg⟩, .fresh 3)]
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [13, 2])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "$B", .app "pair" [.fresh 14, .app "senc" [.app "pair" [.pub "1", .app "pair" [.pub "$A", .fresh 3]], .fresh 0]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"kab", .fresh⟩, .fresh 24), (⟨"zA", .msg⟩, .pub "$A"), (⟨"zB", .msg⟩, .pub "$B"), (⟨"zkas", .msg⟩, .fresh 7), (⟨"zkbs", .msg⟩, .fresh 0), (⟨"zna", .msg⟩, .fresh 3), (⟨"znb", .msg⟩, .fresh 14)]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [23, 2, 9])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.fresh 14, .app "pair" [.app "senc" [.app "pair" [.pub "2", .app "pair" [.pub "$B", .app "pair" [.fresh 24, .fresh 3]]], .fresh 7], .pub "?xcfw"]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"na", .msg⟩, .fresh 3), (⟨"xA", .msg⟩, .pub "$A"), (⟨"xB", .msg⟩, .pub "$B"), (⟨"xcfw", .msg⟩, .pub "?xcfw"), (⟨"xkab", .msg⟩, .fresh 24), (⟨"xkas", .msg⟩, .fresh 7), (⟨"xnb", .msg⟩, .fresh 14)]
def i11 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [5, 9, 28])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "pair" [.app "senc" [.app "pair" [.pub "3", .app "pair" [.pub "$A", .app "pair" [.fresh 24, .fresh 14]]], .fresh 0], .app "senc" [.app "pair" [.pub "4", .fresh 14], .fresh 24]] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"nb", .msg⟩, .fresh 14), (⟨"yA", .msg⟩, .pub "$A"), (⟨"yB", .msg⟩, .pub "$B"), (⟨"ykab", .msg⟩, .fresh 24), (⟨"ykbs", .msg⟩, .fresh 0), (⟨"yna", .msg⟩, .fresh 3)]
def i13 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [16, 2, 32])⟩
def s13 : ExecTrace := runStep transition s12 i13

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Yahalom_BAN.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Yahalom_BAN.A_1.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Yahalom_BAN.Init.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "$A", .app "snd" [.sent 6]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.pub "$A", .app "snd" [.sent 6]]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Yahalom_BAN.B_1.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Yahalom_BAN.B_1.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "$B", .app "pair" [.app "fst" [.app "snd" [.sent 17]], .app "snd" [.app "snd" [.sent 21]]]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Yahalom_BAN.S_1.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.app "fst" [.app "snd" [.sent 17]], .app "pair" [.app "fst" [.app "snd" [.sent 26]], .pub "?xcfw"]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Yahalom_BAN.A_2.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "pair" [.app "snd" [.app "snd" [.sent 26]], .app "snd" [.sent 30]]) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Yahalom_BAN.B_2.deep bs13 (by native_decide) (by native_decide))

theorem reachable : s13.Reachable transition := r13

theorem linear : Linear TamarinDyLean.DFact s13 := linear_of_nodup s13 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s13).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s13 Yahalom_BAN.executability.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s13))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s13 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Yahalom_BAN.executability := (semantics_iff Yahalom_BAN.executability.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s13, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s13) (by native_decide)⟩
end Yahalom_BAN.Replay
