-- The replay of Tamarin's trace for lemma `executability` of `examples/features/auto-sources/spore/Denning-Sacco-SK-Lowe.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.ReplayModel

set_option tamarin.corpusLemmas true

namespace Denning_Sacco_Lowe_SK.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .pub "$B"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 2), (⟨"X", .pub⟩, .pub "$B")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i3 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 11), (⟨"X", .pub⟩, .pub "$A")]
def i5 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"kab", .fresh⟩, .fresh 17), (⟨"t", .fresh⟩, .fresh 18), (⟨"kas", .msg⟩, .fresh 11), (⟨"kbs", .msg⟩, .fresh 2), (⟨"x", .msg⟩, .pub "$A"), (⟨"y", .msg⟩, .pub "$B")]
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [1, 13, 4])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "1", .app "pair" [.pub "$B", .app "pair" [.fresh 17, .app "pair" [.fresh 18, .app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 17, .app "pair" [.pub "$A", .fresh 18]]], .fresh 2]]]]], .fresh 11] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "1", .app "pair" [.pub "$B", .app "pair" [.fresh 17, .app "pair" [.fresh 18, .app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 17, .app "pair" [.pub "$A", .fresh 18]]], .fresh 2]]]]], .fresh 11] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "1", .app "pair" [.pub "$B", .app "pair" [.fresh 17, .app "pair" [.fresh 18, .app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 17, .app "pair" [.pub "$A", .fresh 18]]], .fresh 2]]]]], .fresh 11] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$A"), (⟨"B", .msg⟩, .pub "$B"), (⟨"xkab", .msg⟩, .fresh 17), (⟨"xkas", .msg⟩, .fresh 11), (⟨"xmb", .msg⟩, .app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 17, .app "pair" [.pub "$A", .fresh 18]]], .fresh 2]), (⟨"xt", .msg⟩, .fresh 18)]
def i11 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [9, 13, 25])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$A"), (⟨"B", .msg⟩, .pub "$B"), (⟨"xkab", .msg⟩, .fresh 17), (⟨"xkas", .msg⟩, .fresh 11), (⟨"xmb", .msg⟩, .app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 17, .app "pair" [.pub "$A", .fresh 18]]], .fresh 2]), (⟨"xt", .msg⟩, .fresh 18)]
def i12 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [15, 13, 27])⟩
def s12 : ExecTrace := runStep transition s11 i12
def i13 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 17, .app "pair" [.pub "$A", .fresh 18]]], .fresh 2] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"nb", .fresh⟩, .fresh 36), (⟨"B", .msg⟩, .pub "$B"), (⟨"yA", .msg⟩, .pub "$A"), (⟨"ykab", .msg⟩, .fresh 17), (⟨"ykbs", .msg⟩, .fresh 2), (⟨"yt", .msg⟩, .fresh 18)]
def i14 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [4, 35])⟩
def s14 : ExecTrace := runStep transition s13 i14
def i15 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "3", .fresh 36], .fresh 17] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$A"), (⟨"B", .msg⟩, .pub "$B"), (⟨"xkab", .msg⟩, .fresh 17), (⟨"xnb", .msg⟩, .fresh 36)]
def i16 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [29, 41])⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "3", .fresh 36], .fresh 17] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$A"), (⟨"B", .msg⟩, .pub "$B"), (⟨"xkab", .msg⟩, .fresh 17), (⟨"xkas", .msg⟩, .fresh 11), (⟨"xmb", .msg⟩, .app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 17, .app "pair" [.pub "$A", .fresh 18]]], .fresh 2]), (⟨"xt", .msg⟩, .fresh 18)]
def i18 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [6, 13, 23])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$A"), (⟨"B", .msg⟩, .pub "$B"), (⟨"xkab", .msg⟩, .fresh 17), (⟨"xnb", .msg⟩, .fresh 36)]
def i19 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [47, 45])⟩
def s19 : ExecTrace := runStep transition s18 i19
def i20 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "4", .app "h" [.fresh 36]], .fresh 17] : GTerm).eval sig⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"nb", .fresh⟩, .fresh 36), (⟨"A", .msg⟩, .pub "$A"), (⟨"B", .msg⟩, .pub "$B"), (⟨"ykab", .msg⟩, .fresh 17)]
def i21 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [38, 52])⟩
def s21 : ExecTrace := runStep transition s20 i21

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "$A", .pub "$B"]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.Init.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.A_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.A_1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.Init.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.A_1.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.S_1.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.sent 21) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.sent 21) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.sent 21) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.A_2.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.A_2.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.sent 33) _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.B_1.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.sent 39) _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.A_3.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.sent 39) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.A_2.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.A_3.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (Deriv.sound sig s19 (.sent 50) _ (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.B_2.deep bs21 (by native_decide) (by native_decide))

theorem reachable : s21.Reachable transition := r21

theorem linear : Linear TamarinDyLean.DFact s21 := linear_of_nodup s21 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s21).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s21 Denning_Sacco_Lowe_SK.executability.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s21))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s21 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Denning_Sacco_Lowe_SK.executability := (semantics_iff Denning_Sacco_Lowe_SK.executability.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s21, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s21) (by native_decide)⟩
end Denning_Sacco_Lowe_SK.Replay
