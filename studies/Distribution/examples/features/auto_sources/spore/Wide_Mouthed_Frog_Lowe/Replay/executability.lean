-- The replay of Tamarin's trace for lemma `executability` of `examples/features/auto-sources/spore/Wide_Mouthed_Frog_Lowe.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.ReplayModel

set_option tamarin.corpusLemmas true

namespace WmFrogLowe.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 0), (⟨"X", .pub⟩, .pub "$B")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 3), (⟨"X", .pub⟩, .pub "$A")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"kab", .fresh⟩, .fresh 7), (⟨"kas", .fresh⟩, .fresh 3), (⟨"ta", .fresh⟩, .fresh 6), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [5])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 11), (⟨"X", .pub⟩, .pub "$B")]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 14), (⟨"X", .pub⟩, .pub "$B")]
def i5 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .app "senc" [.app "pair" [.pub "1", .app "pair" [.fresh 6, .app "pair" [.pub "$B", .fresh 7]]], .fresh 3]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .app "senc" [.app "pair" [.pub "1", .app "pair" [.fresh 6, .app "pair" [.pub "$B", .fresh 7]]], .fresh 3]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .app "senc" [.app "pair" [.pub "1", .app "pair" [.fresh 6, .app "pair" [.pub "$B", .fresh 7]]], .fresh 3]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"kas", .fresh⟩, .fresh 3), (⟨"kbs", .fresh⟩, .fresh 14), (⟨"ts", .fresh⟩, .fresh 23), (⟨"a", .msg⟩, .pub "$A"), (⟨"b", .msg⟩, .pub "$B"), (⟨"kab", .msg⟩, .fresh 7), (⟨"ta", .msg⟩, .fresh 6)]
def i9 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [22, 5, 16])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"kas", .fresh⟩, .fresh 3), (⟨"kbs", .fresh⟩, .fresh 11), (⟨"ts", .fresh⟩, .fresh 26), (⟨"a", .msg⟩, .pub "$A"), (⟨"b", .msg⟩, .pub "$B"), (⟨"kab", .msg⟩, .fresh 7), (⟨"ta", .msg⟩, .fresh 6)]
def i10 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [18, 5, 13])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 26, .app "pair" [.pub "$A", .fresh 7]]], .fresh 11] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"kbs", .fresh⟩, .fresh 11), (⟨"nb", .fresh⟩, .fresh 31), (⟨"a", .msg⟩, .pub "$A"), (⟨"kab", .msg⟩, .fresh 7), (⟨"ts", .msg⟩, .fresh 26), (⟨"B", .pub⟩, .pub "$B")]
def i12 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [30, 13])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"kas", .fresh⟩, .fresh 3), (⟨"kbs", .fresh⟩, .fresh 0), (⟨"ts", .fresh⟩, .fresh 35), (⟨"a", .msg⟩, .pub "$A"), (⟨"b", .msg⟩, .pub "$B"), (⟨"kab", .msg⟩, .fresh 7), (⟨"ta", .msg⟩, .fresh 6)]
def i13 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [20, 5, 2])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 35, .app "pair" [.pub "$A", .fresh 7]]], .fresh 0] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"kbs", .fresh⟩, .fresh 0), (⟨"nb", .fresh⟩, .fresh 40), (⟨"a", .msg⟩, .pub "$A"), (⟨"kab", .msg⟩, .fresh 7), (⟨"ts", .msg⟩, .fresh 35), (⟨"B", .pub⟩, .pub "$B")]
def i15 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [39, 2])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "3", .fresh 40], .fresh 7] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"kab", .fresh⟩, .fresh 7), (⟨"kas", .fresh⟩, .fresh 3), (⟨"ta", .fresh⟩, .fresh 6), (⟨"nb", .msg⟩, .fresh 40), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i17 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [5, 9, 45])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "4", .app "succ" [.fresh 40]], .fresh 7] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"kbs", .fresh⟩, .fresh 0), (⟨"nb", .fresh⟩, .fresh 40), (⟨"a", .msg⟩, .pub "$A"), (⟨"kab", .msg⟩, .fresh 7), (⟨"B", .pub⟩, .pub "$B")]
def i19 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [42, 49, 2])⟩
def s19 : ExecTrace := runStep transition s18 i19

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig WmFrogLowe.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig WmFrogLowe.Init.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig WmFrogLowe.A_to_S.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig WmFrogLowe.Init.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig WmFrogLowe.Init.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.pub "$A", .app "snd" [.sent 10]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.pub "$A", .app "snd" [.sent 10]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "$A", .app "snd" [.sent 10]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig WmFrogLowe.S_to_B.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig WmFrogLowe.S_to_B.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.sent 28) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig WmFrogLowe.B_to_A.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig WmFrogLowe.S_to_B.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.sent 37) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig WmFrogLowe.B_to_A.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.sent 43) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig WmFrogLowe.A_to_B.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.sent 47) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig WmFrogLowe.B_from_A.deep bs19 (by native_decide) (by native_decide))

theorem reachable : s19.Reachable transition := r19

theorem linear : Linear TamarinDyLean.DFact s19 := linear_of_nodup s19 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s19).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s19 WmFrogLowe.executability.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s19))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s19 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : WmFrogLowe.executability := (semantics_iff WmFrogLowe.executability.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s19, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s19) (by native_decide)⟩
end WmFrogLowe.Replay
