-- The replay of Tamarin's trace for lemma `injectiveagreement_A` of `examples/features/auto-sources/spore/Denning-Sacco-SK-Lowe.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.ReplayModel

set_option tamarin.corpusLemmas true

namespace Denning_Sacco_Lowe_SK.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .pub "$B"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i2 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 5), (⟨"X", .pub⟩, .pub "$A")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 8), (⟨"X", .pub⟩, .pub "$B")]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"kab", .fresh⟩, .fresh 11), (⟨"t", .fresh⟩, .fresh 12), (⟨"kas", .msg⟩, .fresh 5), (⟨"kbs", .msg⟩, .fresh 8), (⟨"x", .msg⟩, .pub "$A"), (⟨"y", .msg⟩, .pub "$B")]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [1, 7, 10])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "1", .app "pair" [.pub "$B", .app "pair" [.fresh 11, .app "pair" [.fresh 12, .app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 11, .app "pair" [.pub "$A", .fresh 12]]], .fresh 8]]]]], .fresh 5] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "1", .app "pair" [.pub "$B", .app "pair" [.fresh 11, .app "pair" [.fresh 12, .app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 11, .app "pair" [.pub "$A", .fresh 12]]], .fresh 8]]]]], .fresh 5] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "1", .app "pair" [.pub "$B", .app "pair" [.fresh 11, .app "pair" [.fresh 12, .app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 11, .app "pair" [.pub "$A", .fresh 12]]], .fresh 8]]]]], .fresh 5] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$A"), (⟨"B", .msg⟩, .pub "$B"), (⟨"xkab", .msg⟩, .fresh 11), (⟨"xkas", .msg⟩, .fresh 5), (⟨"xmb", .msg⟩, .app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 11, .app "pair" [.pub "$A", .fresh 12]]], .fresh 8]), (⟨"xt", .msg⟩, .fresh 12)]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [3, 7, 17])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i10 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$A"), (⟨"B", .msg⟩, .pub "$B"), (⟨"xkab", .msg⟩, .fresh 11), (⟨"xkas", .msg⟩, .fresh 5), (⟨"xmb", .msg⟩, .app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 11, .app "pair" [.pub "$A", .fresh 12]]], .fresh 8]), (⟨"xt", .msg⟩, .fresh 12)]
def i11 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [26, 7, 21])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 11, .app "pair" [.pub "$A", .fresh 12]]], .fresh 8] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"nb", .fresh⟩, .fresh 33), (⟨"B", .msg⟩, .pub "$B"), (⟨"yA", .msg⟩, .pub "$A"), (⟨"ykab", .msg⟩, .fresh 11), (⟨"ykbs", .msg⟩, .fresh 8), (⟨"yt", .msg⟩, .fresh 12)]
def i13 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [10, 32])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "3", .fresh 33], .fresh 11] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def i15 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "3", .fresh 33], .fresh 11] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i16 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$A"), (⟨"B", .msg⟩, .pub "$B"), (⟨"xkab", .msg⟩, .fresh 11), (⟨"xkas", .msg⟩, .fresh 5), (⟨"xmb", .msg⟩, .app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 11, .app "pair" [.pub "$A", .fresh 12]]], .fresh 8]), (⟨"xt", .msg⟩, .fresh 12)]
def i17 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [42, 7, 19])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$A"), (⟨"B", .msg⟩, .pub "$B"), (⟨"xkab", .msg⟩, .fresh 11), (⟨"xnb", .msg⟩, .fresh 33)]
def i18 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [45, 40])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$A"), (⟨"B", .msg⟩, .pub "$B"), (⟨"xkab", .msg⟩, .fresh 11), (⟨"xnb", .msg⟩, .fresh 33)]
def i19 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [23, 38])⟩
def s19 : ExecTrace := runStep transition s18 i19

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "$A", .pub "$B"]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.A_1.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.Init.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.Init.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.S_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.sent 15) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 15) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.sent 15) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.A_2.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.A_1.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.A_2.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.sent 30) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.B_1.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.sent 36) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.sent 36) _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.A_1.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.A_2.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.A_3.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig Denning_Sacco_Lowe_SK.A_3.deep bs19 (by native_decide) (by native_decide))

theorem reachable : s19.Reachable transition := r19

theorem linear : Linear TamarinDyLean.DFact s19 := linear_of_nodup s19 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s19).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s19 Denning_Sacco_Lowe_SK.injectiveagreement_A.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s19))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s19 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ Denning_Sacco_Lowe_SK.injectiveagreement_A := fun h => TamarinDyLean.ev_false (actionAt_iff s19) (by native_decide) (((semantics_iff Denning_Sacco_Lowe_SK.injectiveagreement_A.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s19 reachable linear restrictions_hold)
end Denning_Sacco_Lowe_SK.Replay
