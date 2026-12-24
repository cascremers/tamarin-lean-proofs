-- The replay of Tamarin's trace for lemma `executability` of `examples/features/auto-sources/spore/Denning-Sacco-SK.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK.ReplayModel

set_option tamarin.corpusLemmas true

namespace Denning_Sacco_SK.Replay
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
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"kxs", .fresh⟩, .fresh 8), (⟨"X", .pub⟩, .pub "$A")]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"kab", .fresh⟩, .fresh 14), (⟨"t", .fresh⟩, .fresh 15), (⟨"kas", .msg⟩, .fresh 8), (⟨"kbs", .msg⟩, .fresh 2), (⟨"x", .msg⟩, .pub "$A"), (⟨"y", .msg⟩, .pub "$B")]
def i6 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [1, 10, 4])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "1", .app "pair" [.pub "$B", .app "pair" [.fresh 14, .app "pair" [.fresh 15, .app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 14, .app "pair" [.pub "$A", .fresh 15]]], .fresh 2]]]]], .fresh 8] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$A"), (⟨"B", .msg⟩, .pub "$B"), (⟨"xkab", .msg⟩, .fresh 14), (⟨"xkas", .msg⟩, .fresh 8), (⟨"xmb", .msg⟩, .app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 14, .app "pair" [.pub "$A", .fresh 15]]], .fresh 2]), (⟨"xt", .msg⟩, .fresh 15)]
def i8 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [6, 10, 20])⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "1", .app "pair" [.pub "$B", .app "pair" [.fresh 14, .app "pair" [.fresh 15, .app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 14, .app "pair" [.pub "$A", .fresh 15]]], .fresh 2]]]]], .fresh 8] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$A"), (⟨"B", .msg⟩, .pub "$B"), (⟨"xkab", .msg⟩, .fresh 14), (⟨"xkas", .msg⟩, .fresh 8), (⟨"xmb", .msg⟩, .app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 14, .app "pair" [.pub "$A", .fresh 15]]], .fresh 2]), (⟨"xt", .msg⟩, .fresh 15)]
def i10 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [12, 10, 24])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 14, .app "pair" [.pub "$A", .fresh 15]]], .fresh 2] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"B", .msg⟩, .pub "$B"), (⟨"yA", .msg⟩, .pub "$A"), (⟨"ykab", .msg⟩, .fresh 14), (⟨"ykbs", .msg⟩, .fresh 2), (⟨"yt", .msg⟩, .fresh 15)]
def i12 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [4, 28])⟩
def s12 : ExecTrace := runStep transition s11 i12

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "$A", .pub "$B"]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Denning_Sacco_SK.Init.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Denning_Sacco_SK.A_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Denning_Sacco_SK.Init.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Denning_Sacco_SK.A_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Denning_Sacco_SK.S_1.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 18) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Denning_Sacco_SK.A_2.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.sent 18) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Denning_Sacco_SK.A_2.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.sent 26) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Denning_Sacco_SK.B_1.deep bs12 (by native_decide) (by native_decide))

theorem reachable : s12.Reachable transition := r12

theorem linear : Linear TamarinDyLean.DFact s12 := linear_of_nodup s12 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s12).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s12 Denning_Sacco_SK.executability.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s12))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s12 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Denning_Sacco_SK.executability := (semantics_iff Denning_Sacco_SK.executability.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s12, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s12) (by native_decide)⟩
end Denning_Sacco_SK.Replay
