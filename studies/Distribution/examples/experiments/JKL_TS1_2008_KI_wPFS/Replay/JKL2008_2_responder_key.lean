-- The replay of Tamarin's trace for lemma `JKL2008_2_responder_key` of `examples/experiments/JKL_TS1_2008-KI_wPFS.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.experiments.JKL_TS1_2008_KI_wPFS.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.experiments.JKL_TS1_2008_KI_wPFS.ReplayModel

set_option tamarin.corpusLemmas true

namespace JKL_TS1_2008.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"lk", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$R")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"lk", .fresh⟩, .fresh 5), (⟨"A", .pub⟩, .pub "$I")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"k", .msg⟩, .fresh 5), (⟨"A", .pub⟩, .pub "$I")]
def i3 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [7])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"lk", .fresh⟩, .fresh 12), (⟨"A", .pub⟩, .pub "$I")]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ekI", .fresh⟩, .fresh 17), (⟨"lkI", .fresh⟩, .fresh 12), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i5 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [14])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.fresh 17 : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ekR", .fresh⟩, .fresh 24), (⟨"lkI", .fresh⟩, .fresh 5), (⟨"lkR", .fresh⟩, .fresh 0), (⟨"X", .msg⟩, .fresh 17), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [23, 2, 8])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"k", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$R")]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [2])⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "h" [.app "pair" [.pub "$I", .app "pair" [.pub "$R", .app "pair" [.fresh 17, .app "pair" [.fresh 24, .app "exp" [.pub "g", .app "mult" [.fresh 5, .fresh 0]]]]]]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig JKL_TS1_2008.generate_ltk.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig JKL_TS1_2008.generate_ltk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig JKL_TS1_2008.Ltk_reveal.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig JKL_TS1_2008.generate_ltk.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig JKL_TS1_2008.Init_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.sent 21) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig JKL_TS1_2008.Resp_1.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig JKL_TS1_2008.Ltk_reveal.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "h" [.app "pair" [.pub "$I", .app "pair" [.pub "$R", .app "pair" [.sent 21, .app "pair" [.sent 28, .app "exp" [.pub "g", .app "mult" [.sent 11, .sent 30]]]]]]]) _ (by native_decide))

theorem reachable : s9.Reachable transition := r9

theorem linear : Linear TamarinDyLean.DFact s9 := linear_of_nodup s9 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s9).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s9 JKL_TS1_2008.JKL2008_2_responder_key.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s9))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s9 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ JKL_TS1_2008.JKL2008_2_responder_key := fun h => TamarinDyLean.ev_false (actionAt_iff s9) (by native_decide) (((semantics_iff JKL_TS1_2008.JKL2008_2_responder_key.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s9 reachable linear restrictions_hold)
end JKL_TS1_2008.Replay
