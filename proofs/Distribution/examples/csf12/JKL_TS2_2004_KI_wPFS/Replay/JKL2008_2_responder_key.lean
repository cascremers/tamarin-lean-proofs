-- The replay of Tamarin's trace for lemma `JKL2008_2_responder_key` of `examples/csf12/JKL_TS2_2004_KI_wPFS.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf12.JKL_TS2_2004_KI_wPFS.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf12.JKL_TS2_2004_KI_wPFS.ReplayModel

set_option tamarin.corpusLemmas true

namespace JKL_TS2_2004_KI_wPFS.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"lk", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$R")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"lk", .fresh⟩, .fresh 5), (⟨"A", .pub⟩, .pub "$I")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ekI", .fresh⟩, .fresh 10), (⟨"lkI", .fresh⟩, .fresh 0), (⟨"I", .pub⟩, .pub "$R"), (⟨"R", .pub⟩, .pub "$I")]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "exp" [.pub "g", .fresh 10] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ekR", .fresh⟩, .fresh 17), (⟨"lkI", .fresh⟩, .fresh 5), (⟨"lkR", .fresh⟩, .fresh 0), (⟨"X", .msg⟩, .app "exp" [.pub "g", .fresh 10]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [16, 2, 8])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "exp" [.pub "g", .fresh 17] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ekI", .fresh⟩, .fresh 10), (⟨"lkI", .fresh⟩, .fresh 0), (⟨"lkR", .fresh⟩, .fresh 5), (⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 17]), (⟨"hkI", .msg⟩, .app "exp" [.pub "g", .fresh 10]), (⟨"I", .pub⟩, .pub "$R"), (⟨"R", .pub⟩, .pub "$I")]
def i7 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [12, 23, 8])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"tid", .fresh⟩, .fresh 10), (⟨"k", .msg⟩, .app "h" [.app "pair" [.app "exp" [.pub "g", .fresh 10], .app "pair" [.app "exp" [.pub "g", .fresh 17], .app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 17, .fresh 10]], .app "exp" [.pub "g", .app "mult" [.fresh 0, .fresh 5]]]]]])]
def i8 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [25])⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "h" [.app "pair" [.app "exp" [.pub "g", .fresh 10], .app "pair" [.app "exp" [.pub "g", .fresh 17], .app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 17, .fresh 10]], .app "exp" [.pub "g", .app "mult" [.fresh 0, .fresh 5]]]]]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig JKL_TS2_2004_KI_wPFS.generate_ltk.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig JKL_TS2_2004_KI_wPFS.generate_ltk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig JKL_TS2_2004_KI_wPFS.Init_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.sent 14) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig JKL_TS2_2004_KI_wPFS.Resp_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.sent 21) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig JKL_TS2_2004_KI_wPFS.Init_2.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig JKL_TS2_2004_KI_wPFS.Sessk_reveal.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.sent 27) _ (by native_decide))

theorem reachable : s9.Reachable transition := r9

theorem linear : Linear TamarinDyLean.DFact s9 := linear_of_nodup s9 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s9).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s9 JKL_TS2_2004_KI_wPFS.JKL2008_2_responder_key.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s9))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s9 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ JKL_TS2_2004_KI_wPFS.JKL2008_2_responder_key := fun h => TamarinDyLean.ev_false (actionAt_iff s9) (by native_decide) (((semantics_iff JKL_TS2_2004_KI_wPFS.JKL2008_2_responder_key.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s9 reachable linear restrictions_hold)
end JKL_TS2_2004_KI_wPFS.Replay
