-- The replay of Tamarin's trace for lemma `key_agreement_reachable` of `examples/csf26-ac/multiset-UD/dh/UM_three_pass_combined_fixed.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf26_ac.multiset_UD.dh.UM_three_pass_combined_fixed.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf26_ac.multiset_UD.dh.UM_three_pass_combined_fixed.ReplayModel

set_option tamarin.corpusLemmas true

namespace UM_three_pass_combined_fixed.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i1 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "exp" [.pub "g", .fresh 0] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 7), (⟨"A", .pub⟩, .pub "$A")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 12), (⟨"A", .pub⟩, .pub "$B")]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 7), (⟨"eb", .fresh⟩, .fresh 12), (⟨"ey", .fresh⟩, .fresh 17), (⟨"X", .msg⟩, .app "exp" [.pub "g", .fresh 0]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [6, 14, 10])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.app "exp" [.pub "g", .fresh 17], .app "MAC" [.app "first" [.app "h" [.app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 0, .fresh 17]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 7, .fresh 12]], .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "exp" [.pub "g", .fresh 0], .app "pair" [.app "exp" [.pub "g", .fresh 17], .pub "UM3"]]]]]]]], .app "pair" [.pub "I", .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "exp" [.pub "g", .fresh 0], .app "exp" [.pub "g", .fresh 17]]]]]]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 7), (⟨"eb", .fresh⟩, .fresh 12), (⟨"ex", .fresh⟩, .fresh 0), (⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 17]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i7 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [2, 23, 9, 15])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "MAC" [.app "first" [.app "h" [.app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 0, .fresh 17]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 7, .fresh 12]], .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "exp" [.pub "g", .fresh 0], .app "pair" [.app "exp" [.pub "g", .fresh 17], .pub "UM3"]]]]]]]], .app "pair" [.pub "R", .app "pair" [.pub "$B", .app "pair" [.pub "$A", .app "pair" [.app "exp" [.pub "g", .fresh 17], .app "exp" [.pub "g", .fresh 0]]]]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 7), (⟨"eb", .fresh⟩, .fresh 12), (⟨"ey", .fresh⟩, .fresh 17), (⟨"X", .msg⟩, .app "exp" [.pub "g", .fresh 0]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [19, 29, 14, 10])⟩
def s9 : ExecTrace := runStep transition s8 i9

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig UM_three_pass_combined_fixed.I_Activate.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.sent 4) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig UM_three_pass_combined_fixed.Register_key_honest.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig UM_three_pass_combined_fixed.Register_key_honest.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig UM_three_pass_combined_fixed.R_Activate.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.app "fst" [.sent 21], .app "snd" [.sent 21]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig UM_three_pass_combined_fixed.I_Complete.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.sent 27) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig UM_three_pass_combined_fixed.R_Complete.deep bs9 (by native_decide) (by native_decide))

theorem reachable : s9.Reachable transition := r9

theorem linear : Linear TamarinDyLean.DFact s9 := linear_of_nodup s9 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s9).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s9 UM_three_pass_combined_fixed.key_agreement_reachable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s9))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s9 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : UM_three_pass_combined_fixed.key_agreement_reachable := (semantics_iff UM_three_pass_combined_fixed.key_agreement_reachable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s9, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s9) (by native_decide)⟩
end UM_three_pass_combined_fixed.Replay
