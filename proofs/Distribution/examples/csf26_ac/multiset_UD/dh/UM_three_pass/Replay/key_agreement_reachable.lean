-- The replay of Tamarin's trace for lemma `key_agreement_reachable` of `examples/csf26-ac/multiset-UD/dh/UM_three_pass.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf26_ac.multiset_UD.dh.UM_three_pass.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf26_ac.multiset_UD.dh.UM_three_pass.ReplayModel

set_option tamarin.corpusLemmas true

namespace UM_three_pass.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$A")]
def i1 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "exp" [.pub "g", .fresh 0] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 7), (⟨"A", .pub⟩, .pub "$A")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 7), (⟨"eb", .fresh⟩, .fresh 7), (⟨"ey", .fresh⟩, .fresh 12), (⟨"X", .msg⟩, .app "exp" [.pub "g", .fresh 0]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$A")]
def i4 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6, 9, 10])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.app "exp" [.pub "g", .fresh 12], .app "MAC" [.app "first" [.app "h" [.app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 0, .fresh 12]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 7, .fresh 7]], .app "pair" [.pub "$A", .app "pair" [.pub "$A", .app "pair" [.app "exp" [.pub "g", .fresh 0], .app "exp" [.pub "g", .fresh 12]]]]]]]], .app "pair" [.pub "I", .app "pair" [.pub "$A", .app "pair" [.pub "$A", .app "pair" [.app "exp" [.pub "g", .fresh 0], .app "exp" [.pub "g", .fresh 12]]]]]]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 7), (⟨"eb", .fresh⟩, .fresh 7), (⟨"ex", .fresh⟩, .fresh 0), (⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 12]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$A")]
def i6 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [2, 18, 9, 10])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "MAC" [.app "first" [.app "h" [.app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 0, .fresh 12]], .app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 7, .fresh 7]], .app "pair" [.pub "$A", .app "pair" [.pub "$A", .app "pair" [.app "exp" [.pub "g", .fresh 0], .app "exp" [.pub "g", .fresh 12]]]]]]]], .app "pair" [.pub "R", .app "pair" [.pub "$A", .app "pair" [.pub "$A", .app "pair" [.app "exp" [.pub "g", .fresh 12], .app "exp" [.pub "g", .fresh 0]]]]]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 7), (⟨"eb", .fresh⟩, .fresh 7), (⟨"ey", .fresh⟩, .fresh 12), (⟨"X", .msg⟩, .app "exp" [.pub "g", .fresh 0]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$A")]
def i8 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [14, 24, 9, 10])⟩
def s8 : ExecTrace := runStep transition s7 i8

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig UM_three_pass.I_Activate.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.sent 4) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig UM_three_pass.Register_key_honest.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig UM_three_pass.R_Activate.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.app "fst" [.sent 16], .app "snd" [.sent 16]]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig UM_three_pass.I_Complete.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 22) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig UM_three_pass.R_Complete.deep bs8 (by native_decide) (by native_decide))

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear TamarinDyLean.DFact s8 := linear_of_nodup s8 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s8).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s8 UM_three_pass.key_agreement_reachable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s8))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s8 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : UM_three_pass.key_agreement_reachable := (semantics_iff UM_three_pass.key_agreement_reachable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s8, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s8) (by native_decide)⟩
end UM_three_pass.Replay
