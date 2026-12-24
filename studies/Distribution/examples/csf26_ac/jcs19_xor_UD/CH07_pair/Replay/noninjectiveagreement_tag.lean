-- The replay of Tamarin's trace for lemma `noninjectiveagreement_tag` of `examples/csf26-ac/jcs19-xor-UD/CH07_pair.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf26_ac.jcs19_xor_UD.CH07_pair.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf26_ac.jcs19_xor_UD.CH07_pair.ReplayModel

set_option tamarin.corpusLemmas true

namespace CH07.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "?r1" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 3), (⟨"k", .fresh⟩, .fresh 2)]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 3), (⟨"k", .fresh⟩, .fresh 2), (⟨"r2", .fresh⟩, .fresh 7), (⟨"r1", .msg⟩, .pub "?r1")]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [1, 6])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"r1", .fresh⟩, .fresh 11)]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.app "xorr" [.fresh 11, .app "xorr" [.fresh 7, .pub "?r1"]], .app "lh" [.app "xorr" [.app "h" [.app "xorr" [.fresh 2, .app "xorr" [.fresh 7, .pub "?r1"]]], .app "rot" [.fresh 3, .app "h" [.app "xorr" [.fresh 2, .app "xorr" [.fresh 7, .pub "?r1"]]]]]]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 3), (⟨"k", .fresh⟩, .fresh 2), (⟨"r1", .fresh⟩, .fresh 11), (⟨"hash", .msg⟩, .app "h" [.app "xorr" [.fresh 2, .app "xorr" [.fresh 7, .pub "?r1"]]]), (⟨"r2", .msg⟩, .app "xorr" [.fresh 11, .app "xorr" [.fresh 7, .pub "?r1"]])]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [13, 5, 16])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "rh" [.app "xorr" [.app "h" [.app "xorr" [.fresh 2, .app "xorr" [.fresh 7, .pub "?r1"]]], .app "rot" [.fresh 3, .app "h" [.app "xorr" [.fresh 2, .app "xorr" [.fresh 7, .pub "?r1"]]]]]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 3), (⟨"k", .fresh⟩, .fresh 2), (⟨"r2", .fresh⟩, .fresh 7), (⟨"hash", .msg⟩, .app "h" [.app "xorr" [.fresh 2, .app "xorr" [.fresh 7, .pub "?r1"]]]), (⟨"r1", .msg⟩, .pub "?r1")]
def i8 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [20, 6, 9])⟩
def s8 : ExecTrace := runStep transition s7 i8

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?r1") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig CH07.Setup.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig CH07.tag1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig CH07.reader1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.app "xorr" [.app "fst" [.sent 10], .app "xorr" [.pub "?r1", .sent 14]], .app "snd" [.sent 10]]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig CH07.reader2.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 18) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig CH07.tag2.deep bs8 (by native_decide) (by native_decide))

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear TamarinDyLean.DFact s8 := linear_of_nodup s8 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s8).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s8 CH07.noninjectiveagreement_tag.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s8))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s8 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ CH07.noninjectiveagreement_tag := fun h => TamarinDyLean.ev_false (actionAt_iff s8) (by native_decide) (((semantics_iff CH07.noninjectiveagreement_tag.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s8 reachable linear restrictions_hold)
end CH07.Replay
