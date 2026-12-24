-- The replay of Tamarin's trace for lemma `noninjectiveagreementREADER` of `examples/jcs19-xor/LAK06_state_attack-nonInjectiveAgreementReader.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.jcs19_xor.LAK06_state_attack_nonInjectiveAgreementReader.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.jcs19_xor.LAK06_state_attack_nonInjectiveAgreementReader.ReplayModel

set_option tamarin.corpusLemmas true

namespace LAK06_state_attack_niagree_Reader.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 1), (⟨"k", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "zero" [] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 1), (⟨"r0", .fresh⟩, .fresh 9)]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [3])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 1), (⟨"r1", .fresh⟩, .fresh 13), (⟨"k", .msg⟩, .app "h" [.app "h" [.fresh 0]]), (⟨"r0", .msg⟩, .app "zero" [])]
def i4 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [4, 6, 8])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.app "xor" [.fresh 9, .fresh 13], .app "h" [.app "xor" [.app "h" [.app "h" [.fresh 0]], .fresh 13]]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 1), (⟨"r0", .fresh⟩, .fresh 9), (⟨"k", .msg⟩, .app "h" [.app "h" [.fresh 0]]), (⟨"k0", .msg⟩, .app "h" [.fresh 0]), (⟨"r1", .msg⟩, .app "xor" [.fresh 9, .fresh 13])]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [11, 19, 5])⟩
def s6 : ExecTrace := runStep transition s5 i6

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig LAK06_state_attack_niagree_Reader.setup.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "zero" []) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig LAK06_state_attack_niagree_Reader.initiatereader.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig LAK06_state_attack_niagree_Reader.tag1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.app "xor" [.sent 12, .app "fst" [.sent 17]], .app "snd" [.sent 17]]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig LAK06_state_attack_niagree_Reader.acceptreaderNew.deep bs6 (by native_decide) (by native_decide))

theorem reachable : s6.Reachable transition := r6

theorem linear : Linear TamarinDyLean.DFact s6 := linear_of_nodup s6 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s6).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s6 LAK06_state_attack_niagree_Reader.noninjectiveagreementREADER.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s6))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s6 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ LAK06_state_attack_niagree_Reader.noninjectiveagreementREADER := fun h => TamarinDyLean.ev_false (actionAt_iff s6) (by native_decide) (((semantics_iff LAK06_state_attack_niagree_Reader.noninjectiveagreementREADER.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s6 reachable linear restrictions_hold)
end LAK06_state_attack_niagree_Reader.Replay
