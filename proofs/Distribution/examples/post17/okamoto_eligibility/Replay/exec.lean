-- The replay of Tamarin's trace for lemma `exec` of `examples/post17/okamoto_eligibility.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.post17.okamoto_eligibility.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.post17.okamoto_eligibility.ReplayModel

set_option tamarin.corpusLemmas true

namespace Okamoto_Eligibilty.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A")]
def i1 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltkV", .fresh⟩, .fresh 5), (⟨"V", .pub⟩, .pub "$V")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"b", .fresh⟩, .fresh 11), (⟨"ltkV", .fresh⟩, .fresh 5), (⟨"r", .fresh⟩, .fresh 10), (⟨"td", .fresh⟩, .fresh 12), (⟨"V", .msg⟩, .pub "$V"), (⟨"vote", .pub⟩, .pub "$vote")]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [7])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.app "blind" [.app "tdcommit" [.pub "$vote", .fresh 10, .fresh 12], .fresh 11], .app "sign_u" [.app "blind" [.app "tdcommit" [.pub "$vote", .fresh 10, .fresh 12], .fresh 11], .fresh 5]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ltkV", .fresh⟩, .fresh 5), (⟨"A", .msg⟩, .pub "$A"), (⟨"V", .msg⟩, .pub "$V"), (⟨"e", .msg⟩, .app "blind" [.app "tdcommit" [.pub "$vote", .fresh 10, .fresh 12], .fresh 11])]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [17, 2, 8])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.app "blind" [.app "tdcommit" [.pub "$vote", .fresh 10, .fresh 12], .fresh 11], .app "sign_u" [.app "blind" [.app "tdcommit" [.pub "$vote", .fresh 10, .fresh 12], .fresh 11], .fresh 0]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"b", .fresh⟩, .fresh 11), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"r", .fresh⟩, .fresh 10), (⟨"td", .fresh⟩, .fresh 12), (⟨"A", .msg⟩, .pub "$A"), (⟨"V", .msg⟩, .pub "$V"), (⟨"vote", .pub⟩, .pub "$vote")]
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [21, 14, 3])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"r", .fresh⟩, .fresh 10), (⟨"x", .msg⟩, .app "tdcommit" [.pub "$vote", .fresh 10, .fresh 12]), (⟨"vote", .pub⟩, .pub "$vote")]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [23])⟩
def s8 : ExecTrace := runStep transition s7 i8

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Okamoto_Eligibilty.Register_Admin_pk.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Okamoto_Eligibilty.Register_Voter_pk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Okamoto_Eligibilty.V_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.app "fst" [.sent 15], .app "snd" [.sent 15]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Okamoto_Eligibilty.A_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.app "fst" [.sent 15], .app "snd" [.sent 19]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Okamoto_Eligibilty.V_2.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Okamoto_Eligibilty.T_1.deep bs8 (by native_decide) (by native_decide))

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear TamarinDyLean.DFact s8 := linear_of_nodup s8 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s8).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s8 Okamoto_Eligibilty.exec.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s8))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s8 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Okamoto_Eligibilty.exec := (semantics_iff Okamoto_Eligibilty.exec.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s8, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s8) (by native_decide)⟩
end Okamoto_Eligibilty.Replay
