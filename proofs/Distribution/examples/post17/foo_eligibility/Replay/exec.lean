-- The replay of Tamarin's trace for lemma `exec` of `examples/post17/foo_eligibility.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.post17.foo_eligibility.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.post17.foo_eligibility.ReplayModel

set_option tamarin.corpusLemmas true

namespace FOO_Eligibility.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A")]
def i1 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltkV", .fresh⟩, .fresh 5), (⟨"V", .pub⟩, .pub "$V")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"b", .fresh⟩, .fresh 11), (⟨"ltkV", .fresh⟩, .fresh 5), (⟨"r", .fresh⟩, .fresh 10), (⟨"V", .msg⟩, .pub "$V"), (⟨"vote", .pub⟩, .pub "$vote")]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [7])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.app "blind" [.app "commit" [.pub "$vote", .fresh 10], .fresh 11], .app "sign_u" [.app "blind" [.app "commit" [.pub "$vote", .fresh 10], .fresh 11], .fresh 5]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ltkV", .fresh⟩, .fresh 5), (⟨"A", .msg⟩, .pub "$A"), (⟨"V", .msg⟩, .pub "$V"), (⟨"e", .msg⟩, .app "blind" [.app "commit" [.pub "$vote", .fresh 10], .fresh 11])]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [16, 2, 7])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.app "blind" [.app "commit" [.pub "$vote", .fresh 10], .fresh 11], .app "sign_u" [.app "blind" [.app "commit" [.pub "$vote", .fresh 10], .fresh 11], .fresh 0]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"b", .fresh⟩, .fresh 11), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"r", .fresh⟩, .fresh 10), (⟨"A", .msg⟩, .pub "$A"), (⟨"V", .msg⟩, .pub "$V"), (⟨"vote", .msg⟩, .pub "$vote")]
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [20, 13, 2])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "commit" [.pub "$vote", .fresh 10] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "pair" [.app "commit" [.pub "$vote", .fresh 10], .app "sign_u" [.app "commit" [.pub "$vote", .fresh 10], .fresh 0]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 0), (⟨"A", .msg⟩, .pub "$A"), (⟨"x", .msg⟩, .app "commit" [.pub "$vote", .fresh 10])]
def i10 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [27, 2])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"r", .fresh⟩, .fresh 10), (⟨"A", .msg⟩, .pub "$A"), (⟨"V", .msg⟩, .pub "$V"), (⟨"vote", .msg⟩, .pub "$vote")]
def i11 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [25, 22])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.fresh 10 : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$A"), (⟨"r", .msg⟩, .fresh 10), (⟨"x", .msg⟩, .app "commit" [.pub "$vote", .fresh 10])]
def i13 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [34, 29])⟩
def s13 : ExecTrace := runStep transition s12 i13

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig FOO_Eligibility.Register_Admin_pk.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig FOO_Eligibility.Register_Voter_pk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig FOO_Eligibility.V_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.app "fst" [.sent 14], .app "snd" [.sent 14]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig FOO_Eligibility.A_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.app "fst" [.sent 14], .app "snd" [.sent 18]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig FOO_Eligibility.V_2.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "fst" [.sent 23]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "pair" [.app "fst" [.sent 23], .app "snd" [.sent 23]]) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig FOO_Eligibility.C_1.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig FOO_Eligibility.V_3.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.sent 32) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig FOO_Eligibility.C_2.deep bs13 (by native_decide) (by native_decide))

theorem reachable : s13.Reachable transition := r13

theorem linear : Linear TamarinDyLean.DFact s13 := linear_of_nodup s13 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s13).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s13 FOO_Eligibility.exec.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s13))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s13 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : FOO_Eligibility.exec := (semantics_iff FOO_Eligibility.exec.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s13, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s13) (by native_decide)⟩
end FOO_Eligibility.Replay
