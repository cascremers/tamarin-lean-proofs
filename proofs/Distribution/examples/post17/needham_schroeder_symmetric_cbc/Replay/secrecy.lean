-- The replay of Tamarin's trace for lemma `secrecy` of `examples/post17/needham_schroeder_symmetric_cbc.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.post17.needham_schroeder_symmetric_cbc.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.post17.needham_schroeder_symmetric_cbc.ReplayModel

set_option tamarin.corpusLemmas true

namespace nsscbc.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$B")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"na", .fresh⟩, .fresh 3), (⟨"A", .pub⟩, .pub "$A.1"), (⟨"B", .pub⟩, .pub "$B.1")]
def i2 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.fresh 3 : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "$B", .app "pair" [.pub "$A", .fresh 3]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 11), (⟨"A", .pub⟩, .pub "$A")]
def i5 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 14), (⟨"n", .fresh⟩, .fresh 3), (⟨"kas", .msg⟩, .fresh 0), (⟨"kbs", .msg⟩, .fresh 11), (⟨"A", .pub⟩, .pub "$B"), (⟨"B", .pub⟩, .pub "$A")]
def i6 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [10, 2, 13])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "enc" [.app "pair" [.fresh 3, .pub "$A"], .fresh 0] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 3), (⟨"nb", .fresh⟩, .fresh 19), (⟨"kbs", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i8 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [18, 2])⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "enc" [.app "succ" [.fresh 19], .fresh 3] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 3), (⟨"nb", .fresh⟩, .fresh 19), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i10 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [21, 24])⟩
def s10 : ExecTrace := runStep transition s9 i10

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig nsscbc.setup.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig nsscbc.Initiator1Request.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "snd" [.app "snd" [.sent 6]]) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "$B", .app "pair" [.pub "$A", .app "snd" [.app "snd" [.sent 6]]]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig nsscbc.setup.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig nsscbc.Server.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "prefix" [.app "prefix" [.sent 16]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig nsscbc.ResponderKeyConfirm.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "enc" [.app "succ" [.app "dec" [.sent 22, .app "snd" [.app "snd" [.sent 6]]]], .app "snd" [.app "snd" [.sent 6]]]) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig nsscbc.ResponderConfirmed.deep bs10 (by native_decide) (by native_decide))

theorem reachable : s10.Reachable transition := r10

theorem linear : Linear TamarinDyLean.DFact s10 := linear_of_nodup s10 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s10).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s10 nsscbc.secrecy.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s10))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s10 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ nsscbc.secrecy := fun h => TamarinDyLean.ev_false (actionAt_iff s10) (by native_decide) (((semantics_iff nsscbc.secrecy.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s10 reachable linear restrictions_hold)
end nsscbc.Replay
