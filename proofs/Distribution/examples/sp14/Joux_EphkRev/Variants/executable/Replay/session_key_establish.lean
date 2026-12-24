-- The replay of Tamarin's trace for lemma `session_key_establish` of `examples/sp14/Joux_EphkRev+executable.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sp14.Joux_EphkRev.Variants.executable.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sp14.Joux_EphkRev.Variants.executable.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "executable"
set_option tamarin.namespaceSuffix "_executable"

namespace Joux_EphkRev_executable.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ekA", .fresh⟩, .fresh 5), (⟨"ltkA", .msg⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"C", .pub⟩, .pub "$C")]
def i2 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 10), (⟨"A", .pub⟩, .pub "$B")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 15), (⟨"A", .pub⟩, .pub "$C")]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ekA", .fresh⟩, .fresh 20), (⟨"ltkA", .msg⟩, .fresh 10), (⟨"A", .pub⟩, .pub "$B"), (⟨"B", .pub⟩, .pub "$A"), (⟨"C", .pub⟩, .pub "$C")]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [12])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"ekA", .fresh⟩, .fresh 25), (⟨"ltkA", .msg⟩, .fresh 15), (⟨"A", .pub⟩, .pub "$C"), (⟨"B", .pub⟩, .pub "$A"), (⟨"C", .pub⟩, .pub "$B")]
def i6 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [17])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pair" [.app "pmult" [.fresh 25, .pub "P"], .app "sign" [.app "pair" [.pub "$C", .app "pair" [.app "union" [.pub "$A", .pub "$B"], .app "pmult" [.fresh 25, .pub "P"]]], .fresh 15]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.app "pmult" [.fresh 25, .pub "P"], .app "sign" [.app "pair" [.pub "$C", .app "pair" [.app "union" [.pub "$A", .pub "$B"], .app "pmult" [.fresh 25, .pub "P"]]], .fresh 15]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "pair" [.app "pmult" [.fresh 5, .pub "P"], .app "sign" [.app "pair" [.pub "$A", .app "pair" [.app "union" [.pub "$B", .pub "$C"], .app "pmult" [.fresh 5, .pub "P"]]], .fresh 0]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"ekA", .fresh⟩, .fresh 20), (⟨"XB", .msg⟩, .app "pmult" [.fresh 5, .pub "P"]), (⟨"XC", .msg⟩, .app "pmult" [.fresh 25, .pub "P"]), (⟨"ltkB", .msg⟩, .fresh 0), (⟨"ltkC", .msg⟩, .fresh 15), (⟨"A", .pub⟩, .pub "$B"), (⟨"B", .pub⟩, .pub "$A"), (⟨"C", .pub⟩, .pub "$C")]
def i10 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [22, 3, 18, 35, 33])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "pair" [.app "pmult" [.fresh 5, .pub "P"], .app "sign" [.app "pair" [.pub "$A", .app "pair" [.app "union" [.pub "$B", .pub "$C"], .app "pmult" [.fresh 5, .pub "P"]]], .fresh 0]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "pair" [.app "pmult" [.fresh 20, .pub "P"], .app "sign" [.app "pair" [.pub "$B", .app "pair" [.app "union" [.pub "$A", .pub "$C"], .app "pmult" [.fresh 20, .pub "P"]]], .fresh 10]] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"ekA", .fresh⟩, .fresh 5), (⟨"XB", .msg⟩, .app "pmult" [.fresh 20, .pub "P"]), (⟨"XC", .msg⟩, .app "pmult" [.fresh 25, .pub "P"]), (⟨"ltkB", .msg⟩, .fresh 10), (⟨"ltkC", .msg⟩, .fresh 15), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"C", .pub⟩, .pub "$C")]
def i13 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [7, 13, 18, 40, 31])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "pair" [.app "pmult" [.fresh 20, .pub "P"], .app "sign" [.app "pair" [.pub "$B", .app "pair" [.app "union" [.pub "$A", .pub "$C"], .app "pmult" [.fresh 20, .pub "P"]]], .fresh 10]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"ekA", .fresh⟩, .fresh 25), (⟨"XB", .msg⟩, .app "pmult" [.fresh 5, .pub "P"]), (⟨"XC", .msg⟩, .app "pmult" [.fresh 20, .pub "P"]), (⟨"ltkB", .msg⟩, .fresh 0), (⟨"ltkC", .msg⟩, .fresh 10), (⟨"A", .pub⟩, .pub "$C"), (⟨"B", .pub⟩, .pub "$A"), (⟨"C", .pub⟩, .pub "$B")]
def i15 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [27, 3, 13, 38, 43])⟩
def s15 : ExecTrace := runStep transition s14 i15

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Joux_EphkRev_executable.Register_pk.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Joux_EphkRev_executable.Proto1.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Joux_EphkRev_executable.Register_pk.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Joux_EphkRev_executable.Register_pk.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Joux_EphkRev_executable.Proto1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Joux_EphkRev_executable.Proto1.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.app "fst" [.sent 29], .app "snd" [.sent 29]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.app "fst" [.sent 29], .app "snd" [.sent 29]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "pair" [.app "fst" [.sent 9], .app "snd" [.sent 9]]) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Joux_EphkRev_executable.Proto2.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "pair" [.app "fst" [.sent 9], .app "snd" [.sent 9]]) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "pair" [.app "fst" [.sent 24], .app "snd" [.sent 24]]) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Joux_EphkRev_executable.Proto2.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "pair" [.app "fst" [.sent 24], .app "snd" [.sent 24]]) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig Joux_EphkRev_executable.Proto2.deep bs15 (by native_decide) (by native_decide))

theorem reachable : s15.Reachable transition := r15

theorem linear : Linear TamarinDyLean.DFact s15 := linear_of_nodup s15 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s15).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s15 Joux_EphkRev_executable.session_key_establish.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s15))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s15 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Joux_EphkRev_executable.session_key_establish := (semantics_iff Joux_EphkRev_executable.session_key_establish.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s15, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s15) (by native_decide)⟩
end Joux_EphkRev_executable.Replay
