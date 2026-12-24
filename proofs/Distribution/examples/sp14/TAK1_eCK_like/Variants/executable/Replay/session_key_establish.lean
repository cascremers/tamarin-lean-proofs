-- The replay of Tamarin's trace for lemma `session_key_establish` of `examples/sp14/TAK1_eCK_like+executable.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sp14.TAK1_eCK_like.Variants.executable.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sp14.TAK1_eCK_like.Variants.executable.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "executable"
set_option tamarin.namespaceSuffix "_eCK_like_executable"

namespace TAK1_eCK_like_executable.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"C", .pub⟩, .pub "$C")]
def i1 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pmult" [.fresh 0, .pub "P"] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pmult" [.fresh 0, .pub "P"] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 9), (⟨"A", .pub⟩, .pub "$A")]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 14), (⟨"A", .pub⟩, .pub "$B")]
def i5 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 19), (⟨"A", .pub⟩, .pub "$C")]
def i6 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 24), (⟨"A", .pub⟩, .pub "$B"), (⟨"B", .pub⟩, .pub "$A"), (⟨"C", .pub⟩, .pub "$C")]
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pmult" [.fresh 24, .pub "P"] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "pmult" [.fresh 24, .pub "P"] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 33), (⟨"A", .pub⟩, .pub "$C"), (⟨"B", .pub⟩, .pub "$A"), (⟨"C", .pub⟩, .pub "$B")]
def i10 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "pmult" [.fresh 33, .pub "P"] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "pmult" [.fresh 33, .pub "P"] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 0), (⟨"XB", .msg⟩, .app "pmult" [.fresh 24, .pub "P"]), (⟨"XC", .msg⟩, .app "pmult" [.fresh 33, .pub "P"]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"C", .pub⟩, .pub "$C")]
def i13 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [2, 30, 39])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 9), (⟨"eb", .fresh⟩, .fresh 14), (⟨"ec", .fresh⟩, .fresh 19), (⟨"ex", .fresh⟩, .fresh 0), (⟨"XB", .msg⟩, .app "pmult" [.fresh 24, .pub "P"]), (⟨"XC", .msg⟩, .app "pmult" [.fresh 33, .pub "P"]), (⟨"emXBXC", .msg⟩, .app "exp" [.app "em" [.pub "P", .pub "P"], .app "mult" [.fresh 24, .fresh 33]]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"C", .pub⟩, .pub "$C")]
def i14 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [43, 11, 17, 22])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 24), (⟨"XB", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"XC", .msg⟩, .app "pmult" [.fresh 33, .pub "P"]), (⟨"A", .pub⟩, .pub "$B"), (⟨"B", .pub⟩, .pub "$A"), (⟨"C", .pub⟩, .pub "$C")]
def i15 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [26, 6, 41])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 14), (⟨"eb", .fresh⟩, .fresh 9), (⟨"ec", .fresh⟩, .fresh 19), (⟨"ex", .fresh⟩, .fresh 24), (⟨"XB", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"XC", .msg⟩, .app "pmult" [.fresh 33, .pub "P"]), (⟨"emXBXC", .msg⟩, .app "exp" [.app "em" [.pub "P", .pub "P"], .app "mult" [.fresh 0, .fresh 33]]), (⟨"A", .pub⟩, .pub "$B"), (⟨"B", .pub⟩, .pub "$A"), (⟨"C", .pub⟩, .pub "$C")]
def i16 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [47, 16, 12, 22])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 33), (⟨"XB", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"XC", .msg⟩, .app "pmult" [.fresh 24, .pub "P"]), (⟨"A", .pub⟩, .pub "$C"), (⟨"B", .pub⟩, .pub "$A"), (⟨"C", .pub⟩, .pub "$B")]
def i17 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [35, 8, 32])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"ea", .fresh⟩, .fresh 19), (⟨"eb", .fresh⟩, .fresh 9), (⟨"ec", .fresh⟩, .fresh 14), (⟨"ex", .fresh⟩, .fresh 33), (⟨"XB", .msg⟩, .app "pmult" [.fresh 0, .pub "P"]), (⟨"XC", .msg⟩, .app "pmult" [.fresh 24, .pub "P"]), (⟨"emXBXC", .msg⟩, .app "exp" [.app "em" [.pub "P", .pub "P"], .app "mult" [.fresh 0, .fresh 24]]), (⟨"A", .pub⟩, .pub "$C"), (⟨"B", .pub⟩, .pub "$A"), (⟨"C", .pub⟩, .pub "$B")]
def i18 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [51, 21, 12, 17])⟩
def s18 : ExecTrace := runStep transition s17 i18

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig TAK1_eCK_like_executable.Proto1.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.sent 4) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.sent 4) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig TAK1_eCK_like_executable.Register_pk.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig TAK1_eCK_like_executable.Register_pk.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig TAK1_eCK_like_executable.Register_pk.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig TAK1_eCK_like_executable.Proto1.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.sent 28) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.sent 28) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig TAK1_eCK_like_executable.Proto1.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.sent 37) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.sent 37) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig TAK1_eCK_like_executable.Proto2.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig TAK1_eCK_like_executable.Proto3.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig TAK1_eCK_like_executable.Proto2.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig TAK1_eCK_like_executable.Proto3.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig TAK1_eCK_like_executable.Proto2.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig TAK1_eCK_like_executable.Proto3.deep bs18 (by native_decide) (by native_decide))

theorem reachable : s18.Reachable transition := r18

theorem linear : Linear TamarinDyLean.DFact s18 := linear_of_nodup s18 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s18).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s18 TAK1_eCK_like_executable.session_key_establish.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s18))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s18 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : TAK1_eCK_like_executable.session_key_establish := (semantics_iff TAK1_eCK_like_executable.session_key_establish.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s18, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s18) (by native_decide)⟩
end TAK1_eCK_like_executable.Replay
