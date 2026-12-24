-- The replay of Tamarin's trace for lemma `key_agreement_reachable` of `examples/sp14/Scott_EphkRev+executable.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sp14.Scott_EphkRev.Variants.executable.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sp14.Scott_EphkRev.Variants.executable.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "executable"
set_option tamarin.namespaceSuffix "_EphkRev_executable"

namespace Scott_EphkRev_executable.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"msk", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"msk", .fresh⟩, .fresh 0), (⟨"ID", .pub⟩, .pub "$A")]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 5), (⟨"s", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i3 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "exp" [.app "em" [.app "hp" [.pub "$A"], .app "hp" [.pub "$B"]], .app "mult" [.fresh 5, .fresh 0]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"msk", .fresh⟩, .fresh 0), (⟨"ID", .pub⟩, .pub "$B")]
def i5 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [2])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"ey", .fresh⟩, .fresh 14), (⟨"s", .fresh⟩, .fresh 0), (⟨"X", .msg⟩, .app "exp" [.app "em" [.app "hp" [.pub "$A"], .app "hp" [.pub "$B"]], .app "mult" [.fresh 5, .fresh 0]]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i6 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [13, 11])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"msk", .fresh⟩, .fresh 0), (⟨"ID", .pub⟩, .pub "$A")]
def i7 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [2])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 21), (⟨"s", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [20])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"ey", .fresh⟩, .fresh 14)]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [17])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"ey", .fresh⟩, .fresh 21)]
def i10 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [24])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "exp" [.app "em" [.app "hp" [.pub "$A"], .app "hp" [.pub "$B"]], .app "mult" [.fresh 14, .fresh 0]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"ex", .fresh⟩, .fresh 5), (⟨"X", .msg⟩, .app "exp" [.app "em" [.app "hp" [.pub "$A"], .app "hp" [.pub "$B"]], .app "mult" [.fresh 5, .fresh 0]]), (⟨"Y", .msg⟩, .app "exp" [.app "em" [.app "hp" [.pub "$A"], .app "hp" [.pub "$B"]], .app "mult" [.fresh 14, .fresh 0]]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i12 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [7, 31])⟩
def s12 : ExecTrace := runStep transition s11 i12

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Scott_EphkRev_executable.KGC_Setup.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Scott_EphkRev_executable.KGC_request.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Scott_EphkRev_executable.Init_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.sent 9) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Scott_EphkRev_executable.KGC_request.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Scott_EphkRev_executable.Resp_1.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Scott_EphkRev_executable.KGC_request.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Scott_EphkRev_executable.Init_1.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Scott_EphkRev_executable.Reveal_ephmeral_key.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Scott_EphkRev_executable.Reveal_ephmeral_key.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "exp" [.sent 25, .app "mult" [.app "inv" [.sent 29], .sent 27]]) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Scott_EphkRev_executable.Init_2.deep bs12 (by native_decide) (by native_decide))

theorem reachable : s12.Reachable transition := r12

theorem linear : Linear TamarinDyLean.DFact s12 := linear_of_nodup s12 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s12).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s12 Scott_EphkRev_executable.key_agreement_reachable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s12))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s12 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Scott_EphkRev_executable.key_agreement_reachable := (semantics_iff Scott_EphkRev_executable.key_agreement_reachable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s12, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s12) (by native_decide)⟩
end Scott_EphkRev_executable.Replay
