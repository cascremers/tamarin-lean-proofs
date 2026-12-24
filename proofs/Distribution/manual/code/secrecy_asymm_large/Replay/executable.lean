-- The replay of Tamarin's trace for lemma `executable` of `manual/code/secrecy-asymm-large.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.manual.code.secrecy_asymm_large.ReplayModel`. Regenerate instead of editing.
import Distribution.manual.code.secrecy_asymm_large.ReplayModel

set_option tamarin.corpusLemmas true

namespace secrecy_template.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 5), (⟨"A", .pub⟩, .pub "$A.1")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 10), (⟨"A", .msg⟩, .pub "$A"), (⟨"B", .msg⟩, .pub "$A.1"), (⟨"ltkA", .msg⟩, .fresh 0), (⟨"pkB", .msg⟩, .app "pk" [.fresh 5])]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2, 8])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 10), (⟨"na", .fresh⟩, .fresh 13), (⟨"A", .msg⟩, .pub "$A"), (⟨"B", .msg⟩, .pub "$A.1"), (⟨"ltkA", .msg⟩, .fresh 0), (⟨"pkB", .msg⟩, .app "pk" [.fresh 5])]
def i4 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [12])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "$A", .fresh 13], .app "pk" [.fresh 5]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 19), (⟨"A", .pub⟩, .pub "$A.2")]
def i6 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 24), (⟨"A", .pub⟩, .pub "$A")]
def i7 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 29), (⟨"A", .msg⟩, .pub "$A"), (⟨"B", .msg⟩, .pub "$A.2"), (⟨"ltkB", .msg⟩, .fresh 19), (⟨"pkA", .msg⟩, .app "pk" [.fresh 24])]
def i8 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [21, 27])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 29), (⟨"A", .msg⟩, .pub "$A"), (⟨"B", .msg⟩, .pub "$A.2"), (⟨"ltkB", .msg⟩, .fresh 19), (⟨"na", .msg⟩, .fresh 13), (⟨"pkA", .msg⟩, .app "pk" [.fresh 24]), (⟨"pkB", .msg⟩, .app "pk" [.fresh 5])]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [31, 18])⟩
def s9 : ExecTrace := runStep transition s8 i9

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig secrecy_template.Register_pk.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig secrecy_template.Register_pk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig secrecy_template.Init_A.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig secrecy_template.A_1_send.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 16) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig secrecy_template.Register_pk.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig secrecy_template.Register_pk.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig secrecy_template.Init_B.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig secrecy_template.B_1_receive.deep bs9 (by native_decide) (by native_decide))

theorem reachable : s9.Reachable transition := r9

theorem linear : Linear TamarinDyLean.DFact s9 := linear_of_nodup s9 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s9).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s9 secrecy_template.executable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s9))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s9 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : secrecy_template.executable := (semantics_iff secrecy_template.executable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s9, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s9) (by native_decide)⟩
end secrecy_template.Replay
