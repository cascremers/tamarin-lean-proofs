-- The replay of Tamarin's trace for lemma `Client_Auth_Both_Responds_Or_Both_Revealed` of `examples/regression/trace/issue216.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.issue216.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.issue216.ReplayModel

set_option tamarin.corpusLemmas true

namespace CTA.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 0), (⟨"y", .fresh⟩, .fresh 1), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i1 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"pk", .msg⟩, .app "pk" [.app "plus" [.fresh 0, .fresh 1]]), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i2 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [5])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pk" [.app "plus" [.fresh 0, .fresh 1]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 10), (⟨"pk", .msg⟩, .app "pk" [.app "plus" [.fresh 0, .fresh 1]]), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i4 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [9, 5])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "enc" [.fresh 10, .app "pk" [.app "plus" [.fresh 0, .fresh 1]]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 10), (⟨"pk", .msg⟩, .app "pk" [.app "plus" [.fresh 0, .fresh 1]]), (⟨"y", .msg⟩, .fresh 1), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i6 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [15, 4, 5])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 10), (⟨"pk", .msg⟩, .app "pk" [.app "plus" [.fresh 0, .fresh 1]]), (⟨"y", .msg⟩, .fresh 1), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [17])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 0), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server")]
def i8 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [3])⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.fresh 10 : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"n", .msg⟩, .fresh 10), (⟨"pk", .msg⟩, .app "pk" [.app "plus" [.fresh 0, .fresh 1]]), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i10 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [23, 12, 5])⟩
def s10 : ExecTrace := runStep transition s9 i10

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig CTA.Register.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig CTA.Client_1.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.sent 7) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig CTA.Server_1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 13) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig CTA.Sibling_1.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig CTA.Compromise_Secret_Channel.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig CTA.Reveal_LtkA.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "comb" [.app "pdec" [.sent 13, .sent 21], .sent 19]) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig CTA.Server_2.deep bs10 (by native_decide) (by native_decide))

theorem reachable : s10.Reachable transition := r10

theorem linear : Linear TamarinDyLean.DFact s10 := linear_of_nodup s10 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s10).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s10 CTA.Client_Auth_Both_Responds_Or_Both_Revealed.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s10))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s10 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ CTA.Client_Auth_Both_Responds_Or_Both_Revealed := fun h => TamarinDyLean.ev_false (actionAt_iff s10) (by native_decide) (((semantics_iff CTA.Client_Auth_Both_Responds_Or_Both_Revealed.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s10 reachable linear restrictions_hold)
end CTA.Replay
