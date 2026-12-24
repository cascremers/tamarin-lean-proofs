-- The replay of Tamarin's trace for lemma `message_authentication` of `manual/code/ChannelExample_conf.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.manual.code.ChannelExample_conf.ReplayModel`. Regenerate instead of editing.
import Distribution.manual.code.ChannelExample_conf.ReplayModel

set_option tamarin.corpusLemmas true

namespace ChannelExample_conf.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "$I" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 2), (⟨"I", .pub⟩, .pub "$A"), (⟨"R", .pub⟩, .pub "$R")]
def i2 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .fresh 2), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$R")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .fresh 2), (⟨"A", .pub⟩, .pub "$I"), (⟨"B", .pub⟩, .pub "$R")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6, 1])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 2), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [8])⟩
def s5 : ExecTrace := runStep transition s4 i5

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "$I") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig ChannelExample_conf.I_1.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig ChannelExample_conf.ChanOut_C.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig ChannelExample_conf.ChanIn_C.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig ChannelExample_conf.R_1.deep bs5 (by native_decide) (by native_decide))

theorem reachable : s5.Reachable transition := r5

theorem linear : Linear TamarinDyLean.DFact s5 := linear_of_nodup s5 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s5).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s5 ChannelExample_conf.message_authentication.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s5))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s5 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ ChannelExample_conf.message_authentication := fun h => TamarinDyLean.ev_false (actionAt_iff s5) (by native_decide) (((semantics_iff ChannelExample_conf.message_authentication.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s5 reachable linear restrictions_hold)
end ChannelExample_conf.Replay
