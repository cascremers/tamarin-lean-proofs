-- The replay of Tamarin's trace for lemma `message_authentication` of `manual/code/ChannelExample.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.manual.code.ChannelExample.ReplayModel`. Regenerate instead of editing.
import Distribution.manual.code.ChannelExample.ReplayModel

set_option tamarin.corpusLemmas true

namespace ChannelExample.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 0), (⟨"I", .pub⟩, .pub "$I.1"), (⟨"R", .pub⟩, .pub "$R.1")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "$I", .app "pair" [.pub "$R", .fresh 0]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 0), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig ChannelExample.I_1.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "$I", .app "pair" [.pub "$R", .app "snd" [.app "snd" [.sent 2]]]]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig ChannelExample.R_1.deep bs3 (by native_decide) (by native_decide))

theorem reachable : s3.Reachable transition := r3

theorem linear : Linear TamarinDyLean.DFact s3 := linear_of_nodup s3 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s3).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s3 ChannelExample.message_authentication.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s3))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s3 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ ChannelExample.message_authentication := fun h => TamarinDyLean.ev_false (actionAt_iff s3) (by native_decide) (((semantics_iff ChannelExample.message_authentication.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s3 reachable linear restrictions_hold)
end ChannelExample.Replay
