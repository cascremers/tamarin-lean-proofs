-- The replay of Tamarin's trace for lemma `only_ok` of `examples/regression/trace/soundness-sapic-channel-embedded.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.soundness_sapic_channel_embedded.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.soundness_sapic_channel_embedded.ReplayModel

set_option tamarin.corpusLemmas true

namespace SoundnessSapicChannelEmbedded.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := []
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"c.1", .msg⟩, .fresh 2)]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"c.1", .msg⟩, .fresh 2)]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.fresh 2, .pub "?y"] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"c.1", .msg⟩, .fresh 2)]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [6])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"c.1", .msg⟩, .fresh 2), (⟨"x.2", .msg⟩, .pub "?y")]
def i6 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [12, 9])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"c.1", .msg⟩, .fresh 2), (⟨"y.1", .msg⟩, .pub "?y")]
def i7 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [14])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"c.1", .msg⟩, .fresh 2), (⟨"y.1", .msg⟩, .pub "?y")]
def i8 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [16])⟩
def s8 : ExecTrace := runStep transition s7 i8

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig SoundnessSapicChannelEmbedded.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig SoundnessSapicChannelEmbedded.newc_0_.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig SoundnessSapicChannelEmbedded.Outc_0_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.sent 7, .pub "?y"]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig SoundnessSapicChannelEmbedded.p_0_11.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig SoundnessSapicChannelEmbedded.incy_2_112.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig SoundnessSapicChannelEmbedded.incy_1_112.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig SoundnessSapicChannelEmbedded.eventRecvy_0_1121.deep bs8 (by native_decide) (by native_decide))

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear TamarinDyLean.DFact s8 := linear_of_nodup s8 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s8).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s8 SoundnessSapicChannelEmbedded.only_ok.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s8))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s8 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ SoundnessSapicChannelEmbedded.only_ok := fun h => TamarinDyLean.ev_false (actionAt_iff s8) (by native_decide) (((semantics_iff SoundnessSapicChannelEmbedded.only_ok.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s8 reachable linear restrictions_hold)
end SoundnessSapicChannelEmbedded.Replay
