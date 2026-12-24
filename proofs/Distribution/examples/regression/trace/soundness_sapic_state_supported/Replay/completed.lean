-- The replay of Tamarin's trace for lemma `completed` of `examples/regression/trace/soundness-sapic-state-supported.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.soundness_sapic_state_supported.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.soundness_sapic_state_supported.ReplayModel

set_option tamarin.corpusLemmas true

namespace SoundnessSapicStateSupported.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := []
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"s.1", .msg⟩, .fresh 2)]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel", .msg⟩, .fresh 5), (⟨"s.1", .msg⟩, .fresh 2)]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel", .msg⟩, .fresh 5), (⟨"s.1", .msg⟩, .fresh 2)]
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [7])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel", .msg⟩, .fresh 5), (⟨"other.1", .msg⟩, .fresh 11), (⟨"s.1", .msg⟩, .fresh 2)]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel", .msg⟩, .fresh 5), (⟨"StateChannel.1", .msg⟩, .fresh 14), (⟨"other.1", .msg⟩, .fresh 11), (⟨"s.1", .msg⟩, .fresh 2)]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [13])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel", .msg⟩, .fresh 5), (⟨"StateChannel.1", .msg⟩, .fresh 14), (⟨"other.1", .msg⟩, .fresh 11), (⟨"s.1", .msg⟩, .fresh 2)]
def i7 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [16])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel", .msg⟩, .fresh 5), (⟨"StateChannel.1", .msg⟩, .fresh 14), (⟨"other.1", .msg⟩, .fresh 11), (⟨"s.1", .msg⟩, .fresh 2)]
def i8 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [18])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel", .msg⟩, .fresh 5), (⟨"StateChannel.1", .msg⟩, .fresh 14), (⟨"other.1", .msg⟩, .fresh 11), (⟨"s.1", .msg⟩, .fresh 2)]
def i9 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [20])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel", .msg⟩, .fresh 5), (⟨"StateChannel.1", .msg⟩, .fresh 14), (⟨"lock", .msg⟩, .fresh 23), (⟨"other.1", .msg⟩, .fresh 11), (⟨"s.1", .msg⟩, .fresh 2), (⟨"v.1", .msg⟩, .pub "0")]
def i10 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [22, 10])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel", .msg⟩, .fresh 5), (⟨"StateChannel.1", .msg⟩, .fresh 14), (⟨"lock", .msg⟩, .fresh 23), (⟨"other.1", .msg⟩, .fresh 11), (⟨"s.1", .msg⟩, .fresh 2), (⟨"v.1", .msg⟩, .pub "0")]
def i11 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [25])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel", .msg⟩, .fresh 5), (⟨"StateChannel.1", .msg⟩, .fresh 14), (⟨"lock", .msg⟩, .fresh 23), (⟨"other.1", .msg⟩, .fresh 11), (⟨"s.1", .msg⟩, .fresh 2), (⟨"v.1", .msg⟩, .pub "0")]
def i12 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [28, 26])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel", .msg⟩, .fresh 5), (⟨"StateChannel.1", .msg⟩, .fresh 14), (⟨"lock", .msg⟩, .fresh 23), (⟨"other.1", .msg⟩, .fresh 11), (⟨"s.1", .msg⟩, .fresh 2), (⟨"v.1", .msg⟩, .pub "0")]
def i13 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [30])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel", .msg⟩, .fresh 5), (⟨"StateChannel.1", .msg⟩, .fresh 14), (⟨"lock", .msg⟩, .fresh 23), (⟨"other.1", .msg⟩, .fresh 11), (⟨"s.1", .msg⟩, .fresh 2), (⟨"v.1", .msg⟩, .pub "0")]
def i14 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [33])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel", .msg⟩, .fresh 5), (⟨"StateChannel.1", .msg⟩, .fresh 14), (⟨"lock", .msg⟩, .fresh 23), (⟨"lock.1", .msg⟩, .fresh 36), (⟨"other.1", .msg⟩, .fresh 11), (⟨"s.1", .msg⟩, .fresh 2), (⟨"v.1", .msg⟩, .pub "0"), (⟨"w.1", .msg⟩, .pub "1")]
def i15 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [35, 31])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"StateChannel", .msg⟩, .fresh 5), (⟨"StateChannel.1", .msg⟩, .fresh 14), (⟨"lock", .msg⟩, .fresh 23), (⟨"lock.1", .msg⟩, .fresh 36), (⟨"other.1", .msg⟩, .fresh 11), (⟨"s.1", .msg⟩, .fresh 2), (⟨"v.1", .msg⟩, .pub "0"), (⟨"w.1", .msg⟩, .pub "1")]
def i16 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [38])⟩
def s16 : ExecTrace := runStep transition s15 i16

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig SoundnessSapicStateSupported.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig SoundnessSapicStateSupported.news_0_.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig SoundnessSapicStateSupported.newStateChannelchannel_0_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig SoundnessSapicStateSupported.inserts_0_11.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig SoundnessSapicStateSupported.newother_0_111.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig SoundnessSapicStateSupported.newStateChannelchannel_0_1111.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig SoundnessSapicStateSupported.insertotherx_0_11111.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig SoundnessSapicStateSupported.deleteother_0_111111.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig SoundnessSapicStateSupported.locks_0_1111111.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig SoundnessSapicStateSupported.lookupsasv_0_11111111.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig SoundnessSapicStateSupported.eventBeforev_0_111111111.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig SoundnessSapicStateSupported.inserts_0_1111111111.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig SoundnessSapicStateSupported.unlocks_0_11111111111.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig SoundnessSapicStateSupported.locks_0_111111111111.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig SoundnessSapicStateSupported.lookupsasw_0_1111111111111.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig SoundnessSapicStateSupported.eventAfterw_0_11111111111111.deep bs16 (by native_decide) (by native_decide))

theorem reachable : s16.Reachable transition := r16

theorem linear : Linear TamarinDyLean.DFact s16 := linear_of_nodup s16 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s16).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s16 SoundnessSapicStateSupported.completed.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s16))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s16 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : SoundnessSapicStateSupported.completed := (semantics_iff SoundnessSapicStateSupported.completed.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s16, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s16) (by native_decide)⟩
end SoundnessSapicStateSupported.Replay
