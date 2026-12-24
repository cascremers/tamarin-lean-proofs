-- The replay of Tamarin's trace for lemma `ExNew` of `examples/regression/trace/issue708.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.issue708.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.issue708.ReplayModel

set_option tamarin.corpusLemmas true

namespace test_state.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.random, 32⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.fresh 0 : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := []
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"state.1", .msg⟩, .fresh 6)]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [5])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"state.1", .msg⟩, .fresh 6)]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [8, 3])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"state.1", .msg⟩, .fresh 6)]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [10])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"state.1", .msg⟩, .fresh 6)]
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [12])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"state.1", .msg⟩, .fresh 6)]
def i8 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [14])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"state.1", .msg⟩, .fresh 6)]
def i9 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [16])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"state.1", .msg⟩, .fresh 6)]
def i10 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [14])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"state.1", .msg⟩, .fresh 6)]
def i11 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [20])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"lock", .msg⟩, .fresh 23), (⟨"state.1", .msg⟩, .fresh 6)]
def i12 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [22])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"lock", .msg⟩, .fresh 23), (⟨"state.1", .msg⟩, .fresh 6), (⟨"x.2", .msg⟩, .pub "oldstate")]
def i13 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [25])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"lock", .msg⟩, .fresh 23), (⟨"state.1", .msg⟩, .fresh 6), (⟨"x.2", .msg⟩, .pub "oldstate")]
def i14 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [27])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"lock", .msg⟩, .fresh 23), (⟨"state.1", .msg⟩, .fresh 6), (⟨"x.2", .msg⟩, .pub "oldstate")]
def i15 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [29])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"lock", .msg⟩, .fresh 23), (⟨"state.1", .msg⟩, .fresh 6), (⟨"x.2", .msg⟩, .pub "oldstate")]
def i16 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [31])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"lock", .msg⟩, .fresh 34), (⟨"state.1", .msg⟩, .fresh 6)]
def i17 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [18])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"state.1", .msg⟩, .fresh 6)]
def i18 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [14])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"state.1", .msg⟩, .fresh 6)]
def i19 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [38])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"lock", .msg⟩, .fresh 34), (⟨"state.1", .msg⟩, .fresh 6), (⟨"x.2", .msg⟩, .pub "newstate")]
def i20 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [36])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"lock", .msg⟩, .fresh 34), (⟨"state.1", .msg⟩, .fresh 6), (⟨"x.2", .msg⟩, .pub "newstate")]
def i21 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [42])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"lock", .msg⟩, .fresh 34), (⟨"state.1", .msg⟩, .fresh 6), (⟨"x.2", .msg⟩, .pub "newstate")]
def i22 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [44])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"lock", .msg⟩, .fresh 34), (⟨"state.1", .msg⟩, .fresh 6), (⟨"x.2", .msg⟩, .pub "newstate")]
def i23 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [46])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"lock", .msg⟩, .fresh 49), (⟨"state.1", .msg⟩, .fresh 6)]
def i24 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [40])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"lock", .msg⟩, .fresh 49), (⟨"state.1", .msg⟩, .fresh 6), (⟨"x.2", .msg⟩, .pub "newstate")]
def i25 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [51])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"x.1", .fresh⟩, .fresh 0), (⟨"lock", .msg⟩, .fresh 49), (⟨"state.1", .msg⟩, .fresh 6), (⟨"x.2", .msg⟩, .pub "newstate")]
def i26 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [53])⟩
def s26 : ExecTrace := runStep transition s25 i26

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.sent 1) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig test_state.Init.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig test_state.newstate_0_.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig test_state.inx_0_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig test_state.insertstateoldstate_0_11.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig test_state.p_0_111.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig test_state.p_1_111.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig test_state.readerstate_0_1111.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig test_state.p_1_111.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig test_state.readerstate_0_1111.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig test_state.lockstate_0_11111.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig test_state.lookupstateasx_0_111111.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig test_state.eventReadstatex_0_1111111.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig test_state.insertstatenewstate_0_11111111.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig test_state.unlockstate_0_111111111.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig test_state.lockstate_0_11111.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig test_state.p_1_111.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig test_state.readerstate_0_1111.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig test_state.lookupstateasx_0_111111.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig test_state.eventReadstatex_0_1111111.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig test_state.insertstatenewstate_0_11111111.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig test_state.unlockstate_0_111111111.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig test_state.lockstate_0_11111.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig test_state.lookupstateasx_0_111111.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig test_state.eventReadstatex_0_1111111.deep bs26 (by native_decide) (by native_decide))

theorem reachable : s26.Reachable transition := r26

theorem linear : Linear TamarinDyLean.DFact s26 := linear_of_nodup s26 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s26).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s26 test_state.ExNew.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s26))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s26 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : test_state.ExNew := (semantics_iff test_state.ExNew.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s26, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s26) (by native_decide)⟩
end test_state.Replay
