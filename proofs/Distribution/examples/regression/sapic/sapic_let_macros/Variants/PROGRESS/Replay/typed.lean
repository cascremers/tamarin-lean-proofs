-- The replay of Tamarin's trace for lemma `typed` of `examples/regression/sapic/sapic-let-macros+PROGRESS.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.sapic.sapic_let_macros.Variants.PROGRESS.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.sapic.sapic_let_macros.Variants.PROGRESS.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "PROGRESS"
set_option tamarin.namespaceSuffix "_PROGRESS"

namespace SapicLetMacros_PROGRESS.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨41, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [4])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [3])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i4 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i5 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i6 : transition.Input := ⟨.rule ⟨40, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [11])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i7 : transition.Input := ⟨.rule ⟨42, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [12])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.pub "?x" : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_211", .fresh⟩, .fresh 22), (⟨"x.1", .msg⟩, .pub "?x")]
def i9 : transition.Input := ⟨.rule ⟨43, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [19, 21])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_211", .fresh⟩, .fresh 22), (⟨"x.1", .msg⟩, .pub "?x")]
def i10 : transition.Input := ⟨.rule ⟨44, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [24])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"y.3", .msg⟩, .pub "ok")]
def i11 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [2])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"y.3", .msg⟩, .pub "ok")]
def i12 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [27])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i13 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [8])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"x.12", .msg⟩, .app "pair" [.pub "ok", .pub "tag"])]
def i14 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [30])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i15 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [10])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i16 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [34])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i17 : transition.Input := ⟨.rule ⟨39, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [36])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i18 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [5])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"y.4", .msg⟩, .pub "ok")]
def i19 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [39])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"y.4", .msg⟩, .pub "ok")]
def i20 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [41])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i21 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [7])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"x.12", .msg⟩, .pub "ok")]
def i22 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [44])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"destructor.14", .msg⟩, .pub "ok")]
def i23 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [46])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"destructor.14", .msg⟩, .pub "ok"), (⟨"x.12", .msg⟩, .pub "ok")]
def i24 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [48])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"y.6", .msg⟩, .pub "ok")]
def i25 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [50])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"y.6", .msg⟩, .pub "ok")]
def i26 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [52])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"y.7", .msg⟩, .app "pair" [.pub "ok", .pub "tag"])]
def i27 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [32])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"y.7", .msg⟩, .app "pair" [.pub "ok", .pub "tag"])]
def i28 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [55])⟩
def s28 : ExecTrace := runStep transition s27 i28

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.eventResultrootoktagoktag_0_11111111111.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.eventResultnestedoktagtailoktagtail_0_11111111121.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.Composed_0_1111112.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.Discarded_0_1112.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.Undefined_0_12.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.Typed_0_2.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.pub "?x") _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.inxbitstring_0_21.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.eventResulttypedxbitstringtagxbitstringtag_0_211.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.letytagoktag_1_1111111121.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.eventResultpatternyok_0_11111111211.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.Argument_0_11112.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.letydcoktag_1_111121.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.Failing_0_112.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.letydbadtag_2_1121.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.eventFaileddestructor_0_11212.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.PatternMacro_0_11111112.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.letytagoktag_1_111111121.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.eventResultpatternmacroyok_0_1111111211.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.Evaluation_0_111112.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.letydcdcok_1_1111121.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.letydcdcok_3_1111121.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.letydcdcok_5_1111121.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.letydcdcok_7_1111121.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.eventResultevaluationyok_0_11111211.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.letydcoktag_3_111121.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig SapicLetMacros_PROGRESS.eventResultargumentyoktag_0_1111211.deep bs28 (by native_decide) (by native_decide))

theorem reachable : s28.Reachable transition := r28

theorem linear : Linear TamarinDyLean.DFact s28 := linear_of_nodup s28 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s28).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s28 SapicLetMacros_PROGRESS.typed.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s28))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s28 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : SapicLetMacros_PROGRESS.typed := (semantics_iff SapicLetMacros_PROGRESS.typed.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s28, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s28) (by native_decide)⟩
end SapicLetMacros_PROGRESS.Replay
