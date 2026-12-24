-- The replay of Tamarin's trace for lemma `timelinessA` of `examples/sapic/manual-proofs/fairexchange-gjm/GJMLocks_a1b1.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a1b1.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a1b1.ReplayModel

set_option tamarin.corpusLemmas true

namespace GJMLocks.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i2 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.pub "c" : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "c", .pub "?m2"] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "pair" [.pub "c", .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "pair" [.pub "TTP", .pub "$TTP"], .pub "$TEXT"]]]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [4])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0)]
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [13])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 16), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"TEXT", .pub⟩, .pub "$TEXT"), (⟨"TTP", .pub⟩, .pub "$TTP")]
def i8 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [15, 11])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 16), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"TEXT", .pub⟩, .pub "$TEXT"), (⟨"TTP", .pub⟩, .pub "$TTP")]
def i9 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [18])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 16), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"TEXT", .pub⟩, .pub "$TEXT"), (⟨"TTP", .pub⟩, .pub "$TTP")]
def i10 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [20])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 16), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"TEXT", .pub⟩, .pub "$TEXT"), (⟨"TTP", .pub⟩, .pub "$TTP")]
def i11 : transition.Input := ⟨.rule ⟨81, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [23])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 16), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"TEXT", .pub⟩, .pub "$TEXT"), (⟨"TTP", .pub⟩, .pub "$TTP")]
def i12 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [22])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 16), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"TEXT", .pub⟩, .pub "$TEXT"), (⟨"TTP", .pub⟩, .pub "$TTP")]
def i13 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [28])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 16), (⟨"sida", .msg⟩, .fresh 33), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"TEXT", .pub⟩, .pub "$TEXT"), (⟨"TTP", .pub⟩, .pub "$TTP")]
def i14 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [31])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 16), (⟨"sida", .msg⟩, .fresh 33), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"TEXT", .pub⟩, .pub "$TEXT"), (⟨"TTP", .pub⟩, .pub "$TTP")]
def i15 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [35])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 16), (⟨"sida", .msg⟩, .fresh 33), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"TEXT", .pub⟩, .pub "$TEXT"), (⟨"TTP", .pub⟩, .pub "$TTP")]
def i16 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [37, 7])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 16), (⟨"m2", .msg⟩, .pub "?m2"), (⟨"sida", .msg⟩, .fresh 33), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"TEXT", .pub⟩, .pub "$TEXT"), (⟨"TTP", .pub⟩, .pub "$TTP")]
def i17 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [39, 9])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"prog_", .fresh⟩, .fresh 0), (⟨"prog_111", .fresh⟩, .fresh 16), (⟨"m2", .msg⟩, .pub "?m2"), (⟨"sida", .msg⟩, .fresh 33), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B"), (⟨"TEXT", .pub⟩, .pub "$TEXT"), (⟨"TTP", .pub⟩, .pub "$TTP")]
def i18 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [42])⟩
def s18 : ExecTrace := runStep transition s17 i18

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig GJMLocks.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig GJMLocks.Par.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.pub "c") _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "c", .pub "?m2"]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "pair" [.pub "c", .app "pair" [.pub "$A", .app "pair" [.pub "$B", .app "pair" [.app "pair" [.pub "TTP", .pub "$TTP"], .pub "$TEXT"]]]]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig GJMLocks.Rep_01.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig GJMLocks.Rep_11.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig GJMLocks.in_c_A_B_TTP_TTP_TEXT_11.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig GJMLocks.event_TTP_TTP_TTP_111.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig GJMLocks.Par1111.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig GJMLocks.Par11112.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig GJMLocks.Par11111.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig GJMLocks.Par111111.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig GJMLocks.new_sida1111111.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig GJMLocks.event_StartA_A_B_A_B_TEXT_TTP_TTP_sida11111111.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig GJMLocks.out_c_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP_111111111.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig GJMLocks.in_c_m211111111111.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig GJMLocks.if_eqcheckpcs_A_B_TEXT_TTP_TTP_2_pk_B_pk_A_pk_TTP_TTP__m2_true_1111111111111.deep bs18 (by native_decide) (by native_decide))

theorem reachable : s18.Reachable transition := r18

theorem linear : Linear TamarinDyLean.DFact s18 := linear_of_nodup s18 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s18).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s18 GJMLocks.timelinessA.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s18))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s18 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ GJMLocks.timelinessA := fun h => TamarinDyLean.ev_false (actionAt_iff s18) (by native_decide) (((semantics_iff GJMLocks.timelinessA.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s18 reachable linear restrictions_hold)
end GJMLocks.Replay
