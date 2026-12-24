-- The replay of Tamarin's trace for lemma `Reach` of `examples/sapic/fast/feature-locations/SOC.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sapic.fast.feature_locations.SOC.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sapic.fast.feature_locations.SOC.ReplayModel

set_option tamarin.corpusLemmas true

namespace SOC.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := []
def i1 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"init.1", .msg⟩, .fresh 2)]
def i2 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"init.1", .msg⟩, .fresh 2)]
def i3 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"init.1", .msg⟩, .fresh 2)]
def i4 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"init.1", .msg⟩, .fresh 2)]
def i5 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"init.1", .msg⟩, .fresh 2)]
def i6 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [11])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"init.1", .msg⟩, .fresh 2)]
def i7 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [7])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"init.1", .msg⟩, .fresh 2)]
def i8 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [15])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"init.1", .msg⟩, .fresh 2)]
def i9 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [17])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"init.1", .msg⟩, .fresh 2), (⟨"skV.1", .msg⟩, .fresh 20)]
def i10 : transition.Input := ⟨.rule ⟨33, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [19])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"init.1", .msg⟩, .fresh 2), (⟨"skV.1", .msg⟩, .fresh 20)]
def i11 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [22])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"init.1", .msg⟩, .fresh 2), (⟨"skV.1", .msg⟩, .fresh 20)]
def i12 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [24])⟩
def s12 : ExecTrace := runStep transition s11 i12
def i13 : transition.Input := ⟨.isend, (.app "pk" [.fresh 20] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"init.1", .msg⟩, .fresh 2), (⟨"pkV.1", .msg⟩, .app "pk" [.fresh 20])]
def i14 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [13, 29])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"init.1", .msg⟩, .fresh 2), (⟨"pkV.1", .msg⟩, .app "pk" [.fresh 20])]
def i15 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [31])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"init.1", .msg⟩, .fresh 2), (⟨"pkV.1", .msg⟩, .app "pk" [.fresh 20])]
def i16 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [33])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"init.1", .msg⟩, .fresh 2), (⟨"pkV.1", .msg⟩, .app "pk" [.fresh 20]), (⟨"shared_k.1", .msg⟩, .fresh 36)]
def i17 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [35])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"init.1", .msg⟩, .fresh 2), (⟨"pkV.1", .msg⟩, .app "pk" [.fresh 20]), (⟨"shared_k.1", .msg⟩, .fresh 36)]
def i18 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [38])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"init.1", .msg⟩, .fresh 2), (⟨"pkV.1", .msg⟩, .app "pk" [.fresh 20]), (⟨"shared_k.1", .msg⟩, .fresh 36)]
def i19 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [40])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"init.1", .msg⟩, .fresh 2), (⟨"pkV.1", .msg⟩, .app "pk" [.fresh 20]), (⟨"shared_k.1", .msg⟩, .fresh 36)]
def i20 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [42])⟩
def s20 : ExecTrace := runStep transition s19 i20
def i21 : transition.Input := ⟨.isend, (.app "pair" [.app "aenc" [.fresh 36, .app "pk" [.fresh 20]], .app "rep" [.app "aenc" [.fresh 36, .app "pk" [.fresh 20]], .app "pair" [.pub "loc", .app "pk" [.fresh 20]]]] : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"cypher.2", .msg⟩, .app "aenc" [.fresh 36, .app "pk" [.fresh 20]]), (⟨"init.1", .msg⟩, .fresh 2), (⟨"signed.2", .msg⟩, .app "rep" [.app "aenc" [.fresh 36, .app "pk" [.fresh 20]], .app "pair" [.pub "loc", .app "pk" [.fresh 20]]]), (⟨"skV.1", .msg⟩, .fresh 20)]
def i22 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [26, 47])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"cypher.2", .msg⟩, .app "aenc" [.fresh 36, .app "pk" [.fresh 20]]), (⟨"init.1", .msg⟩, .fresh 2), (⟨"signed.2", .msg⟩, .app "rep" [.app "aenc" [.fresh 36, .app "pk" [.fresh 20]], .app "pair" [.pub "loc", .app "pk" [.fresh 20]]]), (⟨"skV.1", .msg⟩, .fresh 20)]
def i23 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [49])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"cypher.2", .msg⟩, .app "aenc" [.fresh 36, .app "pk" [.fresh 20]]), (⟨"init.1", .msg⟩, .fresh 2), (⟨"signed.2", .msg⟩, .app "rep" [.app "aenc" [.fresh 36, .app "pk" [.fresh 20]], .app "pair" [.pub "loc", .app "pk" [.fresh 20]]]), (⟨"skV.1", .msg⟩, .fresh 20)]
def i24 : transition.Input := ⟨.rule ⟨39, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [51])⟩
def s24 : ExecTrace := runStep transition s23 i24

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig SOC.Init.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig SOC.newinit_0_.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig SOC.p_0_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig SOC.p_0_11.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig SOC.p_1_11.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig SOC.Rinit_0_111.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig SOC.p_0_12.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig SOC.p_1_12.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig SOC.Vinit_0_121.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig SOC.newskV_0_1211.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig SOC.eventHonestPpkskV_0_12111.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig SOC.outpkskV_0_121111.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.sent 27) _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig SOC.inpkV_0_1111.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig SOC.p_0_11111.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig SOC.p_1_11111.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig SOC.newsharedk_0_111111.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig SOC.eventSessionPpkVsharedk_0_1111111.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig SOC.eventPoutputaencsharedkpkVrepaencsharedkpkVlocpkV_0_11111111.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig SOC.outaencsharedkpkVrepaencsharedkpkVlocpkV_0_111111111.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.app "pair" [.app "fst" [.sent 45], .app "snd" [.sent 45]]) _ (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig SOC.incyphersigned_0_1211111.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig SOC.ifaencadeccypherskVpkskVcheckrepsignedlocpkskV_0_12111111.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig SOC.eventVoutputaencadeccypherskVpkskVsigned_0_121111111.deep bs24 (by native_decide) (by native_decide))

theorem reachable : s24.Reachable transition := r24

theorem linear : Linear TamarinDyLean.DFact s24 := linear_of_nodup s24 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s24).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s24 SOC.Reach.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s24))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s24 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : SOC.Reach := (semantics_iff SOC.Reach.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s24, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s24) (by native_decide)⟩
end SOC.Replay
