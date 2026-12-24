-- The replay of Tamarin's trace for lemma `reachability_right` of `examples/features/auto-sources/tamarin-repo/sapic/statVerifLeftRight/stateverif_left_right-without-SL.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.stateverif_left_right_without_SL.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.stateverif_left_right_without_SL.ReplayModel

set_option tamarin.corpusLemmas true

namespace StatVerif_Security_Device.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "right" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := []
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := []
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [3])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := []
def i4 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [5])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"sk", .msg⟩, .fresh 8)]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [7])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8)]
def i6 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [10])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8)]
def i7 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [13])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8)]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [15])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8)]
def i9 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [17])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8)]
def i10 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [21])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8)]
def i11 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [23])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8)]
def i12 : transition.Input := ⟨.rule ⟨55, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [18])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8)]
def i13 : transition.Input := ⟨.rule ⟨56, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [27])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"lm", .msg⟩, .fresh 30), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8)]
def i14 : transition.Input := ⟨.rule ⟨57, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [29])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"lm", .msg⟩, .fresh 30), (⟨"rm", .msg⟩, .fresh 33), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8)]
def i15 : transition.Input := ⟨.rule ⟨58, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [32])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"lm", .msg⟩, .fresh 30), (⟨"rm", .msg⟩, .fresh 33), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8)]
def i16 : transition.Input := ⟨.rule ⟨59, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [35])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"lm", .msg⟩, .fresh 30), (⟨"rm", .msg⟩, .fresh 33), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8)]
def i17 : transition.Input := ⟨.rule ⟨60, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [37])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.fresh 30, .fresh 33], .app "pk" [.fresh 8]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8)]
def i19 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [20])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8)]
def i20 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [45])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8)]
def i21 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [47])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"lock10", .fresh⟩, .fresh 50), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8), (⟨"10", .pub⟩, .pub "$10")]
def i22 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [49])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"lock10", .fresh⟩, .fresh 50), (⟨"req", .msg⟩, .pub "right"), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8)]
def i23 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [52, 1])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"lock10", .fresh⟩, .fresh 50), (⟨"req", .msg⟩, .pub "right"), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8), (⟨"status", .msg⟩, .pub "init")]
def i24 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [54])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"lock10", .fresh⟩, .fresh 50), (⟨"req", .msg⟩, .pub "right"), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8), (⟨"status", .msg⟩, .pub "init")]
def i25 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [56])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"lock10", .fresh⟩, .fresh 50), (⟨"req", .msg⟩, .pub "right"), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8), (⟨"status", .msg⟩, .pub "init")]
def i26 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [58])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"lock10", .fresh⟩, .fresh 50), (⟨"req", .msg⟩, .pub "right"), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8), (⟨"status", .msg⟩, .pub "init")]
def i27 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [60])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"lock10", .fresh⟩, .fresh 50), (⟨"req", .msg⟩, .pub "right"), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8), (⟨"status", .msg⟩, .pub "init")]
def i28 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [62])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"lock10", .fresh⟩, .fresh 50), (⟨"req", .msg⟩, .pub "right"), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8), (⟨"status", .msg⟩, .pub "init")]
def i29 : transition.Input := ⟨.rule ⟨28, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [64])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"lock10", .fresh⟩, .fresh 50), (⟨"req", .msg⟩, .pub "right"), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8), (⟨"status", .msg⟩, .pub "init"), (⟨"10", .pub⟩, .pub "$10")]
def i30 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [66])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"lock9", .fresh⟩, .fresh 69), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8), (⟨"9", .pub⟩, .pub "$9")]
def i31 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [25])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"lock9", .fresh⟩, .fresh 69), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8), (⟨"x", .msg⟩, .fresh 30), (⟨"y", .msg⟩, .fresh 33)]
def i32 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [71, 42])⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"lock9", .fresh⟩, .fresh 69), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8), (⟨"status", .msg⟩, .pub "right"), (⟨"x", .msg⟩, .fresh 30), (⟨"y", .msg⟩, .fresh 33)]
def i33 : transition.Input := ⟨.rule ⟨38, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [73])⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"lock9", .fresh⟩, .fresh 69), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8), (⟨"status", .msg⟩, .pub "right"), (⟨"x", .msg⟩, .fresh 30), (⟨"y", .msg⟩, .fresh 33)]
def i34 : transition.Input := ⟨.rule ⟨41, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [75])⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"lock9", .fresh⟩, .fresh 69), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8), (⟨"status", .msg⟩, .pub "right"), (⟨"x", .msg⟩, .fresh 30), (⟨"y", .msg⟩, .fresh 33)]
def i35 : transition.Input := ⟨.rule ⟨46, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [77])⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"lock9", .fresh⟩, .fresh 69), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8), (⟨"status", .msg⟩, .pub "right"), (⟨"x", .msg⟩, .fresh 30), (⟨"y", .msg⟩, .fresh 33)]
def i36 : transition.Input := ⟨.rule ⟨48, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [79])⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"lock9", .fresh⟩, .fresh 69), (⟨"s", .msg⟩, .fresh 11), (⟨"sk", .msg⟩, .fresh 8), (⟨"status", .msg⟩, .pub "right"), (⟨"x", .msg⟩, .fresh 30), (⟨"y", .msg⟩, .fresh 33)]
def i37 : transition.Input := ⟨.rule ⟨49, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [81])⟩
def s37 : ExecTrace := runStep transition s36 i37
def i38 : transition.Input := ⟨.isend, (.fresh 33 : GTerm).eval sig⟩
def s38 : ExecTrace := runStep transition s37 i38

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "right") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.Init_.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.Rep_0_.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.Rep_1_.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.new_sk_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.new_s_11.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.insert_s_init__111.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.Par_1111.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.Par_11111.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.Rep_0_111112.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.Rep_1_111112.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.Rep_0_11112.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.Rep_1_11112.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.new_lm_111121.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.new_rm_1111211.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.event_Exclusivelm_rm_11112111.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.out_aenc_lm_rm_pksk_111121111.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.sent 40) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.Par_111111.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.Rep_0_1111112.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.Rep_1_1111112.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.lock_s_11111121.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.in_req_111111211.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.lookup_s_as_status_0_1111112111.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.if_eqstatus_init__0_11111121111.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.if_eqreq_left__1_111111211111.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.if_eqreq_right__0_1111112111112.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.event_InitDevices_11111121111121.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.insert_s_req_111111211111211.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.unlock_s_1111112111112111.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.lock_s_1111121.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.in_aenc_x_y_pksk_11111211.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.lookup_s_as_status_0_111112111.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.if_eqstatus_left__1_1111121111.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.if_eqstatus_right__0_11111211112.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.event_Accessy_111112111121.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig StatVerif_Security_Device.out_y_1111121111211.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (Deriv.sound sig s37 (.sent 84) _ (by native_decide))

theorem reachable : s38.Reachable transition := r38

theorem linear : Linear TamarinDyLean.DFact s38 := linear_of_nodup s38 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s38).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s38 StatVerif_Security_Device.reachability_right.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s38))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s38 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : StatVerif_Security_Device.reachability_right := (semantics_iff StatVerif_Security_Device.reachability_right.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s38, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s38) (by native_decide)⟩
end StatVerif_Security_Device.Replay
