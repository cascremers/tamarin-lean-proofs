import Distribution.examples.sapic.slow.encWrapDecUnwrap.encwrapdecunwrap_nolocks.Theory
import TamarinDyLean.Replay.Semantics

set_option tamarin.corpusLemmas true

#tamarin_dylean EncWrapDecUnwrap.deep as EncWrapDecUnwrap.Replay
namespace EncWrapDecUnwrap.Replay
open DY Tamarin
set_option maxRecDepth 8192

private abbrev hVal : GTerm := .fresh 28
private abbrev kVal : GTerm := .fresh 31
private def bsEmpty : TamarinDyLean.Replay.Bindings := []
private def bsAll : TamarinDyLean.Replay.Bindings := [
  (⟨"h.1", .msg⟩, hVal), (⟨"k.1", .msg⟩, kVal),
  (⟨"h.2", .msg⟩, hVal), (⟨"a.1", .msg⟩, .pub "init"),
  (⟨"h.3", .msg⟩, hVal), (⟨"a.2", .msg⟩, .pub "init"),
  (⟨"h1.1", .msg⟩, hVal), (⟨"h2.1", .msg⟩, hVal),
  (⟨"a1.1", .msg⟩, .pub "wrap"), (⟨"k1.1", .msg⟩, kVal), (⟨"k2.1", .msg⟩, kVal),
  (⟨"h.4", .msg⟩, hVal), (⟨"a.3", .msg⟩, .pub "dec"),
  (⟨"m.1", .msg⟩, kVal), (⟨"k.2", .msg⟩, kVal), (⟨"kp.1", .msg⟩, kVal)
]

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsEmpty, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Init.deep bsEmpty (by native_decide) (by native_decide))
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsEmpty, [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig p_0_.deep bsEmpty (by native_decide) (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsEmpty, [3])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig p_1_.deep bsEmpty (by native_decide) (by native_decide))
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsEmpty, [5])⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig p_0_1.deep bsEmpty (by native_decide) (by native_decide))
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsEmpty, [7])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig p_0_11.deep bsEmpty (by native_decide) (by native_decide))
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsEmpty, [10])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig p_0_111.deep bsEmpty (by native_decide) (by native_decide))
def i7 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsEmpty, [13])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig p_0_1111.deep bsEmpty (by native_decide) (by native_decide))
def i8 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsEmpty, [16])⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig p_0_11111.deep bsEmpty (by native_decide) (by native_decide))
def i9 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsEmpty, [19])⟩
def s9 : ExecTrace := runStep transition s8 i9
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig p_0_111111.deep bsEmpty (by native_decide) (by native_decide))
def i10 : transition.Input := ⟨.isend, (.pub "create" : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.pub "create") _ (by native_decide))
def i11 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsEmpty, [22, 25])⟩
def s11 : ExecTrace := runStep transition s10 i11
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig increate_0_1111111.deep bsEmpty (by native_decide) (by native_decide))
def i12 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [27])⟩
def s12 : ExecTrace := runStep transition s11 i12
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig newh_0_11111111.deep bsAll (by native_decide) (by native_decide))
def i13 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [30])⟩
def s13 : ExecTrace := runStep transition s12 i13
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig newk_0_111111111.deep bsAll (by native_decide) (by native_decide))
def i14 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [33])⟩
def s14 : ExecTrace := runStep transition s13 i14
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig eventNewKeyhk_0_1111111111.deep bsAll (by native_decide) (by native_decide))
def i15 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [35])⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig insertkeyhk_0_11111111111.deep bsAll (by native_decide) (by native_decide))
def i16 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [37])⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig insertatthinit_0_111111111111.deep bsAll (by native_decide) (by native_decide))
def i17 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [39])⟩
def s17 : ExecTrace := runStep transition s16 i17
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig outh_0_1111111111111.deep bsAll (by native_decide) (by native_decide))
def i18 : transition.Input := ⟨.isend, (.app "pair" [.pub "set_wrap", hVal] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "pair" [.pub "set_wrap", .sent 42]) _ (by native_decide))
def i19 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [23, 44])⟩
def s19 : ExecTrace := runStep transition s18 i19
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig insetwraph_0_1111112.deep bsAll (by native_decide) (by native_decide))
def i20 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [46])⟩
def s20 : ExecTrace := runStep transition s19 i20
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig lookupatthasa_0_11111121.deep bsAll (by native_decide) (by native_decide))
def i21 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [48])⟩
def s21 : ExecTrace := runStep transition s20 i21
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig ifainit_0_111111211.deep bsAll (by native_decide) (by native_decide))
def i22 : transition.Input := ⟨.isend, (.app "pair" [.pub "set_dec", hVal] : GTerm).eval sig⟩
def s22 : ExecTrace := runStep transition s21 i22
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (Deriv.sound sig s21 (.app "pair" [.pub "set_dec", .sent 42]) _ (by native_decide))
def i23 : transition.Input := ⟨.rule ⟨28, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [20, 52])⟩
def s23 : ExecTrace := runStep transition s22 i23
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig insetdech_0_111112.deep bsAll (by native_decide) (by native_decide))
def i24 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [54])⟩
def s24 : ExecTrace := runStep transition s23 i24
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig lookupatthasa_0_1111121.deep bsAll (by native_decide) (by native_decide))
def i25 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [56])⟩
def s25 : ExecTrace := runStep transition s24 i25
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig ifainit_0_11111211.deep bsAll (by native_decide) (by native_decide))
def i26 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [50])⟩
def s26 : ExecTrace := runStep transition s25 i26
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig deleteatth_0_1111112111.deep bsAll (by native_decide) (by native_decide))
def i27 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [60])⟩
def s27 : ExecTrace := runStep transition s26 i27
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig insertatthwrap_0_11111121111.deep bsAll (by native_decide) (by native_decide))
def i28 : transition.Input := ⟨.isend, (.app "pair" [hVal, hVal] : GTerm).eval sig⟩
def s28 : ExecTrace := runStep transition s27 i28
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (Deriv.sound sig s27 (.app "pair" [.sent 42, .sent 42]) _ (by native_decide))
def i29 : transition.Input := ⟨.rule ⟨67, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [11, 64])⟩
def s29 : ExecTrace := runStep transition s28 i29
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig inhh_0_112.deep bsAll (by native_decide) (by native_decide))
def i30 : transition.Input := ⟨.rule ⟨68, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [66])⟩
def s30 : ExecTrace := runStep transition s29 i30
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig lookupatthasa_0_1121.deep bsAll (by native_decide) (by native_decide))
def i31 : transition.Input := ⟨.rule ⟨70, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [68])⟩
def s31 : ExecTrace := runStep transition s30 i31
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig ifawrap_0_11211.deep bsAll (by native_decide) (by native_decide))
def i32 : transition.Input := ⟨.rule ⟨72, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [70])⟩
def s32 : ExecTrace := runStep transition s31 i32
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig lookupkeyhask_0_112111.deep bsAll (by native_decide) (by native_decide))
def i33 : transition.Input := ⟨.rule ⟨74, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [72])⟩
def s33 : ExecTrace := runStep transition s32 i33
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig lookupkeyhask_0_1121111.deep bsAll (by native_decide) (by native_decide))
def i34 : transition.Input := ⟨.rule ⟨76, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [74])⟩
def s34 : ExecTrace := runStep transition s33 i34
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig eventWrapkk_0_11211111.deep bsAll (by native_decide) (by native_decide))
def i35 : transition.Input := ⟨.rule ⟨77, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [76])⟩
def s35 : ExecTrace := runStep transition s34 i35
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig outsenckk_0_112111111.deep bsAll (by native_decide) (by native_decide))
def i36 : transition.Input := ⟨.rule ⟨33, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [58])⟩
def s36 : ExecTrace := runStep transition s35 i36
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig deleteatth_0_111112111.deep bsAll (by native_decide) (by native_decide))
def i37 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [81])⟩
def s37 : ExecTrace := runStep transition s36 i37
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig insertatthdec_0_1111121111.deep bsAll (by native_decide) (by native_decide))
def i38 : transition.Input := ⟨.isend, (.app "pair" [hVal, .app "senc" [kVal, kVal]] : GTerm).eval sig⟩
def s38 : ExecTrace := runStep transition s37 i38
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (Deriv.sound sig s37 (.app "pair" [.sent 42, .sent 79]) _ (by native_decide))
def i39 : transition.Input := ⟨.rule ⟨38, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [17, 85])⟩
def s39 : ExecTrace := runStep transition s38 i39
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (TamarinDyLean.Replay.wf sig inhsencmk_0_11112.deep bsAll (by native_decide) (by native_decide))
def i40 : transition.Input := ⟨.rule ⟨39, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [87])⟩
def s40 : ExecTrace := runStep transition s39 i40
theorem r40 : s40.Reachable transition := reachable_step r39 i40 (TamarinDyLean.Replay.wf sig lookupatthasa_0_111121.deep bsAll (by native_decide) (by native_decide))
def i41 : transition.Input := ⟨.rule ⟨41, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [89])⟩
def s41 : ExecTrace := runStep transition s40 i41
theorem r41 : s41.Reachable transition := reachable_step r40 i41 (TamarinDyLean.Replay.wf sig ifadec_0_1111211.deep bsAll (by native_decide) (by native_decide))
def i42 : transition.Input := ⟨.rule ⟨43, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [91])⟩
def s42 : ExecTrace := runStep transition s41 i42
theorem r42 : s42.Reachable transition := reachable_step r41 i42 (TamarinDyLean.Replay.wf sig lookupkeyhaskp_0_11112111.deep bsAll (by native_decide) (by native_decide))
def i43 : transition.Input := ⟨.rule ⟨45, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [93])⟩
def s43 : ExecTrace := runStep transition s42 i43
theorem r43 : s43.Reachable transition := reachable_step r42 i43 (TamarinDyLean.Replay.wf sig ifkpk_0_111121111.deep bsAll (by native_decide) (by native_decide))
def i44 : transition.Input := ⟨.rule ⟨47, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [95])⟩
def s44 : ExecTrace := runStep transition s43 i44
theorem r44 : s44.Reachable transition := reachable_step r43 i44 (TamarinDyLean.Replay.wf sig eventDecUsingkm_0_1111211111.deep bsAll (by native_decide) (by native_decide))
def i45 : transition.Input := ⟨.rule ⟨48, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bsAll, [97])⟩
def s45 : ExecTrace := runStep transition s44 i45
theorem r45 : s45.Reachable transition := reachable_step r44 i45 (TamarinDyLean.Replay.wf sig outm_0_11112111111.deep bsAll (by native_decide) (by native_decide))
def i46 : transition.Input := ⟨.isend, (kVal : GTerm).eval sig⟩
def s46 : ExecTrace := runStep transition s45 i46
theorem r46 : s46.Reachable transition := reachable_step r45 i46 (Deriv.sound sig s45 (.sent 100) _ (by native_decide))

#tamarin_model_correspondence

theorem reachable : s46.Reachable transition := r46
theorem linear : Linear TamarinDyLean.DFact s46 := linear_of_nodup s46 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s46 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem can_obtain_key_proof : can_obtain_key :=
  (semantics_iff can_obtain_key.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
    ⟨s46, reachable, linear, restrictions_hold,
      TamarinDyLean.ev_true (actionAt_iff s46) (by native_decide)⟩

end EncWrapDecUnwrap.Replay
