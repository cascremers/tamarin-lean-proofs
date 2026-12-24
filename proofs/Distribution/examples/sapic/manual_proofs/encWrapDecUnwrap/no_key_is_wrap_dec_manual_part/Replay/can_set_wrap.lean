-- The replay of Tamarin's trace for lemma `can_set_wrap` of `examples/sapic/manual-proofs/encWrapDecUnwrap/no_key_is_wrap_dec_manual_part.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.no_key_is_wrap_dec_manual_part.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sapic.manual_proofs.encWrapDecUnwrap.no_key_is_wrap_dec_manual_part.ReplayModel

set_option tamarin.corpusLemmas true

namespace EncWrapDecUnwrap.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "create" : GTerm).eval sig⟩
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
def bs5 : TamarinDyLean.Replay.Bindings := []
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [7])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := []
def i6 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [3])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := []
def i7 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [13])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := []
def i8 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [15])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := []
def i9 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [18])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := []
def i10 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [21])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := []
def i11 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [24])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := []
def i12 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [27])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := []
def i13 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [30, 1])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 34)]
def i14 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [33])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 34), (⟨"h", .msg⟩, .fresh 37)]
def i15 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [36])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 34), (⟨"h", .msg⟩, .fresh 37), (⟨"k", .msg⟩, .fresh 40)]
def i16 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [39])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 34), (⟨"h", .msg⟩, .fresh 37), (⟨"k", .msg⟩, .fresh 40)]
def i17 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [42])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 34), (⟨"h", .msg⟩, .fresh 37), (⟨"k", .msg⟩, .fresh 40)]
def i18 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [44])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 34), (⟨"h", .msg⟩, .fresh 37), (⟨"k", .msg⟩, .fresh 40)]
def i19 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [46])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 34), (⟨"h", .msg⟩, .fresh 37), (⟨"k", .msg⟩, .fresh 40)]
def i20 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [48])⟩
def s20 : ExecTrace := runStep transition s19 i20
def i21 : transition.Input := ⟨.isend, (.app "pair" [.pub "set_wrap", .fresh 37] : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := []
def i22 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [10])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := []
def i23 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [55])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := []
def i24 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [58])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := []
def i25 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [61])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"h", .msg⟩, .fresh 37)]
def i26 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [65, 53])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 68), (⟨"h", .msg⟩, .fresh 37)]
def i27 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [67])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 68), (⟨"h", .msg⟩, .fresh 37), (⟨"v", .msg⟩, .app "pair" [.fresh 40, .pub "init"])]
def i28 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [70])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 68), (⟨"h", .msg⟩, .fresh 37), (⟨"v", .msg⟩, .app "pair" [.fresh 40, .pub "init"])]
def i29 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [72])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 68), (⟨"h", .msg⟩, .fresh 37), (⟨"v", .msg⟩, .app "pair" [.fresh 40, .pub "init"])]
def i30 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [74])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 68), (⟨"h", .msg⟩, .fresh 37), (⟨"v", .msg⟩, .app "pair" [.fresh 40, .pub "init"])]
def i31 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [76])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 68), (⟨"h", .msg⟩, .fresh 37), (⟨"v", .msg⟩, .app "pair" [.fresh 40, .pub "init"])]
def i32 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [78])⟩
def s32 : ExecTrace := runStep transition s31 i32

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "create") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.«0».deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.Rep0.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.Par01.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.Par011.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.Rep0.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.Par01.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.Par011.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.Par0111.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.Par01111.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.Par011111.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.Par0111111.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.in__create_01111111.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.lock__device_011111111.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.new_h0111111111.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.new_k01111111111.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.event_NewKey_h__k_011111111111.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.insert_h__k___init__0111111111111.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.out_h01111111111111.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.unlock__device_011111111111111.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.app "pair" [.pub "set_wrap", .sent 49]) _ (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.Par0111.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.Par01111.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.Par011111.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.Par0111111.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.in___set_wrap___h_01111112.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.lock__device_011111121.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.lookup_h_as_v0111111211.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.if_eq_att_v____init__01111112111.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.event_WrapKey_h__key_v__011111121111.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.insert_h__key_v____wrap__0111111211111.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig EncWrapDecUnwrap.event_WrapHandle_h_01111112111111.deep bs32 (by native_decide) (by native_decide))

theorem reachable : s32.Reachable transition := r32

theorem linear : Linear TamarinDyLean.DFact s32 := linear_of_nodup s32 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s32).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s32 EncWrapDecUnwrap.can_set_wrap.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s32))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s32 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : EncWrapDecUnwrap.can_set_wrap := (semantics_iff EncWrapDecUnwrap.can_set_wrap.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s32, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s32) (by native_decide)⟩
end EncWrapDecUnwrap.Replay
