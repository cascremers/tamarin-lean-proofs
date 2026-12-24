-- The replay of Tamarin's trace for lemma `Honest_Revoked_Known_Reachable` of `examples/sapic/manual-proofs/MoedersheimWebService/set-abstr-lookup-sanity.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sapic.manual_proofs.MoedersheimWebService.set_abstr_lookup_sanity.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sapic.manual_proofs.MoedersheimWebService.set_abstr_lookup_sanity.ReplayModel

set_option tamarin.corpusLemmas true

namespace SetAbst.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := []
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := []
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := []
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [3])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"user", .msg⟩, .fresh 7)]
def i4 : transition.Input := ⟨.rule ⟨27, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"user", .msg⟩, .fresh 7)]
def i5 : transition.Input := ⟨.rule ⟨28, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.pub "new", .fresh 7] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"user", .msg⟩, .fresh 7)]
def i7 : transition.Input := ⟨.rule ⟨29, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [11])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := []
def i8 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [1])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := []
def i9 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [18])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"pki", .msg⟩, .fresh 22)]
def i10 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [20])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"pki", .msg⟩, .fresh 22)]
def i11 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [24])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"pki", .msg⟩, .fresh 22)]
def i12 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [26])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"pki", .msg⟩, .fresh 22), (⟨"user", .msg⟩, .fresh 7)]
def i13 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [28, 14])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"sk", .fresh⟩, .fresh 32), (⟨"pki", .msg⟩, .fresh 22), (⟨"user", .msg⟩, .fresh 7)]
def i14 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [31])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 35), (⟨"sk", .fresh⟩, .fresh 32), (⟨"pki", .msg⟩, .fresh 22), (⟨"user", .msg⟩, .fresh 7)]
def i15 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [34])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 35), (⟨"sk", .fresh⟩, .fresh 32), (⟨"pki", .msg⟩, .fresh 22), (⟨"user", .msg⟩, .fresh 7)]
def i16 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [37])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 35), (⟨"sk", .fresh⟩, .fresh 32), (⟨"pki", .msg⟩, .fresh 22), (⟨"user", .msg⟩, .fresh 7)]
def i17 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [39])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"lock7", .fresh⟩, .fresh 35), (⟨"sk", .fresh⟩, .fresh 32), (⟨"pki", .msg⟩, .fresh 22), (⟨"user", .msg⟩, .fresh 7)]
def i18 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [41])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"nsk", .fresh⟩, .fresh 44), (⟨"user", .msg⟩, .fresh 7)]
def i19 : transition.Input := ⟨.rule ⟨30, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [16])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"lock11", .fresh⟩, .fresh 47), (⟨"nsk", .fresh⟩, .fresh 44), (⟨"user", .msg⟩, .fresh 7)]
def i20 : transition.Input := ⟨.rule ⟨31, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [46])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"lock11", .fresh⟩, .fresh 47), (⟨"nsk", .fresh⟩, .fresh 44), (⟨"sk", .fresh⟩, .fresh 32), (⟨"user", .msg⟩, .fresh 7)]
def i21 : transition.Input := ⟨.rule ⟨32, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [49])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"lock11", .fresh⟩, .fresh 47), (⟨"nsk", .fresh⟩, .fresh 44), (⟨"sk", .fresh⟩, .fresh 32), (⟨"user", .msg⟩, .fresh 7)]
def i22 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [51])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"lock11", .fresh⟩, .fresh 47), (⟨"nsk", .fresh⟩, .fresh 44), (⟨"sk", .fresh⟩, .fresh 32), (⟨"user", .msg⟩, .fresh 7)]
def i23 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [53])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"lock11", .fresh⟩, .fresh 47), (⟨"nsk", .fresh⟩, .fresh 44), (⟨"sk", .fresh⟩, .fresh 32), (⟨"user", .msg⟩, .fresh 7)]
def i24 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [55])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"lock11", .fresh⟩, .fresh 47), (⟨"nsk", .fresh⟩, .fresh 44), (⟨"sk", .fresh⟩, .fresh 32), (⟨"user", .msg⟩, .fresh 7)]
def i25 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [57])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"lock11", .fresh⟩, .fresh 47), (⟨"nsk", .fresh⟩, .fresh 44), (⟨"sk", .fresh⟩, .fresh 32), (⟨"user", .msg⟩, .fresh 7)]
def i26 : transition.Input := ⟨.rule ⟨38, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [59])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"lock11", .fresh⟩, .fresh 47), (⟨"nsk", .fresh⟩, .fresh 44), (⟨"sk", .fresh⟩, .fresh 32), (⟨"user", .msg⟩, .fresh 7)]
def i27 : transition.Input := ⟨.rule ⟨39, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [61])⟩
def s27 : ExecTrace := runStep transition s26 i27
def i28 : transition.Input := ⟨.isend, (.app "sign" [.app "pair" [.pub "confirm", .app "sign" [.app "pair" [.pub "renew", .app "pair" [.fresh 7, .app "pk" [.fresh 44]]], .fresh 32]], .pub "?pki"] : GTerm).eval sig⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"lock11", .fresh⟩, .fresh 47), (⟨"nsk", .fresh⟩, .fresh 44), (⟨"sk", .fresh⟩, .fresh 32), (⟨"pki", .msg⟩, .pub "?pki"), (⟨"user", .msg⟩, .fresh 7)]
def i29 : transition.Input := ⟨.rule ⟨40, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [64, 67])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"lock11", .fresh⟩, .fresh 47), (⟨"nsk", .fresh⟩, .fresh 44), (⟨"sk", .fresh⟩, .fresh 32), (⟨"pki", .msg⟩, .pub "?pki"), (⟨"user", .msg⟩, .fresh 7)]
def i30 : transition.Input := ⟨.rule ⟨41, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [69])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"lock11", .fresh⟩, .fresh 47), (⟨"nsk", .fresh⟩, .fresh 44), (⟨"sk", .fresh⟩, .fresh 32), (⟨"pki", .msg⟩, .pub "?pki"), (⟨"user", .msg⟩, .fresh 7)]
def i31 : transition.Input := ⟨.rule ⟨42, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [71])⟩
def s31 : ExecTrace := runStep transition s30 i31
def i32 : transition.Input := ⟨.isend, (.fresh 32 : GTerm).eval sig⟩
def s32 : ExecTrace := runStep transition s31 i32

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig SetAbst.«0».deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig SetAbst.Rep0.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig SetAbst.Par01.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig SetAbst.new_user012.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig SetAbst.out_user0121.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.pub "new", .sent 12]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig SetAbst.Rep01211.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig SetAbst.Rep0.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig SetAbst.Par01.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig SetAbst.new_pki011.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig SetAbst.Rep0111.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig SetAbst.Par01111.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig SetAbst.in___new___user_011111.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig SetAbst.new__sk0111111.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig SetAbst.lock___SERVER___user_01111111.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig SetAbst.event_HonestKey__sk_011111111.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig SetAbst.insert___SERVER___pki__user__pk__sk_0111111111.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig SetAbst.insert___USER___user___sk01111111111.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig SetAbst.new__nsk012111.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig SetAbst.lock___USER___user_0121111.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig SetAbst.lookup___USER___user__as__sk01211111.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig SetAbst.event_HonestKey__nsk_012111111.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig SetAbst.delete___USER___user_0121111111.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig SetAbst.insert___USER___user___nsk01211111111.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig SetAbst.unlock___USER___user_012111111111.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig SetAbst.out___renew___user__pk__nsk__0121111111111.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig SetAbst.out_sign___renew___user__pk__nsk_____sk_01211111111111.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (Deriv.sound sig s27 (.app "sign" [.app "pair" [.pub "confirm", .sent 65], .pub "?pki"]) _ (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig SetAbst.in_sign___confirm___sign___renew___user__pk__nsk_____sk____pki_012111111111111.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig SetAbst.event_Revoked__sk_0121111111111111.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig SetAbst.out__sk01211111111111111.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (Deriv.sound sig s31 (.sent 74) _ (by native_decide))

theorem reachable : s32.Reachable transition := r32

theorem linear : Linear TamarinDyLean.DFact s32 := linear_of_nodup s32 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s32).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s32 SetAbst.Honest_Revoked_Known_Reachable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s32))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s32 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : SetAbst.Honest_Revoked_Known_Reachable := (semantics_iff SetAbst.Honest_Revoked_Known_Reachable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s32, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s32) (by native_decide)⟩
end SetAbst.Replay
