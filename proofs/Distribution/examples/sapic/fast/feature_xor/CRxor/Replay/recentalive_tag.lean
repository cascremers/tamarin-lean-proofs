-- The replay of Tamarin's trace for lemma `recentalive_tag` of `examples/sapic/fast/feature-xor/CRxor.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.sapic.fast.feature_xor.CRxor.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.sapic.fast.feature_xor.CRxor.ReplayModel

set_option tamarin.corpusLemmas true

namespace CRXOR.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "?na.1" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := []
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4)]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [3])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4)]
def i4 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4)]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [8])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4)]
def i6 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [10])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4)]
def i7 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [13])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4), (⟨"na.2", .msg⟩, .pub "?na.1")]
def i8 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [15, 1])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4), (⟨"nb.2", .fresh⟩, .fresh 18), (⟨"na.2", .msg⟩, .pub "?na.1")]
def i9 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [17])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4), (⟨"nb.2", .fresh⟩, .fresh 18), (⟨"na.2", .msg⟩, .pub "?na.1"), (⟨"zero", .msg⟩, .app "zero" [])]
def i10 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [20])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4), (⟨"nb.2", .fresh⟩, .fresh 18), (⟨"na.2", .msg⟩, .pub "?na.1"), (⟨"zero", .msg⟩, .app "zero" [])]
def i11 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [22])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4), (⟨"nb.2", .fresh⟩, .fresh 18), (⟨"na.2", .msg⟩, .pub "?na.1")]
def i12 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [24])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4), (⟨"nb.2", .fresh⟩, .fresh 18), (⟨"na.2", .msg⟩, .pub "?na.1")]
def i13 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [26])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4)]
def i14 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [8])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4)]
def i15 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [31])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4)]
def i16 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [33])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4), (⟨"na.1", .fresh⟩, .fresh 37)]
def i17 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [36])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4), (⟨"na.1", .fresh⟩, .fresh 37)]
def i18 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [39])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4), (⟨"na.1", .fresh⟩, .fresh 37)]
def i19 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [41])⟩
def s19 : ExecTrace := runStep transition s18 i19
def i20 : transition.Input := ⟨.isend, (.app "pair" [.app "h" [.app "xor" [.fresh 4, .app "xor" [.fresh 18, .pub "?na.1"]]], .app "xor" [.fresh 37, .app "xor" [.fresh 18, .pub "?na.1"]]] : GTerm).eval sig⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4), (⟨"na.1", .fresh⟩, .fresh 37), (⟨"m.1", .msg⟩, .app "h" [.app "xor" [.fresh 4, .app "xor" [.fresh 18, .pub "?na.1"]]]), (⟨"nb.1", .msg⟩, .app "xor" [.fresh 37, .app "xor" [.fresh 18, .pub "?na.1"]])]
def i21 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [43, 46])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4), (⟨"na.1", .fresh⟩, .fresh 37), (⟨"m.1", .msg⟩, .app "h" [.app "xor" [.fresh 4, .app "xor" [.fresh 18, .pub "?na.1"]]]), (⟨"nb.1", .msg⟩, .app "xor" [.fresh 37, .app "xor" [.fresh 18, .pub "?na.1"]])]
def i22 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [48])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"k.1", .fresh⟩, .fresh 4), (⟨"na.1", .fresh⟩, .fresh 37), (⟨"m.1", .msg⟩, .app "h" [.app "xor" [.fresh 4, .app "xor" [.fresh 18, .pub "?na.1"]]]), (⟨"nb.1", .msg⟩, .app "xor" [.fresh 37, .app "xor" [.fresh 18, .pub "?na.1"]])]
def i23 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [50])⟩
def s23 : ExecTrace := runStep transition s22 i23

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?na.1") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig CRXOR.Init.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig CRXOR.newk_0_.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig CRXOR.p_0_1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig CRXOR.p_1_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig CRXOR.p_0_11.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig CRXOR.Responder_0_112.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig CRXOR.inna_0_1121.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig CRXOR.newnb_0_11211.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig CRXOR.ifnazero_1_112111.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig CRXOR.eventNeqForExecnazero_0_1121112.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig CRXOR.eventResponsek_0_11211121.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig CRXOR.outhknbnanb_0_112111211.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig CRXOR.p_1_1.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig CRXOR.p_0_11.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig CRXOR.Initiator_0_111.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig CRXOR.newna_0_1111.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig CRXOR.eventChallengena_0_11111.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig CRXOR.outna_0_111111.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (Deriv.sound sig s19 (.app "pair" [.app "fst" [.sent 29], .app "xor" [.app "xor" [.pub "?na.1", .app "snd" [.sent 29]], .sent 44]]) _ (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig CRXOR.inmnb_0_1111111.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig CRXOR.ifhknanbm_0_11111111.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig CRXOR.eventAlivenak_0_111111111.deep bs23 (by native_decide) (by native_decide))

theorem reachable : s23.Reachable transition := r23

theorem linear : Linear TamarinDyLean.DFact s23 := linear_of_nodup s23 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s23).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s23 CRXOR.recentalive_tag.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s23))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s23 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : CRXOR.recentalive_tag := (semantics_iff CRXOR.recentalive_tag.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s23, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s23) (by native_decide)⟩
end CRXOR.Replay
