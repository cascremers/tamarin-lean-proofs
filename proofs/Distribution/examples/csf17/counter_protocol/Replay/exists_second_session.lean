-- The replay of Tamarin's trace for lemma `exists_second_session` of `examples/csf17/counter-protocol.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf17.counter_protocol.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf17.counter_protocol.ReplayModel

set_option tamarin.corpusLemmas true

namespace counter_example.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "?ni.2" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.pub "?ni.3" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 4)]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 8)]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 12), (⟨"ltkA", .fresh⟩, .fresh 4), (⟨"ltkB", .fresh⟩, .fresh 8)]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [6, 10])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 12), (⟨"ltkR", .fresh⟩, .fresh 4), (⟨"nr", .fresh⟩, .fresh 15), (⟨"ni", .msg⟩, .pub "?ni.2"), (⟨"pkI", .msg⟩, .app "pk" [.fresh 8]), (⟨"rc", .msg⟩, .pub "0")]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [14, 1])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 19)]
def i7 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 23), (⟨"ltkA", .fresh⟩, .fresh 4), (⟨"ltkB", .fresh⟩, .fresh 19)]
def i8 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [6, 21])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 23), (⟨"ltkI", .fresh⟩, .fresh 4), (⟨"ni", .fresh⟩, .fresh 26), (⟨"ic", .msg⟩, .pub "0"), (⟨"pkR", .msg⟩, .app "pk" [.fresh 19])]
def i9 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [25])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.fresh 26 : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 32)]
def i11 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 36), (⟨"ltkA", .fresh⟩, .fresh 19), (⟨"ltkB", .fresh⟩, .fresh 32)]
def i12 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [21, 34])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 36), (⟨"ltkR", .fresh⟩, .fresh 19), (⟨"nr", .fresh⟩, .fresh 39), (⟨"ni", .msg⟩, .pub "?ni.3"), (⟨"pkI", .msg⟩, .app "pk" [.fresh 32]), (⟨"rc", .msg⟩, .pub "0")]
def i13 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [38, 3])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 43), (⟨"ltkA", .fresh⟩, .fresh 19), (⟨"ltkB", .fresh⟩, .fresh 4)]
def i14 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [21, 6])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 43), (⟨"ltkR", .fresh⟩, .fresh 19), (⟨"nr", .fresh⟩, .fresh 46), (⟨"ni", .msg⟩, .fresh 26), (⟨"pkI", .msg⟩, .app "pk" [.fresh 4]), (⟨"rc", .msg⟩, .pub "0")]
def i15 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [45, 31])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 19], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.fresh 26, .app "pair" [.fresh 46, .app "S" [.pub "0"]]]]]], .app "sign" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 19], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.fresh 26, .app "pair" [.fresh 46, .app "S" [.pub "0"]]]]]], .fresh 19]] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 23), (⟨"ltkI", .fresh⟩, .fresh 4), (⟨"ic", .msg⟩, .pub "0"), (⟨"ni", .msg⟩, .fresh 26), (⟨"nr", .msg⟩, .fresh 46), (⟨"pkR", .msg⟩, .app "pk" [.fresh 19]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 19], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.fresh 26, .app "pair" [.fresh 46, .app "S" [.pub "0"]]]]]], .fresh 19]), (⟨"src", .msg⟩, .app "S" [.pub "0"])]
def i17 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [28, 51])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 19], .app "pair" [.fresh 26, .app "pair" [.fresh 46, .app "S" [.pub "0"]]]]]], .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 19], .app "pair" [.fresh 26, .app "pair" [.fresh 46, .app "S" [.pub "0"]]]]]], .fresh 4]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 43), (⟨"inj", .fresh⟩, .fresh 57), (⟨"ltkR", .fresh⟩, .fresh 19), (⟨"ni", .msg⟩, .fresh 26), (⟨"nr", .msg⟩, .fresh 46), (⟨"pkI", .msg⟩, .app "pk" [.fresh 4]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 19], .app "pair" [.fresh 26, .app "pair" [.fresh 46, .app "S" [.pub "0"]]]]]], .fresh 4]), (⟨"src", .msg⟩, .app "S" [.pub "0"])]
def i19 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [48, 56])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 23), (⟨"ltkI", .fresh⟩, .fresh 4), (⟨"ni", .fresh⟩, .fresh 60), (⟨"ic", .msg⟩, .app "S" [.pub "0"]), (⟨"pkR", .msg⟩, .app "pk" [.fresh 19])]
def i20 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [53])⟩
def s20 : ExecTrace := runStep transition s19 i20
def i21 : transition.Input := ⟨.isend, (.fresh 60 : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 43), (⟨"ltkR", .fresh⟩, .fresh 19), (⟨"nr", .fresh⟩, .fresh 66), (⟨"ni", .msg⟩, .fresh 60), (⟨"pkI", .msg⟩, .app "pk" [.fresh 4]), (⟨"rc", .msg⟩, .app "S" [.pub "0"])]
def i22 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [59, 65])⟩
def s22 : ExecTrace := runStep transition s21 i22
def i23 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 19], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.fresh 60, .app "pair" [.fresh 66, .app "S" [.app "S" [.pub "0"]]]]]]], .app "sign" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 19], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.fresh 60, .app "pair" [.fresh 66, .app "S" [.app "S" [.pub "0"]]]]]]], .fresh 19]] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 23), (⟨"ltkI", .fresh⟩, .fresh 4), (⟨"ic", .msg⟩, .app "S" [.pub "0"]), (⟨"ni", .msg⟩, .fresh 60), (⟨"nr", .msg⟩, .fresh 66), (⟨"pkR", .msg⟩, .app "pk" [.fresh 19]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 19], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.fresh 60, .app "pair" [.fresh 66, .app "S" [.app "S" [.pub "0"]]]]]]], .fresh 19]), (⟨"src", .msg⟩, .app "S" [.app "S" [.pub "0"]])]
def i24 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [62, 71])⟩
def s24 : ExecTrace := runStep transition s23 i24
def i25 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 19], .app "pair" [.fresh 60, .app "pair" [.fresh 66, .app "S" [.app "S" [.pub "0"]]]]]]], .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 19], .app "pair" [.fresh 60, .app "pair" [.fresh 66, .app "S" [.app "S" [.pub "0"]]]]]]], .fresh 4]] : GTerm).eval sig⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 43), (⟨"inj", .fresh⟩, .fresh 77), (⟨"ltkR", .fresh⟩, .fresh 19), (⟨"ni", .msg⟩, .fresh 60), (⟨"nr", .msg⟩, .fresh 66), (⟨"pkI", .msg⟩, .app "pk" [.fresh 4]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 19], .app "pair" [.fresh 60, .app "pair" [.fresh 66, .app "S" [.app "S" [.pub "0"]]]]]]], .fresh 4]), (⟨"src", .msg⟩, .app "S" [.app "S" [.pub "0"]])]
def i26 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [68, 76])⟩
def s26 : ExecTrace := runStep transition s25 i26

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?ni.2") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "?ni.3") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig counter_example.RegisterKey.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig counter_example.RegisterKey.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig counter_example.BindState_Resp.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig counter_example.R_m1.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig counter_example.RegisterKey.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig counter_example.BindState_Init.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig counter_example.I_m0.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.sent 29) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig counter_example.RegisterKey.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig counter_example.BindState_Resp.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig counter_example.R_m1.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig counter_example.BindState_Resp.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig counter_example.R_m1.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 42]]], .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 18]]], .app "pair" [.sent 29, .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 49]]]]]], .app "S" [.pub "0"]]]]]], .app "snd" [.sent 49]]) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig counter_example.I_m2.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "pair" [.app "pair" [.pub "2", .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 18]]], .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 42]]], .app "pair" [.sent 29, .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 49]]]]]], .app "S" [.pub "0"]]]]]], .app "snd" [.sent 54]]) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig counter_example.R_m2.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig counter_example.I_m0.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.sent 63) _ (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig counter_example.R_m1.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 42]]], .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 18]]], .app "pair" [.sent 63, .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 69]]]]]], .app "S" [.app "S" [.pub "0"]]]]]]], .app "snd" [.sent 69]]) _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig counter_example.I_m2.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (Deriv.sound sig s24 (.app "pair" [.app "pair" [.pub "2", .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 18]]], .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 42]]], .app "pair" [.sent 63, .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 69]]]]]], .app "S" [.app "S" [.pub "0"]]]]]]], .app "snd" [.sent 74]]) _ (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig counter_example.R_m2.deep bs26 (by native_decide) (by native_decide))

theorem reachable : s26.Reachable transition := r26

theorem linear : Linear TamarinDyLean.DFact s26 := linear_of_nodup s26 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s26).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s26 counter_example.exists_second_session.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s26))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s26 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : counter_example.exists_second_session := (semantics_iff counter_example.exists_second_session.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s26, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s26) (by native_decide)⟩
end counter_example.Replay
