-- The replay of Tamarin's trace for lemma `exists_detect_no_R_compromise` of `examples/csf17/counter-protocol.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf17.counter_protocol.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf17.counter_protocol.ReplayModel

set_option tamarin.corpusLemmas true

namespace counter_example.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "?ni.1" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.pub "?ni.2" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.pub "?ni.3" : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 6)]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 10)]
def i5 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 14), (⟨"ltkA", .fresh⟩, .fresh 6), (⟨"ltkB", .fresh⟩, .fresh 10)]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [8, 12])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 14), (⟨"ltkR", .fresh⟩, .fresh 6), (⟨"nr", .fresh⟩, .fresh 17), (⟨"ni", .msg⟩, .pub "?ni.2"), (⟨"pkI", .msg⟩, .app "pk" [.fresh 10]), (⟨"rc", .msg⟩, .pub "0")]
def i7 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [16, 3])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 21)]
def i8 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 25), (⟨"ltkA", .fresh⟩, .fresh 21), (⟨"ltkB", .fresh⟩, .fresh 6)]
def i9 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [23, 8])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 28), (⟨"ltkA", .fresh⟩, .fresh 6), (⟨"ltkB", .fresh⟩, .fresh 21)]
def i10 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [8, 23])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 28), (⟨"ltkI", .fresh⟩, .fresh 6), (⟨"ni", .fresh⟩, .fresh 31), (⟨"ic", .msg⟩, .pub "0"), (⟨"pkR", .msg⟩, .app "pk" [.fresh 21])]
def i11 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [30])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.fresh 31 : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 37)]
def i13 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 41), (⟨"ltkA", .fresh⟩, .fresh 21), (⟨"ltkB", .fresh⟩, .fresh 37)]
def i14 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [23, 39])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 41), (⟨"ltkR", .fresh⟩, .fresh 21), (⟨"nr", .fresh⟩, .fresh 44), (⟨"ni", .msg⟩, .pub "?ni.3"), (⟨"pkI", .msg⟩, .app "pk" [.fresh 37]), (⟨"rc", .msg⟩, .pub "0")]
def i15 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [43, 5])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 6)]
def i16 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [8])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 25), (⟨"ltkR", .fresh⟩, .fresh 21), (⟨"nr", .fresh⟩, .fresh 50), (⟨"ni", .msg⟩, .pub "?ni.1"), (⟨"pkI", .msg⟩, .app "pk" [.fresh 6]), (⟨"rc", .msg⟩, .pub "0")]
def i17 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [27, 1])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 6], .app "pair" [.app "pk" [.fresh 21], .app "pair" [.pub "?ni.1", .app "pair" [.fresh 50, .app "S" [.pub "0"]]]]]], .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 6], .app "pair" [.app "pk" [.fresh 21], .app "pair" [.pub "?ni.1", .app "pair" [.fresh 50, .app "S" [.pub "0"]]]]]], .fresh 6]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 25), (⟨"inj", .fresh⟩, .fresh 56), (⟨"ltkR", .fresh⟩, .fresh 21), (⟨"ni", .msg⟩, .pub "?ni.1"), (⟨"nr", .msg⟩, .fresh 50), (⟨"pkI", .msg⟩, .app "pk" [.fresh 6]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 6], .app "pair" [.app "pk" [.fresh 21], .app "pair" [.pub "?ni.1", .app "pair" [.fresh 50, .app "S" [.pub "0"]]]]]], .fresh 6]), (⟨"src", .msg⟩, .app "S" [.pub "0"])]
def i19 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [52, 55])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 25), (⟨"ltkR", .fresh⟩, .fresh 21), (⟨"nr", .fresh⟩, .fresh 59), (⟨"ni", .msg⟩, .fresh 31), (⟨"pkI", .msg⟩, .app "pk" [.fresh 6]), (⟨"rc", .msg⟩, .app "S" [.pub "0"])]
def i20 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [58, 36])⟩
def s20 : ExecTrace := runStep transition s19 i20
def i21 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 21], .app "pair" [.app "pk" [.fresh 6], .app "pair" [.fresh 31, .app "pair" [.fresh 59, .app "S" [.app "S" [.pub "0"]]]]]]], .app "sign" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 21], .app "pair" [.app "pk" [.fresh 6], .app "pair" [.fresh 31, .app "pair" [.fresh 59, .app "S" [.app "S" [.pub "0"]]]]]]], .fresh 21]] : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 28), (⟨"ltkI", .fresh⟩, .fresh 6), (⟨"ic", .msg⟩, .pub "0"), (⟨"ni", .msg⟩, .fresh 31), (⟨"nr", .msg⟩, .fresh 59), (⟨"pkR", .msg⟩, .app "pk" [.fresh 21]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 21], .app "pair" [.app "pk" [.fresh 6], .app "pair" [.fresh 31, .app "pair" [.fresh 59, .app "S" [.app "S" [.pub "0"]]]]]]], .fresh 21]), (⟨"src", .msg⟩, .app "S" [.app "S" [.pub "0"]])]
def i22 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [33, 64])⟩
def s22 : ExecTrace := runStep transition s21 i22

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?ni.1") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "?ni.2") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.pub "?ni.3") _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig counter_example.RegisterKey.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig counter_example.RegisterKey.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig counter_example.BindState_Resp.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig counter_example.R_m1.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig counter_example.RegisterKey.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig counter_example.BindState_Resp.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig counter_example.BindState_Init.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig counter_example.I_m0.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.sent 34) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig counter_example.RegisterKey.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig counter_example.BindState_Resp.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig counter_example.R_m1.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig counter_example.CompromiseKey.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig counter_example.R_m1.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "pair" [.app "pair" [.pub "2", .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 20]]], .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 47]]], .app "pair" [.pub "?ni.1", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 53]]]]]], .app "S" [.pub "0"]]]]]], .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 20]]], .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 47]]], .app "pair" [.pub "?ni.1", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 53]]]]]], .app "S" [.pub "0"]]]]]], .sent 49]]) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig counter_example.R_m2.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig counter_example.R_m1.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 47]]], .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 20]]], .app "pair" [.sent 34, .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 62]]]]]], .app "S" [.app "S" [.pub "0"]]]]]]], .app "snd" [.sent 62]]) _ (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig counter_example.I_detect.deep bs22 (by native_decide) (by native_decide))

theorem reachable : s22.Reachable transition := r22

theorem linear : Linear TamarinDyLean.DFact s22 := linear_of_nodup s22 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s22).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s22 counter_example.exists_detect_no_R_compromise.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s22))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s22 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : counter_example.exists_detect_no_R_compromise := (semantics_iff counter_example.exists_detect_no_R_compromise.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s22, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s22) (by native_decide)⟩
end counter_example.Replay
