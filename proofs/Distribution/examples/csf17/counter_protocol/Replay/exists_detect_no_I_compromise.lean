-- The replay of Tamarin's trace for lemma `exists_detect_no_I_compromise` of `examples/csf17/counter-protocol.spthy` (spthy2lean replay,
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
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 4)]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 8)]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 12)]
def i5 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 16)]
def i6 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 20), (⟨"ltkA", .fresh⟩, .fresh 12), (⟨"ltkB", .fresh⟩, .fresh 16)]
def i7 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [14, 18])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 20), (⟨"ltkI", .fresh⟩, .fresh 12), (⟨"ni", .fresh⟩, .fresh 23), (⟨"ic", .msg⟩, .pub "0"), (⟨"pkR", .msg⟩, .app "pk" [.fresh 16])]
def i8 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [22])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 27), (⟨"ltkA", .fresh⟩, .fresh 16), (⟨"ltkB", .fresh⟩, .fresh 8)]
def i9 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [18, 10])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 27), (⟨"ltkR", .fresh⟩, .fresh 16), (⟨"nr", .fresh⟩, .fresh 30), (⟨"ni", .msg⟩, .pub "?ni.2"), (⟨"pkI", .msg⟩, .app "pk" [.fresh 8]), (⟨"rc", .msg⟩, .pub "0")]
def i10 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [29, 3])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 16)]
def i11 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [18])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 36), (⟨"ltkA", .fresh⟩, .fresh 12), (⟨"ltkB", .fresh⟩, .fresh 4)]
def i12 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [14, 6])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 36), (⟨"ltkR", .fresh⟩, .fresh 12), (⟨"nr", .fresh⟩, .fresh 39), (⟨"ni", .msg⟩, .pub "?ni.1"), (⟨"pkI", .msg⟩, .app "pk" [.fresh 4]), (⟨"rc", .msg⟩, .pub "0")]
def i13 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [38, 1])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 16], .app "pair" [.app "pk" [.fresh 12], .app "pair" [.fresh 23, .app "pair" [.pub "?nr", .pub "?src"]]]]], .app "sign" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 16], .app "pair" [.app "pk" [.fresh 12], .app "pair" [.fresh 23, .app "pair" [.pub "?nr", .pub "?src"]]]]], .fresh 16]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 20), (⟨"ltkI", .fresh⟩, .fresh 12), (⟨"ic", .msg⟩, .pub "0"), (⟨"ni", .msg⟩, .fresh 23), (⟨"nr", .msg⟩, .pub "?nr"), (⟨"pkR", .msg⟩, .app "pk" [.fresh 16]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 16], .app "pair" [.app "pk" [.fresh 12], .app "pair" [.fresh 23, .app "pair" [.pub "?nr", .pub "?src"]]]]], .fresh 16]), (⟨"src", .msg⟩, .pub "?src")]
def i15 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [25, 44])⟩
def s15 : ExecTrace := runStep transition s14 i15

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?ni.1") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "?ni.2") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig counter_example.RegisterKey.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig counter_example.RegisterKey.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig counter_example.RegisterKey.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig counter_example.RegisterKey.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig counter_example.BindState_Init.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig counter_example.I_m0.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig counter_example.BindState_Resp.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig counter_example.R_m1.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig counter_example.CompromiseKey.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig counter_example.BindState_Resp.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig counter_example.R_m1.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 33]]], .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 42]]], .app "pair" [.sent 26, .app "pair" [.pub "?nr", .pub "?src"]]]]], .app "sign" [.app "pair" [.pub "1", .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 33]]], .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 42]]], .app "pair" [.sent 26, .app "pair" [.pub "?nr", .pub "?src"]]]]], .sent 35]]) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig counter_example.I_detect.deep bs15 (by native_decide) (by native_decide))

theorem reachable : s15.Reachable transition := r15

theorem linear : Linear TamarinDyLean.DFact s15 := linear_of_nodup s15 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s15).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s15 counter_example.exists_detect_no_I_compromise.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s15))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s15 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : counter_example.exists_detect_no_I_compromise := (semantics_iff counter_example.exists_detect_no_I_compromise.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s15, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s15) (by native_decide)⟩
end counter_example.Replay
