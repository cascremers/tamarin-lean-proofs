-- The replay of Tamarin's trace for lemma `authentic_reachable` of `examples/loops/TESLA_Scheme1.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.loops.TESLA_Scheme1.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.loops.TESLA_Scheme1.ReplayModel

set_option tamarin.corpusLemmas true

namespace TESLA_Scheme1.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "?R.2", .app "pair" [.pub "$S", .pub "?nR.1"]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 2), (⟨"A", .pub⟩, .pub "$S")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"nR", .fresh⟩, .fresh 7), (⟨"R", .pub⟩, .pub "$R.1"), (⟨"S", .pub⟩, .pub "$S")]
def i3 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "?R", .app "pair" [.pub "$S", .fresh 7]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 13), (⟨"A", .pub⟩, .pub "$S")]
def i5 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"k1", .fresh⟩, .fresh 18), (⟨"S", .pub⟩, .pub "$S")]
def i6 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"k1", .fresh⟩, .fresh 18), (⟨"k2", .fresh⟩, .fresh 23), (⟨"m1", .fresh⟩, .fresh 22), (⟨"S", .msg⟩, .pub "$S")]
def i7 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [20])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"R", .msg⟩, .pub "?R.2"), (⟨"S", .msg⟩, .pub "$S"), (⟨"k1", .msg⟩, .fresh 18), (⟨"ltkS", .msg⟩, .fresh 2), (⟨"nR", .msg⟩, .pub "?nR.1")]
def i8 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [21, 1, 4])⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.fresh 22, .app "f" [.fresh 23]], .app "MAC" [.app "pair" [.fresh 22, .app "f" [.fresh 23]], .fresh 18]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"R", .msg⟩, .pub "?R"), (⟨"S", .msg⟩, .pub "$S"), (⟨"k1", .msg⟩, .fresh 18), (⟨"ltkS", .msg⟩, .fresh 13), (⟨"nR", .msg⟩, .fresh 7)]
def i10 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [21, 12, 15])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "pair" [.pub "$S", .app "pair" [.pub "$R.1", .app "pair" [.app "f" [.fresh 18], .app "sign" [.app "pair" [.app "f" [.fresh 18], .fresh 7], .fresh 13]]]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"rid", .fresh⟩, .fresh 35), (⟨"R", .msg⟩, .pub "$R.1"), (⟨"S", .msg⟩, .pub "$S"), (⟨"commit_k1", .msg⟩, .app "f" [.fresh 18]), (⟨"nR", .msg⟩, .fresh 7), (⟨"pkS", .msg⟩, .app "pk" [.fresh 13]), (⟨"signature", .msg⟩, .app "sign" [.app "pair" [.app "f" [.fresh 18], .fresh 7], .fresh 13])]
def i12 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [9, 16, 34])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"rid", .fresh⟩, .fresh 38), (⟨"S", .msg⟩, .pub "$S"), (⟨"commit_k1", .msg⟩, .app "f" [.fresh 18]), (⟨"nR", .msg⟩, .fresh 35)]
def i13 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [37])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"S", .msg⟩, .pub "$S"), (⟨"commit_k1", .msg⟩, .app "f" [.fresh 18]), (⟨"commit_k2", .msg⟩, .app "f" [.fresh 23]), (⟨"m1", .msg⟩, .fresh 22), (⟨"mac1", .msg⟩, .app "MAC" [.app "pair" [.fresh 22, .app "f" [.fresh 23]], .fresh 18]), (⟨"rid", .msg⟩, .fresh 35)]
def i14 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [40, 30])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 23), (⟨"kNew", .fresh⟩, .fresh 44), (⟨"kOld", .fresh⟩, .fresh 18), (⟨"m", .fresh⟩, .fresh 43), (⟨"S", .msg⟩, .pub "$S")]
def i15 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [25])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "?m", .app "pair" [.pub "?commit_kNew", .fresh 18]], .pub "?mac"] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"S", .msg⟩, .pub "$S"), (⟨"commit_k", .msg⟩, .app "f" [.fresh 23]), (⟨"commit_kNew", .msg⟩, .pub "?commit_kNew"), (⟨"dataOld", .msg⟩, .app "pair" [.fresh 22, .app "f" [.fresh 23]]), (⟨"kOld", .msg⟩, .fresh 18), (⟨"m", .msg⟩, .pub "?m"), (⟨"mac", .msg⟩, .pub "?mac"), (⟨"rid", .msg⟩, .fresh 35)]
def i17 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [49, 42])⟩
def s17 : ExecTrace := runStep transition s16 i17

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "?R.2", .app "pair" [.pub "$S", .pub "?nR.1"]]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig TESLA_Scheme1.Generate_Keypair.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig TESLA_Scheme1.Receiver0a.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "?R", .app "pair" [.pub "$S", .app "snd" [.app "snd" [.sent 10]]]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig TESLA_Scheme1.Generate_Keypair.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig TESLA_Scheme1.Sender_Setup.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig TESLA_Scheme1.Send1.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig TESLA_Scheme1.Sender0a.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.app "pair" [.app "pair" [.app "fst" [.app "fst" [.sent 26]], .app "snd" [.app "fst" [.sent 26]]], .app "snd" [.sent 26]]) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig TESLA_Scheme1.Sender0a.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "pair" [.pub "$S", .app "pair" [.pub "$R.1", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 28]]], .app "snd" [.app "snd" [.app "snd" [.sent 32]]]]]]) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig TESLA_Scheme1.Receiver0b.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig TESLA_Scheme1.Receiver0b_check.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig TESLA_Scheme1.Recv1.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig TESLA_Scheme1.SendN.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.app "pair" [.app "pair" [.pub "?m", .app "pair" [.pub "?commit_kNew", .app "snd" [.app "snd" [.app "fst" [.sent 47]]]]], .pub "?mac"]) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig TESLA_Scheme1.RecvN.deep bs17 (by native_decide) (by native_decide))

theorem reachable : s17.Reachable transition := r17

theorem linear : Linear TamarinDyLean.DFact s17 := linear_of_nodup s17 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s17).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s17 TESLA_Scheme1.authentic_reachable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s17))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s17 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : TESLA_Scheme1.authentic_reachable := (semantics_iff TESLA_Scheme1.authentic_reachable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s17, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s17) (by native_decide)⟩
end TESLA_Scheme1.Replay
