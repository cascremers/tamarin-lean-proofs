-- The replay of Tamarin's trace for lemma `honestly_executable` of `examples/loops/TESLA_Scheme2_lossless.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.loops.TESLA_Scheme2_lossless.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.loops.TESLA_Scheme2_lossless.ReplayModel

set_option tamarin.corpusLemmas true

namespace TESLA_Scheme2_lossless.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "?nR.1" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 2), (⟨"A", .pub⟩, .pub "$S")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"nR", .fresh⟩, .fresh 7), (⟨"S", .pub⟩, .pub "$S")]
def i3 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.fresh 7 : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 13), (⟨"A", .pub⟩, .pub "$S")]
def i5 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"seed", .fresh⟩, .fresh 18)]
def i6 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"chain", .msg⟩, .fresh 18)]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [20])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"chain", .msg⟩, .app "f" [.fresh 18])]
def i8 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [22])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"kZero", .msg⟩, .app "f" [.app "f" [.fresh 18]]), (⟨"S", .pub⟩, .pub "$S")]
def i9 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [25])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"S", .msg⟩, .pub "$S"), (⟨"kOne", .msg⟩, .app "f" [.fresh 18]), (⟨"kZero", .msg⟩, .app "f" [.app "f" [.fresh 18]]), (⟨"mOne", .msg⟩, .fresh 30)]
def i10 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [28, 26])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "pair" [.fresh 30, .app "MAC" [.app "f" [.fresh 18], .fresh 30]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"S", .msg⟩, .pub "$S"), (⟨"kZero", .msg⟩, .app "f" [.app "f" [.fresh 18]]), (⟨"ltkS", .msg⟩, .fresh 2), (⟨"nR", .msg⟩, .pub "?nR.1")]
def i12 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [29, 4, 1])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"S", .msg⟩, .pub "$S"), (⟨"kZero", .msg⟩, .app "f" [.app "f" [.fresh 18]]), (⟨"ltkS", .msg⟩, .fresh 13), (⟨"nR", .msg⟩, .fresh 7)]
def i13 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [29, 15, 12])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.fresh 7, .app "f" [.app "f" [.fresh 18]]], .app "sign" [.app "pair" [.fresh 7, .app "f" [.app "f" [.fresh 18]]], .fresh 13]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"S", .msg⟩, .pub "$S"), (⟨"kZero", .msg⟩, .app "f" [.app "f" [.fresh 18]]), (⟨"nR", .msg⟩, .fresh 7), (⟨"pkS", .msg⟩, .app "pk" [.fresh 13]), (⟨"signature", .msg⟩, .app "sign" [.app "pair" [.fresh 7, .app "f" [.app "f" [.fresh 18]]], .fresh 13])]
def i15 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [9, 16, 41])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"S", .msg⟩, .pub "$S"), (⟨"expiryCheckOne", .msg⟩, .fresh 44), (⟨"kZero", .msg⟩, .app "f" [.app "f" [.fresh 18]]), (⟨"mOne", .msg⟩, .fresh 30), (⟨"macOne", .msg⟩, .app "MAC" [.app "f" [.fresh 18], .fresh 30])]
def i16 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [43, 35])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"S", .msg⟩, .pub "$S"), (⟨"kN", .msg⟩, .fresh 18), (⟨"kNp", .msg⟩, .app "f" [.fresh 18]), (⟨"mN", .msg⟩, .fresh 47)]
def i17 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [32, 23])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "pair" [.app "f" [.fresh 18], .app "pair" [.pub "?mN", .pub "?macN"]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"S", .msg⟩, .pub "$S"), (⟨"expiryCheckN", .msg⟩, .fresh 53), (⟨"expiryCheckNp", .msg⟩, .fresh 44), (⟨"kNp", .msg⟩, .app "f" [.fresh 18]), (⟨"kNpp", .msg⟩, .app "f" [.app "f" [.fresh 18]]), (⟨"mN", .msg⟩, .pub "?mN"), (⟨"mNp", .msg⟩, .fresh 30), (⟨"macN", .msg⟩, .pub "?macN"), (⟨"macNp", .msg⟩, .app "MAC" [.app "f" [.fresh 18], .fresh 30]), (⟨"msgNp", .msg⟩, .app "pair" [.fresh 30, .app "MAC" [.app "f" [.fresh 18], .fresh 30]])]
def i19 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [46, 52])⟩
def s19 : ExecTrace := runStep transition s18 i19

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?nR.1") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig TESLA_Scheme2_lossless.Generate_Keypair.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig TESLA_Scheme2_lossless.Receiver0a.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "snd" [.sent 10]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig TESLA_Scheme2_lossless.Generate_Keypair.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig TESLA_Scheme2_lossless.Gen_Start.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig TESLA_Scheme2_lossless.Gen_Step.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig TESLA_Scheme2_lossless.Gen_Step.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig TESLA_Scheme2_lossless.Gen_Stop.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig TESLA_Scheme2_lossless.Sender1.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "pair" [.app "fst" [.sent 33], .app "snd" [.sent 33]]) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig TESLA_Scheme2_lossless.Sender0.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig TESLA_Scheme2_lossless.Sender0.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "pair" [.app "pair" [.app "snd" [.sent 10], .app "snd" [.app "fst" [.sent 37]]], .app "snd" [.sent 39]]) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig TESLA_Scheme2_lossless.Receiver0b.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig TESLA_Scheme2_lossless.Receiver1.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig TESLA_Scheme2_lossless.SenderN.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "pair" [.app "fst" [.sent 50], .app "pair" [.pub "?mN", .pub "?macN"]]) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig TESLA_Scheme2_lossless.ReceiverN.deep bs19 (by native_decide) (by native_decide))

theorem reachable : s19.Reachable transition := r19

theorem linear : Linear TamarinDyLean.DFact s19 := linear_of_nodup s19 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s19).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s19 TESLA_Scheme2_lossless.honestly_executable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s19))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s19 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : TESLA_Scheme2_lossless.honestly_executable := (semantics_iff TESLA_Scheme2_lossless.honestly_executable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s19, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s19) (by native_decide)⟩
end TESLA_Scheme2_lossless.Replay
