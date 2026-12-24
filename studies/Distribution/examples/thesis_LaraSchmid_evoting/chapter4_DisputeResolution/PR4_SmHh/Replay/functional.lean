-- The replay of Tamarin's trace for lemma `functional` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR4_SmHh.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR4_SmHh.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR4_SmHh.ReplayModel

set_option tamarin.corpusLemmas true

namespace PR4_SmHh.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "vs", .pub "?vs"]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "bs", .app "pair" [.pub "v", .pub "H"]]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "P", .app "pair" [.pub "S", .app "pair" [.pub "v", .pub "H"]]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "H", .app "pair" [.pub "P", .app "pair" [.pub "v", .pub "H"]]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 8), (⟨"X", .pub⟩, .pub "S")]
def i5 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"skS", .fresh⟩, .fresh 8), (⟨"v", .pub⟩, .pub "v")]
def i6 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [10])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"BB", .pub⟩, .pub "BB"), (⟨"H", .pub⟩, .pub "H"), (⟨"P", .pub⟩, .pub "P"), (⟨"v", .pub⟩, .pub "v")]
def i7 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [14])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"bs", .msg⟩, .app "pair" [.pub "v", .pub "H"]), (⟨"vs", .msg⟩, .pub "?vs"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i8 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [15, 3, 1])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bs", .app "pair" [.pub "v", .pub "H"]]), (⟨"A", .pub⟩, .pub "BB")]
def i9 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [25])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bs", .app "pair" [.pub "v", .pub "H"]]), (⟨"A", .pub⟩, .pub "BB")]
def i10 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [28])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "pair" [.pub "v", .pub "H"]), (⟨"A", .pub⟩, .pub "H"), (⟨"B", .pub⟩, .pub "P")]
def i11 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [7])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"b", .msg⟩, .app "pair" [.pub "v", .pub "H"]), (⟨"H", .pub⟩, .pub "H"), (⟨"P", .pub⟩, .pub "P"), (⟨"S", .pub⟩, .pub "S")]
def i12 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [16, 33])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "pair" [.pub "v", .pub "H"]), (⟨"A", .pub⟩, .pub "P"), (⟨"B", .pub⟩, .pub "S")]
def i13 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [5])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"skS", .fresh⟩, .fresh 8), (⟨"H", .pub⟩, .pub "H"), (⟨"P", .pub⟩, .pub "P"), (⟨"S", .pub⟩, .pub "S"), (⟨"v", .pub⟩, .pub "v")]
def i14 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [18, 37])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "sg" [.app "pair" [.pub "v", .pub "H"], .fresh 8]), (⟨"A", .pub⟩, .pub "S"), (⟨"B", .pub⟩, .pub "P")]
def i15 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [39])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "P", .app "sg" [.app "pair" [.pub "v", .pub "H"], .fresh 8]]] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.app "pair" [.pub "P", .app "pair" [.pub "H", .app "sg" [.app "pair" [.pub "v", .pub "H"], .fresh 8]]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "sg" [.app "pair" [.pub "v", .pub "H"], .fresh 8]), (⟨"A", .pub⟩, .pub "P"), (⟨"B", .pub⟩, .pub "H")]
def i18 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [45])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"c", .msg⟩, .app "sg" [.app "pair" [.pub "v", .pub "H"], .fresh 8]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"H", .pub⟩, .pub "H"), (⟨"P", .pub⟩, .pub "P"), (⟨"v", .pub⟩, .pub "v")]
def i19 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [22, 47])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"bRecorded", .msg⟩, .app "pair" [.pub "v", .pub "H"]), (⟨"c", .msg⟩, .app "sg" [.app "pair" [.pub "v", .pub "H"], .fresh 8]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"H", .pub⟩, .pub "H"), (⟨"P", .pub⟩, .pub "P"), (⟨"v", .pub⟩, .pub "v")]
def i20 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [49, 31])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "sg" [.app "pair" [.pub "v", .pub "H"], .fresh 8]), (⟨"A", .pub⟩, .pub "S"), (⟨"B", .pub⟩, .pub "P")]
def i21 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [43])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"c", .msg⟩, .app "sg" [.app "pair" [.pub "v", .pub "H"], .fresh 8]), (⟨"H", .pub⟩, .pub "H"), (⟨"P", .pub⟩, .pub "P"), (⟨"S", .pub⟩, .pub "S")]
def i22 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [17, 52])⟩
def s22 : ExecTrace := runStep transition s21 i22

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "S", .app "pair" [.pub "vs", .pub "?vs"]]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "S", .app "pair" [.pub "bs", .app "pair" [.pub "v", .pub "H"]]]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "P", .app "pair" [.pub "S", .app "pair" [.pub "v", .pub "H"]]]) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "H", .app "pair" [.pub "P", .app "pair" [.pub "v", .pub "H"]]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig PR4_SmHh.publickeyinfrastructure.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig PR4_SmHh.Setup.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig PR4_SmHh.H_1.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig PR4_SmHh.BB.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig PR4_SmHh.ChanOut_A.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig PR4_SmHh.ChanIn_A.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig PR4_SmHh.ChanIn_IR_HP.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig PR4_SmHh.P.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig PR4_SmHh.ChanIn_IR_PS.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig PR4_SmHh.S_1.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig PR4_SmHh.ChanOut_IR_SP.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.app "pair" [.pub "S", .app "pair" [.pub "P", .app "snd" [.app "snd" [.sent 41]]]]) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.pub "P", .app "pair" [.pub "H", .app "snd" [.app "snd" [.sent 41]]]]) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig PR4_SmHh.ChanIn_IR_PH.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig PR4_SmHh.H_2.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig PR4_SmHh.H_5.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig PR4_SmHh.ChanIn_IR_SP.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig PR4_SmHh.P_2.deep bs22 (by native_decide) (by native_decide))

theorem reachable : s22.Reachable transition := r22

theorem linear : Linear TamarinDyLean.DFact s22 := linear_of_nodup s22 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s22).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s22 PR4_SmHh.functional.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s22))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s22 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : PR4_SmHh.functional := (semantics_iff PR4_SmHh.functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s22, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s22) (by native_decide)⟩
end PR4_SmHh.Replay
