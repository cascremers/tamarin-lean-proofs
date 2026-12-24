-- The replay of Tamarin's trace for lemma `functional` of `examples/thesis-LaraSchmid-evoting/chapter4_DisputeResolution/PR4_ShHh.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR4_ShHh.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter4_DisputeResolution.PR4_ShHh.ReplayModel

set_option tamarin.corpusLemmas true

namespace PR4_ShHh.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "P", .app "pair" [.pub "S", .app "pair" [.pub "v", .pub "H"]]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "H", .app "pair" [.pub "P", .app "pair" [.pub "v", .pub "H"]]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 4), (⟨"X", .pub⟩, .pub "S")]
def i3 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"skS", .fresh⟩, .fresh 4), (⟨"v", .pub⟩, .pub "v")]
def i4 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"BB", .pub⟩, .pub "BB"), (⟨"H", .pub⟩, .pub "H"), (⟨"P", .pub⟩, .pub "P"), (⟨"v", .pub⟩, .pub "v")]
def i5 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [10])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "pair" [.pub "v", .pub "H"]), (⟨"A", .pub⟩, .pub "H"), (⟨"B", .pub⟩, .pub "P")]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [3])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"b", .msg⟩, .app "pair" [.pub "v", .pub "H"]), (⟨"H", .pub⟩, .pub "H"), (⟨"P", .pub⟩, .pub "P"), (⟨"S", .pub⟩, .pub "S")]
def i7 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [12, 20])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "pair" [.pub "v", .pub "H"]), (⟨"A", .pub⟩, .pub "P"), (⟨"B", .pub⟩, .pub "S")]
def i8 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [1])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"skS", .fresh⟩, .fresh 4), (⟨"H", .pub⟩, .pub "H"), (⟨"P", .pub⟩, .pub "P"), (⟨"S", .pub⟩, .pub "S"), (⟨"v", .pub⟩, .pub "v")]
def i9 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [14, 24])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bs", .app "pair" [.pub "v", .pub "H"]]), (⟨"A", .pub⟩, .pub "S")]
def i10 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [27])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bs", .app "pair" [.pub "v", .pub "H"]]), (⟨"A", .pub⟩, .pub "S")]
def i11 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [30])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "vs", .pub "v"]), (⟨"A", .pub⟩, .pub "S")]
def i12 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [28])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "vs", .pub "v"]), (⟨"A", .pub⟩, .pub "S")]
def i13 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [35])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"bs", .msg⟩, .app "pair" [.pub "v", .pub "H"]), (⟨"vs", .msg⟩, .pub "v"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i14 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [11, 33, 38])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bs", .app "pair" [.pub "v", .pub "H"]]), (⟨"A", .pub⟩, .pub "BB")]
def i15 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [40])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bs", .app "pair" [.pub "v", .pub "H"]]), (⟨"A", .pub⟩, .pub "BB")]
def i16 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [43])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "sg" [.app "pair" [.pub "v", .pub "H"], .fresh 4]), (⟨"A", .pub⟩, .pub "S"), (⟨"B", .pub⟩, .pub "P")]
def i17 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [26])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "P", .app "sg" [.app "pair" [.pub "v", .pub "H"], .fresh 4]]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.app "pair" [.pub "P", .app "pair" [.pub "H", .app "sg" [.app "pair" [.pub "v", .pub "H"], .fresh 4]]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "sg" [.app "pair" [.pub "v", .pub "H"], .fresh 4]), (⟨"A", .pub⟩, .pub "P"), (⟨"B", .pub⟩, .pub "H")]
def i20 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [52])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"c", .msg⟩, .app "sg" [.app "pair" [.pub "v", .pub "H"], .fresh 4]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"H", .pub⟩, .pub "H"), (⟨"P", .pub⟩, .pub "P"), (⟨"v", .pub⟩, .pub "v")]
def i21 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [17, 54])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"bRecorded", .msg⟩, .app "pair" [.pub "v", .pub "H"]), (⟨"c", .msg⟩, .app "sg" [.app "pair" [.pub "v", .pub "H"], .fresh 4]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"H", .pub⟩, .pub "H"), (⟨"P", .pub⟩, .pub "P"), (⟨"v", .pub⟩, .pub "v")]
def i22 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [56, 46])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"m", .msg⟩, .app "sg" [.app "pair" [.pub "v", .pub "H"], .fresh 4]), (⟨"A", .pub⟩, .pub "S"), (⟨"B", .pub⟩, .pub "P")]
def i23 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [50])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"c", .msg⟩, .app "sg" [.app "pair" [.pub "v", .pub "H"], .fresh 4]), (⟨"H", .pub⟩, .pub "H"), (⟨"P", .pub⟩, .pub "P"), (⟨"S", .pub⟩, .pub "S")]
def i24 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [13, 59])⟩
def s24 : ExecTrace := runStep transition s23 i24

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "P", .app "pair" [.pub "S", .app "pair" [.pub "v", .pub "H"]]]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "H", .app "pair" [.pub "P", .app "pair" [.pub "v", .pub "H"]]]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig PR4_ShHh.publickeyinfrastructure.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig PR4_ShHh.Setup.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig PR4_ShHh.H_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig PR4_ShHh.ChanIn_IR_HP.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig PR4_ShHh.P.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig PR4_ShHh.ChanIn_IR_PS.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig PR4_ShHh.S_1.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig PR4_ShHh.ChanOut_A.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig PR4_ShHh.ChanIn_A.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig PR4_ShHh.ChanOut_A.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig PR4_ShHh.ChanIn_A.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig PR4_ShHh.BB.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig PR4_ShHh.ChanOut_A.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig PR4_ShHh.ChanIn_A.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig PR4_ShHh.ChanOut_IR_SP.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "pair" [.pub "S", .app "pair" [.pub "P", .app "snd" [.app "snd" [.sent 48]]]]) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.app "pair" [.pub "P", .app "pair" [.pub "H", .app "snd" [.app "snd" [.sent 48]]]]) _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig PR4_ShHh.ChanIn_IR_PH.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig PR4_ShHh.H_2.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig PR4_ShHh.H_5.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig PR4_ShHh.ChanIn_IR_SP.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig PR4_ShHh.P_2.deep bs24 (by native_decide) (by native_decide))

theorem reachable : s24.Reachable transition := r24

theorem linear : Linear TamarinDyLean.DFact s24 := linear_of_nodup s24 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s24).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s24 PR4_ShHh.functional.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s24))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s24 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : PR4_ShHh.functional := (semantics_iff PR4_ShHh.functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s24, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s24) (by native_decide)⟩
end PR4_ShHh.Replay
