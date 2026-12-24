-- The replay of Tamarin's trace for lemma `functional` of `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_vot_abst_SmHh.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_abst_SmHh.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_abst_SmHh.ReplayModel

set_option tamarin.corpusLemmas true

namespace alethea_vot_abst_SmHh.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "v", .pub "empty"]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "zkp", .pub "?p"]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 4), (⟨"X", .pub⟩, .pub "S")]
def i3 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"skS", .fresh⟩, .fresh 4), (⟨"x1", .fresh⟩, .fresh 9), (⟨"x2", .fresh⟩, .fresh 10)]
def i4 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"v", .pub⟩, .pub "empty")]
def i5 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [12])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkDSG", .app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 9]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i6 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [16])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkDSG", .app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 9]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [22])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "empty"), (⟨"A", .pub⟩, .pub "H1"), (⟨"B", .pub⟩, .pub "D1")]
def i8 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [20])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "empty"), (⟨"A", .pub⟩, .pub "H1"), (⟨"B", .pub⟩, .pub "D1")]
def i9 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [27])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "bPrime", .app "encp" [.pub "empty", .fresh 9, .app "pk" [.fresh 4]]]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "empty", .fresh 9, .app "pk" [.fresh 4]], .app "h" [.app "pair" [.pub "H1", .fresh 9]]]]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"bPrimea", .msg⟩, .app "encp" [.pub "empty", .fresh 9, .app "pk" [.fresh 4]]), (⟨"ba", .msg⟩, .app "sg" [.app "encp" [.pub "empty", .fresh 9, .app "pk" [.fresh 4]], .app "h" [.app "pair" [.pub "H1", .fresh 9]]]), (⟨"p", .msg⟩, .pub "?p"), (⟨"spkDa", .msg⟩, .app "pk" [.app "h" [.app "pair" [.pub "H1", .fresh 9]]]), (⟨"va", .msg⟩, .pub "empty"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i12 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [15, 33, 31, 1, 3])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "v", .pub "empty"]), (⟨"A", .pub⟩, .pub "BB")]
def i13 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [37])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "v", .pub "empty"]), (⟨"A", .pub⟩, .pub "BB")]
def i14 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [40])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "zkp", .pub "?p"]), (⟨"A", .pub⟩, .pub "BB")]
def i15 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [38])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "zkp", .pub "?p"]), (⟨"A", .pub⟩, .pub "BB")]
def i16 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [45])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 9), (⟨"pkS", .msg⟩, .app "pk" [.fresh 4]), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"S", .pub⟩, .pub "S")]
def i17 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [13, 29])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "sg" [.app "encp" [.pub "empty", .fresh 9, .app "pk" [.fresh 4]], .app "h" [.app "pair" [.pub "H1", .fresh 9]]]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i18 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [50])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "sg" [.app "encp" [.pub "empty", .fresh 9, .app "pk" [.fresh 4]], .app "h" [.app "pair" [.pub "H1", .fresh 9]]]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i19 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [52])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"b", .msg⟩, .app "sg" [.app "encp" [.pub "empty", .fresh 9, .app "pk" [.fresh 4]], .app "h" [.app "pair" [.pub "H1", .fresh 9]]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"v", .pub⟩, .pub "empty")]
def i20 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [19, 54])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "empty", .fresh 9, .app "pk" [.fresh 4]], .app "h" [.app "pair" [.pub "H1", .fresh 9]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i21 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [35])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "empty", .fresh 9, .app "pk" [.fresh 4]], .app "h" [.app "pair" [.pub "H1", .fresh 9]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i22 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [58])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"b", .msg⟩, .app "sg" [.app "encp" [.pub "empty", .fresh 9, .app "pk" [.fresh 4]], .app "h" [.app "pair" [.pub "H1", .fresh 9]]]), (⟨"ba", .msg⟩, .app "sg" [.app "encp" [.pub "empty", .fresh 9, .app "pk" [.fresh 4]], .app "h" [.app "pair" [.pub "H1", .fresh 9]]]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"v", .pub⟩, .pub "empty")]
def i23 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [56, 61])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "empty", .fresh 9, .app "pk" [.fresh 4]], .app "h" [.app "pair" [.pub "H1", .fresh 9]]]]), (⟨"A", .pub⟩, .pub "BB")]
def i24 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [58])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bPrime", .app "encp" [.pub "empty", .fresh 9, .app "pk" [.fresh 4]]]), (⟨"A", .pub⟩, .pub "BB")]
def i25 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [36])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bPrime", .app "encp" [.pub "empty", .fresh 9, .app "pk" [.fresh 4]]]), (⟨"A", .pub⟩, .pub "BB")]
def i26 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [66])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"bPrimea", .msg⟩, .app "encp" [.pub "empty", .fresh 9, .app "pk" [.fresh 4]]), (⟨"p", .msg⟩, .pub "?p"), (⟨"pkS", .msg⟩, .app "pk" [.fresh 4]), (⟨"sskDa", .msg⟩, .app "h" [.app "pair" [.pub "H1", .fresh 9]]), (⟨"va", .msg⟩, .pub "empty"), (⟨"A", .pub⟩, .pub "A"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i27 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [14, 64, 69, 43, 48, 25])⟩
def s27 : ExecTrace := runStep transition s26 i27

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "S", .app "pair" [.pub "v", .pub "empty"]]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "S", .app "pair" [.pub "zkp", .pub "?p"]]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.publickeyinfrastructure.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.Setup.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.H_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.ChanOut_A.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.ChanIn_A.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.ChanOut_S.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.ChanIn_S.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.pub "S", .app "pair" [.pub "bPrime", .app "encp" [.pub "empty", .app "snd" [.app "snd" [.sent 17]], .app "pk" [.app "fst" [.app "snd" [.sent 17]]]]]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "pair" [.pub "S", .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "empty", .app "snd" [.app "snd" [.sent 17]], .app "pk" [.app "fst" [.app "snd" [.sent 17]]]], .app "h" [.app "pair" [.pub "H1", .app "snd" [.app "snd" [.sent 17]]]]]]]) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.BB.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.ChanOut_A.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.ChanIn_A.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.ChanOut_A.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.ChanIn_A.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.D_1.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.ChanOut_S.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.ChanIn_S.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.H_2.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.ChanOut_A.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.ChanIn_A.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.H_3.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.ChanIn_A.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.ChanOut_A.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.ChanIn_A.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig alethea_vot_abst_SmHh.A_1.deep bs27 (by native_decide) (by native_decide))

theorem reachable : s27.Reachable transition := r27

theorem linear : Linear TamarinDyLean.DFact s27 := linear_of_nodup s27 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s27).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s27 alethea_vot_abst_SmHh.functional.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s27))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s27 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : alethea_vot_abst_SmHh.functional := (semantics_iff alethea_vot_abst_SmHh.functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s27, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s27) (by native_decide)⟩
end alethea_vot_abst_SmHh.Replay
