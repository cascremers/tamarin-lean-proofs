-- The replay of Tamarin's trace for lemma `functional2` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh+infallible.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.Variants.infallible.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.Variants.infallible.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "infallible"
set_option tamarin.namespaceSuffix "_infallible"

namespace aletheaD_vot_HE_ShHh_infallible.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 0), (⟨"X", .pub⟩, .pub "S")]
def i1 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 5), (⟨"X", .pub⟩, .pub "D1")]
def i2 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"skS", .fresh⟩, .fresh 0), (⟨"sskD1", .fresh⟩, .fresh 5), (⟨"v1", .pub⟩, .pub "$v")]
def i3 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2, 7])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"v", .pub⟩, .pub "$v")]
def i4 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [11])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "v", .pub "$v"]), (⟨"A", .pub⟩, .pub "H1"), (⟨"B", .pub⟩, .pub "D1")]
def i5 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [22])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "v", .pub "$v"]), (⟨"A", .pub⟩, .pub "H1"), (⟨"B", .pub⟩, .pub "D1")]
def i6 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [24])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"r", .fresh⟩, .fresh 27), (⟨"sskD", .fresh⟩, .fresh 5), (⟨"pkS", .msg⟩, .app "pk" [.fresh 0]), (⟨"v", .msg⟩, .pub "$v"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"S", .pub⟩, .pub "S")]
def i7 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [12, 26])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "$v", .fresh 27, .app "pk" [.fresh 0]], .fresh 5]]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i8 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [29])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "$v", .fresh 27, .app "pk" [.fresh 0]], .fresh 5]]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i9 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [31])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"b", .msg⟩, .app "sg" [.app "encp" [.pub "$v", .fresh 27, .app "pk" [.fresh 0]], .fresh 5]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S"), (⟨"v", .pub⟩, .pub "$v")]
def i10 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [21, 33])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "sg" [.app "encp" [.pub "$v", .fresh 27, .app "pk" [.fresh 0]], .fresh 5] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"skS", .fresh⟩, .fresh 0), (⟨"sskDa", .fresh⟩, .fresh 5), (⟨"ra", .msg⟩, .fresh 27), (⟨"va", .msg⟩, .pub "$v"), (⟨"S", .pub⟩, .pub "S")]
def i12 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [16, 38])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bs", .app "sg" [.app "encp" [.pub "$v", .fresh 27, .app "pk" [.fresh 0]], .fresh 5]]), (⟨"A", .pub⟩, .pub "S")]
def i13 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [41])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bs", .app "sg" [.app "encp" [.pub "$v", .fresh 27, .app "pk" [.fresh 0]], .fresh 5]]), (⟨"A", .pub⟩, .pub "S")]
def i14 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [46])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bPrime", .app "encp" [.pub "$v", .fresh 27, .app "pk" [.fresh 0]]]), (⟨"A", .pub⟩, .pub "S")]
def i15 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [42])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bPrime", .app "encp" [.pub "$v", .fresh 27, .app "pk" [.fresh 0]]]), (⟨"A", .pub⟩, .pub "S")]
def i16 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [51])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "vs", .pub "$v"]), (⟨"A", .pub⟩, .pub "S")]
def i17 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [43])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "vs", .pub "$v"]), (⟨"A", .pub⟩, .pub "S")]
def i18 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [56])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "zkp", .app "zkp" [.app "encp" [.pub "$v", .fresh 27, .app "pk" [.fresh 0]], .pub "$v", .fresh 0]]), (⟨"A", .pub⟩, .pub "S")]
def i19 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [44])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "zkp", .app "zkp" [.app "encp" [.pub "$v", .fresh 27, .app "pk" [.fresh 0]], .pub "$v", .fresh 0]]), (⟨"A", .pub⟩, .pub "S")]
def i20 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [61])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"bPrimea", .msg⟩, .app "encp" [.pub "$v", .fresh 27, .app "pk" [.fresh 0]]), (⟨"ba", .msg⟩, .app "sg" [.app "encp" [.pub "$v", .fresh 27, .app "pk" [.fresh 0]], .fresh 5]), (⟨"p", .msg⟩, .app "zkp" [.app "encp" [.pub "$v", .fresh 27, .app "pk" [.fresh 0]], .pub "$v", .fresh 0]), (⟨"spkDa", .msg⟩, .app "pk" [.fresh 5]), (⟨"va", .msg⟩, .pub "$v"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i21 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [14, 49, 54, 59, 64])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bs", .app "sg" [.app "encp" [.pub "$v", .fresh 27, .app "pk" [.fresh 0]], .fresh 5]]), (⟨"A", .pub⟩, .pub "BB")]
def i22 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [66])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bs", .app "sg" [.app "encp" [.pub "$v", .fresh 27, .app "pk" [.fresh 0]], .fresh 5]]), (⟨"A", .pub⟩, .pub "BB")]
def i23 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [71])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"b", .msg⟩, .app "sg" [.app "encp" [.pub "$v", .fresh 27, .app "pk" [.fresh 0]], .fresh 5]), (⟨"BB", .pub⟩, .pub "BB"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"v", .pub⟩, .pub "$v")]
def i24 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [35, 74])⟩
def s24 : ExecTrace := runStep transition s23 i24

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.publickeyinfrastructure.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.publickeyinfrastructure.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.Setup.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.H_1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.ChanOut_S.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.ChanIn_S.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.D_1.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.ChanOut_S.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.ChanIn_S.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.H_2.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.app "snd" [.sent 36]) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.S_1a.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.ChanOut_A.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.ChanIn_A.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.ChanOut_A.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.ChanIn_A.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.ChanOut_A.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.ChanIn_A.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.ChanOut_A.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.ChanIn_A.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.BB.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.ChanOut_A.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.ChanIn_A.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_infallible.H_3.deep bs24 (by native_decide) (by native_decide))

theorem reachable : s24.Reachable transition := r24

theorem linear : Linear TamarinDyLean.DFact s24 := linear_of_nodup s24 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s24).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s24 aletheaD_vot_HE_ShHh_infallible.functional2.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s24))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s24 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : aletheaD_vot_HE_ShHh_infallible.functional2 := (semantics_iff aletheaD_vot_HE_ShHh_infallible.functional2.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s24, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s24) (by native_decide)⟩
end aletheaD_vot_HE_ShHh_infallible.Replay
