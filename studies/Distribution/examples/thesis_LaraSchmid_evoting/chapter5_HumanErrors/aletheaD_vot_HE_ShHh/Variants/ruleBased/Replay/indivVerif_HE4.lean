-- The replay of Tamarin's trace for lemma `indivVerif_HE4` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh+ruleBased.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.Variants.ruleBased.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.Variants.ruleBased.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "ruleBased"
set_option tamarin.namespaceSuffix "_ruleBased"

namespace aletheaD_vot_HE_ShHh_ruleBased.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "v", .pub "$v1"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 2), (⟨"X", .pub⟩, .pub "S")]
def i2 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 7), (⟨"X", .pub⟩, .pub "D1")]
def i3 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"skS", .fresh⟩, .fresh 2), (⟨"sskD1", .fresh⟩, .fresh 7), (⟨"v1", .pub⟩, .pub "$v1")]
def i4 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [4, 9])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"H", .pub⟩, .pub "H1"), (⟨"goal", .pub⟩, .pub "vote")]
def i5 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"H", .pub⟩, .pub "H1"), (⟨"goal", .pub⟩, .pub "IVHE4")]
def i6 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 24), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "b")]
def i7 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 27), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "bs")]
def i8 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "$v1"), (⟨"A", .pub⟩, .pub "$A.1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "v")]
def i9 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [1])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "$v1"), (⟨"A", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "v")]
def i10 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [31])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "v", .pub "$v1"]), (⟨"A", .pub⟩, .pub "H1"), (⟨"B", .pub⟩, .pub "D1")]
def i11 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [33])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "v", .pub "$v1"]), (⟨"A", .pub⟩, .pub "H1"), (⟨"B", .pub⟩, .pub "D1")]
def i12 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [35])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"r", .fresh⟩, .fresh 38), (⟨"sskD", .fresh⟩, .fresh 7), (⟨"pkS", .msg⟩, .app "pk" [.fresh 2]), (⟨"v", .msg⟩, .pub "$v1"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"S", .pub⟩, .pub "S")]
def i13 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [14, 37])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "$v1", .fresh 38, .app "pk" [.fresh 2]], .fresh 7]]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i14 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [40])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "$v1", .fresh 38, .app "pk" [.fresh 2]], .fresh 7]]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i15 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [42])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "sg" [.app "encp" [.pub "$v1", .fresh 38, .app "pk" [.fresh 2]], .fresh 7]), (⟨"A", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "b")]
def i16 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [44])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "sg" [.app "encp" [.pub "$v1", .fresh 38, .app "pk" [.fresh 2]], .fresh 7]), (⟨"A", .pub⟩, .pub "$A"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "b")]
def i17 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [46])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "sg" [.app "encp" [.pub "$v1", .fresh 38, .app "pk" [.fresh 2]], .fresh 7] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"skS", .fresh⟩, .fresh 2), (⟨"sskDa", .fresh⟩, .fresh 7), (⟨"ra", .msg⟩, .fresh 38), (⟨"va", .msg⟩, .pub "$v1"), (⟨"S", .pub⟩, .pub "S")]
def i19 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [18, 50])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bPrime", .app "encp" [.pub "$v1", .fresh 38, .app "pk" [.fresh 2]]]), (⟨"A", .pub⟩, .pub "S")]
def i20 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [54])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bPrime", .app "encp" [.pub "$v1", .fresh 38, .app "pk" [.fresh 2]]]), (⟨"A", .pub⟩, .pub "S")]
def i21 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [58])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "vs", .pub "$v1"]), (⟨"A", .pub⟩, .pub "S")]
def i22 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [55])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "vs", .pub "$v1"]), (⟨"A", .pub⟩, .pub "S")]
def i23 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [63])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "zkp", .app "zkp" [.app "encp" [.pub "$v1", .fresh 38, .app "pk" [.fresh 2]], .pub "$v1", .fresh 2]]), (⟨"A", .pub⟩, .pub "S")]
def i24 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [56])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "zkp", .app "zkp" [.app "encp" [.pub "$v1", .fresh 38, .app "pk" [.fresh 2]], .pub "$v1", .fresh 2]]), (⟨"A", .pub⟩, .pub "S")]
def i25 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [68])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bs", .app "sg" [.app "encp" [.pub "$v1", .fresh 38, .app "pk" [.fresh 2]], .fresh 7]]), (⟨"A", .pub⟩, .pub "S")]
def i26 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [53])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bs", .app "sg" [.app "encp" [.pub "$v1", .fresh 38, .app "pk" [.fresh 2]], .fresh 7]]), (⟨"A", .pub⟩, .pub "S")]
def i27 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [73])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"bPrimea", .msg⟩, .app "encp" [.pub "$v1", .fresh 38, .app "pk" [.fresh 2]]), (⟨"ba", .msg⟩, .app "sg" [.app "encp" [.pub "$v1", .fresh 38, .app "pk" [.fresh 2]], .fresh 7]), (⟨"p", .msg⟩, .app "zkp" [.app "encp" [.pub "$v1", .fresh 38, .app "pk" [.fresh 2]], .pub "$v1", .fresh 2]), (⟨"spkDa", .msg⟩, .app "pk" [.fresh 7]), (⟨"va", .msg⟩, .pub "$v1"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i28 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [16, 76, 61, 66, 71])⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bs", .app "sg" [.app "encp" [.pub "$v1", .fresh 38, .app "pk" [.fresh 2]], .fresh 7]]), (⟨"A", .pub⟩, .pub "BB")]
def i29 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [78])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bs", .app "sg" [.app "encp" [.pub "$v1", .fresh 38, .app "pk" [.fresh 2]], .fresh 7]]), (⟨"A", .pub⟩, .pub "BB")]
def i30 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [83])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "sg" [.app "encp" [.pub "$v1", .fresh 38, .app "pk" [.fresh 2]], .fresh 7]), (⟨"A", .pub⟩, .pub "BB"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "bs")]
def i31 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [86])⟩
def s31 : ExecTrace := runStep transition s30 i31

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "v", .pub "$v1"]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.publickeyinfrastructure.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.publickeyinfrastructure.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.Setup.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.H_Claim.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.H_Claim.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.H_Fresh.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.H_Fresh.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.H_Receive_I.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.H_Send_S.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.ChanOut_S.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.ChanIn_S.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.D_1.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.ChanOut_S.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.ChanIn_S.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.H_Receive_S.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.H_Send_I.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "snd" [.sent 48]) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.S_1a.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.ChanOut_A.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.ChanIn_A.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.ChanOut_A.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.ChanIn_A.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.ChanOut_A.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.ChanIn_A.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.ChanOut_A.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.ChanIn_A.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.BB.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.ChanOut_A.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.ChanIn_A.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_ShHh_ruleBased.H_Receive_A.deep bs31 (by native_decide) (by native_decide))

theorem reachable : s31.Reachable transition := r31

theorem linear : Linear TamarinDyLean.DFact s31 := linear_of_nodup s31 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s31).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s31 aletheaD_vot_HE_ShHh_ruleBased.indivVerif_HE4.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s31))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s31 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ aletheaD_vot_HE_ShHh_ruleBased.indivVerif_HE4 := fun h => TamarinDyLean.ev_false (actionAt_iff s31) (by native_decide) (((semantics_iff aletheaD_vot_HE_ShHh_ruleBased.indivVerif_HE4.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s31 reachable linear restrictions_hold)
end aletheaD_vot_HE_ShHh_ruleBased.Replay
