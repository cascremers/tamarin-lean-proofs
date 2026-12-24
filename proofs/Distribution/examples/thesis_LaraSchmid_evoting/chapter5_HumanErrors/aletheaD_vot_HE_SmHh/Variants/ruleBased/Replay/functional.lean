-- The replay of Tamarin's trace for lemma `functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_SmHh+ruleBased.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_SmHh.Variants.ruleBased.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_SmHh.Variants.ruleBased.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "ruleBased"
set_option tamarin.namespaceSuffix "_ruleBased"

namespace aletheaD_vot_HE_SmHh_ruleBased.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "vs", .pub "$v1"]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "v", .pub "$v1"] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "v", .pub "$v1"] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 6), (⟨"X", .pub⟩, .pub "S")]
def i4 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 11), (⟨"X", .pub⟩, .pub "D1")]
def i5 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"skS", .fresh⟩, .fresh 6), (⟨"sskD1", .fresh⟩, .fresh 11), (⟨"v1", .pub⟩, .pub "$v1")]
def i6 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [8, 13])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"H", .pub⟩, .pub "H1"), (⟨"goal", .pub⟩, .pub "ballot")]
def i7 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"H", .pub⟩, .pub "H1"), (⟨"goal", .pub⟩, .pub "vote")]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"H", .pub⟩, .pub "H1"), (⟨"goal", .pub⟩, .pub "IVHE4")]
def i9 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkD", .app "pk" [.fresh 11]]), (⟨"A", .pub⟩, .pub "BB")]
def i10 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [21])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "spkD", .app "pk" [.fresh 11]]), (⟨"A", .pub⟩, .pub "BB")]
def i11 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [30])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "$v1"), (⟨"A", .pub⟩, .pub "$A.2"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "v")]
def i12 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [3])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "$v1"), (⟨"A", .pub⟩, .pub "$A.1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "v")]
def i13 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [35])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "$v1"), (⟨"A", .pub⟩, .pub "$A.5"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "v")]
def i14 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [5])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "$v1"), (⟨"A", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "v")]
def i15 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [39])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "v", .pub "$v1"]), (⟨"A", .pub⟩, .pub "H1"), (⟨"B", .pub⟩, .pub "D1")]
def i16 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [41])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "v", .pub "$v1"]), (⟨"A", .pub⟩, .pub "H1"), (⟨"B", .pub⟩, .pub "D1")]
def i17 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [43])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"r", .fresh⟩, .fresh 46), (⟨"sskD", .fresh⟩, .fresh 11), (⟨"pkS", .msg⟩, .app "pk" [.fresh 6]), (⟨"v", .msg⟩, .pub "$v1"), (⟨"D", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"S", .pub⟩, .pub "S")]
def i18 : transition.Input := ⟨.rule ⟨14, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [18, 45])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .fresh 11]]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i19 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [48])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .fresh 11]]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i20 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [50])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "sg" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .fresh 11]), (⟨"A", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "b")]
def i21 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [52])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .fresh 11]]), (⟨"A", .pub⟩, .pub "D1"), (⟨"B", .pub⟩, .pub "H1")]
def i22 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [50])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "sg" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .fresh 11]), (⟨"A", .pub⟩, .pub "D1"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "b")]
def i23 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [56])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "sg" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .fresh 11]), (⟨"A", .pub⟩, .pub "$A.4"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "b")]
def i24 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [58])⟩
def s24 : ExecTrace := runStep transition s23 i24
def i25 : transition.Input := ⟨.isend, (.app "pair" [.pub "b", .app "sg" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .fresh 11]] : GTerm).eval sig⟩
def s25 : ExecTrace := runStep transition s24 i25
def i26 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "bs", .app "sg" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .fresh 11]]] : GTerm).eval sig⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "sg" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .fresh 11]), (⟨"A", .pub⟩, .pub "$A.3"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "b")]
def i27 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [62])⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "sg" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .fresh 11]), (⟨"A", .pub⟩, .pub "$A"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "b")]
def i28 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [66])⟩
def s28 : ExecTrace := runStep transition s27 i28
def i29 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "bPrime", .app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]]]] : GTerm).eval sig⟩
def s29 : ExecTrace := runStep transition s28 i29
def i30 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .app "pair" [.pub "zkp", .app "zkp" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .pub "$v1", .fresh 6]]] : GTerm).eval sig⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"bPrimea", .msg⟩, .app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]]), (⟨"ba", .msg⟩, .app "sg" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .fresh 11]), (⟨"p", .msg⟩, .app "zkp" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .pub "$v1", .fresh 6]), (⟨"spkDa", .msg⟩, .app "pk" [.fresh 11]), (⟨"va", .msg⟩, .pub "$v1"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i31 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [20, 64, 70, 1, 72])⟩
def s31 : ExecTrace := runStep transition s30 i31
def bs32 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bs", .app "sg" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .fresh 11]]), (⟨"A", .pub⟩, .pub "BB")]
def i32 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs32, [74])⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bs", .app "sg" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .fresh 11]]), (⟨"A", .pub⟩, .pub "BB")]
def i33 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [79])⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "sg" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .fresh 11]), (⟨"A", .pub⟩, .pub "BB"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "bs")]
def i34 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [82])⟩
def s34 : ExecTrace := runStep transition s33 i34
def bs35 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bs", .app "sg" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .fresh 11]]), (⟨"A", .pub⟩, .pub "BB")]
def i35 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs35, [79])⟩
def s35 : ExecTrace := runStep transition s34 i35
def bs36 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "sg" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .fresh 11]), (⟨"A", .pub⟩, .pub "BB"), (⟨"H", .pub⟩, .pub "H1"), (⟨"t", .pub⟩, .pub "bs")]
def i36 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs36, [86])⟩
def s36 : ExecTrace := runStep transition s35 i36
def bs37 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bs", .app "sg" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .fresh 11]]), (⟨"A", .pub⟩, .pub "BB")]
def i37 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs37, [79])⟩
def s37 : ExecTrace := runStep transition s36 i37
def bs38 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bPrime", .app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]]]), (⟨"A", .pub⟩, .pub "BB")]
def i38 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs38, [75])⟩
def s38 : ExecTrace := runStep transition s37 i38
def bs39 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "bPrime", .app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]]]), (⟨"A", .pub⟩, .pub "BB")]
def i39 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs39, [92])⟩
def s39 : ExecTrace := runStep transition s38 i39
def bs40 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "vs", .pub "$v1"]), (⟨"A", .pub⟩, .pub "BB")]
def i40 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs40, [76])⟩
def s40 : ExecTrace := runStep transition s39 i40
def bs41 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "vs", .pub "$v1"]), (⟨"A", .pub⟩, .pub "BB")]
def i41 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs41, [97])⟩
def s41 : ExecTrace := runStep transition s40 i41
def bs42 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "zkp", .app "zkp" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .pub "$v1", .fresh 6]]), (⟨"A", .pub⟩, .pub "BB")]
def i42 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs42, [77])⟩
def s42 : ExecTrace := runStep transition s41 i42
def bs43 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "zkp", .app "zkp" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .pub "$v1", .fresh 6]]), (⟨"A", .pub⟩, .pub "BB")]
def i43 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs43, [102])⟩
def s43 : ExecTrace := runStep transition s42 i43
def bs44 : TamarinDyLean.Replay.Bindings := [(⟨"bPrimea", .msg⟩, .app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]]), (⟨"p", .msg⟩, .app "zkp" [.app "encp" [.pub "$v1", .fresh 46, .app "pk" [.fresh 6]], .pub "$v1", .fresh 6]), (⟨"pkS", .msg⟩, .app "pk" [.fresh 6]), (⟨"sskDa", .msg⟩, .fresh 11), (⟨"va", .msg⟩, .pub "$v1"), (⟨"A", .pub⟩, .pub "A"), (⟨"BB", .pub⟩, .pub "BB"), (⟨"S", .pub⟩, .pub "S")]
def i44 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs44, [19, 90, 95, 100, 105, 33])⟩
def s44 : ExecTrace := runStep transition s43 i44

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "S", .app "pair" [.pub "vs", .pub "$v1"]]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "v", .pub "$v1"]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "v", .pub "$v1"]) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.publickeyinfrastructure.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.publickeyinfrastructure.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.Setup.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.H_Claim.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.H_Claim.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.H_Claim.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.ChanOut_A.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.ChanIn_A.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.H_Receive_I.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.H_Send_I.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.H_Receive_I.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.H_Send_S.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.ChanOut_S.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.ChanIn_S.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.D_1.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.ChanOut_S.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.ChanIn_S.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.H_Receive_S.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.ChanIn_S.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.H_Receive_S.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.H_Send_I.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (Deriv.sound sig s24 (.app "pair" [.pub "b", .app "snd" [.sent 60]]) _ (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (Deriv.sound sig s25 (.app "pair" [.pub "S", .app "pair" [.pub "bs", .app "snd" [.sent 60]]]) _ (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.H_Receive_I.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.H_Send_I.deep bs28 (by native_decide) (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (Deriv.sound sig s28 (.app "pair" [.pub "S", .app "pair" [.pub "bPrime", .app "ver" [.app "snd" [.sent 60], .app "snd" [.app "snd" [.sent 31]]]]]) _ (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (Deriv.sound sig s29 (.app "pair" [.pub "S", .app "pair" [.pub "zkp", .app "zkp" [.app "ver" [.app "snd" [.sent 60], .app "snd" [.app "snd" [.sent 31]]], .pub "$v1", .app "fst" [.app "snd" [.sent 25]]]]]) _ (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.BB.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.ChanOut_A.deep bs32 (by native_decide) (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.ChanIn_A.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.H_Receive_A.deep bs34 (by native_decide) (by native_decide))
theorem r35 : s35.Reachable transition := reachable_step r34 i35 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.ChanIn_A.deep bs35 (by native_decide) (by native_decide))
theorem r36 : s36.Reachable transition := reachable_step r35 i36 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.H_Receive_A.deep bs36 (by native_decide) (by native_decide))
theorem r37 : s37.Reachable transition := reachable_step r36 i37 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.ChanIn_A.deep bs37 (by native_decide) (by native_decide))
theorem r38 : s38.Reachable transition := reachable_step r37 i38 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.ChanOut_A.deep bs38 (by native_decide) (by native_decide))
theorem r39 : s39.Reachable transition := reachable_step r38 i39 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.ChanIn_A.deep bs39 (by native_decide) (by native_decide))
theorem r40 : s40.Reachable transition := reachable_step r39 i40 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.ChanOut_A.deep bs40 (by native_decide) (by native_decide))
theorem r41 : s41.Reachable transition := reachable_step r40 i41 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.ChanIn_A.deep bs41 (by native_decide) (by native_decide))
theorem r42 : s42.Reachable transition := reachable_step r41 i42 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.ChanOut_A.deep bs42 (by native_decide) (by native_decide))
theorem r43 : s43.Reachable transition := reachable_step r42 i43 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.ChanIn_A.deep bs43 (by native_decide) (by native_decide))
theorem r44 : s44.Reachable transition := reachable_step r43 i44 (TamarinDyLean.Replay.wf sig aletheaD_vot_HE_SmHh_ruleBased.A_1.deep bs44 (by native_decide) (by native_decide))

theorem reachable : s44.Reachable transition := r44

theorem linear : Linear TamarinDyLean.DFact s44 := linear_of_nodup s44 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s44).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s44 aletheaD_vot_HE_SmHh_ruleBased.functional.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s44))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s44 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : aletheaD_vot_HE_SmHh_ruleBased.functional := (semantics_iff aletheaD_vot_HE_SmHh_ruleBased.functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s44, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s44) (by native_decide)⟩
end aletheaD_vot_HE_SmHh_ruleBased.Replay
