-- The replay of Tamarin's trace for lemma `entity_authentication` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Phoolproof_EA+ruleBased.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_EA.Variants.ruleBased.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_EA.Variants.ruleBased.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "ruleBased"
set_option tamarin.namespaceSuffix "_ruleBased"

namespace Phoolproof_EA_ruleBased.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "hello" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 2), (⟨"X", .pub⟩, .pub "Human"), (⟨"Y", .pub⟩, .pub "$S.1")]
def i2 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 5), (⟨"X", .pub⟩, .pub "Human"), (⟨"Y", .pub⟩, .pub "$S")]
def i3 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 8), (⟨"X", .pub⟩, .pub "$S")]
def i4 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 13), (⟨"X", .pub⟩, .pub "$D")]
def i5 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 5), (⟨"skD", .fresh⟩, .fresh 13), (⟨"skS", .fresh⟩, .fresh 8), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH")]
def i6 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [7, 10, 15])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 27), (⟨"X", .pub⟩, .pub "$S.1")]
def i7 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 32), (⟨"X", .pub⟩, .pub "$D.3")]
def i8 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 37), (⟨"X", .pub⟩, .pub "Human"), (⟨"Y", .pub⟩, .pub "$S.2")]
def i9 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 40), (⟨"X", .pub⟩, .pub "$S.2")]
def i10 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 45), (⟨"X", .pub⟩, .pub "$D.2")]
def i11 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 37), (⟨"skD", .fresh⟩, .fresh 45), (⟨"skS", .fresh⟩, .fresh 40), (⟨"D", .pub⟩, .pub "$D.2"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P.1"), (⟨"S", .pub⟩, .pub "$S.2"), (⟨"idH", .pub⟩, .pub "$idH.2")]
def i12 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [39, 42, 47])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 59), (⟨"X", .pub⟩, .pub "Human"), (⟨"Y", .pub⟩, .pub "$S.1")]
def i13 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 62), (⟨"X", .pub⟩, .pub "$S.1")]
def i14 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 67), (⟨"X", .pub⟩, .pub "$D.4")]
def i15 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 59), (⟨"skD", .fresh⟩, .fresh 67), (⟨"skS", .fresh⟩, .fresh 62), (⟨"D", .pub⟩, .pub "$D.4"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P.5"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.4")]
def i16 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [61, 64, 69])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"x.2", .msg⟩, .pub "$S.1"), (⟨"A", .pub⟩, .pub "$D.1"), (⟨"H", .pub⟩, .pub "Human"), (⟨"x.1", .pub⟩, .pub "S")]
def i17 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [77])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "$S.1"), (⟨"xn", .msg⟩, .pub "S"), (⟨"A", .pub⟩, .pub "Human"), (⟨"B", .pub⟩, .pub "$D.1")]
def i18 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [82])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "$S.1"), (⟨"xn", .msg⟩, .pub "S"), (⟨"A", .pub⟩, .pub "Human"), (⟨"B", .pub⟩, .pub "$D.1")]
def i19 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [84])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 87), (⟨"X", .pub⟩, .pub "Human"), (⟨"Y", .pub⟩, .pub "$S.1")]
def i20 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 87), (⟨"skD", .fresh⟩, .fresh 32), (⟨"skS", .fresh⟩, .fresh 27), (⟨"D", .pub⟩, .pub "$D.3"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P.4"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.3")]
def i21 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [89, 29, 34])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"x.2", .msg⟩, .app "pw" [.fresh 87]), (⟨"H", .pub⟩, .pub "Human"), (⟨"x.1", .pub⟩, .pub "pw")]
def i22 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [96])⟩
def s22 : ExecTrace := runStep transition s21 i22
def i23 : transition.Input := ⟨.isend, (.app "pair" [.pub "$idH.1", .app "pw" [.fresh 87]] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 103), (⟨"X", .pub⟩, .pub "$S.1")]
def i24 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 108), (⟨"X", .pub⟩, .pub "$D.1")]
def i25 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 87), (⟨"skD", .fresh⟩, .fresh 108), (⟨"skS", .fresh⟩, .fresh 103), (⟨"D", .pub⟩, .pub "$D.1"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P.2"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1")]
def i26 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [89, 105, 110])⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"chall", .fresh⟩, .fresh 122), (⟨"pw", .fresh⟩, .fresh 87), (⟨"skD", .fresh⟩, .fresh 108), (⟨"skS", .fresh⟩, .fresh 103), (⟨"D", .pub⟩, .pub "$D.1"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1")]
def i27 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [115, 1])⟩
def s27 : ExecTrace := runStep transition s26 i27
def i28 : transition.Input := ⟨.isend, (.app "pair" [.fresh 122, .app "sign" [.fresh 122, .fresh 103]] : GTerm).eval sig⟩
def s28 : ExecTrace := runStep transition s27 i28
def bs29 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 2), (⟨"skD", .fresh⟩, .fresh 108), (⟨"skS", .fresh⟩, .fresh 103), (⟨"D", .pub⟩, .pub "$D.1"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P.3"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1")]
def i29 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs29, [4, 105, 110])⟩
def s29 : ExecTrace := runStep transition s28 i29
def bs30 : TamarinDyLean.Replay.Bindings := [(⟨"skD", .fresh⟩, .fresh 108), (⟨"skS", .fresh⟩, .fresh 103), (⟨"D", .pub⟩, .pub "$D.1"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1")]
def i30 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs30, [129, 86])⟩
def s30 : ExecTrace := runStep transition s29 i30
def bs31 : TamarinDyLean.Replay.Bindings := [(⟨"chall", .fresh⟩, .fresh 122), (⟨"skD", .fresh⟩, .fresh 108), (⟨"skS", .fresh⟩, .fresh 103), (⟨"D", .pub⟩, .pub "$D.1"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1")]
def i31 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs31, [138, 127])⟩
def s31 : ExecTrace := runStep transition s30 i31
def i32 : transition.Input := ⟨.isend, (.app "pair" [.pub "$idH.1", .app "sign" [.app "pair" [.pub "$idH.1", .fresh 122], .fresh 108]] : GTerm).eval sig⟩
def s32 : ExecTrace := runStep transition s31 i32
def bs33 : TamarinDyLean.Replay.Bindings := [(⟨"chall", .fresh⟩, .fresh 122), (⟨"pw", .fresh⟩, .fresh 87), (⟨"skD", .fresh⟩, .fresh 108), (⟨"skS", .fresh⟩, .fresh 103), (⟨"D", .pub⟩, .pub "$D.1"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1")]
def i33 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs33, [124, 143])⟩
def s33 : ExecTrace := runStep transition s32 i33
def bs34 : TamarinDyLean.Replay.Bindings := [(⟨"chall", .fresh⟩, .fresh 122), (⟨"pw", .fresh⟩, .fresh 87), (⟨"skD", .fresh⟩, .fresh 108), (⟨"skS", .fresh⟩, .fresh 103), (⟨"D", .pub⟩, .pub "$D.1"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1")]
def i34 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs34, [145, 102])⟩
def s34 : ExecTrace := runStep transition s33 i34

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "hello") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.passworddistribution.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.passworddistribution.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.publickeyinfrastructure.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.publickeyinfrastructure.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.Setup.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.publickeyinfrastructure.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.publickeyinfrastructure.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.passworddistribution.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.publickeyinfrastructure.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.publickeyinfrastructure.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.Setup.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.passworddistribution.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.publickeyinfrastructure.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.publickeyinfrastructure.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.Setup.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.H_send_S.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.ChanOut_S.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.ChanIn_S.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.passworddistribution.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.Setup.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.H_send.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.app "pair" [.pub "$idH.1", .app "snd" [.sent 100]]) _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.publickeyinfrastructure.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.publickeyinfrastructure.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.Setup.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.S_3.deep bs27 (by native_decide) (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (Deriv.sound sig s27 (.app "pair" [.app "fst" [.sent 125], .app "snd" [.sent 125]]) _ (by native_decide))
theorem r29 : s29.Reachable transition := reachable_step r28 i29 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.Setup.deep bs29 (by native_decide) (by native_decide))
theorem r30 : s30.Reachable transition := reachable_step r29 i30 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.D_1.deep bs30 (by native_decide) (by native_decide))
theorem r31 : s31.Reachable transition := reachable_step r30 i31 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.D_5.deep bs31 (by native_decide) (by native_decide))
theorem r32 : s32.Reachable transition := reachable_step r31 i32 (Deriv.sound sig s31 (.app "pair" [.pub "$idH.1", .app "snd" [.sent 141]]) _ (by native_decide))
theorem r33 : s33.Reachable transition := reachable_step r32 i33 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.S_7.deep bs33 (by native_decide) (by native_decide))
theorem r34 : s34.Reachable transition := reachable_step r33 i34 (TamarinDyLean.Replay.wf sig Phoolproof_EA_ruleBased.S_9.deep bs34 (by native_decide) (by native_decide))

theorem reachable : s34.Reachable transition := r34

theorem linear : Linear TamarinDyLean.DFact s34 := linear_of_nodup s34 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s34).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s34 Phoolproof_EA_ruleBased.entity_authentication.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s34))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s34 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ Phoolproof_EA_ruleBased.entity_authentication := fun h => TamarinDyLean.ev_false (actionAt_iff s34) (by native_decide) (((semantics_iff Phoolproof_EA_ruleBased.entity_authentication.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s34 reachable linear restrictions_hold)
end Phoolproof_EA_ruleBased.Replay
