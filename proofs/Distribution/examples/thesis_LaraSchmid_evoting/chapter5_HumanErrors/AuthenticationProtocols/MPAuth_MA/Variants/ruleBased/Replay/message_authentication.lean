-- The replay of Tamarin's trace for lemma `message_authentication` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_MA+ruleBased.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_MA.Variants.ruleBased.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_MA.Variants.ruleBased.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "ruleBased"
set_option tamarin.namespaceSuffix "_ruleBased"

namespace MPAuth_MA_ruleBased.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "ok", .pub "ok"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 2), (⟨"X", .pub⟩, .pub "$S")]
def i2 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 7), (⟨"X", .pub⟩, .pub "$H"), (⟨"Y", .pub⟩, .pub "$S.4")]
def i3 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 10), (⟨"X", .pub⟩, .pub "$S.4")]
def i4 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 15), (⟨"pw", .fresh⟩, .fresh 7), (⟨"rD", .fresh⟩, .fresh 17), (⟨"rS", .fresh⟩, .fresh 16), (⟨"skS", .fresh⟩, .fresh 10), (⟨"D", .pub⟩, .pub "$D.4"), (⟨"H", .pub⟩, .pub "$H"), (⟨"P", .pub⟩, .pub "$P.4"), (⟨"S", .pub⟩, .pub "$S.4"), (⟨"idH", .pub⟩, .pub "$idH.4"), (⟨"idS", .pub⟩, .pub "$idS.4")]
def i5 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9, 12])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 29), (⟨"X", .pub⟩, .pub "$H"), (⟨"Y", .pub⟩, .pub "$S.2")]
def i6 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 32), (⟨"X", .pub⟩, .pub "$S.2")]
def i7 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 37), (⟨"pw", .fresh⟩, .fresh 29), (⟨"rD", .fresh⟩, .fresh 39), (⟨"rS", .fresh⟩, .fresh 38), (⟨"skS", .fresh⟩, .fresh 32), (⟨"D", .pub⟩, .pub "$D.1"), (⟨"H", .pub⟩, .pub "$H"), (⟨"P", .pub⟩, .pub "$P.1"), (⟨"S", .pub⟩, .pub "$S.2"), (⟨"idH", .pub⟩, .pub "$idH.2"), (⟨"idS", .pub⟩, .pub "$idS.2")]
def i8 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [31, 34])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"x.2", .msg⟩, .app "m" [.fresh 15]), (⟨"H", .pub⟩, .pub "$H"), (⟨"x.1", .pub⟩, .pub "m")]
def i9 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [24])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "m" [.fresh 15] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 55), (⟨"X", .pub⟩, .pub "Human"), (⟨"Y", .pub⟩, .pub "$S.3")]
def i11 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 58), (⟨"X", .pub⟩, .pub "Human"), (⟨"Y", .pub⟩, .pub "$S.1")]
def i12 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 61), (⟨"X", .pub⟩, .pub "$S.3")]
def i13 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 66), (⟨"pw", .fresh⟩, .fresh 55), (⟨"rD", .fresh⟩, .fresh 68), (⟨"rS", .fresh⟩, .fresh 67), (⟨"skS", .fresh⟩, .fresh 61), (⟨"D", .pub⟩, .pub "$D.3"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P.3"), (⟨"S", .pub⟩, .pub "$S.3"), (⟨"idH", .pub⟩, .pub "$idH.3"), (⟨"idS", .pub⟩, .pub "$idS.3")]
def i14 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [57, 63])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"x.2", .msg⟩, .pub "ok"), (⟨"H", .pub⟩, .pub "Human"), (⟨"x.1", .pub⟩, .pub "ok")]
def i15 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [1])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 82), (⟨"X", .pub⟩, .pub "$S.1")]
def i16 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 87), (⟨"pw", .fresh⟩, .fresh 58), (⟨"rD", .fresh⟩, .fresh 89), (⟨"rS", .fresh⟩, .fresh 88), (⟨"skS", .fresh⟩, .fresh 82), (⟨"D", .pub⟩, .pub "$D.2"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P.2"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1"), (⟨"idS", .pub⟩, .pub "$idS.1")]
def i17 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [60, 84])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 15), (⟨"rD", .fresh⟩, .fresh 89), (⟨"rS", .fresh⟩, .fresh 88), (⟨"rS2", .fresh⟩, .fresh 101), (⟨"skS", .fresh⟩, .fresh 82), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1"), (⟨"idS", .pub⟩, .pub "$idS.1")]
def i18 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [92, 54])⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.app "m" [.fresh 15], .fresh 101], .app "f" [.app "pair" [.fresh 88, .fresh 89]]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 15), (⟨"rD", .fresh⟩, .fresh 89), (⟨"rS", .fresh⟩, .fresh 88), (⟨"rS2", .fresh⟩, .fresh 101), (⟨"skS", .fresh⟩, .fresh 82), (⟨"D", .pub⟩, .pub "$D.2"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1"), (⟨"idS", .pub⟩, .pub "$idS.1")]
def i20 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [91, 106])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 110), (⟨"X", .pub⟩, .pub "Human"), (⟨"Y", .pub⟩, .pub "$S")]
def i21 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 113), (⟨"pw", .fresh⟩, .fresh 110), (⟨"rD", .fresh⟩, .fresh 115), (⟨"rS", .fresh⟩, .fresh 114), (⟨"skS", .fresh⟩, .fresh 2), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i22 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [112, 4])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"x.2", .msg⟩, .pub "ok"), (⟨"A", .pub⟩, .pub "$D.2"), (⟨"H", .pub⟩, .pub "Human"), (⟨"x.1", .pub⟩, .pub "ok")]
def i23 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [81])⟩
def s23 : ExecTrace := runStep transition s22 i23
def bs24 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "ok"), (⟨"xn", .msg⟩, .pub "ok"), (⟨"A", .pub⟩, .pub "Human"), (⟨"B", .pub⟩, .pub "$D.2")]
def i24 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs24, [128])⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "ok"), (⟨"xn", .msg⟩, .pub "ok"), (⟨"A", .pub⟩, .pub "Human"), (⟨"B", .pub⟩, .pub "$D.2")]
def i25 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [130])⟩
def s25 : ExecTrace := runStep transition s24 i25
def bs26 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 15), (⟨"rD", .fresh⟩, .fresh 89), (⟨"rS", .fresh⟩, .fresh 88), (⟨"rS2", .fresh⟩, .fresh 101), (⟨"skS", .fresh⟩, .fresh 82), (⟨"D", .pub⟩, .pub "$D.2"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1"), (⟨"idS", .pub⟩, .pub "$idS.1")]
def i26 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs26, [108, 132])⟩
def s26 : ExecTrace := runStep transition s25 i26
def i27 : transition.Input := ⟨.isend, (.app "senc" [.app "f" [.app "pair" [.app "m" [.fresh 15], .fresh 101]], .app "f" [.app "pair" [.fresh 88, .fresh 89]]] : GTerm).eval sig⟩
def s27 : ExecTrace := runStep transition s26 i27
def bs28 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 15), (⟨"rD", .fresh⟩, .fresh 89), (⟨"rS", .fresh⟩, .fresh 88), (⟨"rS2", .fresh⟩, .fresh 101), (⟨"skS", .fresh⟩, .fresh 82), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1"), (⟨"idS", .pub⟩, .pub "$idS.1")]
def i28 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs28, [103, 136])⟩
def s28 : ExecTrace := runStep transition s27 i28

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "ok", .pub "ok"]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.publickeyinfrastructure.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.passworddistribution.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.publickeyinfrastructure.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.SetupAfterEA.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.passworddistribution.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.publickeyinfrastructure.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.SetupAfterEA.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.H_send.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "snd" [.sent 52]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.passworddistribution.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.passworddistribution.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.publickeyinfrastructure.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.SetupAfterEA.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.H_receive.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.publickeyinfrastructure.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.SetupAfterEA.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.S_13.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.sent 104) _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.D_15.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.passworddistribution.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.SetupAfterEA.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.H_send_S.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.ChanOut_S.deep bs24 (by native_decide) (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.ChanIn_S.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.D_17.deep bs26 (by native_decide) (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (Deriv.sound sig s26 (.sent 134) _ (by native_decide))
theorem r28 : s28.Reachable transition := reachable_step r27 i28 (TamarinDyLean.Replay.wf sig MPAuth_MA_ruleBased.S_19.deep bs28 (by native_decide) (by native_decide))

theorem reachable : s28.Reachable transition := r28

theorem linear : Linear TamarinDyLean.DFact s28 := linear_of_nodup s28 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s28).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s28 MPAuth_MA_ruleBased.message_authentication.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s28))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s28 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ MPAuth_MA_ruleBased.message_authentication := fun h => TamarinDyLean.ev_false (actionAt_iff s28) (by native_decide) (((semantics_iff MPAuth_MA_ruleBased.message_authentication.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s28 reachable linear restrictions_hold)
end MPAuth_MA_ruleBased.Replay
