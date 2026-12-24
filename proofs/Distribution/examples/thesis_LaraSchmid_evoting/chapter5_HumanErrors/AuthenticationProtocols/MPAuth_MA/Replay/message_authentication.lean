-- The replay of Tamarin's trace for lemma `message_authentication` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_MA.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_MA.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_MA.ReplayModel

set_option tamarin.corpusLemmas true

namespace MPAuth_MA.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "ok", .pub "ok"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 2), (⟨"X", .pub⟩, .pub "$S")]
def i2 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 7), (⟨"X", .pub⟩, .pub "$H"), (⟨"Y", .pub⟩, .pub "$S.3")]
def i3 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 10), (⟨"X", .pub⟩, .pub "$S.3")]
def i4 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 15), (⟨"pw", .fresh⟩, .fresh 7), (⟨"rD", .fresh⟩, .fresh 17), (⟨"rS", .fresh⟩, .fresh 16), (⟨"skS", .fresh⟩, .fresh 10), (⟨"D", .pub⟩, .pub "$D.3"), (⟨"H", .pub⟩, .pub "$H"), (⟨"P", .pub⟩, .pub "$P.3"), (⟨"S", .pub⟩, .pub "$S.3"), (⟨"idH", .pub⟩, .pub "$idH.3"), (⟨"idS", .pub⟩, .pub "$idS.3")]
def i5 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9, 12])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 15), (⟨"D", .pub⟩, .pub "$D.3"), (⟨"H", .pub⟩, .pub "$H"), (⟨"P", .pub⟩, .pub "$P.3"), (⟨"S", .pub⟩, .pub "$S.3"), (⟨"idH", .pub⟩, .pub "$idH.3"), (⟨"idS", .pub⟩, .pub "$idS.3")]
def i6 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [28])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "m" [.fresh 15] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 34), (⟨"X", .pub⟩, .pub "Human"), (⟨"Y", .pub⟩, .pub "$S.2")]
def i8 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 37), (⟨"X", .pub⟩, .pub "$S.2")]
def i9 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 42), (⟨"pw", .fresh⟩, .fresh 34), (⟨"rD", .fresh⟩, .fresh 44), (⟨"rS", .fresh⟩, .fresh 43), (⟨"skS", .fresh⟩, .fresh 37), (⟨"D", .pub⟩, .pub "$D.1"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P.1"), (⟨"S", .pub⟩, .pub "$S.2"), (⟨"idH", .pub⟩, .pub "$idH.2"), (⟨"idS", .pub⟩, .pub "$idS.2")]
def i10 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [36, 39])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"x.2", .msg⟩, .pub "ok"), (⟨"H", .pub⟩, .pub "Human"), (⟨"x.1", .pub⟩, .pub "ok")]
def i11 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [1])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 58), (⟨"X", .pub⟩, .pub "Human"), (⟨"Y", .pub⟩, .pub "$S.1")]
def i12 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 61), (⟨"X", .pub⟩, .pub "$S.1")]
def i13 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 66), (⟨"pw", .fresh⟩, .fresh 58), (⟨"rD", .fresh⟩, .fresh 68), (⟨"rS", .fresh⟩, .fresh 67), (⟨"skS", .fresh⟩, .fresh 61), (⟨"D", .pub⟩, .pub "$D.2"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P.2"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1"), (⟨"idS", .pub⟩, .pub "$idS.1")]
def i14 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [60, 63])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 15), (⟨"rD", .fresh⟩, .fresh 68), (⟨"rS", .fresh⟩, .fresh 67), (⟨"rS2", .fresh⟩, .fresh 80), (⟨"skS", .fresh⟩, .fresh 61), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1"), (⟨"idS", .pub⟩, .pub "$idS.1")]
def i15 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [71, 33])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.app "m" [.fresh 15], .fresh 80], .app "f" [.app "pair" [.fresh 67, .fresh 68]]] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 15), (⟨"rD", .fresh⟩, .fresh 68), (⟨"rS", .fresh⟩, .fresh 67), (⟨"rS2", .fresh⟩, .fresh 80), (⟨"skS", .fresh⟩, .fresh 61), (⟨"D", .pub⟩, .pub "$D.2"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1"), (⟨"idS", .pub⟩, .pub "$idS.1")]
def i17 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [70, 85])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 89), (⟨"X", .pub⟩, .pub "Human"), (⟨"Y", .pub⟩, .pub "$S")]
def i18 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 92), (⟨"pw", .fresh⟩, .fresh 89), (⟨"rD", .fresh⟩, .fresh 94), (⟨"rS", .fresh⟩, .fresh 93), (⟨"skS", .fresh⟩, .fresh 2), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i19 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [91, 4])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"x.2", .msg⟩, .pub "ok"), (⟨"A", .pub⟩, .pub "$D.2"), (⟨"H", .pub⟩, .pub "Human"), (⟨"x.1", .pub⟩, .pub "ok")]
def i20 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [57])⟩
def s20 : ExecTrace := runStep transition s19 i20
def bs21 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "ok"), (⟨"xn", .msg⟩, .pub "ok"), (⟨"A", .pub⟩, .pub "Human"), (⟨"B", .pub⟩, .pub "$D.2")]
def i21 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs21, [107])⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "ok"), (⟨"xn", .msg⟩, .pub "ok"), (⟨"A", .pub⟩, .pub "Human"), (⟨"B", .pub⟩, .pub "$D.2")]
def i22 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [109])⟩
def s22 : ExecTrace := runStep transition s21 i22
def bs23 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 15), (⟨"rD", .fresh⟩, .fresh 68), (⟨"rS", .fresh⟩, .fresh 67), (⟨"rS2", .fresh⟩, .fresh 80), (⟨"skS", .fresh⟩, .fresh 61), (⟨"D", .pub⟩, .pub "$D.2"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1"), (⟨"idS", .pub⟩, .pub "$idS.1")]
def i23 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs23, [87, 111])⟩
def s23 : ExecTrace := runStep transition s22 i23
def i24 : transition.Input := ⟨.isend, (.app "senc" [.app "f" [.app "pair" [.app "m" [.fresh 15], .fresh 80]], .app "f" [.app "pair" [.fresh 67, .fresh 68]]] : GTerm).eval sig⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 15), (⟨"rD", .fresh⟩, .fresh 68), (⟨"rS", .fresh⟩, .fresh 67), (⟨"rS2", .fresh⟩, .fresh 80), (⟨"skS", .fresh⟩, .fresh 61), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1"), (⟨"idS", .pub⟩, .pub "$idS.1")]
def i25 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [82, 115])⟩
def s25 : ExecTrace := runStep transition s24 i25

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "ok", .pub "ok"]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig MPAuth_MA.publickeyinfrastructure.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig MPAuth_MA.passworddistribution.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig MPAuth_MA.publickeyinfrastructure.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig MPAuth_MA.SetupAfterEA.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig MPAuth_MA.H_12.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "snd" [.sent 31]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig MPAuth_MA.passworddistribution.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig MPAuth_MA.publickeyinfrastructure.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig MPAuth_MA.SetupAfterEA.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig MPAuth_MA.H_receive.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig MPAuth_MA.passworddistribution.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig MPAuth_MA.publickeyinfrastructure.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig MPAuth_MA.SetupAfterEA.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig MPAuth_MA.S_13.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.sent 83) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig MPAuth_MA.D_15.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig MPAuth_MA.passworddistribution.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig MPAuth_MA.SetupAfterEA.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig MPAuth_MA.H_send_S.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (TamarinDyLean.Replay.wf sig MPAuth_MA.ChanOut_S.deep bs21 (by native_decide) (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig MPAuth_MA.ChanIn_S.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (TamarinDyLean.Replay.wf sig MPAuth_MA.D_17.deep bs23 (by native_decide) (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (Deriv.sound sig s23 (.sent 113) _ (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig MPAuth_MA.S_19.deep bs25 (by native_decide) (by native_decide))

theorem reachable : s25.Reachable transition := r25

theorem linear : Linear TamarinDyLean.DFact s25 := linear_of_nodup s25 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s25).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s25 MPAuth_MA.message_authentication.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s25))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s25 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ MPAuth_MA.message_authentication := fun h => TamarinDyLean.ev_false (actionAt_iff s25) (by native_decide) (((semantics_iff MPAuth_MA.message_authentication.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s25 reachable linear restrictions_hold)
end MPAuth_MA.Replay
