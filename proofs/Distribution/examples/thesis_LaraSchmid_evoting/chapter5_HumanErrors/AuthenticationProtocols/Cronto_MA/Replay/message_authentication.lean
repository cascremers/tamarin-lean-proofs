-- The replay of Tamarin's trace for lemma `message_authentication` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Cronto_MA.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Cronto_MA.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Cronto_MA.ReplayModel

set_option tamarin.corpusLemmas true

namespace Cronto_MA.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"X", .pub⟩, .pub "$D"), (⟨"Y", .pub⟩, .pub "$S")]
def i1 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"kDS", .fresh⟩, .fresh 0), (⟨"m", .fresh⟩, .fresh 3), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH")]
def i2 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 13), (⟨"X", .pub⟩, .pub "$D.1"), (⟨"Y", .pub⟩, .pub "$S.2")]
def i3 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"kDS", .fresh⟩, .fresh 13), (⟨"m", .fresh⟩, .fresh 16), (⟨"D", .pub⟩, .pub "$D.1"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P.1"), (⟨"S", .pub⟩, .pub "$S.2"), (⟨"idH", .pub⟩, .pub "$idH.2")]
def i4 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [15])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 26), (⟨"X", .pub⟩, .pub "$D.2"), (⟨"Y", .pub⟩, .pub "$S.3")]
def i5 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"kDS", .fresh⟩, .fresh 26), (⟨"m", .fresh⟩, .fresh 29), (⟨"D", .pub⟩, .pub "$D.2"), (⟨"H", .pub⟩, .pub "$H"), (⟨"P", .pub⟩, .pub "$P.4"), (⟨"S", .pub⟩, .pub "$S.3"), (⟨"idH", .pub⟩, .pub "$idH.3")]
def i6 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [28])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 29), (⟨"D", .pub⟩, .pub "$D.2"), (⟨"H", .pub⟩, .pub "$H"), (⟨"P", .pub⟩, .pub "$P.4"), (⟨"S", .pub⟩, .pub "$S.3"), (⟨"idH", .pub⟩, .pub "$idH.3")]
def i7 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [38])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "$idH.1", .app "m" [.fresh 29]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 44), (⟨"X", .pub⟩, .pub "$A"), (⟨"Y", .pub⟩, .pub "$S.1")]
def i9 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"kDS", .fresh⟩, .fresh 44), (⟨"m", .fresh⟩, .fresh 47), (⟨"D", .pub⟩, .pub "$A"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P.2"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1")]
def i10 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [46])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"kDS", .fresh⟩, .fresh 44), (⟨"m", .fresh⟩, .fresh 29), (⟨"r", .fresh⟩, .fresh 57), (⟨"D", .pub⟩, .pub "$A"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1")]
def i11 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [50, 43])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.fresh 57, .app "m" [.fresh 29]], .fresh 44] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"kDS", .fresh⟩, .fresh 44), (⟨"m", .fresh⟩, .fresh 63), (⟨"D", .pub⟩, .pub "$A"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P.3"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.4")]
def i13 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [46])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"kDS", .fresh⟩, .fresh 44), (⟨"m", .fresh⟩, .fresh 29), (⟨"r", .fresh⟩, .fresh 57), (⟨"D", .pub⟩, .pub "$A"), (⟨"H", .pub⟩, .pub "Human")]
def i14 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [65, 62])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.app "m" [.fresh 29], .app "otpw" [.app "pair" [.fresh 57, .app "m" [.fresh 29]]]]), (⟨"xn", .msg⟩, .app "pair" [.pub "m", .pub "otpw"]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "Human")]
def i15 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [74])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.app "m" [.fresh 29], .app "otpw" [.app "pair" [.fresh 57, .app "m" [.fresh 29]]]]), (⟨"xn", .msg⟩, .app "pair" [.pub "m", .pub "otpw"]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "Human")]
def i16 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [76])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"x.2", .msg⟩, .app "m" [.fresh 29]), (⟨"y.2", .msg⟩, .app "otpw" [.app "pair" [.fresh 57, .app "m" [.fresh 29]]]), (⟨"A", .pub⟩, .pub "$A"), (⟨"H", .pub⟩, .pub "Human"), (⟨"x.1", .pub⟩, .pub "m"), (⟨"y.1", .pub⟩, .pub "otpw")]
def i17 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [78])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"x.2", .msg⟩, .app "otpw" [.app "pair" [.fresh 57, .app "m" [.fresh 29]]]), (⟨"H", .pub⟩, .pub "Human"), (⟨"x.1", .pub⟩, .pub "otpw")]
def i18 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [81])⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.app "otpw" [.app "pair" [.fresh 57, .app "m" [.fresh 29]]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"kDS", .fresh⟩, .fresh 44), (⟨"m", .fresh⟩, .fresh 29), (⟨"r", .fresh⟩, .fresh 57), (⟨"D", .pub⟩, .pub "$A"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1")]
def i20 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [59, 85])⟩
def s20 : ExecTrace := runStep transition s19 i20

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Cronto_MA.sharedsecretkey.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Cronto_MA.Setup.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Cronto_MA.sharedsecretkey.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Cronto_MA.Setup.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Cronto_MA.sharedsecretkey.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Cronto_MA.Setup.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Cronto_MA.H_1.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "$idH.1", .app "snd" [.app "snd" [.app "snd" [.sent 41]]]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Cronto_MA.sharedsecretkey.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Cronto_MA.Setup.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Cronto_MA.S_2.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.sent 60) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Cronto_MA.Setup.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig Cronto_MA.D_4.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig Cronto_MA.ChanOut_S.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig Cronto_MA.ChanIn_S.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig Cronto_MA.H_receive_S2.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig Cronto_MA.H_send.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.app "snd" [.sent 83]) _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig Cronto_MA.S_7.deep bs20 (by native_decide) (by native_decide))

theorem reachable : s20.Reachable transition := r20

theorem linear : Linear TamarinDyLean.DFact s20 := linear_of_nodup s20 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s20).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s20 Cronto_MA.message_authentication.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s20))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s20 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ Cronto_MA.message_authentication := fun h => TamarinDyLean.ev_false (actionAt_iff s20) (by native_decide) (((semantics_iff Cronto_MA.message_authentication.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s20 reachable linear restrictions_hold)
end Cronto_MA.Replay
