-- The replay of Tamarin's trace for lemma `message_authentication` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Cronto_MA+untrained.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Cronto_MA.Variants.untrained.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Cronto_MA.Variants.untrained.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "untrained"
set_option tamarin.namespaceSuffix "_untrained"

namespace Cronto_MA_untrained.Replay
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
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 26), (⟨"X", .pub⟩, .pub "$D.3"), (⟨"Y", .pub⟩, .pub "$S.4")]
def i5 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"kDS", .fresh⟩, .fresh 26), (⟨"m", .fresh⟩, .fresh 29), (⟨"D", .pub⟩, .pub "$D.3"), (⟨"H", .pub⟩, .pub "$H"), (⟨"P", .pub⟩, .pub "$P.5"), (⟨"S", .pub⟩, .pub "$S.4"), (⟨"idH", .pub⟩, .pub "$idH.5")]
def i6 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [28])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 39), (⟨"X", .pub⟩, .pub "$D.2"), (⟨"Y", .pub⟩, .pub "$S.3")]
def i7 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"kDS", .fresh⟩, .fresh 39), (⟨"m", .fresh⟩, .fresh 42), (⟨"D", .pub⟩, .pub "$D.2"), (⟨"H", .pub⟩, .pub "$H"), (⟨"P", .pub⟩, .pub "$P.3"), (⟨"S", .pub⟩, .pub "$S.3"), (⟨"idH", .pub⟩, .pub "$idH.3")]
def i8 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [41])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"x.2", .msg⟩, .app "m" [.fresh 29]), (⟨"H", .pub⟩, .pub "$H"), (⟨"x.1", .pub⟩, .pub "m")]
def i9 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [36])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.pub "$idH.1", .app "m" [.fresh 29]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 56), (⟨"X", .pub⟩, .pub "$A"), (⟨"Y", .pub⟩, .pub "$S.1")]
def i11 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"kDS", .fresh⟩, .fresh 56), (⟨"m", .fresh⟩, .fresh 59), (⟨"D", .pub⟩, .pub "$A"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P.2"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1")]
def i12 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [58])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"kDS", .fresh⟩, .fresh 56), (⟨"m", .fresh⟩, .fresh 29), (⟨"r", .fresh⟩, .fresh 69), (⟨"D", .pub⟩, .pub "$A"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1")]
def i13 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [62, 55])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.fresh 69, .app "m" [.fresh 29]], .fresh 56] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"kDS", .fresh⟩, .fresh 56), (⟨"m", .fresh⟩, .fresh 75), (⟨"D", .pub⟩, .pub "$A"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P.4"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.4")]
def i15 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [58])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"kDS", .fresh⟩, .fresh 56), (⟨"m", .fresh⟩, .fresh 29), (⟨"r", .fresh⟩, .fresh 69), (⟨"D", .pub⟩, .pub "$A"), (⟨"H", .pub⟩, .pub "Human")]
def i16 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [77, 74])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.app "m" [.fresh 29], .app "otpw" [.app "pair" [.fresh 69, .app "m" [.fresh 29]]]]), (⟨"xn", .msg⟩, .app "pair" [.pub "m", .pub "otpw"]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "Human")]
def i17 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [86])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.app "m" [.fresh 29], .app "otpw" [.app "pair" [.fresh 69, .app "m" [.fresh 29]]]]), (⟨"xn", .msg⟩, .app "pair" [.pub "m", .pub "otpw"]), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "Human")]
def i18 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [88])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"x.2", .msg⟩, .app "m" [.fresh 29]), (⟨"y.2", .msg⟩, .app "otpw" [.app "pair" [.fresh 69, .app "m" [.fresh 29]]]), (⟨"A", .pub⟩, .pub "$A"), (⟨"H", .pub⟩, .pub "Human"), (⟨"x.1", .pub⟩, .pub "m"), (⟨"y.1", .pub⟩, .pub "otpw")]
def i19 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [90])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"x.2", .msg⟩, .app "otpw" [.app "pair" [.fresh 69, .app "m" [.fresh 29]]]), (⟨"H", .pub⟩, .pub "Human"), (⟨"x.1", .pub⟩, .pub "otpw")]
def i20 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [93])⟩
def s20 : ExecTrace := runStep transition s19 i20
def i21 : transition.Input := ⟨.isend, (.app "otpw" [.app "pair" [.fresh 69, .app "m" [.fresh 29]]] : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"kDS", .fresh⟩, .fresh 56), (⟨"m", .fresh⟩, .fresh 29), (⟨"r", .fresh⟩, .fresh 69), (⟨"D", .pub⟩, .pub "$A"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1")]
def i22 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [71, 97])⟩
def s22 : ExecTrace := runStep transition s21 i22

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.sharedsecretkey.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.Setup.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.sharedsecretkey.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.Setup.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.sharedsecretkey.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.Setup.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.sharedsecretkey.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.Setup.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.H_send.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.pub "$idH.1", .app "snd" [.sent 53]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.sharedsecretkey.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.Setup.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.S_2.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.sent 72) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.Setup.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.D_4.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.ChanOut_S.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.ChanIn_S.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.H_receive_S2.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.H_send.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.app "snd" [.sent 95]) _ (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig Cronto_MA_untrained.S_7.deep bs22 (by native_decide) (by native_decide))

theorem reachable : s22.Reachable transition := r22

theorem linear : Linear TamarinDyLean.DFact s22 := linear_of_nodup s22 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s22).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s22 Cronto_MA_untrained.message_authentication.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s22))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s22 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ Cronto_MA_untrained.message_authentication := fun h => TamarinDyLean.ev_false (actionAt_iff s22) (by native_decide) (((semantics_iff Cronto_MA_untrained.message_authentication.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s22 reachable linear restrictions_hold)
end Cronto_MA_untrained.Replay
