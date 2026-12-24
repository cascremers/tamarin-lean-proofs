-- The replay of Tamarin's trace for lemma `functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/OTPoverSMS_EA+infallible.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_EA.Variants.infallible.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_EA.Variants.infallible.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "infallible"
set_option tamarin.namespaceSuffix "_infallible"

namespace OTPoverSMS_EA_infallible.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "$S" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.pub "$idH" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH")]
def i3 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"otpw", .fresh⟩, .fresh 12), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH")]
def i4 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [6, 3])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .fresh 12), (⟨"xn", .msg⟩, .pub "l"), (⟨"A", .pub⟩, .pub "$S.1"), (⟨"B", .pub⟩, .pub "$D")]
def i5 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [15])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .fresh 12), (⟨"xn", .msg⟩, .pub "l"), (⟨"A", .pub⟩, .pub "$S"), (⟨"B", .pub⟩, .pub "$D")]
def i6 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [17, 1])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"otpw", .fresh⟩, .fresh 12), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S")]
def i7 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [5, 19])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH")]
def i8 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [11])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .fresh 12), (⟨"xn", .msg⟩, .pub "otpw"), (⟨"A", .pub⟩, .pub "$D"), (⟨"B", .pub⟩, .pub "Human")]
def i9 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [21])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .fresh 12), (⟨"xn", .msg⟩, .pub "otpw"), (⟨"A", .pub⟩, .pub "$D"), (⟨"B", .pub⟩, .pub "Human")]
def i10 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [26])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"otpw", .fresh⟩, .fresh 12), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH")]
def i11 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [23, 28])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.fresh 12 : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"otpw", .fresh⟩, .fresh 12), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH")]
def i13 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [14, 32])⟩
def s13 : ExecTrace := runStep transition s12 i13

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "$S") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "$idH") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig OTPoverSMS_EA_infallible.Setup.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig OTPoverSMS_EA_infallible.S_2.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig OTPoverSMS_EA_infallible.ChanOut_C.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig OTPoverSMS_EA_infallible.ChanIn_C.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig OTPoverSMS_EA_infallible.D_4.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig OTPoverSMS_EA_infallible.H_1.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig OTPoverSMS_EA_infallible.ChanOut_S.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig OTPoverSMS_EA_infallible.ChanIn_S.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig OTPoverSMS_EA_infallible.H_4.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "snd" [.sent 30]) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig OTPoverSMS_EA_infallible.S_6.deep bs13 (by native_decide) (by native_decide))

theorem reachable : s13.Reachable transition := r13

theorem linear : Linear TamarinDyLean.DFact s13 := linear_of_nodup s13 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s13).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s13 OTPoverSMS_EA_infallible.functional.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s13))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s13 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : OTPoverSMS_EA_infallible.functional := (semantics_iff OTPoverSMS_EA_infallible.functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s13, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s13) (by native_decide)⟩
end OTPoverSMS_EA_infallible.Replay
