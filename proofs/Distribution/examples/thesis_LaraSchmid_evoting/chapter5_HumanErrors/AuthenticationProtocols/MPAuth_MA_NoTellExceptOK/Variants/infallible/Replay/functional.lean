-- The replay of Tamarin's trace for lemma `functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_MA_NoTellExceptOK+infallible.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_MA_NoTellExceptOK.Variants.infallible.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_MA_NoTellExceptOK.Variants.infallible.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "infallible"
set_option tamarin.namespaceSuffix "_infallible"

namespace MPAuth_MA_NoTellExceptOK_infallible.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 0), (⟨"X", .pub⟩, .pub "Human"), (⟨"Y", .pub⟩, .pub "$S")]
def i1 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 3), (⟨"X", .pub⟩, .pub "$S")]
def i2 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 8), (⟨"pw", .fresh⟩, .fresh 0), (⟨"rD", .fresh⟩, .fresh 10), (⟨"rS", .fresh⟩, .fresh 9), (⟨"skS", .fresh⟩, .fresh 3), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S"), (⟨"X", .pub⟩, .pub "$X"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i3 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2, 5])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 8), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i4 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [21])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "m" [.fresh 8] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 8), (⟨"rD", .fresh⟩, .fresh 10), (⟨"rS", .fresh⟩, .fresh 9), (⟨"rS2", .fresh⟩, .fresh 27), (⟨"skS", .fresh⟩, .fresh 3), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i6 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [13, 26])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.app "m" [.fresh 8], .fresh 27], .app "f" [.app "pair" [.fresh 9, .fresh 10]]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 8), (⟨"rD", .fresh⟩, .fresh 10), (⟨"rS", .fresh⟩, .fresh 9), (⟨"rS2", .fresh⟩, .fresh 27), (⟨"skS", .fresh⟩, .fresh 3), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i8 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [12, 32])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "m" [.fresh 8]), (⟨"xn", .msg⟩, .pub "m"), (⟨"A", .pub⟩, .pub "$D"), (⟨"B", .pub⟩, .pub "Human")]
def i9 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [35])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "m" [.fresh 8]), (⟨"xn", .msg⟩, .pub "m"), (⟨"A", .pub⟩, .pub "$D"), (⟨"B", .pub⟩, .pub "Human")]
def i10 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [37])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 8), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i11 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [23, 39])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "ok"), (⟨"xn", .msg⟩, .pub "ok"), (⟨"A", .pub⟩, .pub "Human"), (⟨"B", .pub⟩, .pub "$D")]
def i12 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [41])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "ok"), (⟨"xn", .msg⟩, .pub "ok"), (⟨"A", .pub⟩, .pub "Human"), (⟨"B", .pub⟩, .pub "$D")]
def i13 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [43])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 8), (⟨"rD", .fresh⟩, .fresh 10), (⟨"rS", .fresh⟩, .fresh 9), (⟨"rS2", .fresh⟩, .fresh 27), (⟨"skS", .fresh⟩, .fresh 3), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i14 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [34, 45])⟩
def s14 : ExecTrace := runStep transition s13 i14
def i15 : transition.Input := ⟨.isend, (.app "senc" [.app "f" [.app "pair" [.app "m" [.fresh 8], .fresh 27]], .app "f" [.app "pair" [.fresh 9, .fresh 10]]] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 8), (⟨"rD", .fresh⟩, .fresh 10), (⟨"rS", .fresh⟩, .fresh 9), (⟨"rS2", .fresh⟩, .fresh 27), (⟨"skS", .fresh⟩, .fresh 3), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i16 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [29, 49])⟩
def s16 : ExecTrace := runStep transition s15 i16

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig MPAuth_MA_NoTellExceptOK_infallible.passworddistribution.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig MPAuth_MA_NoTellExceptOK_infallible.publickeyinfrastructure.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig MPAuth_MA_NoTellExceptOK_infallible.SetupAfterEA.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig MPAuth_MA_NoTellExceptOK_infallible.H_12.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.app "snd" [.sent 24]) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig MPAuth_MA_NoTellExceptOK_infallible.S_13.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 30) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig MPAuth_MA_NoTellExceptOK_infallible.D_15.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig MPAuth_MA_NoTellExceptOK_infallible.ChanOut_S.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig MPAuth_MA_NoTellExceptOK_infallible.ChanIn_S.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig MPAuth_MA_NoTellExceptOK_infallible.H_16.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig MPAuth_MA_NoTellExceptOK_infallible.ChanOut_S.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig MPAuth_MA_NoTellExceptOK_infallible.ChanIn_S.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig MPAuth_MA_NoTellExceptOK_infallible.D_17.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.sent 47) _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig MPAuth_MA_NoTellExceptOK_infallible.S_19.deep bs16 (by native_decide) (by native_decide))

theorem reachable : s16.Reachable transition := r16

theorem linear : Linear TamarinDyLean.DFact s16 := linear_of_nodup s16 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s16).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s16 MPAuth_MA_NoTellExceptOK_infallible.functional.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s16))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s16 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : MPAuth_MA_NoTellExceptOK_infallible.functional := (semantics_iff MPAuth_MA_NoTellExceptOK_infallible.functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s16, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s16) (by native_decide)⟩
end MPAuth_MA_NoTellExceptOK_infallible.Replay
