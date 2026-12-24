-- The replay of Tamarin's trace for lemma `functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_VC+infallible.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_VC.Variants.infallible.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_VC.Variants.infallible.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "infallible"
set_option tamarin.namespaceSuffix "_infallible"

namespace MPAuth_VC_infallible.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 0), (⟨"X", .pub⟩, .pub "$S")]
def i1 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 5), (⟨"rD", .fresh⟩, .fresh 7), (⟨"rS", .fresh⟩, .fresh 6), (⟨"skS", .fresh⟩, .fresh 0), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i2 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 5), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i3 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [17])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "m" [.fresh 5] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 5), (⟨"rD", .fresh⟩, .fresh 7), (⟨"rS", .fresh⟩, .fresh 6), (⟨"rS2", .fresh⟩, .fresh 23), (⟨"skS", .fresh⟩, .fresh 0), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i5 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [10, 22])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.app "m" [.fresh 5], .fresh 23], .app "f" [.app "pair" [.fresh 6, .fresh 7]]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 5), (⟨"rD", .fresh⟩, .fresh 7), (⟨"rS", .fresh⟩, .fresh 6), (⟨"rS2", .fresh⟩, .fresh 23), (⟨"skS", .fresh⟩, .fresh 0), (⟨"vc", .fresh⟩, .fresh 29), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i7 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [9, 28])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.fresh 29, .app "m" [.fresh 5]]), (⟨"xn", .msg⟩, .app "pair" [.pub "vc", .pub "m"]), (⟨"A", .pub⟩, .pub "$D"), (⟨"B", .pub⟩, .pub "Human")]
def i8 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [32])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.fresh 29, .app "m" [.fresh 5]]), (⟨"xn", .msg⟩, .app "pair" [.pub "vc", .pub "m"]), (⟨"A", .pub⟩, .pub "$D"), (⟨"B", .pub⟩, .pub "Human")]
def i9 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [34])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 5), (⟨"vc", .fresh⟩, .fresh 29), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i10 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [19, 36])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .fresh 29), (⟨"xn", .msg⟩, .pub "vc"), (⟨"A", .pub⟩, .pub "Human"), (⟨"B", .pub⟩, .pub "$D")]
def i11 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [38])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .fresh 29), (⟨"xn", .msg⟩, .pub "vc"), (⟨"A", .pub⟩, .pub "Human"), (⟨"B", .pub⟩, .pub "$D")]
def i12 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [40])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 5), (⟨"rD", .fresh⟩, .fresh 7), (⟨"rS", .fresh⟩, .fresh 6), (⟨"rS2", .fresh⟩, .fresh 23), (⟨"skS", .fresh⟩, .fresh 0), (⟨"vc", .fresh⟩, .fresh 29), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i13 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [31, 42])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "senc" [.app "f" [.app "pair" [.app "m" [.fresh 5], .fresh 23]], .app "f" [.app "pair" [.fresh 6, .fresh 7]]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 5), (⟨"rD", .fresh⟩, .fresh 7), (⟨"rS", .fresh⟩, .fresh 6), (⟨"rS2", .fresh⟩, .fresh 23), (⟨"skS", .fresh⟩, .fresh 0), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i15 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [25, 46])⟩
def s15 : ExecTrace := runStep transition s14 i15

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig MPAuth_VC_infallible.publickeyinfrastructure.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig MPAuth_VC_infallible.SetupAfterEA.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig MPAuth_VC_infallible.H_9.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "snd" [.sent 20]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig MPAuth_VC_infallible.S_10.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.sent 26) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig MPAuth_VC_infallible.D_12.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig MPAuth_VC_infallible.ChanOut_S.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig MPAuth_VC_infallible.ChanIn_S.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig MPAuth_VC_infallible.H_13.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig MPAuth_VC_infallible.ChanOut_S.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig MPAuth_VC_infallible.ChanIn_S.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig MPAuth_VC_infallible.D_14.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.sent 44) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig MPAuth_VC_infallible.S_16.deep bs15 (by native_decide) (by native_decide))

theorem reachable : s15.Reachable transition := r15

theorem linear : Linear TamarinDyLean.DFact s15 := linear_of_nodup s15 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s15).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s15 MPAuth_VC_infallible.functional.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s15))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s15 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : MPAuth_VC_infallible.functional := (semantics_iff MPAuth_VC_infallible.functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s15, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s15) (by native_decide)⟩
end MPAuth_VC_infallible.Replay
