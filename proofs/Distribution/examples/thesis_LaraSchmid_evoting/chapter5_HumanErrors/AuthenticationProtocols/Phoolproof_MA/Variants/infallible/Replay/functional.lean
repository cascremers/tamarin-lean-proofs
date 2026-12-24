-- The replay of Tamarin's trace for lemma `functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Phoolproof_MA+infallible.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_MA.Variants.infallible.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_MA.Variants.infallible.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "infallible"
set_option tamarin.namespaceSuffix "_infallible"

namespace Phoolproof_MA_infallible.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "hello" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 2), (⟨"X", .pub⟩, .pub "Human"), (⟨"Y", .pub⟩, .pub "$S")]
def i2 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 5), (⟨"X", .pub⟩, .pub "$S")]
def i3 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 10), (⟨"X", .pub⟩, .pub "$D")]
def i4 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 15), (⟨"pw", .fresh⟩, .fresh 2), (⟨"skD", .fresh⟩, .fresh 10), (⟨"skS", .fresh⟩, .fresh 5), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH")]
def i5 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [4, 7, 12])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"chall", .fresh⟩, .fresh 26), (⟨"pw", .fresh⟩, .fresh 2), (⟨"skD", .fresh⟩, .fresh 10), (⟨"skS", .fresh⟩, .fresh 5), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH")]
def i6 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [18, 1])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pair" [.fresh 26, .app "sign" [.fresh 26, .fresh 5]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 15), (⟨"pw", .fresh⟩, .fresh 2), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH")]
def i8 : transition.Input := ⟨.rule ⟨25, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [25])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 15), (⟨"pw", .fresh⟩, .fresh 2), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH")]
def i9 : transition.Input := ⟨.rule ⟨26, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [33])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "$S", .fresh 15]), (⟨"xn", .msg⟩, .app "pair" [.pub "S", .pub "m"]), (⟨"A", .pub⟩, .pub "Human"), (⟨"B", .pub⟩, .pub "$D")]
def i10 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [34])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "$S", .fresh 15]), (⟨"xn", .msg⟩, .app "pair" [.pub "S", .pub "m"]), (⟨"A", .pub⟩, .pub "Human"), (⟨"B", .pub⟩, .pub "$D")]
def i11 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [38])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 15), (⟨"skD", .fresh⟩, .fresh 10), (⟨"skS", .fresh⟩, .fresh 5), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH")]
def i12 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [17, 40])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"chall", .fresh⟩, .fresh 26), (⟨"m", .fresh⟩, .fresh 15), (⟨"skD", .fresh⟩, .fresh 10), (⟨"skS", .fresh⟩, .fresh 5), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH")]
def i13 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [42, 31])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "pair" [.pub "$idH", .app "pair" [.fresh 15, .app "sign" [.app "pair" [.pub "$idH", .app "pair" [.fresh 26, .fresh 15]], .fresh 10]]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def i15 : transition.Input := ⟨.isend, (.app "pair" [.pub "$idH", .app "pair" [.fresh 15, .app "pw" [.fresh 2]]] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"chall", .fresh⟩, .fresh 26), (⟨"m", .fresh⟩, .fresh 15), (⟨"pw", .fresh⟩, .fresh 2), (⟨"skD", .fresh⟩, .fresh 10), (⟨"skS", .fresh⟩, .fresh 5), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH")]
def i16 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [28, 47])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"chall", .fresh⟩, .fresh 26), (⟨"m", .fresh⟩, .fresh 15), (⟨"pw", .fresh⟩, .fresh 2), (⟨"skD", .fresh⟩, .fresh 10), (⟨"skS", .fresh⟩, .fresh 5), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH")]
def i17 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [51, 49])⟩
def s17 : ExecTrace := runStep transition s16 i17

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "hello") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Phoolproof_MA_infallible.passworddistribution.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Phoolproof_MA_infallible.publickeyinfrastructure.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Phoolproof_MA_infallible.publickeyinfrastructure.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Phoolproof_MA_infallible.Setup.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Phoolproof_MA_infallible.S_3.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.app "pair" [.app "fst" [.sent 29], .app "snd" [.sent 29]]) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Phoolproof_MA_infallible.H_1.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Phoolproof_MA_infallible.H_8.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Phoolproof_MA_infallible.ChanOut_S.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Phoolproof_MA_infallible.ChanIn_S.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Phoolproof_MA_infallible.D_1.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Phoolproof_MA_infallible.D_5.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "pair" [.pub "$idH", .app "pair" [.app "fst" [.app "snd" [.sent 45]], .app "snd" [.app "snd" [.sent 45]]]]) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.app "pair" [.pub "$idH", .app "pair" [.app "fst" [.app "snd" [.sent 45]], .app "fst" [.app "snd" [.sent 36]]]]) _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig Phoolproof_MA_infallible.S_7.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig Phoolproof_MA_infallible.S_9.deep bs17 (by native_decide) (by native_decide))

theorem reachable : s17.Reachable transition := r17

theorem linear : Linear TamarinDyLean.DFact s17 := linear_of_nodup s17 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s17).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s17 Phoolproof_MA_infallible.functional.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s17))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s17 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Phoolproof_MA_infallible.functional := (semantics_iff Phoolproof_MA_infallible.functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s17, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s17) (by native_decide)⟩
end Phoolproof_MA_infallible.Replay
