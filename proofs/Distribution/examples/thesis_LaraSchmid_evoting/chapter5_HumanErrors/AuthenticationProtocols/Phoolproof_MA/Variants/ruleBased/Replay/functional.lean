-- The replay of Tamarin's trace for lemma `functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/Phoolproof_MA+ruleBased.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_MA.Variants.ruleBased.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.Phoolproof_MA.Variants.ruleBased.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "ruleBased"
set_option tamarin.namespaceSuffix "_ruleBased"

namespace Phoolproof_MA_ruleBased.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "hello" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "S", .pub "$S"] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 4), (⟨"X", .pub⟩, .pub "Human"), (⟨"Y", .pub⟩, .pub "$S")]
def i3 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 7), (⟨"X", .pub⟩, .pub "$S")]
def i4 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 12), (⟨"X", .pub⟩, .pub "$D")]
def i5 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 17), (⟨"pw", .fresh⟩, .fresh 4), (⟨"skD", .fresh⟩, .fresh 12), (⟨"skS", .fresh⟩, .fresh 7), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH")]
def i6 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [6, 9, 14])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"chall", .fresh⟩, .fresh 28), (⟨"pw", .fresh⟩, .fresh 4), (⟨"skD", .fresh⟩, .fresh 12), (⟨"skS", .fresh⟩, .fresh 7), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH")]
def i7 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [20, 1])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.fresh 28, .app "sign" [.fresh 28, .fresh 7]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"x.2", .msg⟩, .app "pw" [.fresh 4]), (⟨"H", .pub⟩, .pub "Human"), (⟨"x.1", .pub⟩, .pub "pw")]
def i9 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [25])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"x.2", .msg⟩, .pub "$S"), (⟨"H", .pub⟩, .pub "Human"), (⟨"x.1", .pub⟩, .pub "S")]
def i10 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [3])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 38), (⟨"H", .pub⟩, .pub "Human"), (⟨"x.1", .pub⟩, .pub "m")]
def i11 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"x.2", .msg⟩, .pub "$S"), (⟨"y.2", .msg⟩, .fresh 38), (⟨"A", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"x.1", .pub⟩, .pub "S"), (⟨"y.1", .pub⟩, .pub "m")]
def i12 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [37, 40])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "$S", .fresh 38]), (⟨"xn", .msg⟩, .app "pair" [.pub "S", .pub "m"]), (⟨"A", .pub⟩, .pub "Human"), (⟨"B", .pub⟩, .pub "$D")]
def i13 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [42])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .app "pair" [.pub "$S", .fresh 38]), (⟨"xn", .msg⟩, .app "pair" [.pub "S", .pub "m"]), (⟨"A", .pub⟩, .pub "Human"), (⟨"B", .pub⟩, .pub "$D")]
def i14 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [44])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"m", .fresh⟩, .fresh 38), (⟨"skD", .fresh⟩, .fresh 12), (⟨"skS", .fresh⟩, .fresh 7), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH")]
def i15 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [19, 46])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"chall", .fresh⟩, .fresh 28), (⟨"m", .fresh⟩, .fresh 38), (⟨"skD", .fresh⟩, .fresh 12), (⟨"skS", .fresh⟩, .fresh 7), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH")]
def i16 : transition.Input := ⟨.rule ⟨21, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [48, 33])⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.app "pair" [.pub "$idH", .app "pair" [.fresh 38, .app "sign" [.app "pair" [.pub "$idH", .app "pair" [.fresh 28, .fresh 38]], .fresh 12]]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "pair" [.pub "$idH", .app "pair" [.fresh 38, .app "pw" [.fresh 4]]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"chall", .fresh⟩, .fresh 28), (⟨"m", .fresh⟩, .fresh 38), (⟨"pw", .fresh⟩, .fresh 4), (⟨"skD", .fresh⟩, .fresh 12), (⟨"skS", .fresh⟩, .fresh 7), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH")]
def i19 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [30, 53])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"chall", .fresh⟩, .fresh 28), (⟨"m", .fresh⟩, .fresh 38), (⟨"pw", .fresh⟩, .fresh 4), (⟨"skD", .fresh⟩, .fresh 12), (⟨"skS", .fresh⟩, .fresh 7), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH")]
def i20 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [57, 55])⟩
def s20 : ExecTrace := runStep transition s19 i20

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "hello") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "S", .pub "$S"]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Phoolproof_MA_ruleBased.passworddistribution.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Phoolproof_MA_ruleBased.publickeyinfrastructure.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Phoolproof_MA_ruleBased.publickeyinfrastructure.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Phoolproof_MA_ruleBased.Setup.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Phoolproof_MA_ruleBased.S_3.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.app "fst" [.sent 31], .app "snd" [.sent 31]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Phoolproof_MA_ruleBased.H_send.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Phoolproof_MA_ruleBased.H_receive.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Phoolproof_MA_ruleBased.H_fresh.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig Phoolproof_MA_ruleBased.H_send_S2.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Phoolproof_MA_ruleBased.ChanOut_S.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig Phoolproof_MA_ruleBased.ChanIn_S.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig Phoolproof_MA_ruleBased.D_1.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig Phoolproof_MA_ruleBased.D_5.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.pub "$idH", .app "pair" [.app "fst" [.app "snd" [.sent 51]], .app "snd" [.app "snd" [.sent 51]]]]) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "pair" [.pub "$idH", .app "pair" [.app "fst" [.app "snd" [.sent 51]], .app "snd" [.sent 35]]]) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig Phoolproof_MA_ruleBased.S_7.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig Phoolproof_MA_ruleBased.S_9.deep bs20 (by native_decide) (by native_decide))

theorem reachable : s20.Reachable transition := r20

theorem linear : Linear TamarinDyLean.DFact s20 := linear_of_nodup s20 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s20).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s20 Phoolproof_MA_ruleBased.functional.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s20))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s20 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Phoolproof_MA_ruleBased.functional := (semantics_iff Phoolproof_MA_ruleBased.functional.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s20, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s20) (by native_decide)⟩
end Phoolproof_MA_ruleBased.Replay
