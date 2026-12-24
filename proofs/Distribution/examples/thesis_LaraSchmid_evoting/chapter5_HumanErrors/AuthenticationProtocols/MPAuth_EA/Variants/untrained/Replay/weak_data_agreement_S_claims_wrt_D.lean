-- The replay of Tamarin's trace for lemma `weak_data_agreement_S_claims_wrt_D` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_EA+untrained.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA.Variants.untrained.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA.Variants.untrained.ReplayModel

set_option tamarin.corpusLemmas true
set_option tamarin.flags "untrained"
set_option tamarin.namespaceSuffix "_untrained"

namespace MPAuth_EA_untrained.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "start" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.pub "start" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 4), (⟨"X", .pub⟩, .pub "$S")]
def i3 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 9), (⟨"X", .pub⟩, .pub "Human"), (⟨"Y", .pub⟩, .pub "$S.1")]
def i4 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 12), (⟨"X", .pub⟩, .pub "$S.1")]
def i5 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 9), (⟨"skS", .fresh⟩, .fresh 12), (⟨"D", .pub⟩, .pub "$D.1"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P"), (⟨"S", .pub⟩, .pub "$S.1"), (⟨"idH", .pub⟩, .pub "$idH.1"), (⟨"idS", .pub⟩, .pub "$idS.1")]
def i6 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [11, 14])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 28), (⟨"X", .pub⟩, .pub "Human"), (⟨"Y", .pub⟩, .pub "$S")]
def i7 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 28), (⟨"skS", .fresh⟩, .fresh 4), (⟨"D", .pub⟩, .pub "$D.1"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P.3"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH.3"), (⟨"idS", .pub⟩, .pub "$idS.3")]
def i8 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [30, 6])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 42), (⟨"X", .pub⟩, .pub "$S")]
def i9 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 28), (⟨"skS", .fresh⟩, .fresh 42), (⟨"D", .pub⟩, .pub "$D.1"), (⟨"H", .pub⟩, .pub "Human"), (⟨"P", .pub⟩, .pub "$P.1"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i10 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [30, 44])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 28), (⟨"rS", .fresh⟩, .fresh 58), (⟨"skS", .fresh⟩, .fresh 42), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i11 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [49, 1])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 62), (⟨"X", .pub⟩, .pub "$H"), (⟨"Y", .pub⟩, .pub "$S.2")]
def i12 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"skX", .fresh⟩, .fresh 65), (⟨"X", .pub⟩, .pub "$S.2")]
def i13 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 62), (⟨"skS", .fresh⟩, .fresh 65), (⟨"D", .pub⟩, .pub "$D.2"), (⟨"H", .pub⟩, .pub "$H"), (⟨"P", .pub⟩, .pub "$P.2"), (⟨"S", .pub⟩, .pub "$S.2"), (⟨"idH", .pub⟩, .pub "$idH.2"), (⟨"idS", .pub⟩, .pub "$idS.2")]
def i14 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [64, 67])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 62), (⟨"rS", .fresh⟩, .fresh 81), (⟨"skS", .fresh⟩, .fresh 65), (⟨"H", .pub⟩, .pub "$H"), (⟨"S", .pub⟩, .pub "$S.2"), (⟨"idH", .pub⟩, .pub "$idH.2"), (⟨"idS", .pub⟩, .pub "$idS.2")]
def i15 : transition.Input := ⟨.rule ⟨23, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [72, 3])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"x.2", .msg⟩, .app "pw" [.fresh 28]), (⟨"H", .pub⟩, .pub "Human"), (⟨"x.1", .pub⟩, .pub "pw")]
def i16 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [38])⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.app "pair" [.app "aenc" [.app "r" [.fresh 81], .app "pk" [.fresh 42]], .app "senc" [.app "pair" [.app "f" [.app "r" [.fresh 58]], .app "pair" [.pub "$idH", .app "pw" [.fresh 28]]], .app "f" [.app "pair" [.app "r" [.fresh 58], .app "r" [.fresh 81]]]]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"pw", .fresh⟩, .fresh 28), (⟨"rD", .fresh⟩, .fresh 81), (⟨"rS", .fresh⟩, .fresh 58), (⟨"skS", .fresh⟩, .fresh 42), (⟨"D", .pub⟩, .pub "$D"), (⟨"H", .pub⟩, .pub "Human"), (⟨"S", .pub⟩, .pub "$S"), (⟨"idH", .pub⟩, .pub "$idH"), (⟨"idS", .pub⟩, .pub "$idS")]
def i18 : transition.Input := ⟨.rule ⟨24, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [60, 88])⟩
def s18 : ExecTrace := runStep transition s17 i18

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "start") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "start") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig MPAuth_EA_untrained.publickeyinfrastructure.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig MPAuth_EA_untrained.passworddistribution.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig MPAuth_EA_untrained.publickeyinfrastructure.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig MPAuth_EA_untrained.Setup.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig MPAuth_EA_untrained.passworddistribution.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig MPAuth_EA_untrained.Setup.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig MPAuth_EA_untrained.publickeyinfrastructure.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig MPAuth_EA_untrained.Setup.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig MPAuth_EA_untrained.S_2.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig MPAuth_EA_untrained.passworddistribution.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig MPAuth_EA_untrained.publickeyinfrastructure.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig MPAuth_EA_untrained.Setup.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig MPAuth_EA_untrained.S_2.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig MPAuth_EA_untrained.H_send.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.app "aenc" [.app "snd" [.sent 84], .sent 46], .app "senc" [.app "pair" [.app "f" [.app "snd" [.sent 61]], .app "pair" [.pub "$idH", .app "snd" [.sent 86]]], .app "f" [.app "pair" [.app "snd" [.sent 61], .app "snd" [.sent 84]]]]]) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig MPAuth_EA_untrained.S_8.deep bs18 (by native_decide) (by native_decide))

theorem reachable : s18.Reachable transition := r18

theorem linear : Linear TamarinDyLean.DFact s18 := linear_of_nodup s18 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s18).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s18 MPAuth_EA_untrained.weak_data_agreement_S_claims_wrt_D.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s18))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s18 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ MPAuth_EA_untrained.weak_data_agreement_S_claims_wrt_D := fun h => TamarinDyLean.ev_false (actionAt_iff s18) (by native_decide) (((semantics_iff MPAuth_EA_untrained.weak_data_agreement_S_claims_wrt_D.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s18 reachable linear restrictions_hold)
end MPAuth_EA_untrained.Replay
