-- The replay of Tamarin's trace for lemma `KI_Perfect_Forward_Secrecy_I` of `examples/csf12/STS_MAC.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf12.STS_MAC.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf12.STS_MAC.ReplayModel

set_option tamarin.corpusLemmas true

namespace STS_MAC.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A"), (⟨"E", .pub⟩, .pub "$E")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ekI", .fresh⟩, .fresh 6), (⟨"ltkI", .fresh⟩, .fresh 0), (⟨"I", .pub⟩, .pub "$A"), (⟨"R", .pub⟩, .pub "$R")]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [2])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "$E", .app "pair" [.pub "$R", .app "exp" [.pub "g", .fresh 6]]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 12), (⟨"A", .pub⟩, .pub "$R"), (⟨"E", .pub⟩, .pub "$E.1")]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ekR", .fresh⟩, .fresh 18), (⟨"ltkR", .fresh⟩, .fresh 12), (⟨"X", .msg⟩, .app "exp" [.pub "g", .fresh 6]), (⟨"I", .pub⟩, .pub "$E"), (⟨"R", .pub⟩, .pub "$R")]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [14, 11])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.pub "$R", .app "pair" [.pub "$A", .app "pair" [.app "exp" [.pub "g", .fresh 18], .app "pair" [.app "sign" [.app "pair" [.app "exp" [.pub "g", .fresh 18], .app "exp" [.pub "g", .fresh 6]], .fresh 12], .app "mac" [.app "exp" [.pub "g", .app "mult" [.fresh 6, .fresh 18]], .app "sign" [.app "pair" [.app "exp" [.pub "g", .fresh 18], .app "exp" [.pub "g", .fresh 6]], .fresh 12]]]]]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ekI", .fresh⟩, .fresh 6), (⟨"ltkI", .fresh⟩, .fresh 0), (⟨"ltkR", .fresh⟩, .fresh 12), (⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 18]), (⟨"I", .pub⟩, .pub "$A"), (⟨"R", .pub⟩, .pub "$R")]
def i7 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [8, 15, 23])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.pub "$E", .app "pair" [.pub "$R", .app "pair" [.app "sign" [.app "pair" [.app "exp" [.pub "g", .fresh 6], .app "exp" [.pub "g", .fresh 18]], .fresh 0], .app "mac" [.app "exp" [.pub "g", .app "mult" [.fresh 6, .fresh 18]], .app "sign" [.app "pair" [.app "exp" [.pub "g", .fresh 6], .app "exp" [.pub "g", .fresh 18]], .fresh 0]]]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"ekR", .fresh⟩, .fresh 18), (⟨"ltkI", .fresh⟩, .fresh 0), (⟨"ltkR", .fresh⟩, .fresh 12), (⟨"X", .msg⟩, .app "exp" [.pub "g", .fresh 6]), (⟨"I", .pub⟩, .pub "$E"), (⟨"R", .pub⟩, .pub "$R")]
def i9 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [4, 20, 28])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"tid", .fresh⟩, .fresh 18), (⟨"k", .msg⟩, .app "KDF" [.app "exp" [.pub "g", .app "mult" [.fresh 6, .fresh 18]]]), (⟨"I", .pub⟩, .pub "$E"), (⟨"R", .pub⟩, .pub "$R")]
def i10 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [30])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "KDF" [.app "exp" [.pub "g", .app "mult" [.fresh 6, .fresh 18]]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig STS_MAC.Register_pk_clone.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig STS_MAC.Init_1.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "$E", .app "pair" [.pub "$R", .app "snd" [.app "snd" [.sent 9]]]]) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig STS_MAC.Register_pk_clone.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig STS_MAC.Resp_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.pub "$R", .app "pair" [.pub "$A", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 21]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 21]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 21]]]]]]]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig STS_MAC.Init_2.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.pub "$E", .app "pair" [.pub "$R", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 26]]], .app "snd" [.app "snd" [.app "snd" [.sent 26]]]]]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig STS_MAC.Resp_2.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig STS_MAC.Sessionkey_Reveal.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.sent 32) _ (by native_decide))

theorem reachable : s11.Reachable transition := r11

theorem linear : Linear TamarinDyLean.DFact s11 := linear_of_nodup s11 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s11).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s11 STS_MAC.KI_Perfect_Forward_Secrecy_I.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s11))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s11 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ STS_MAC.KI_Perfect_Forward_Secrecy_I := fun h => TamarinDyLean.ev_false (actionAt_iff s11) (by native_decide) (((semantics_iff STS_MAC.KI_Perfect_Forward_Secrecy_I.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s11 reachable linear restrictions_hold)
end STS_MAC.Replay
