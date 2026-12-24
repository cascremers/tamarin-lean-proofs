-- The replay of Tamarin's trace for lemma `KI_Perfect_Forward_Secrecy_R` of `examples/csf12/STS_MAC.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf12.STS_MAC.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf12.STS_MAC.ReplayModel

set_option tamarin.corpusLemmas true

namespace STS_MAC.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$I"), (⟨"E", .pub⟩, .pub "$E.1")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 6), (⟨"A", .pub⟩, .pub "$A"), (⟨"E", .pub⟩, .pub "$E")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ekI", .fresh⟩, .fresh 12), (⟨"ltkI", .fresh⟩, .fresh 0), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$E")]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "$I", .app "pair" [.pub "$A", .app "exp" [.pub "g", .fresh 12]]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ekR", .fresh⟩, .fresh 18), (⟨"ltkR", .fresh⟩, .fresh 6), (⟨"X", .msg⟩, .app "exp" [.pub "g", .fresh 12]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$A")]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [8, 17])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.pub "$E", .app "pair" [.pub "$I", .app "pair" [.app "exp" [.pub "g", .fresh 18], .app "pair" [.app "sign" [.app "pair" [.app "exp" [.pub "g", .fresh 18], .app "exp" [.pub "g", .fresh 12]], .fresh 6], .app "mac" [.app "exp" [.pub "g", .app "mult" [.fresh 12, .fresh 18]], .app "sign" [.app "pair" [.app "exp" [.pub "g", .fresh 18], .app "exp" [.pub "g", .fresh 12]], .fresh 6]]]]]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ekI", .fresh⟩, .fresh 12), (⟨"ltkI", .fresh⟩, .fresh 0), (⟨"ltkR", .fresh⟩, .fresh 6), (⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 18]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$E")]
def i7 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [14, 10, 23])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"tid", .fresh⟩, .fresh 12), (⟨"k", .msg⟩, .app "KDF" [.app "exp" [.pub "g", .app "mult" [.fresh 12, .fresh 18]]]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$E")]
def i8 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [25])⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "KDF" [.app "exp" [.pub "g", .app "mult" [.fresh 12, .fresh 18]]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.pub "$I", .app "pair" [.pub "$A", .app "pair" [.app "sign" [.app "pair" [.app "exp" [.pub "g", .fresh 12], .app "exp" [.pub "g", .fresh 18]], .fresh 0], .app "mac" [.app "exp" [.pub "g", .app "mult" [.fresh 12, .fresh 18]], .app "sign" [.app "pair" [.app "exp" [.pub "g", .fresh 12], .app "exp" [.pub "g", .fresh 18]], .fresh 0]]]]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"ekR", .fresh⟩, .fresh 18), (⟨"ltkI", .fresh⟩, .fresh 0), (⟨"ltkR", .fresh⟩, .fresh 6), (⟨"X", .msg⟩, .app "exp" [.pub "g", .fresh 12]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$A")]
def i11 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [3, 20, 32])⟩
def s11 : ExecTrace := runStep transition s10 i11

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig STS_MAC.Register_pk_clone.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig STS_MAC.Register_pk_clone.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig STS_MAC.Init_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "$I", .app "pair" [.pub "$A", .app "snd" [.app "snd" [.sent 15]]]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig STS_MAC.Resp_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.pub "$E", .app "pair" [.pub "$I", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 21]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 21]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 21]]]]]]]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig STS_MAC.Init_2.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig STS_MAC.Sessionkey_Reveal.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.sent 28) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.pub "$I", .app "pair" [.pub "$A", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 26]]], .app "snd" [.app "snd" [.app "snd" [.sent 26]]]]]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig STS_MAC.Resp_2.deep bs11 (by native_decide) (by native_decide))

theorem reachable : s11.Reachable transition := r11

theorem linear : Linear TamarinDyLean.DFact s11 := linear_of_nodup s11 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s11).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s11 STS_MAC.KI_Perfect_Forward_Secrecy_R.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s11))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s11 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ STS_MAC.KI_Perfect_Forward_Secrecy_R := fun h => TamarinDyLean.ev_false (actionAt_iff s11) (by native_decide) (((semantics_iff STS_MAC.KI_Perfect_Forward_Secrecy_R.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s11 reachable linear restrictions_hold)
end STS_MAC.Replay
