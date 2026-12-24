-- The replay of Tamarin's trace for lemma `Secrecy` of `examples/features/auto-sources/spore/SpliceAS.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.spore.SpliceAS.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.spore.SpliceAS.ReplayModel

set_option tamarin.corpusLemmas true

namespace SpliceAS.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "?x", .app "pair" [.pub "$U", .pub "?n"]]] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 2), (⟨"U", .pub⟩, .pub "$C")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ltkC", .fresh⟩, .fresh 2), (⟨"n1", .fresh⟩, .fresh 6), (⟨"C", .pub⟩, .pub "$C"), (⟨"S", .pub⟩, .pub "$S")]
def i3 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 10), (⟨"U", .pub⟩, .pub "$U")]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 10), (⟨"U", .pub⟩, .pub "$U")]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [12])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.pub "Req", .app "pair" [.pub "$C", .app "pair" [.pub "$U", .fresh 6]]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 18), (⟨"U", .pub⟩, .pub "AS")]
def i7 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"ltkAS", .fresh⟩, .fresh 18), (⟨"ltkY", .fresh⟩, .fresh 10), (⟨"n", .msg⟩, .fresh 6), (⟨"x", .msg⟩, .pub "$C"), (⟨"y", .msg⟩, .pub "$U")]
def i8 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [17, 20, 13])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"ltkAS", .fresh⟩, .fresh 18), (⟨"ltkY", .fresh⟩, .fresh 10), (⟨"n", .msg⟩, .pub "?n"), (⟨"x", .msg⟩, .pub "?x"), (⟨"y", .msg⟩, .pub "$U")]
def i9 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [1, 20, 13])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.pub "AS", .app "pair" [.pub "$C", .app "pair" [.fresh 6, .app "pair" [.app "pk" [.fresh 10], .app "sign" [.app "pair" [.pub "Key", .app "pair" [.pub "AS", .app "pair" [.pub "$C", .app "pair" [.fresh 6, .app "pk" [.fresh 10]]]]], .fresh 18]]]]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"l", .fresh⟩, .fresh 29), (⟨"ltkAS", .fresh⟩, .fresh 18), (⟨"ltkC", .fresh⟩, .fresh 2), (⟨"n1", .fresh⟩, .fresh 6), (⟨"n2", .fresh⟩, .fresh 30), (⟨"t", .fresh⟩, .fresh 28), (⟨"pkS", .msg⟩, .app "pk" [.fresh 10]), (⟨"C", .pub⟩, .pub "$C"), (⟨"S", .pub⟩, .pub "$S")]
def i11 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [27, 8, 21, 4])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.fresh 30 : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "Req", .app "pair" [.pub "?x", .app "pair" [.pub "$U", .pub "?n"]]]) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig SpliceAS.Register_pk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig SpliceAS.C_to_AS.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig SpliceAS.Register_pk.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig SpliceAS.Reveal_ltk.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.pub "Req", .app "pair" [.pub "$C", .app "pair" [.pub "$U", .app "snd" [.app "snd" [.app "snd" [.sent 9]]]]]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig SpliceAS.Register_pk.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig SpliceAS.AS_send_key.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig SpliceAS.AS_send_key.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.pub "AS", .app "pair" [.pub "$C", .app "pair" [.app "snd" [.app "snd" [.app "snd" [.sent 9]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.sent 25]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 23]]]]]]]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig SpliceAS.C_to_S.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "snd" [.app "adec" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 33]]]]], .sent 15]]) _ (by native_decide))

theorem reachable : s12.Reachable transition := r12

theorem linear : Linear TamarinDyLean.DFact s12 := linear_of_nodup s12 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s12).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s12 SpliceAS.Secrecy.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s12))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s12 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ SpliceAS.Secrecy := fun h => TamarinDyLean.ev_false (actionAt_iff s12) (by native_decide) (((semantics_iff SpliceAS.Secrecy.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s12 reachable linear restrictions_hold)
end SpliceAS.Replay
